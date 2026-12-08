import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.CosetOrthMatrices

/-!
# `G4` Outer Coset Completeness for `.orth` and Unified Coset Specification (`PhaseD_AS.G4Outer.CosetReps`)

Completes coset coverage (`g4CosetsM?_orth`) for orthogonal geometries (`PΩ` in `PΓO`), proves the
unified specification `g4CosetsM?_spec` across `.sp`, `.su`, and `.orth`, and establishes
`pullbackS G Ambient` generation, normality, and index bounds (`g4OuterGen_spec`) for
`cosetsP` / `p1OuterP`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer

open Equiv Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.PhaseC_HA
open scoped LinearAlgebra.Projectivization

noncomputable section

private lemma index_two_mul_inv_mem {G : Type*} [Group G] (H : Subgroup G)
    (hidx : H.index = 2) (x y : G) (hx : x ∉ H) (hy : y ∉ H) :
    x * y⁻¹ ∈ H := by
  classical
  haveI : H.FiniteIndex := ⟨by omega⟩
  haveI : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  letI : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  have hcard : Fintype.card (G ⧸ H) = 2 := by
    rw [Fintype.card_eq_nat_card, ← Subgroup.index_eq_card]; exact hidx
  let q1 : G ⧸ H := QuotientGroup.mk 1
  let qy : G ⧸ H := QuotientGroup.mk y⁻¹
  let qx : G ⧸ H := QuotientGroup.mk x⁻¹
  have hqy : qy ≠ q1 := fun h => hy (by have hq := QuotientGroup.eq.1 h; simpa using hq)
  have hqx : qx ≠ q1 := fun h => hx (by have hq := QuotientGroup.eq.1 h; simpa using hq)
  have huniv : ({q1, qy} : Finset (G ⧸ H)) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_pair hqy.symm, hcard]
  have hmem : qx ∈ ({q1, qy} : Finset (G ⧸ H)) := by rw [huniv]; exact Finset.mem_univ _
  rcases Finset.mem_insert.1 hmem with h1 | h2
  · exact absurd h1 hqx
  · have heq : qx = qy := Finset.mem_singleton.1 h2
    have hq := QuotientGroup.eq.1 heq
    simpa only [inv_inv] using hq

private lemma g4CosetsM?_orth_item {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (hk : D.kind = .orth)
    {hyp aniso : List (Fin D.d → Fin D.q)} {Binv : Fin D.d → Fin D.d → Fin D.q}
    (LB : let _ : Fact D.p.Prime := G.hp
      (Fin D.d → GaloisField D.p D.e) ≃ₗ[GaloisField D.p D.e] (Fin D.d → GaloisField D.p D.e))
    (hLB_entry : let _ : Fact D.p.Prime := G.hp
      ∀ (u : Fin D.d → GaloisField D.p D.e) i,
        LB u i = ∑ m : Fin D.d, G.eF ⟨ffColsMat D.ops (hyp ++ aniso) i m⟩ * u m)
    (hLBinv : let _ : Fact D.p.Prime := G.hp
      ∀ v : Fin D.d → Fin D.q,
        (fun i => G.eF ⟨ffMatMulVec D.ops Binv v i⟩) = LB.symm (fun i => G.eF ⟨v i⟩))
    (k : ℕ) (Ak : Fin D.d → Fin D.d → Fin D.q)
    (LAk : let _ : Fact D.p.Prime := G.hp
      (Fin D.d → GaloisField D.p D.e) ≃ₗ[GaloisField D.p D.e] (Fin D.d → GaloisField D.p D.e))
    (gFk : let _ : Fact D.p.Prime := G.hp; Perm (Fin D.d → GaloisField D.p D.e))
    (hLAk : let _ : Fact D.p.Prime := G.hp
      ∀ v : Fin D.d → Fin D.q,
        (fun i => G.eF ⟨ffMatMulVec D.ops Ak v i⟩) = LAk (fun i => G.eF ⟨v i⟩))
    (hgFk_eq : let _ : Fact D.p.Prime := G.hp
      ∀ v, gFk v = LB (LAk (fun i => frobPowRingAut (GaloisField D.p D.e) D.p k (LB.symm v i))))
    (hgFk_add : let _ : Fact D.p.Prime := G.hp
      ∀ x y, gFk (x + y) = gFk x + gFk y)
    (hgFk_smul : let _ : Fact D.p.Prime := G.hp
      ∀ (r : GaloisField D.p D.e) x,
        gFk (r • x) = frobPowRingAut (GaloisField D.p D.e) D.p k r • gFk x)
    (hQgFk : letI : Fact D.p.Prime := G.hp
      let Q := quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
      ∀ x, Q (gFk x) = frobPowRingAut (GaloisField D.p D.e) D.p k (Q x))
    (Mlin : Fin D.d → Fin D.d → Fin D.q)
    (LMlin : let _ : Fact D.p.Prime := G.hp
      (Fin D.d → GaloisField D.p D.e) ≃ₗ[GaloisField D.p D.e] (Fin D.d → GaloisField D.p D.e))
    (hLMlin : let _ : Fact D.p.Prime := G.hp
      ∀ v : Fin D.d → Fin D.q,
        (fun i => G.eF ⟨ffMatMulVec D.ops Mlin v i⟩) = LMlin (fun i => G.eF ⟨v i⟩))
    (cM : let _ : Fact D.p.Prime := G.hp; GaloisField D.p D.e) (hcM0 : cM ≠ 0)
    (hQM : letI : Fact D.p.Prime := G.hp
      let Q := quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
      ∀ x, Q ((LB.symm.trans (LMlin.trans LB)) x) = cM * Q x) :
    letI : Fact D.p.Prime := G.hp
    letI : Fact D.p.Prime := G.hp
    haveI : Nonempty (Fin D.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
    let K := GaloisField D.p D.e
    let V := Fin D.d → K
    let Q := quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
    let Bmat := ffColsMat D.ops (hyp ++ aniso)
    let gFun : Perm V := (LB.symm.trans (LMlin.trans LB)).toEquiv * gFk
    ∃ (hgGL : gFun ∈ GammaL K V) (σm : Perm (Fin M)),
      ffFrobSemilinActionM? D G.hMleN (ffMatMul D.ops Bmat (ffMatMul D.ops Mlin Ak)) Binv k = some σm ∧
      MatchesOnS G (projHom K V ⟨gFun, hgGL⟩) σm ∧
      projHom K V ⟨gFun, hgGL⟩ ∈ PGammaO K V Q := by
  letI : Fact D.p.Prime := G.hp
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let eF := G.eF
  let K := GaloisField D.p D.e
  let V := Fin D.d → K
  let Q := quadFormOfMat (fun x => eF ⟨x⟩) D.formMat
  let Bmat := ffColsMat D.ops (hyp ++ aniso)
  let σ_k := frobPowRingAut K D.p k
  haveI : Nonempty (Fin D.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
  let LMlin_V : V ≃ₗ[K] V := LB.symm.trans (LMlin.trans LB)
  let gFun : Perm V := LMlin_V.toEquiv * gFk
  have hg_eq : ∀ v : V, gFun v = (LAk.trans (LMlin.trans LB)) (fun i => σ_k (LB.symm v i)) := fun v => by
    change LMlin_V (gFk v) = LB (LMlin (LAk (fun i => σ_k (LB.symm v i))))
    rw [hgFk_eq]; dsimp only [LMlin_V, LinearEquiv.trans_apply]; rw [LB.symm_apply_apply]
  have hadd : ∀ x y : V, gFun (x + y) = gFun x + gFun y := fun x y => by
    change LMlin_V (gFk (x + y)) = LMlin_V (gFk x) + LMlin_V (gFk y)
    rw [hgFk_add, LMlin_V.map_add]
  have hsmul : ∀ (r : K) (x : V), gFun (r • x) = σ_k r • gFun x := fun r x => by
    change LMlin_V (gFk (r • x)) = σ_k r • LMlin_V (gFk x)
    rw [hgFk_smul, LMlin_V.map_smul]
  have hgGL : gFun ∈ GammaL K V := ⟨σ_k, hadd, hsmul⟩
  have hQg : ∀ x : V, Q (gFun x) = cM * σ_k (Q x) := fun x => by
    change Q (LMlin_V (gFk x)) = cM * σ_k (Q x)
    rw [hQM, hQgFk]
  have hg_GamO : gFun ∈ GammaOV K V Q := ⟨hgGL, σ_k, cM, hcM0, hsmul, hQg⟩
  have hmulVec_assoc : ∀ (P R : Fin D.d → Fin D.d → Fin D.q) (w : Fin D.d → Fin D.q)
      (LP LR : V ≃ₗ[K] V),
      (∀ z, (fun i => eF ⟨ffMatMulVec D.ops P z i⟩) = LP (fun i => eF ⟨z i⟩)) →
      (∀ z, (fun i => eF ⟨ffMatMulVec D.ops R z i⟩) = LR (fun i => eF ⟨z i⟩)) →
      (fun i => eF ⟨ffMatMulVec D.ops (ffMatMul D.ops P R) w i⟩) =
        (LR.trans LP) (fun i => eF ⟨w i⟩) := fun P R w LP LR hLP hLR => by
    have hm1 : (fun i => eF ⟨ffMatMulVec D.ops (ffMatMul D.ops P R) w i⟩) =
        (fun i => eF ⟨ffMatMulVec D.ops P (ffMatMulVec D.ops R w) i⟩) := by
      ext i; rw [ffMatMulVec_eq G.hOps eF, ffMatMulVec_eq G.hOps eF]
      simp_rw [ffMatMul_eq G.hOps eF, ffMatMulVec_eq G.hOps eF]
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm]
    rw [hm1, hLP, hLR]; rfl
  have hLA : ∀ v : Fin D.d → Fin D.q,
      (fun i => eF ⟨ffMatMulVec D.ops (ffMatMul D.ops Bmat (ffMatMul D.ops Mlin Ak)) v i⟩) =
      (LAk.trans (LMlin.trans LB)) (fun i => eF ⟨v i⟩) := fun v => by
    have hB : ∀ z : Fin D.d → Fin D.q,
        (fun i => eF ⟨ffMatMulVec D.ops Bmat z i⟩) = LB (fun i => eF ⟨z i⟩) := fun z => by
      ext i; rw [ffMatMulVec_eq G.hOps eF, hLB_entry]
    have hMA : ∀ z : Fin D.d → Fin D.q,
        (fun i => eF ⟨ffMatMulVec D.ops (ffMatMul D.ops Mlin Ak) z i⟩) =
        (LAk.trans LMlin) (fun i => eF ⟨z i⟩) := fun z => hmulVec_assoc Mlin Ak z LMlin LAk hLMlin hLAk
    exact hmulVec_assoc Bmat (ffMatMul D.ops Mlin Ak) v LB (LAk.trans LMlin) hB hMA
  have hPG : projHom K V ⟨gFun, hgGL⟩ ∈ PGammaO K V Q := by
    rw [PGammaO, projImage_eq_map (GammaOV K V Q) (fun _ h => h.1)]
    exact ⟨⟨gFun, hgGL⟩, hg_GamO, rfl⟩
  obtain ⟨σm, hσm, hmσ⟩ := ffFrobSemilinActionM?_spec G
    (ffMatMul D.ops Bmat (ffMatMul D.ops Mlin Ak)) Binv k
    (LAk.trans (LMlin.trans LB)) LB.symm hLA
    (fun v => hLBinv v) σ_k (fun x => frobPowRingAut_apply K D.p k x) gFun hgGL hg_eq
    (g4Orth_hS_gam G hk (projHom K V ⟨gFun, hgGL⟩) hPG)
  exact ⟨hgGL, σm, hσm, hmσ, hPG⟩

private lemma g4CosetsM?_orth_cover_aux {p e d : ℕ} [Fact p.Prime]
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e))
    (g : Perm (Fin d → GaloisField p e))
    (σ : GaloisField p e ≃+* GaloisField p e) (c : GaloisField p e) (hc0 : c ≠ 0)
    (hadd : ∀ x y, g (x + y) = g x + g y)
    (hsmul : ∀ (r : GaloisField p e) x, g (r • x) = σ r • g x)
    (hQg : ∀ x, Q (g x) = c * σ (Q x))
    (a : (GaloisField p e)ˣ) (k : ℕ) (hσk : σ = frobPowRingAut (GaloisField p e) p k)
    (gBase : Perm (Fin d → GaloisField p e))
    (hgB_add : ∀ x y, gBase (x + y) = gBase x + gBase y)
    (hgB_smul : ∀ (r : GaloisField p e) x, gBase (r • x) = frobPowRingAut (GaloisField p e) p k r • gBase x)
    (cC : GaloisField p e) (hc_eq : c = cC * ((a : GaloisField p e) * a))
    (hQB : ∀ x, Q (gBase x) = cC * frobPowRingAut (GaloisField p e) p k (Q x)) :
    let K := GaloisField p e
    let V := Fin d → K
    ∃ (L : V ≃ₗ[K] V),
      L.toEquiv ∈ GOV K V Q ∧
      (∀ x : V, L x = (a⁻¹ : K) • g (gBase⁻¹ x)) := by
  let K := GaloisField p e
  let V := Fin d → K
  let σ_k := frobPowRingAut K p k
  have hcC0 : cC ≠ 0 := fun h0 => hc0 (by rw [hc_eq, h0, zero_mul])
  have hgB_inv_add : ∀ x y : V, gBase⁻¹ (x + y) = gBase⁻¹ x + gBase⁻¹ y := fun x y => by
    apply gBase.injective; rw [perm_apply_inv_self, hgB_add, perm_apply_inv_self, perm_apply_inv_self]
  have hgB_inv_smul : ∀ (r : K) (x : V), gBase⁻¹ (r • x) = σ_k.symm r • gBase⁻¹ x := fun r x => by
    apply gBase.injective; rw [perm_apply_inv_self, hgB_smul, RingEquiv.apply_symm_apply, perm_apply_inv_self]
  let L : V ≃ₗ[K] V :=
    { toFun := fun x => (a⁻¹ : K) • g (gBase⁻¹ x)
      invFun := fun y => gBase (g⁻¹ ((a : K) • y))
      left_inv := fun x => by dsimp only; simp
      right_inv := fun y => by dsimp only; simp
      map_add' := fun x y => by change (a⁻¹ : K) • g (gBase⁻¹ (x + y)) = _; rw [hgB_inv_add, hadd, smul_add]
      map_smul' := fun r x => by
        change (a⁻¹ : K) • g (gBase⁻¹ (r • x)) = r • ((a⁻¹ : K) • g (gBase⁻¹ x))
        rw [hgB_inv_smul, hsmul, hσk, RingEquiv.apply_symm_apply, smul_comm] }
  have hQL : ∀ x : V, Q (L x) = Q x := fun x => by
    change Q ((a⁻¹ : K) • g (gBase⁻¹ x)) = Q x
    rw [QuadraticMap.map_smul, smul_eq_mul, hQg, hσk]
    have hQBinv : σ_k (Q (gBase⁻¹ x)) = cC⁻¹ * Q x := by
      have h := hQB (gBase⁻¹ x)
      rw [perm_apply_inv_self] at h
      change Q x = cC * σ_k (Q (gBase⁻¹ x)) at h
      rw [h]; field_simp [hcC0]
    rw [hQBinv, hc_eq]
    have ha0 : (a : K) ≠ 0 := a.ne_zero
    field_simp [ha0, hcC0]
  exact ⟨L, ⟨L, rfl, hQL⟩, fun _ => rfl⟩

private lemma g4Orth_cover_finish {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Nontrivial V]
    (Q : QuadraticForm K V) (g gC : Perm V) (hgGL : g ∈ GammaL K V) (hgC_GL : gC ∈ GammaL K V)
    (a : Kˣ) (L_om : Perm V) (hOm : L_om ∈ OmegaV K V Q)
    (hrel : ∀ x : V, (g * gC⁻¹) x = (a : K) • L_om x) :
    projHom K V ⟨g, hgGL⟩ * (projHom K V ⟨gC, hgC_GL⟩)⁻¹ ∈ POmega K V Q := by
  have hOm_GL : OmegaV K V Q ≤ GammaL K V := fun _ h => GLV_le_GammaL K V (OmegaV_le_GLV K V Q h)
  have hg_inv : (projHom K V ⟨g, hgGL⟩ * (projHom K V ⟨gC, hgC_GL⟩)⁻¹) =
      projHom K V ⟨L_om, hOm_GL hOm⟩ := by
    ext P
    induction P using Projectivization.ind with
    | h v hv =>
      have hv1 : gC⁻¹ v ≠ 0 := fun h0 =>
        hv (gC⁻¹.injective (h0.trans (GammaL_map_zero K V ((GammaL K V).inv_mem hgC_GL)).symm))
      have hv2 : (g * gC⁻¹) v ≠ 0 := fun h0 =>
        hv ((g * gC⁻¹).injective (h0.trans (GammaL_map_zero K V ((GammaL K V).mul_mem hgGL ((GammaL K V).inv_mem hgC_GL))).symm))
      have hv3 : L_om v ≠ 0 := fun h0 =>
        hv (L_om.injective (h0.trans (GammaL_map_zero K V (hOm_GL hOm)).symm))
      change projHom K V ⟨g, hgGL⟩ ((projHom K V ⟨gC, hgC_GL⟩)⁻¹ (Projectivization.mk K v hv)) =
        projHom K V ⟨L_om, hOm_GL hOm⟩ (Projectivization.mk K v hv)
      rw [← (projHom K V).map_inv]
      change projPerm ⟨g, hgGL⟩ (projPerm ⟨gC⁻¹, (GammaL K V).inv_mem hgC_GL⟩ (Projectivization.mk K v hv)) =
        projPerm ⟨L_om, hOm_GL hOm⟩ (Projectivization.mk K v hv)
      rw [projPerm_mk ⟨gC⁻¹, (GammaL K V).inv_mem hgC_GL⟩ v hv hv1,
        projPerm_mk ⟨g, hgGL⟩ (gC⁻¹ v) hv1 hv2,
        projPerm_mk ⟨L_om, hOm_GL hOm⟩ v hv hv3]
      exact (Projectivization.mk_eq_mk_iff K _ _ hv2 hv3).2 ⟨a, by
        change (a : K) • L_om v = (g * gC⁻¹) v
        exact (hrel v).symm⟩
  rw [hg_inv, POmega, projImage_eq_map]
  case hS => exact hOm_GL
  exact ⟨⟨L_om, hOm_GL hOm⟩, hOm, rfl⟩

lemma g4CosetsM?_orth {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (hPrimLit : PrimitiveLiterature)
    (hk : D.kind = .orth) :
    letI : Fact D.p.Prime := G.hp
    let K := GaloisField D.p D.e
    let V := Fin D.d → K
    let Q := quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
    ∃ cosetsM : List (Perm (Fin M)),
      g4CosetsM? D G.hMleN = some cosetsM ∧
      cosetsM.length ≤ 8 * M * M ∧
      (∀ σ ∈ cosetsM, σ ∈ pullbackS G (PGammaO K V Q)) ∧
      (∀ τ ∈ PGammaO K V Q, ∃ σ ∈ cosetsM, ∃ τc ∈ PGammaO K V Q,
        MatchesOnS G τc σ ∧ τ * τc⁻¹ ∈ POmega K V Q) := by
  classical
  letI : Fact D.p.Prime := G.hp
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let eF := G.eF
  let K := GaloisField D.p D.e
  let V := Fin D.d → K
  let Q := quadFormOfMat (fun x => eF ⟨x⟩) D.formMat
  have hd9 := G.hd9
  haveI : Nonempty (Fin D.d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨⟨hyp, aniso⟩, hWitt⟩ := buildOrthWitt?_complete G hk
  have hv : verifyOrthWittB D.ops D.p D.d D.formMat hyp aniso = true := by
    have hw := hWitt
    unfold buildOrthWitt? at hw; dsimp only at hw
    cases hn : normOrthAniso? D.ops D.p D.formMat (buildOrthWittLoop D.ops D.formMat (D.d / 2)
        ((List.finRange D.d).map (ffStdVec D.ops D.d))).2 with
    | none => rw [hn] at hw; cases hw
    | some an' =>
      rw [hn] at hw; dsimp only at hw
      split_ifs at hw with hv'
      · cases hw; exact hv'
  obtain ⟨_, _, hlen, hLI, _, _, _, _⟩ := verifyOrthWittB_sound G.hOps eF D.formMat hyp aniso hv
  let all := hyp ++ aniso
  let Bmat := ffColsMat D.ops all
  have hBmat_col : ∀ j : Fin D.d, (fun r => eF ⟨Bmat r j⟩) = fun r => eF ⟨(all.getD j.1 (fun _ => D.ops.zero)) r⟩ :=
    fun _ => rfl
  obtain ⟨Binv, hBinv_eq⟩ := ffColsMat_invert_complete G.hOps eF all hlen hLI
  obtain ⟨hBmat_Binv, hBinv_Bmat⟩ := ffInvertMat?_sound G.hOps eF Bmat Binv hBinv_eq
  let LB : V ≃ₗ[K] V := linEquivOfFFMat G.hOps eF Bmat Binv hBmat_Binv hBinv_Bmat
  have hLB_entry : ∀ (u : V) i, LB u i = ∑ m : Fin D.d, eF ⟨Bmat i m⟩ * u m := fun _ _ => rfl
  have hLB_std : ∀ i : Fin D.d, LB (Pi.single i 1) = fun r => eF ⟨(all.getD i.1 (fun _ => D.ops.zero)) r⟩ := fun i => by
    ext r; rw [hLB_entry]; simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [congrFun (hBmat_col i) r]
  have hLBinv : ∀ v : Fin D.d → Fin D.q,
      (fun i => eF ⟨ffMatMulVec D.ops Binv v i⟩) = LB.symm (fun i => eF ⟨v i⟩) := fun v => by
    ext i; rw [ffMatMulVec_eq G.hOps eF]; rfl
  have hfMats_ex : ∀ l : List ℕ, ∃ fM : List (Fin D.d → Fin D.d → Fin D.q),
      l.mapM (fun k => g4OrthFkMat? D hyp aniso k) = some fM ∧
      fM.length = l.length ∧
      ∀ (i : Fin l.length), g4OrthFkMat? D hyp aniso (l[i.1]'i.2) = some (fM.getD i.1 (ffIdMat D.ops D.d)) := by
    intro l; induction l with
    | nil => exact ⟨[], rfl, rfl, fun i => Fin.elim0 i⟩
    | cons k t ih =>
      obtain ⟨Ak, _, _, hAk, _⟩ := g4Orth_fk_spec G hv LB hLB_std k
      obtain ⟨fM', hfM', hlen', hget'⟩ := ih
      refine ⟨Ak :: fM', ?_, by simp [hlen'], fun i => ?_⟩
      · rw [List.mapM_cons, hAk, hfM']; rfl
      · cases i using Fin.cases with
        | zero => exact hAk
        | succ j => exact hget' j
  obtain ⟨fMats, hfMats_eq, hfMats_len, hfMats_get⟩ := hfMats_ex (List.range D.e)
  have hfMats_getD : ∀ k : Fin D.e,
      g4OrthFkMat? D hyp aniso k.1 = some (fMats.getD k.1 (ffIdMat D.ops D.d)) := fun k => by
    have hk_lt : k.1 < (List.range D.e).length := by simp [k.2]
    simpa [List.getElem_range] using hfMats_get ⟨k.1, hk_lt⟩
  let hsp := G.hKindSpec
  have hQnd : (QuadraticMap.polarBilin Q).Nondegenerate := by rw [hk] at hsp; exact hsp.2.2.1
  have htr := hPrimLit.classicalPolarTrans.2 D.p D.e D.d Q G.he (by omega) hQnd
  have hqM := g4_q_lt_M G
  have heM : D.e ≤ M := by
    have hp2 : 2 ≤ D.p := G.hp.out.two_le
    calc D.e ≤ 2 ^ D.e := Nat.le_of_lt Nat.lt_two_pow_self
      _ ≤ D.p ^ D.e := Nat.pow_le_pow_left hp2 D.e
      _ = D.q := G.hq
      _ ≤ M := by omega
  have hmapM_gen : ∀ {α : Type} (l : List α) (f : α → Option (Perm (Fin M))),
      (∀ x ∈ l, ∃ σ, f x = some σ) →
      ∃ res : List (Perm (Fin M)), l.mapM f = some res ∧ res.length = l.length ∧
        (∀ σ ∈ res, ∃ x ∈ l, f x = some σ) ∧
        (∀ x ∈ l, ∃ σ ∈ res, f x = some σ) := by
    intro α l f h
    induction l with
    | nil => exact ⟨[], rfl, rfl, fun _ hc => by simp at hc, fun _ hx => by simp at hx⟩
    | cons x t ih =>
      obtain ⟨σ0, hσ0⟩ := h x List.mem_cons_self
      obtain ⟨res', hres', hlen', hf', hb'⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      refine ⟨σ0 :: res', ?_, by simp [hlen'], ?_, ?_⟩
      · rw [List.mapM_cons, hσ0, hres']; rfl
      · intro σ hσ; rcases List.mem_cons.1 hσ with rfl | hσ
        · exact ⟨x, List.mem_cons_self, hσ0⟩
        · obtain ⟨y, hy, hyf⟩ := hf' σ hσ; exact ⟨y, List.mem_cons_of_mem _ hy, hyf⟩
      · intro y hy; rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨σ0, List.mem_cons_self, hσ0⟩
        · obtain ⟨σ, hσ, hσf⟩ := hb' y hy; exact ⟨σ, List.mem_cons_of_mem _ hσ, hσf⟩
  let idM := ffIdMat D.ops D.d
  let Lid : V ≃ₗ[K] V := LinearEquiv.refl K V
  have hLid : ∀ v : Fin D.d → Fin D.q, (fun i => eF ⟨ffMatMulVec D.ops idM v i⟩) = Lid (fun i => eF ⟨v i⟩) := fun v => by
    ext i; rw [ffMatMulVec_eq G.hOps eF]; dsimp only [idM, ffIdMat, Lid, LinearEquiv.refl_apply]
    rw [Finset.sum_eq_single i]
    · simp [show (⟨D.ops.one⟩ : FFCarrier D.q D.ops) = 1 from rfl]
    · intro j _ hj; simp [beq_false_of_ne hj.symm, show (⟨D.ops.zero⟩ : FFCarrier D.q D.ops) = 0 from rfl]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQ_Lid : ∀ x : V, Q ((LB.symm.trans (Lid.trans LB)) x) = 1 * Q x := fun x => by
    dsimp only [Lid, LinearEquiv.trans_apply, LinearEquiv.refl_apply]; rw [LB.apply_symm_apply, one_mul]
  have hmul_assoc : ∀ (M1 M2 : Fin D.d → Fin D.d → Fin D.q) (L1 L2 : V ≃ₗ[K] V),
      (∀ v, (fun i => eF ⟨ffMatMulVec D.ops M1 v i⟩) = L1 (fun i => eF ⟨v i⟩)) →
      (∀ v, (fun i => eF ⟨ffMatMulVec D.ops M2 v i⟩) = L2 (fun i => eF ⟨v i⟩)) →
      ∀ v, (fun i => eF ⟨ffMatMulVec D.ops (ffMatMul D.ops M1 M2) v i⟩) = (L2.trans L1) (fun i => eF ⟨v i⟩) :=
    fun M1 M2 L1 L2 h1 h2 v => by
      have hm1 : (fun i => eF ⟨ffMatMulVec D.ops (ffMatMul D.ops M1 M2) v i⟩) =
          (fun i => eF ⟨ffMatMulVec D.ops M1 (ffMatMulVec D.ops M2 v) i⟩) := by
        ext i; rw [ffMatMulVec_eq G.hOps eF, ffMatMulVec_eq G.hOps eF]
        simp_rw [ffMatMul_eq G.hOps eF, ffMatMulVec_eq G.hOps eF]
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm]
      rw [hm1, h1, h2]; rfl
  have hmapM_comp : ∀ {α β γ : Type} (g : α → β) (h : β → Option γ) (l : List α),
      (l.map g).mapM h = l.mapM (fun x => h (g x)) := fun g h l => by
    induction l with
    | nil => rfl
    | cons a t ih => simp [List.mapM_cons, ih]
  by_cases hp2 : D.p = 2
  · let mR1 : Fin D.d → Fin D.d → Fin D.q := fun i j =>
      if i.1 < 2 && j.1 < 2 then (if i != j then D.ops.one else D.ops.zero)
      else (if i == j then D.ops.one else D.ops.zero)
    obtain ⟨LR1, hLR1, hR1_GOV, hR1_nOm, hR1_Q⟩ := g4Orth_mR1_even2_spec G hPrimLit hk hp2 hv LB hLB_std
    let pairs := [idM, mR1].flatMap fun Mlin => (List.finRange D.e).map fun k => (Mlin, k)
    have hitem : ∀ p ∈ pairs, ∃ σm : Perm (Fin M),
        ffFrobSemilinActionM? D G.hMleN (ffMatMul D.ops Bmat (ffMatMul D.ops p.1 (fMats.getD p.2.1 idM))) Binv p.2.1 = some σm ∧
        ∃ gC : Perm V, ∃ hgC : gC ∈ GammaL K V,
          MatchesOnS G (projHom K V ⟨gC, hgC⟩) σm ∧ projHom K V ⟨gC, hgC⟩ ∈ PGammaO K V Q := by
      intro pr hpr
      obtain ⟨Ak, LAk, gFk, hAk_eq, hLAk, hgFk_eq, _, hgFk_add, hgFk_smul, hQgFk⟩ :=
        g4Orth_fk_spec G hv LB hLB_std pr.2.1
      have hAk_get := hfMats_getD pr.2
      rw [hAk_eq] at hAk_get; rw [← Option.some.inj hAk_get]
      have hpr' : pr.1 = idM ∨ pr.1 = mR1 := by
        simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with ⟨Mlin, rfl | rfl, k, _, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
      rcases hpr' with h1 | h1 <;> rw [h1]
      · obtain ⟨hgGL, σm, hσm, hmσ, hPG⟩ := g4CosetsM?_orth_item G hk LB hLB_entry hLBinv pr.2.1 Ak LAk gFk
          hLAk hgFk_eq hgFk_add hgFk_smul hQgFk idM Lid hLid 1 one_ne_zero hQ_Lid
        exact ⟨σm, hσm, _, hgGL, hmσ, hPG⟩
      · obtain ⟨hgGL, σm, hσm, hmσ, hPG⟩ := g4CosetsM?_orth_item G hk LB hLB_entry hLBinv pr.2.1 Ak LAk gFk
          hLAk hgFk_eq hgFk_add hgFk_smul hQgFk mR1 LR1 hLR1 1 one_ne_zero (fun x => by rw [hR1_Q x, one_mul])
        exact ⟨σm, hσm, _, hgGL, hmσ, hPG⟩
    obtain ⟨cosetsM, hcos_eq, hcos_len, hf_cos, hb_cos⟩ := hmapM_gen pairs
      (fun p => ffFrobSemilinActionM? D G.hMleN (ffMatMul D.ops Bmat (ffMatMul D.ops p.1 (fMats.getD p.2.1 idM))) Binv p.2.1)
      (fun p hp => by obtain ⟨σm, hσm, _⟩ := hitem p hp; exact ⟨σm, hσm⟩)
    have hdef : g4CosetsM? D G.hMleN = some cosetsM := by
      unfold g4CosetsM?; rw [hk]; dsimp only; unfold g4CosetsOrth?
      rw [hWitt]; dsimp only; rw [hBinv_eq]; dsimp only; rw [hfMats_eq]; dsimp only
      rw [ite_eq_left (beq_iff_eq.2 hp2)]
      have hm_eq : (pairs.map fun p => (ffMatMul D.ops Bmat (ffMatMul D.ops p.1 (fMats.getD p.2.1 idM)), p.2.1)) =
          [idM, mR1].flatMap fun Mlin => (List.finRange D.e).map fun k =>
            (ffMatMul D.ops Bmat (ffMatMul D.ops Mlin (fMats.getD k.1 idM)), k.1) := by
        simp only [pairs, List.map_flatMap, List.map_map]; rfl
      rw [← hcos_eq, ← hmapM_comp (fun p => (ffMatMul D.ops Bmat (ffMatMul D.ops p.1 (fMats.getD p.2.1 idM)), p.2.1))
        (fun (A, k) => ffFrobSemilinActionM? D G.hMleN A Binv k) pairs, hm_eq]
    refine ⟨cosetsM, hdef, ?_, ?_, ?_⟩
    · rw [hcos_len]
      have hplen : pairs.length = 2 * D.e := by
        simp only [pairs, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, List.length_map, List.length_finRange]; omega
      rw [hplen]
      calc 2 * D.e ≤ 2 * M := Nat.mul_le_mul_left 2 heM
        _ ≤ 8 * M * M := by nlinarith [show 1 ≤ M by omega]
    · intro σ hσ
      obtain ⟨p, hp, hp_act⟩ := hf_cos σ hσ
      obtain ⟨σm, hσm, gC, hgC, hmC, hPG⟩ := hitem p hp
      rw [← Option.some.inj (hp_act.symm.trans hσm)] at hmC
      exact ⟨_, hPG, hmC⟩
    · intro τ hτ
      have hτ' := hτ
      rw [PGammaO, projImage_eq_map (GammaOV K V Q) (fun _ h => h.1)] at hτ'
      rcases hτ' with ⟨⟨g, hgGL⟩, ⟨_, σ, c, hc0, hg_smul, hQg⟩, rfl⟩
      have hg_add := GammaL_add K V hgGL
      obtain ⟨k, hk_lt, hσk⟩ := ringAut_eq_frobPow_lt D.p D.e G.he σ
      have hσk' : σ = frobPowRingAut K D.p k :=
        RingEquiv.ext fun x => (hσk x).trans (frobPowRingAut_apply K D.p k x).symm
      have hsq := g4_square_or_prim_mul_square G.he G.hq G.hOps G.eF c hc0
      rw [if_pos hp2] at hsq
      obtain ⟨a, ha⟩ := hsq
      have hc_eq : c = 1 * ((a : K) * a) := by rw [one_mul, ha]
      obtain ⟨Ak, LAk, gFk, hAk_eq, hLAk, hgFk_eq, _, hgFk_add, hgFk_smul, hQgFk⟩ :=
        g4Orth_fk_spec G hv LB hLB_std k
      have hAk_get := hfMats_getD ⟨k, hk_lt⟩
      rw [hAk_eq] at hAk_get
      obtain ⟨L, hL_GOV, hL_eq⟩ := g4CosetsM?_orth_cover_aux Q g σ c hc0 hg_add hg_smul hQg a k hσk' gFk
        hgFk_add hgFk_smul 1 hc_eq (fun x => by rw [one_mul, hQgFk x])
      have hev_idx := (htr.2.2.2.2.1 hp2).1
      let LR1_V : V ≃ₗ[K] V := LB.symm.trans (LR1.trans LB)
      by_cases hOm : L.toEquiv ∈ OmegaV K V Q
      · obtain ⟨hgBase_GL, σ_id, hσ_id, hm_id, hPG_id⟩ := g4CosetsM?_orth_item G hk LB hLB_entry hLBinv k
          Ak LAk gFk hLAk hgFk_eq hgFk_add hgFk_smul hQgFk idM Lid hLid 1 one_ne_zero hQ_Lid
        have hAk_eq_get : Ak = fMats.getD k (ffIdMat D.ops D.d) :=
          Option.some.inj (hAk_eq.symm.trans (hfMats_getD ⟨k, hk_lt⟩))
        rw [hAk_eq_get] at hσ_id
        have hp_mem : (idM, ⟨k, hk_lt⟩) ∈ pairs :=
          List.mem_flatMap.2 ⟨idM, List.mem_cons_self, List.mem_map.2 ⟨⟨k, hk_lt⟩, List.mem_finRange _, rfl⟩⟩
        obtain ⟨σc, hσc_mem, hσc_act⟩ := hb_cos (idM, ⟨k, hk_lt⟩) hp_mem
        rw [Option.some.inj (hσ_id.symm.trans hσc_act)] at hm_id
        refine ⟨σc, hσc_mem, projHom K V ⟨_, hgBase_GL⟩, hPG_id, hm_id, ?_⟩
        refine g4Orth_cover_finish Q g _ hgGL hgBase_GL a L.toEquiv hOm (fun x => ?_)
        have hLid_V : (LB.symm.trans (Lid.trans LB)).toEquiv = 1 :=
          Equiv.ext fun y => by change LB (Lid (LB.symm y)) = y; simp [Lid]
        rw [hLid_V, one_mul, Perm.mul_apply]
        change g (gFk⁻¹ x) = (a : K) • L x
        rw [hL_eq, smul_smul, mul_inv_cancel₀ a.ne_zero, one_smul]
      · have hL_om : L.toEquiv * LR1_V.toEquiv⁻¹ ∈ OmegaV K V Q := by
          let LG : GOV K V Q := ⟨L.toEquiv, hL_GOV⟩
          let RG : GOV K V Q := ⟨LR1_V.toEquiv, hR1_GOV⟩
          exact index_two_mul_inv_mem ((OmegaV K V Q).subgroupOf (GOV K V Q)) hev_idx LG RG hOm hR1_nOm
        obtain ⟨hgC_GL, σ_r1, hσ_r1, hm_r1, hPG_r1⟩ := g4CosetsM?_orth_item G hk LB hLB_entry hLBinv k
          Ak LAk gFk hLAk hgFk_eq hgFk_add hgFk_smul hQgFk mR1 LR1 hLR1 1 one_ne_zero (fun x => by rw [hR1_Q x, one_mul])
        have hAk_eq_get : Ak = fMats.getD k (ffIdMat D.ops D.d) :=
          Option.some.inj (hAk_eq.symm.trans (hfMats_getD ⟨k, hk_lt⟩))
        rw [hAk_eq_get] at hσ_r1
        have hp_mem : (mR1, ⟨k, hk_lt⟩) ∈ pairs :=
          List.mem_flatMap.2 ⟨mR1, List.mem_cons_of_mem _ (List.mem_singleton.2 rfl),
            List.mem_map.2 ⟨⟨k, hk_lt⟩, List.mem_finRange _, rfl⟩⟩
        obtain ⟨σc, hσc_mem, hσc_act⟩ := hb_cos (mR1, ⟨k, hk_lt⟩) hp_mem
        rw [Option.some.inj (hσ_r1.symm.trans hσc_act)] at hm_r1
        refine ⟨σc, hσc_mem, projHom K V ⟨_, hgC_GL⟩, hPG_r1, hm_r1, ?_⟩
        refine g4Orth_cover_finish Q g _ hgGL hgC_GL a (L.toEquiv * LR1_V.toEquiv⁻¹) hL_om (fun x => ?_)
        change g ((LR1_V.toEquiv * gFk)⁻¹ x) = (a : K) • L.toEquiv (LR1_V.toEquiv⁻¹ x)
        rw [mul_inv_rev, Perm.mul_apply]
        change g (gFk⁻¹ (LR1_V.toEquiv⁻¹ x)) = (a : K) • L (LR1_V.toEquiv⁻¹ x)
        rw [hL_eq, smul_smul, mul_inv_cancel₀ a.ne_zero, one_smul]
  · set prim := ffFindNonSquare D.q D.ops
    obtain ⟨hns_nz, _⟩ := ffFindNonSquare_spec G.he G.hq hp2 G.hOps eF
    let pK : K := eF ⟨prim⟩
    obtain ⟨LR12, hLR12, hR12_SOV, hR12_nOm, hR12_Q⟩ := g4Orth_mR12_odd_spec G hPrimLit hk hp2 hv LB hLB_std
    let LR12_V : V ≃ₗ[K] V := LB.symm.trans (LR12.trans LB)
    let mR12 : Fin D.d → Fin D.d → Fin D.q := ffDiagMat D.ops fun i =>
      if i.1 == 0 then prim else if i.1 == 1 then D.ops.inv prim else D.ops.one
    by_cases hodd_d : D.d % 2 = 1
    · let pairs := [idM, mR12].flatMap fun Mlin => (List.finRange D.e).map fun k => (Mlin, k)
      have hitem : ∀ p ∈ pairs, ∃ σm : Perm (Fin M),
          ffFrobSemilinActionM? D G.hMleN (ffMatMul D.ops Bmat (ffMatMul D.ops p.1 (fMats.getD p.2.1 idM))) Binv p.2.1 = some σm ∧
          ∃ gC : Perm V, ∃ hgC : gC ∈ GammaL K V,
            MatchesOnS G (projHom K V ⟨gC, hgC⟩) σm ∧ projHom K V ⟨gC, hgC⟩ ∈ PGammaO K V Q := by
        intro pr hpr
        obtain ⟨Ak, LAk, gFk, hAk_eq, hLAk, hgFk_eq, _, hgFk_add, hgFk_smul, hQgFk⟩ :=
          g4Orth_fk_spec G hv LB hLB_std pr.2.1
        have hAk_get := hfMats_getD pr.2
        rw [hAk_eq] at hAk_get; rw [← Option.some.inj hAk_get]
        have hpr' : pr.1 = idM ∨ pr.1 = mR12 := by
          simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hpr
          rcases hpr with ⟨Mlin, rfl | rfl, k, _, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
        rcases hpr' with h1 | h1 <;> rw [h1]
        · obtain ⟨hgGL, σm, hσm, hmσ, hPG⟩ := g4CosetsM?_orth_item G hk LB hLB_entry hLBinv pr.2.1 Ak LAk gFk
            hLAk hgFk_eq hgFk_add hgFk_smul hQgFk idM Lid hLid 1 one_ne_zero hQ_Lid
          exact ⟨σm, hσm, _, hgGL, hmσ, hPG⟩
        · obtain ⟨hgGL, σm, hσm, hmσ, hPG⟩ := g4CosetsM?_orth_item G hk LB hLB_entry hLBinv pr.2.1 Ak LAk gFk
            hLAk hgFk_eq hgFk_add hgFk_smul hQgFk mR12 LR12 hLR12 1 one_ne_zero (fun x => by rw [hR12_Q x, one_mul])
          exact ⟨σm, hσm, _, hgGL, hmσ, hPG⟩
      obtain ⟨cosetsM, hcos_eq, hcos_len, hf_cos, hb_cos⟩ := hmapM_gen pairs
        (fun p => ffFrobSemilinActionM? D G.hMleN (ffMatMul D.ops Bmat (ffMatMul D.ops p.1 (fMats.getD p.2.1 idM))) Binv p.2.1)
        (fun p hp => by obtain ⟨σm, hσm, _⟩ := hitem p hp; exact ⟨σm, hσm⟩)
      have hdef : g4CosetsM? D G.hMleN = some cosetsM := by
        unfold g4CosetsM?; rw [hk]; dsimp only; unfold g4CosetsOrth?
        rw [hWitt]; dsimp only; rw [hBinv_eq]; dsimp only; rw [hfMats_eq]; dsimp only
        rw [ite_eq_right (by simpa using hp2), ite_eq_left (beq_iff_eq.2 hodd_d)]
        have hm_eq : (pairs.map fun p => (ffMatMul D.ops Bmat (ffMatMul D.ops p.1 (fMats.getD p.2.1 idM)), p.2.1)) =
            [idM, mR12].flatMap fun Mlin => (List.finRange D.e).map fun k =>
              (ffMatMul D.ops Bmat (ffMatMul D.ops Mlin (fMats.getD k.1 idM)), k.1) := by
          simp only [pairs, List.map_flatMap, List.map_map]; rfl
        rw [← hcos_eq, ← hmapM_comp (fun p => (ffMatMul D.ops Bmat (ffMatMul D.ops p.1 (fMats.getD p.2.1 idM)), p.2.1))
          (fun (A, k) => ffFrobSemilinActionM? D G.hMleN A Binv k) pairs, hm_eq]
      refine ⟨cosetsM, hdef, ?_, ?_, ?_⟩
      · rw [hcos_len]
        have hplen : pairs.length = 2 * D.e := by
          simp only [pairs, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, List.length_map, List.length_finRange]; omega
        rw [hplen]
        calc 2 * D.e ≤ 2 * M := Nat.mul_le_mul_left 2 heM
          _ ≤ 8 * M * M := by nlinarith [show 1 ≤ M by omega]
      · intro σ hσ
        obtain ⟨p, hp, hp_act⟩ := hf_cos σ hσ
        obtain ⟨σm, hσm, gC, hgC, hmC, hPG⟩ := hitem p hp
        rw [← Option.some.inj (hp_act.symm.trans hσm)] at hmC
        exact ⟨_, hPG, hmC⟩
      · intro τ hτ
        have hτ' := hτ
        rw [PGammaO, projImage_eq_map (GammaOV K V Q) (fun _ h => h.1)] at hτ'
        rcases hτ' with ⟨⟨g, hgGL⟩, ⟨_, σ, c, hc0, hg_smul, hQg⟩, rfl⟩
        have hg_add := GammaL_add K V hgGL
        obtain ⟨k, hk_lt, hσk⟩ := ringAut_eq_frobPow_lt D.p D.e G.he σ
        have hσk' : σ = frobPowRingAut K D.p k :=
          RingEquiv.ext fun x => (hσk x).trans (frobPowRingAut_apply K D.p k x).symm
        obtain ⟨Ak, LAk, gFk, hAk_eq, hLAk, hgFk_eq, _, hgFk_add, hgFk_smul, hQgFk⟩ :=
          g4Orth_fk_spec G hv LB hLB_std k
        have hAk_get := hfMats_getD ⟨k, hk_lt⟩
        rw [hAk_eq] at hAk_get
        have hgFk_inv_add : ∀ x y : V, gFk⁻¹ (x + y) = gFk⁻¹ x + gFk⁻¹ y := fun x y =>
          gFk.injective (by rw [perm_apply_inv_self, hgFk_add, perm_apply_inv_self, perm_apply_inv_self])
        have hgFk_inv_smul : ∀ (r : K) (x : V), gFk⁻¹ (r • x) = (frobPowRingAut K D.p k).symm r • gFk⁻¹ x := fun r x =>
          gFk.injective (by rw [perm_apply_inv_self, hgFk_smul, RingEquiv.apply_symm_apply, perm_apply_inv_self])
        let L₀ : V ≃ₗ[K] V :=
          { toFun := fun x => g (gFk⁻¹ x)
            invFun := fun y => gFk (g⁻¹ y)
            left_inv := fun x => by dsimp only; simp
            right_inv := fun y => by dsimp only; simp
            map_add' := fun x y => by rw [hgFk_inv_add, hg_add]
            map_smul' := fun r x => by
              have hg_smul' : ∀ (s : K) (y : V), g (s • y) = σ s • g y := hg_smul
              change g (gFk⁻¹ (r • x)) = r • g (gFk⁻¹ x)
              rw [hgFk_inv_smul, hg_smul', hσk', RingEquiv.apply_symm_apply] }
        have hQL0 : ∀ x : V, Q (L₀ x) = c * Q x := fun x => by
          change Q (g (gFk⁻¹ x)) = c * Q x
          have hQg' : ∀ y, Q (g y) = c * σ (Q y) := hQg
          rw [hQg', hσk']
          have hFk_inv : frobPowRingAut K D.p k (Q (gFk⁻¹ x)) = Q x := by
            have h := hQgFk (gFk⁻¹ x); rw [perm_apply_inv_self] at h; exact h.symm
          rw [hFk_inv]
        obtain ⟨a, ha⟩ := g4_odd_dim_sim_sq hodd_d Q hQnd L₀ c hc0 hQL0
        let L : V ≃ₗ[K] V :=
          { toFun := fun x => (a⁻¹ : K) • L₀ x
            invFun := fun y => L₀.symm ((a : K) • y)
            left_inv := fun x => by
              change L₀.symm ((a : K) • ((a⁻¹ : K) • L₀ x)) = x
              rw [smul_smul, mul_inv_cancel₀ a.ne_zero, one_smul, L₀.symm_apply_apply]
            right_inv := fun y => by
              change (a⁻¹ : K) • L₀ (L₀.symm ((a : K) • y)) = y
              rw [L₀.apply_symm_apply, smul_smul, inv_mul_cancel₀ a.ne_zero, one_smul]
            map_add' := fun x y => by rw [L₀.map_add, smul_add]
            map_smul' := fun r x => by
              change (a⁻¹ : K) • L₀ (r • x) = r • ((a⁻¹ : K) • L₀ x)
              rw [L₀.map_smul, smul_comm] }
        have hL_GOV : L.toEquiv ∈ GOV K V Q := ⟨L, rfl, fun x => by
          change Q ((a⁻¹ : K) • L₀ x) = Q x; rw [QuadraticMap.map_smul, smul_eq_mul, hQL0, ha]
          field_simp [a.ne_zero]⟩
        let negId : V ≃ₗ[K] V :=
          { toFun := fun x => -x
            invFun := fun x => -x
            left_inv := neg_neg
            right_inv := neg_neg
            map_add' := neg_add
            map_smul' := fun r x => (smul_neg r x).symm }
        have hneg_GOV : negId.toEquiv ∈ GOV K V Q := ⟨negId, rfl, fun x => QuadraticMap.map_neg Q x⟩
        have hneg_nSOV : negId.toEquiv ∉ SOV K V Q := by
          rintro ⟨_, L', hLdet, hLeq⟩
          have hL_eq : L' = negId := LinearEquiv.ext fun x => congrArg (fun f : Perm V => f x) hLeq
          have hd1 : LinearMap.det (negId : V →ₗ[K] V) = 1 := by
            rw [← hL_eq, ← LinearEquiv.coe_det]; exact congrArg Units.val hLdet
          have hneg_det : LinearMap.det (negId : V →ₗ[K] V) = (-1 : K) ^ D.d := by
            have hneg_lm : (negId : V →ₗ[K] V) = (-1 : K) • LinearMap.id :=
              LinearMap.ext fun v => by ext i; change -v i = (-1 : K) * v i; ring
            rw [hneg_lm, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun]
          have hpow : (-1 : K) ^ D.d = -1 := by
            have hd_eq : D.d = 2 * (D.d / 2) + 1 := by omega
            rw [hd_eq, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
          rw [hneg_det, hpow] at hd1
          have hchar : (2 : K) = 0 := by
            calc (2 : K) = 1 - (-1) := by ring
              _ = 1 - 1 := by rw [hd1]
              _ = 0 := sub_self 1
          have hp_div := CharP.cast_eq_zero_iff K D.p 2 |>.1 (by simpa using hchar)
          rcases (Nat.dvd_prime Nat.prime_two).1 hp_div with h1 | h2
          · exact G.hp.out.ne_one h1
          · exact hp2 h2
        obtain ⟨_, _, _, _, _, hodd⟩ := htr
        obtain ⟨hidx_SO, hidx_Om, _⟩ := hodd hp2
        have hSOV_pair : ∃ (a' : Kˣ) (L₁ : V ≃ₗ[K] V), L₁.toEquiv ∈ SOV K V Q ∧
            ∀ x, L₁ x = ((a'⁻¹ : Kˣ) : K) • g (gFk⁻¹ x) := by
          by_cases hLS : L.toEquiv ∈ SOV K V Q
          · exact ⟨a, L, hLS, fun x => by change (a⁻¹ : K) • g (gFk⁻¹ x) = ((a⁻¹ : Kˣ) : K) • g (gFk⁻¹ x); rw [Units.val_inv_eq_inv_val]⟩
          · have hL1_SOV : L.toEquiv * negId.toEquiv⁻¹ ∈ SOV K V Q :=
              index_two_mul_inv_mem ((SOV K V Q).subgroupOf (GOV K V Q)) hidx_SO
                ⟨L.toEquiv, hL_GOV⟩ ⟨negId.toEquiv, hneg_GOV⟩ hLS hneg_nSOV
            let L₁ := negId.symm.trans L
            have hL1_eq : L₁.toEquiv = L.toEquiv * negId.toEquiv⁻¹ := rfl
            refine ⟨-a, L₁, hL1_eq ▸ hL1_SOV, fun x => ?_⟩
            have hneg_x : negId.symm x = -x := rfl
            have hLn : L (-x) = -L x := _root_.map_neg L x
            change L (negId.symm x) = (((-a)⁻¹ : Kˣ) : K) • g (gFk⁻¹ x)
            rw [hneg_x, hLn]
            change -((a⁻¹ : K) • g (gFk⁻¹ x)) = _
            rw [Units.val_inv_eq_inv_val, Units.val_neg, inv_neg, neg_smul]
        obtain ⟨a', L₁, hL1_SOV, hL1_eq⟩ := hSOV_pair
        by_cases hOm : L₁.toEquiv ∈ OmegaV K V Q
        · obtain ⟨hgBase_GL, σ_id, hσ_id, hm_id, hPG_id⟩ := g4CosetsM?_orth_item G hk LB hLB_entry hLBinv k
            Ak LAk gFk hLAk hgFk_eq hgFk_add hgFk_smul hQgFk idM Lid hLid 1 one_ne_zero hQ_Lid
          have hAk_eq_get : Ak = fMats.getD k (ffIdMat D.ops D.d) :=
            Option.some.inj (hAk_eq.symm.trans (hfMats_getD ⟨k, hk_lt⟩))
          rw [hAk_eq_get] at hσ_id
          have hp_mem : (idM, ⟨k, hk_lt⟩) ∈ pairs :=
            List.mem_flatMap.2 ⟨idM, List.mem_cons_self, List.mem_map.2 ⟨⟨k, hk_lt⟩, List.mem_finRange _, rfl⟩⟩
          obtain ⟨σc, hσc_mem, hσc_act⟩ := hb_cos (idM, ⟨k, hk_lt⟩) hp_mem
          rw [Option.some.inj (hσ_id.symm.trans hσc_act)] at hm_id
          refine ⟨σc, hσc_mem, projHom K V ⟨_, hgBase_GL⟩, hPG_id, hm_id, ?_⟩
          refine g4Orth_cover_finish Q g _ hgGL hgBase_GL a' L₁.toEquiv hOm (fun x => ?_)
          have hLid_V : (LB.symm.trans (Lid.trans LB)).toEquiv = 1 :=
            Equiv.ext fun y => by change LB (Lid (LB.symm y)) = y; simp [Lid]
          rw [hLid_V, one_mul, Perm.mul_apply]
          change g (gFk⁻¹ x) = (a' : K) • L₁ x
          rw [hL1_eq, smul_smul, Units.val_inv_eq_inv_val, mul_inv_cancel₀ a'.ne_zero, one_smul]
        · have hL_om : L₁.toEquiv * LR12_V.toEquiv⁻¹ ∈ OmegaV K V Q :=
            index_two_mul_inv_mem ((OmegaV K V Q).subgroupOf (SOV K V Q)) hidx_Om
              ⟨L₁.toEquiv, hL1_SOV⟩ ⟨LR12_V.toEquiv, hR12_SOV⟩ hOm hR12_nOm
          obtain ⟨hgC_GL, σ_r12, hσ_r12, hm_r12, hPG_r12⟩ := g4CosetsM?_orth_item G hk LB hLB_entry hLBinv k
            Ak LAk gFk hLAk hgFk_eq hgFk_add hgFk_smul hQgFk mR12 LR12 hLR12 1 one_ne_zero (fun x => by rw [hR12_Q x, one_mul])
          have hAk_eq_get : Ak = fMats.getD k (ffIdMat D.ops D.d) :=
            Option.some.inj (hAk_eq.symm.trans (hfMats_getD ⟨k, hk_lt⟩))
          rw [hAk_eq_get] at hσ_r12
          have hp_mem : (mR12, ⟨k, hk_lt⟩) ∈ pairs :=
            List.mem_flatMap.2 ⟨mR12, List.mem_cons_of_mem _ (List.mem_singleton.2 rfl),
              List.mem_map.2 ⟨⟨k, hk_lt⟩, List.mem_finRange _, rfl⟩⟩
          obtain ⟨σc, hσc_mem, hσc_act⟩ := hb_cos (mR12, ⟨k, hk_lt⟩) hp_mem
          rw [Option.some.inj (hσ_r12.symm.trans hσc_act)] at hm_r12
          refine ⟨σc, hσc_mem, projHom K V ⟨_, hgC_GL⟩, hPG_r12, hm_r12, ?_⟩
          refine g4Orth_cover_finish Q g _ hgGL hgC_GL a' (L₁.toEquiv * LR12_V.toEquiv⁻¹) hL_om (fun x => ?_)
          change g ((LR12_V.toEquiv * gFk)⁻¹ x) = (a' : K) • L₁.toEquiv (LR12_V.toEquiv⁻¹ x)
          rw [mul_inv_rev, Perm.mul_apply]
          change g (gFk⁻¹ (LR12_V.toEquiv⁻¹ x)) = (a' : K) • L₁ (LR12_V.toEquiv⁻¹ x)
          rw [hL1_eq, smul_smul, Units.val_inv_eq_inv_val, mul_inv_cancel₀ a'.ne_zero, one_smul]
    · have heven_d : D.d % 2 = 0 := by omega
      obtain ⟨LR1, hLR1, hR1_GOV, hR1_nSOV, hR1_Q⟩ := g4Orth_mR1_odd_spec G hp2 hv LB hLB_std
      obtain ⟨mS, LS, hmS_eq, hLS, hLS_Q⟩ := g4Orth_mS_even_odd_spec G hp2 heven_d hv LB hLB_std
      let LR1_V : V ≃ₗ[K] V := LB.symm.trans (LR1.trans LB)
      let LS_V : V ≃ₗ[K] V := LB.symm.trans (LS.trans LB)
      let mR1 : Fin D.d → Fin D.d → Fin D.q := fun i j =>
        if i.1 < 2 && j.1 < 2 then (if i != j then D.ops.neg D.ops.one else D.ops.zero)
        else (if i == j then D.ops.one else D.ops.zero)
      let msOf : Bool → (Fin D.d → Fin D.d → Fin D.q) := fun b => if b then mS else idM
      let LSof : Bool → (V ≃ₗ[K] V) := fun b => if b then LS else Lid
      let cSof : Bool → K := fun b => if b then pK else 1
      let mr1Of : Bool → (Fin D.d → Fin D.d → Fin D.q) := fun b => if b then mR1 else idM
      let LR1of : Bool → (V ≃ₗ[K] V) := fun b => if b then LR1 else Lid
      let mr12Of : Bool → (Fin D.d → Fin D.d → Fin D.q) := fun b => if b then mR12 else idM
      let LR12of : Bool → (V ≃ₗ[K] V) := fun b => if b then LR12 else Lid
      let Mof : Bool × Bool × Bool → (Fin D.d → Fin D.d → Fin D.q) := fun t =>
        ffMatMul D.ops (mr12Of t.2.2) (ffMatMul D.ops (mr1Of t.2.1) (msOf t.1))
      let Lof : Bool × Bool × Bool → (V ≃ₗ[K] V) := fun t =>
        (LSof t.1).trans ((LR1of t.2.1).trans (LR12of t.2.2))
      have hMof : ∀ t v, (fun i => eF ⟨ffMatMulVec D.ops (Mof t) v i⟩) = Lof t (fun i => eF ⟨v i⟩) := fun t =>
        hmul_assoc (mr12Of t.2.2) (ffMatMul D.ops (mr1Of t.2.1) (msOf t.1)) (LR12of t.2.2) ((LSof t.1).trans (LR1of t.2.1))
          (by cases t.2.2 <;> [exact hLid; exact hLR12])
          (hmul_assoc (mr1Of t.2.1) (msOf t.1) (LR1of t.2.1) (LSof t.1)
            (by cases t.2.1 <;> [exact hLid; exact hLR1])
            (by cases t.1 <;> [exact hLid; exact hLS]))
      have hLof_Q : ∀ t x, Q ((LB.symm.trans ((Lof t).trans LB)) x) = cSof t.1 * Q x := fun t x => by
        change Q (LB (LR12of t.2.2 (LR1of t.2.1 (LSof t.1 (LB.symm x))))) = cSof t.1 * Q x
        have h12 : ∀ z, Q (LB (LR12of t.2.2 z)) = Q (LB z) := fun z => by
          cases htb : t.2.2
          · simpa [LR12of, htb, LinearEquiv.symm_apply_apply] using hQ_Lid (LB z)
          · simpa [LR12of, htb, LinearEquiv.symm_apply_apply] using hR12_Q (LB z)
        have h1 : ∀ z, Q (LB (LR1of t.2.1 z)) = Q (LB z) := fun z => by
          cases htb : t.2.1
          · simpa [LR1of, htb, LinearEquiv.symm_apply_apply] using hQ_Lid (LB z)
          · simpa [LR1of, htb, LinearEquiv.symm_apply_apply] using hR1_Q (LB z)
        have hs : ∀ z, Q (LB (LSof t.1 z)) = cSof t.1 * Q (LB z) := fun z => by
          cases htb : t.1
          · simpa [LSof, cSof, htb, LinearEquiv.symm_apply_apply] using hQ_Lid (LB z)
          · simpa [LSof, cSof, htb, LinearEquiv.symm_apply_apply] using hLS_Q (LB z)
        rw [h12, h1, hs, LB.apply_symm_apply]
      have hcSof_nz : ∀ b, cSof b ≠ 0 := fun b => by cases b <;> [exact one_ne_zero; exact hns_nz]
      let Btriples : List (Bool × Bool × Bool) :=
        [false, true].flatMap fun bS => [false, true].flatMap fun bR1 => [false, true].map fun bR12 => (bS, bR1, bR12)
      let pairs := Btriples.flatMap fun t => (List.finRange D.e).map fun k => (t, k)
      have hitem : ∀ p ∈ pairs, ∃ σm : Perm (Fin M),
          ffFrobSemilinActionM? D G.hMleN (ffMatMul D.ops Bmat (ffMatMul D.ops (Mof p.1) (fMats.getD p.2.1 idM))) Binv p.2.1 = some σm ∧
          ∃ gC : Perm V, ∃ hgC : gC ∈ GammaL K V,
            MatchesOnS G (projHom K V ⟨gC, hgC⟩) σm ∧ projHom K V ⟨gC, hgC⟩ ∈ PGammaO K V Q := by
        intro pr _
        obtain ⟨Ak, LAk, gFk, hAk_eq, hLAk, hgFk_eq, _, hgFk_add, hgFk_smul, hQgFk⟩ :=
          g4Orth_fk_spec G hv LB hLB_std pr.2.1
        have hAk_get := hfMats_getD pr.2
        rw [hAk_eq] at hAk_get; rw [← Option.some.inj hAk_get]
        obtain ⟨hgGL, σm, hσm, hmσ, hPG⟩ := g4CosetsM?_orth_item G hk LB hLB_entry hLBinv pr.2.1 Ak LAk gFk
          hLAk hgFk_eq hgFk_add hgFk_smul hQgFk (Mof pr.1) (Lof pr.1) (hMof pr.1) (cSof pr.1.1) (hcSof_nz pr.1.1) (hLof_Q pr.1)
        exact ⟨σm, hσm, _, hgGL, hmσ, hPG⟩
      obtain ⟨cosetsM, hcos_eq, hcos_len, hf_cos, hb_cos⟩ := hmapM_gen pairs
        (fun p => ffFrobSemilinActionM? D G.hMleN (ffMatMul D.ops Bmat (ffMatMul D.ops (Mof p.1) (fMats.getD p.2.1 idM))) Binv p.2.1)
        (fun p hp => by obtain ⟨σm, hσm, _⟩ := hitem p hp; exact ⟨σm, hσm⟩)
      have hdef : g4CosetsM? D G.hMleN = some cosetsM := by
        unfold g4CosetsM?; rw [hk]; dsimp only; unfold g4CosetsOrth?
        rw [hWitt]; dsimp only; rw [hBinv_eq]; dsimp only; rw [hfMats_eq]; dsimp only
        rw [ite_eq_right (by simpa using hp2), ite_eq_right (by simpa using heven_d)]
        let mSfn : List (Fin D.d → Fin D.q) → Option (Fin D.d → Fin D.d → Fin D.q) := fun an =>
          match an with
          | [] => some (ffDiagMat D.ops fun i => if i.1 % 2 == 0 then prim else D.ops.one)
          | [v₀, v₁] =>
            let q0 := evalQuadMat D.ops D.d D.formMat v₀
            let q1 := evalQuadMat D.ops D.d D.formMat v₁
            match ffFindBinaryQuadRep? D.ops q0 q1 (D.ops.mul prim q0) with
            | none => none
            | some (x, y) =>
              let c10 := D.ops.neg (D.ops.mul (D.ops.mul q1 y) (D.ops.inv q0))
              some fun i j =>
                if j.1 < hyp.length then
                  if i == j then (if j.1 % 2 == 0 then prim else D.ops.one) else D.ops.zero
                else if j.1 == hyp.length then
                  if i.1 == hyp.length then x else if i.1 == hyp.length + 1 then y else D.ops.zero
                else if j.1 == hyp.length + 1 then
                  if i.1 == hyp.length then c10 else if i.1 == hyp.length + 1 then x else D.ops.zero
                else if i == j then D.ops.one else D.ops.zero
          | _ => none
        have hmS_fn : mSfn aniso = some mS := hmS_eq
        change (match mSfn aniso with
          | none => none
          | some mS =>
            (([idM, mS].flatMap fun ms => [idM, mR1].flatMap fun mr1 => [idM, mR12].map fun mr12 =>
              ffMatMul D.ops mr12 (ffMatMul D.ops mr1 ms)).flatMap fun Mlin =>
              (List.finRange D.e).map fun k => (ffMatMul D.ops Bmat (ffMatMul D.ops Mlin (fMats.getD k.1 idM)), k.1)).mapM
                fun (A, k) => ffFrobSemilinActionM? D G.hMleN A Binv k) = some cosetsM
        rw [hmS_fn]; dsimp only
        have hm_eq : (pairs.map fun p => (ffMatMul D.ops Bmat (ffMatMul D.ops (Mof p.1) (fMats.getD p.2.1 idM)), p.2.1)) =
            ([idM, mS].flatMap fun ms => [idM, mR1].flatMap fun mr1 => [idM, mR12].map fun mr12 =>
              ffMatMul D.ops mr12 (ffMatMul D.ops mr1 ms)).flatMap fun Mlin =>
              (List.finRange D.e).map fun k => (ffMatMul D.ops Bmat (ffMatMul D.ops Mlin (fMats.getD k.1 idM)), k.1) := by
          simp only [pairs, Btriples, List.map_flatMap, List.flatMap_assoc, List.map_map]
          rfl
        rw [← hcos_eq, ← hmapM_comp (fun p => (ffMatMul D.ops Bmat (ffMatMul D.ops (Mof p.1) (fMats.getD p.2.1 idM)), p.2.1))
          (fun (A, k) => ffFrobSemilinActionM? D G.hMleN A Binv k) pairs, hm_eq]
      refine ⟨cosetsM, hdef, ?_, ?_, ?_⟩
      · rw [hcos_len]
        have hblen : Btriples.length = 8 := by decide
        have hplen : pairs.length = 8 * D.e := by
          have : ∀ l : List (Bool × Bool × Bool), (l.flatMap fun t => (List.finRange D.e).map fun k => (t, k)).length = l.length * D.e := fun l => by
            induction l with
            | nil => simp
            | cons _ _ ih => rw [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange, ih, List.length_cons, Nat.add_one_mul]; omega
          rw [show pairs = Btriples.flatMap fun t => (List.finRange D.e).map fun k => (t, k) from rfl, this, hblen]
        rw [hplen]
        calc 8 * D.e ≤ 8 * M := Nat.mul_le_mul_left 8 heM
          _ ≤ 8 * M * M := by nlinarith [show 1 ≤ M by omega]
      · intro σ hσ
        obtain ⟨p, hp, hp_act⟩ := hf_cos σ hσ
        obtain ⟨σm, hσm, gC, hgC, hmC, hPG⟩ := hitem p hp
        rw [← Option.some.inj (hp_act.symm.trans hσm)] at hmC
        exact ⟨_, hPG, hmC⟩
      · intro τ hτ
        have hτ' := hτ
        rw [PGammaO, projImage_eq_map (GammaOV K V Q) (fun _ h => h.1)] at hτ'
        rcases hτ' with ⟨⟨g, hgGL⟩, ⟨_, σ, c, hc0, hg_smul, hQg⟩, rfl⟩
        have hg_add := GammaL_add K V hgGL
        obtain ⟨k, hk_lt, hσk⟩ := ringAut_eq_frobPow_lt D.p D.e G.he σ
        have hσk' : σ = frobPowRingAut K D.p k :=
          RingEquiv.ext fun x => (hσk x).trans (frobPowRingAut_apply K D.p k x).symm
        obtain ⟨a, bS, hc_eq⟩ := g4_square_or_nonsq_mul_square G.he G.hq hp2 G.hOps eF c hc0
        have hc_eq' : c = cSof bS * ((a : K) * a) := by simpa [cSof, pK] using hc_eq
        obtain ⟨Ak, LAk, gFk, hAk_eq, hLAk, hgFk_eq, _, hgFk_add, hgFk_smul, hQgFk⟩ :=
          g4Orth_fk_spec G hv LB hLB_std k
        have hAk_get := hfMats_getD ⟨k, hk_lt⟩
        rw [hAk_eq] at hAk_get
        let gBase : Perm V := (LB.symm.trans ((LSof bS).trans LB)).toEquiv * gFk
        have hgBase_add : ∀ x y, gBase (x + y) = gBase x + gBase y := fun x y => by
          change (LB.symm.trans ((LSof bS).trans LB)) (gFk (x + y)) =
            (LB.symm.trans ((LSof bS).trans LB)) (gFk x) + (LB.symm.trans ((LSof bS).trans LB)) (gFk y)
          rw [hgFk_add, LinearEquiv.map_add]
        have hgBase_smul : ∀ (r : K) x, gBase (r • x) = frobPowRingAut K D.p k r • gBase x := fun r x => by
          change (LB.symm.trans ((LSof bS).trans LB)) (gFk (r • x)) =
            frobPowRingAut K D.p k r • (LB.symm.trans ((LSof bS).trans LB)) (gFk x)
          rw [hgFk_smul, LinearEquiv.map_smul]
        have hQB : ∀ x, Q (gBase x) = cSof bS * frobPowRingAut K D.p k (Q x) := fun x => by
          change Q ((LB.symm.trans ((LSof bS).trans LB)) (gFk x)) = _
          have hs : ∀ z, Q ((LB.symm.trans ((LSof bS).trans LB)) z) = cSof bS * Q z := by
            cases bS <;> [exact hQ_Lid; exact hLS_Q]
          rw [hs, hQgFk]
        obtain ⟨L, hL_GOV, hL_eq⟩ := g4CosetsM?_orth_cover_aux Q g σ c hc0 hg_add hg_smul hQg a k hσk' gBase
          hgBase_add hgBase_smul (cSof bS) hc_eq' hQB
        obtain ⟨_, _, _, _, _, hodd⟩ := htr
        obtain ⟨hidx_SO, hidx_Om, _⟩ := hodd hp2
        have hSOV_step : ∃ (bR1 : Bool) (L₁ : V ≃ₗ[K] V), L₁.toEquiv ∈ SOV K V Q ∧
            L₁.toEquiv * (LB.symm.trans ((LR1of bR1).trans LB)).toEquiv = L.toEquiv := by
          by_cases hLS_mem : L.toEquiv ∈ SOV K V Q
          · refine ⟨false, L, hLS_mem, ?_⟩
            have h1 : (LB.symm.trans ((LR1of false).trans LB)).toEquiv = 1 :=
              Equiv.ext fun y => by change LB (Lid (LB.symm y)) = y; simp [Lid]
            rw [h1, mul_one]
          · have hL1_SOV : L.toEquiv * LR1_V.toEquiv⁻¹ ∈ SOV K V Q :=
              index_two_mul_inv_mem ((SOV K V Q).subgroupOf (GOV K V Q)) hidx_SO
                ⟨L.toEquiv, hL_GOV⟩ ⟨LR1_V.toEquiv, hR1_GOV⟩ hLS_mem hR1_nSOV
            refine ⟨true, LR1_V.symm.trans L, ?_, ?_⟩
            · have heq : (LR1_V.symm.trans L).toEquiv = L.toEquiv * LR1_V.toEquiv⁻¹ :=
                Equiv.ext fun _ => rfl
              rwa [heq]
            · exact Equiv.ext fun y => by change L (LR1_V.symm (LR1_V y)) = L y; simp
        obtain ⟨bR1, L₁, hL1_SOV, hL1_rel⟩ := hSOV_step
        have hOm_step : ∃ (bR12 : Bool) (L₂ : Perm V), L₂ ∈ OmegaV K V Q ∧
            L₂ * (LB.symm.trans ((LR12of bR12).trans LB)).toEquiv = L₁.toEquiv := by
          by_cases hOm : L₁.toEquiv ∈ OmegaV K V Q
          · refine ⟨false, L₁.toEquiv, hOm, ?_⟩
            have h1 : (LB.symm.trans ((LR12of false).trans LB)).toEquiv = 1 :=
              Equiv.ext fun y => by change LB (Lid (LB.symm y)) = y; simp [Lid]
            rw [h1, mul_one]
          · have hL2_Om : L₁.toEquiv * LR12_V.toEquiv⁻¹ ∈ OmegaV K V Q :=
              index_two_mul_inv_mem ((OmegaV K V Q).subgroupOf (SOV K V Q)) hidx_Om
                ⟨L₁.toEquiv, hL1_SOV⟩ ⟨LR12_V.toEquiv, hR12_SOV⟩ hOm hR12_nOm
            refine ⟨true, L₁.toEquiv * LR12_V.toEquiv⁻¹, hL2_Om, ?_⟩
            have htr : (LB.symm.trans ((LR12of true).trans LB)).toEquiv = LR12_V.toEquiv := rfl
            rw [htr, mul_assoc, inv_mul_cancel, mul_one]
        obtain ⟨bR12, L₂, hL2_Om, hL2_rel⟩ := hOm_step
        let t : Bool × Bool × Bool := (bS, bR1, bR12)
        obtain ⟨hgC_GL, σ_t, hσ_t, hm_t, hPG_t⟩ := g4CosetsM?_orth_item G hk LB hLB_entry hLBinv k
          Ak LAk gFk hLAk hgFk_eq hgFk_add hgFk_smul hQgFk (Mof t) (Lof t) (hMof t) (cSof bS) (hcSof_nz bS) (hLof_Q t)
        have hAk_eq_get : Ak = fMats.getD k (ffIdMat D.ops D.d) :=
          Option.some.inj (hAk_eq.symm.trans (hfMats_getD ⟨k, hk_lt⟩))
        rw [hAk_eq_get] at hσ_t
        have ht_mem : t ∈ Btriples := by
          dsimp only [Btriples, t]
          exact List.mem_flatMap.2 ⟨bS, by cases bS <;> simp,
            List.mem_flatMap.2 ⟨bR1, by cases bR1 <;> simp,
              List.mem_map.2 ⟨bR12, by cases bR12 <;> simp, rfl⟩⟩⟩
        have hp_mem : (t, ⟨k, hk_lt⟩) ∈ pairs :=
          List.mem_flatMap.2 ⟨t, ht_mem, List.mem_map.2 ⟨⟨k, hk_lt⟩, List.mem_finRange _, rfl⟩⟩
        obtain ⟨σc, hσc_mem, hσc_act⟩ := hb_cos (t, ⟨k, hk_lt⟩) hp_mem
        rw [Option.some.inj (hσ_t.symm.trans hσc_act)] at hm_t
        refine ⟨σc, hσc_mem, projHom K V ⟨_, hgC_GL⟩, hPG_t, hm_t, ?_⟩
        refine g4Orth_cover_finish Q g _ hgGL hgC_GL a L₂ hL2_Om (fun x => ?_)
        have hcomp_gC : (LB.symm.trans ((Lof t).trans LB)).toEquiv * gFk =
            (LB.symm.trans ((LR12of bR12).trans LB)).toEquiv *
              ((LB.symm.trans ((LR1of bR1).trans LB)).toEquiv * gBase) :=
          Equiv.ext fun y => by
            change LB ((LR12of bR12) ((LR1of bR1) ((LSof bS) (LB.symm (gFk y))))) =
              LB ((LR12of bR12) (LB.symm (LB ((LR1of bR1) (LB.symm (LB ((LSof bS) (LB.symm (gFk y)))))))))
            simp only [LinearEquiv.symm_apply_apply]
        have hL2_eq : L₂ = L₁.toEquiv * (LB.symm.trans ((LR12of bR12).trans LB)).toEquiv⁻¹ :=
          eq_mul_inv_of_mul_eq hL2_rel
        have hL1_eq : L₁.toEquiv = L.toEquiv * (LB.symm.trans ((LR1of bR1).trans LB)).toEquiv⁻¹ :=
          eq_mul_inv_of_mul_eq hL1_rel
        let z := (LB.symm.trans ((LR1of bR1).trans LB)).toEquiv⁻¹
          ((LB.symm.trans ((LR12of bR12).trans LB)).toEquiv⁻¹ x)
        have hgg : (g * ((LB.symm.trans ((Lof t).trans LB)).toEquiv * gFk)⁻¹) x = g (gBase⁻¹ z) := by
          rw [hcomp_gC, mul_inv_rev, mul_inv_rev]; rfl
        have hLz : L₂ x = L z := by
          rw [hL2_eq, hL1_eq]; rfl
        have hL_z := hL_eq z
        rw [hgg, hLz]
        have ha0 : (a : K) ≠ 0 := a.ne_zero
        calc g (gBase⁻¹ z) = (a : K) • ((a⁻¹ : K) • g (gBase⁻¹ z)) := by
              rw [smul_smul, mul_inv_cancel₀ ha0, one_smul]
          _ = (a : K) • L z := by rw [hL_z]

theorem g4CosetsM?_spec {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (hPrimLit : PrimitiveLiterature) :
    ∃ cosetsM : List (Perm (Fin M)),
      g4CosetsM? D G.hMleN = some cosetsM ∧
      cosetsM.length ≤ 8 * M * M ∧
      match D.kind with
      | .sp =>
        let _ : Fact D.p.Prime := G.hp
        let K := GaloisField D.p D.e
        let V := Fin D.d → K
        let B := altFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
        (∀ σ ∈ cosetsM, σ ∈ pullbackS G (PGammaSp K V B)) ∧
        (∀ τ ∈ PGammaSp K V B, ∃ σ ∈ cosetsM, ∃ τc ∈ PGammaSp K V B,
          MatchesOnS G τc σ ∧ τ * τc⁻¹ ∈ PSp K V B)
      | .su =>
        let _ : Fact D.p.Prime := G.hp
        let K := GaloisField D.p D.e
        let V := Fin D.d → K
        ∀ σ_h : K ≃+* K, (∀ x : Fin D.q, σ_h (G.eF ⟨x⟩) = G.eF ⟨D.frob x⟩) →
          let B := hermFormOfMat σ_h (fun x => G.eF ⟨x⟩) D.formMat
          (∀ σ ∈ cosetsM, σ ∈ pullbackS G (PGammaU K V B)) ∧
          (∀ τ ∈ PGammaU K V B, ∃ σ ∈ cosetsM, ∃ τc ∈ PGammaU K V B,
            MatchesOnS G τc σ ∧ τ * τc⁻¹ ∈ PSU K V B)
      | .orth =>
        let _ : Fact D.p.Prime := G.hp
        let K := GaloisField D.p D.e
        let V := Fin D.d → K
        let Q := quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
        (∀ σ ∈ cosetsM, σ ∈ pullbackS G (PGammaO K V Q)) ∧
        (∀ τ ∈ PGammaO K V Q, ∃ σ ∈ cosetsM, ∃ τc ∈ PGammaO K V Q,
          MatchesOnS G τc σ ∧ τ * τc⁻¹ ∈ POmega K V Q) := by
  haveI : Fact D.p.Prime := G.hp
  cases hk : D.kind with
  | sp => exact g4CosetsM?_sp G hk
  | su =>
    have hspec := G.hKindSpec; rw [hk] at hspec; dsimp only at hspec
    rcases hspec with ⟨_, _, _, _, _, σ₀, _, _, hσ0_eq, _, _, _, _⟩
    obtain ⟨cosetsM, h1, h2, h3, h4⟩ := g4CosetsM?_su G hk σ₀ hσ0_eq
    refine ⟨cosetsM, h1, h2, ?_⟩
    dsimp only; intro σ hσ_eq
    have heq := g4_su_sigma_eq G hσ_eq hσ0_eq
    subst heq; exact ⟨h3, h4⟩
  | orth => exact g4CosetsM?_orth G hPrimLit hk

end

end GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer
