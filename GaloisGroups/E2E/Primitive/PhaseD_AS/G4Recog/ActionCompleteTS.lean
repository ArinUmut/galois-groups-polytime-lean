import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.TSCtx
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.NKGenBase

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization

noncomputable section G4ActionCompleteTSMain

/-- Additivity of a Hermitian form in its second argument over a finite sum. -/
private theorem hermitian_sum_right {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {σ : K ≃+* K} {B : W → W → K} (hB : IsHermitianForm σ B)
    {ι : Type*} (x : W) (s : Finset ι) (f : ι → W) :
    B x (∑ i ∈ s, f i) = ∑ i ∈ s, B x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hermitian_zero_right hB]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hB.1, ih]

set_option maxHeartbeats 1000000 in

/-- Full completeness of `g4RecogCandsP` on `TS_k` actions (`Sp`, `SU`, `O`). -/
theorem g4RecogCandsP_complete_ts (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hbig : g4Cutoff f.natDegree < Nat.card (GalLab f ℓ))
    {kind : G4Kind} {p e d k : ℕ} [Fact p.Prime]
    (hinst : IsG4Instance kind .ts p e d k f.natDegree (GalLab f ℓ)) :
    ∃ mdl ∈ (g4RecogCandsP f a).run O,
      mdl.data.kind = kind ∧ mdl.data.p = p ∧ mdl.data.e = e ∧ mdl.data.d = d := by
  classical
  set n := f.natDegree
  have hn4 := four_le_deg_of_g4Cutoff_lt hg hbig
  rcases hinst with ⟨hprim, he, hd4, hbody⟩
  cases kind with
  | sp =>
    let K := GaloisField p e; let V := Fin d → K
    letI : Fintype K := Fintype.ofFinite K
    letI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
    have h2 : 2 ≤ Module.finrank K V := by rw [Module.finrank_fin_fun]; omega
    rcases hbody with ⟨hEven, B, hAlt, hNd, H, hPSp, hH_le, hk2, h2k, hinv, eK, hGmap, hinjH⟩
    have hn_eq : n = Nat.card (TSAlt B k) := by rw [← Nat.card_congr eK, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hbigPG : g4Cutoff n < Nat.card (PGammaSp K V B) := by
      have hcard_map : Nat.card (GalLab f ℓ) = Nat.card H := by
        have h1 : Nat.card (GalLab f ℓ) = Nat.card ((GalLab f ℓ).map (Equiv.permCongrHom eK).toMonoidHom) :=
          Nat.card_congr (Subgroup.equivMapOfInjective (GalLab f ℓ)
            (Equiv.permCongrHom eK).toMonoidHom (Equiv.permCongrHom eK).injective)
        rw [h1, hGmap]
        let φH : H → (restrictPermSub (H := (H.subgroupOf (PGammaL K V)).map (subspaceActHom K V h2 k)) (TSAlt B k) hinv).range :=
          fun π => ⟨restrictPermSub (TSAlt B k) hinv ⟨subspaceActHom K V h2 k ⟨π.1, (hH_le.trans (PGammaSp_le_PGammaL B)) π.2⟩,
            Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 π.2)⟩, ⟨_, rfl⟩⟩
        have hbij : Function.Bijective φH :=
          ⟨fun a b hab => hinjH (Subtype.ext_iff.1 hab),
           fun ⟨y, hy⟩ => by
             obtain ⟨⟨σ, hσ_mem⟩, hσy⟩ := hy
             obtain ⟨π, hπ, hπσ⟩ := Subgroup.mem_map.1 hσ_mem
             refine ⟨⟨π.1, Subgroup.mem_subgroupOf.1 hπ⟩, ?_⟩
             apply Subtype.ext
             dsimp only [φH]
             have harg : (⟨subspaceActHom K V h2 k
                 ⟨π.1, (hH_le.trans (PGammaSp_le_PGammaL B)) (Subgroup.mem_subgroupOf.1 hπ)⟩,
                 Subgroup.mem_map_of_mem _
                   (Subgroup.mem_subgroupOf.2 (Subgroup.mem_subgroupOf.1 hπ))⟩ :
                 (H.subgroupOf (PGammaL K V)).map (subspaceActHom K V h2 k)) = ⟨σ, hσ_mem⟩ :=
               Subtype.ext hπσ
             rw [harg]
             exact hσy⟩
        exact (Nat.card_congr (Equiv.ofBijective φH hbij)).symm
      rw [hcard_map] at hbig
      exact hbig.trans_le (Nat.card_le_card_of_injective (Subgroup.inclusion hH_le) (Subgroup.inclusion_injective hH_le))
    obtain ⟨hd24, h3k6, hS_le⟩ := ts_bounds_of_large_sp he hd4 hk2 h2k B hAlt hNd hn_eq hbigPG
    let ctx := polarTSCtx_sp hd4 B hAlt hNd
    have hTS_eq : TSOf ctx k = TSAlt B k := by ext W; simp [TSOf, TSAlt, ctx, polarTSCtx_sp]
    let eK' : Fin n ≃ {U : SubspaceK K V k // U ∈ TSOf ctx k} :=
      eK.trans { toFun := fun U => ⟨U.1, hTS_eq.symm ▸ U.2⟩, invFun := fun U => ⟨U.1, hTS_eq ▸ U.2⟩,
                 left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    -- Pick a collinear pair `(u₀, w₀)` and its pair orbit `O₂`:
    obtain ⟨H0, hH0, -⟩ := exists_ts_sup ctx (r := k - 1) (by rw [Module.finrank_fin_fun]; omega) (k - 1) (⊥ : Submodule K V)
      (fun _ _ => trivial) (fun a ha b hb => by
        rw [(Submodule.mem_bot K).1 ha]; exact (ctx.perp_comm 0 b).2 (ctx.perp_zero_right b)) (by simp)
    obtain ⟨U₀, W₀, hcol0, -⟩ := exists_collinear_edge_with_inter ctx (by omega) (by rw [Module.finrank_fin_fun]; omega) H0 hH0
    let u₀ := eK'.symm U₀; let w₀ := eK'.symm W₀
    have hcol0' : IsCollinearTS ctx (eK' u₀).1 (eK' w₀).1 := by
      simpa [u₀, w₀, eK'.apply_symm_apply] using hcol0
    have huw0_ne : u₀ ≠ w₀ := fun h => hcol0.1 (congrArg Subtype.val (eK'.symm.injective h))
    let ω₀ : Fin 2 ↪ Fin n := ⟨![u₀, w₀], fun i j h => by
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd h huw0_ne
        | exact absurd h.symm huw0_ne⟩
    obtain ⟨O₂, hO₂_mem, hω₀_in⟩ := (tupleOrbFastP_spec hO hg 2).1 ω₀
    have hO₂_ne : (!O₂.isEmpty) = true := by cases O₂ with | nil => cases hω₀_in | cons _ _ => rfl
    -- Exact collinearity of `pairOrbGraph n O₂`:
    have hadj_iff : ∀ x y : Fin n, (pairOrbGraph n O₂).adj x y = true ↔ IsCollinearTS ctx (eK' x).1 (eK' y).1 := by
      intro x y
      simp only [pairOrbGraph, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨hxy, ω, hωO, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
        · obtain ⟨π, hπG, hπ_eq⟩ := (tupleOrbFastP_block_closed hO hg 2 O₂ hO₂_mem ω₀ hω₀_in ω).1 hωO
          have hx_eq : π u₀ = x := (congrArg (fun g : Fin 2 ↪ Fin n => g 0) hπ_eq).trans h0
          have hy_eq : π w₀ = y := (congrArg (fun g : Fin 2 ↪ Fin n => g 1) hπ_eq).trans h1
          have hmem : Equiv.permCongr eK π ∈ (restrictPermSub (TSAlt B k) hinv).range := hGmap ▸ Subgroup.mem_map_of_mem _ hπG
          obtain ⟨⟨_, ⟨⟨σ, hσ⟩, hσH, rfl⟩⟩, hσeq⟩ := hmem
          obtain ⟨g, ⟨τ, c, hc0, hadd, hsmul, hgB⟩, hproj⟩ := hH_le hσH
          have hgGL : g ∈ GammaL K V := ⟨τ, hadd, hsmul⟩
          have hσ_eq : σ = projHom K V ⟨g, hgGL⟩ := by
            ext P; induction P using Projectivization.ind with
            | h v hv =>
              obtain ⟨hne, hmk⟩ := hproj v hv
              change σ (Projectivization.mk K v hv) = projPerm ⟨g, hgGL⟩ (Projectivization.mk K v hv)
              rw [show σ (Projectivization.mk K v hv) = Projectivization.mk K (g v) hne from hmk]; exact (projPerm_mk ⟨g, hgGL⟩ v hv hne).symm
          have hmap_sub : ∀ z : Fin n, (eK' (π z)).1.1 = gammaMapSubspace ⟨g, hgGL⟩ (eK' z).1.1 := fun z => by
            have h1 := Equiv.congr_fun hσeq.symm (eK z)
            have hperm : eK (π z) = Equiv.permCongr eK π (eK z) := by simp [Equiv.permCongr_apply]
            have h3 := congrArg (fun w : {W : SubspaceK K V k // W ∈ TSAlt B k} => w.1.1) (hperm.trans h1)
            change (eK' (π z)).1.1 = (subspaceActHom K V h2 k ⟨σ, _⟩ (eK z).1).1 at h3
            rw [h3, subspaceActHom_apply_of_eq h2 k hσ_eq (eK z).1]
            rfl
          rw [← hx_eq, ← hy_eq]
          unfold IsCollinearTS
          rw [hmap_sub u₀, hmap_sub w₀]
          refine ⟨fun h => huw0_ne (π.injective (eK'.injective (Subtype.ext h))), ?_, ?_⟩
          · have hsup : gammaMapSubspace ⟨g, hgGL⟩ (eK' u₀).1.1 ⊔ gammaMapSubspace ⟨g, hgGL⟩ (eK' w₀).1.1 =
                gammaMapSubspace ⟨g, hgGL⟩ ((eK' u₀).1.1 ⊔ (eK' w₀).1.1) := by
              ext v; simp only [Submodule.mem_sup, mem_gammaMapSubspace]
              constructor
              · rintro ⟨a, ha, b, hb, rfl⟩
                have hinv_add : g⁻¹ (a + b) = g⁻¹ a + g⁻¹ b := by
                  apply g.injective; rw [hadd, perm_apply_inv_self g, perm_apply_inv_self g, perm_apply_inv_self g]
                rw [hinv_add]; exact ⟨g⁻¹ a, ha, g⁻¹ b, hb, rfl⟩
              · rintro ⟨a, ha, b, hb, hab⟩
                exact ⟨g a, by rwa [perm_inv_apply_self g], g b, by rwa [perm_inv_apply_self g], by rw [← hadd, hab, perm_apply_inv_self g]⟩
            rw [hsup, finrank_gammaMapSubspace]; simpa using hcol0'.2.1
          · intro a ha b hb
            rw [mem_gammaMapSubspace] at ha hb
            have h0 : B (g⁻¹ a) (g⁻¹ b) = 0 := by
              have hc' : IsCollinearTS ctx (eK' u₀).1 (eK' w₀).1 := by simpa using hcol0'
              exact hc'.2.2 _ ha _ hb
            have h1 := hgB (g⁻¹ a) (g⁻¹ b); rw [perm_apply_inv_self g, perm_apply_inv_self g, h0, map_zero, mul_zero] at h1
            exact h1
        · obtain ⟨π, hπG, hπ_eq⟩ := (tupleOrbFastP_block_closed hO hg 2 O₂ hO₂_mem ω₀ hω₀_in ω).1 hωO
          have hx_eq : π w₀ = x := (congrArg (fun g : Fin 2 ↪ Fin n => g 1) hπ_eq).trans h1
          have hy_eq : π u₀ = y := (congrArg (fun g : Fin 2 ↪ Fin n => g 0) hπ_eq).trans h0
          -- Apply symmetry of collinearity!
          have hmem : Equiv.permCongr eK π ∈ (restrictPermSub (TSAlt B k) hinv).range := hGmap ▸ Subgroup.mem_map_of_mem _ hπG
          obtain ⟨⟨_, ⟨⟨σ, hσ⟩, hσH, rfl⟩⟩, hσeq⟩ := hmem
          obtain ⟨g, ⟨τ, c, hc0, hadd, hsmul, hgB⟩, hproj⟩ := hH_le hσH
          have hgGL : g ∈ GammaL K V := ⟨τ, hadd, hsmul⟩
          have hσ_eq : σ = projHom K V ⟨g, hgGL⟩ := by
            ext P; induction P using Projectivization.ind with
            | h v hv =>
              obtain ⟨hne, hmk⟩ := hproj v hv
              change σ (Projectivization.mk K v hv) = projPerm ⟨g, hgGL⟩ (Projectivization.mk K v hv)
              rw [show σ (Projectivization.mk K v hv) = Projectivization.mk K (g v) hne from hmk]; exact (projPerm_mk ⟨g, hgGL⟩ v hv hne).symm
          have hmap_sub : ∀ z : Fin n, (eK' (π z)).1.1 = gammaMapSubspace ⟨g, hgGL⟩ (eK' z).1.1 := fun z => by
            have h1 := Equiv.congr_fun hσeq.symm (eK z)
            have hperm : eK (π z) = Equiv.permCongr eK π (eK z) := by simp [Equiv.permCongr_apply]
            have h3 := congrArg (fun w : {W : SubspaceK K V k // W ∈ TSAlt B k} => w.1.1) (hperm.trans h1)
            change (eK' (π z)).1.1 = (subspaceActHom K V h2 k ⟨σ, _⟩ (eK z).1).1 at h3
            rw [h3, subspaceActHom_apply_of_eq h2 k hσ_eq (eK z).1]
            rfl
          apply isCollinearTS_symm ctx
          rw [← hx_eq, ← hy_eq]
          unfold IsCollinearTS
          rw [hmap_sub u₀, hmap_sub w₀]
          refine ⟨fun h => huw0_ne (π.injective (eK'.injective (Subtype.ext h))), ?_, ?_⟩
          · have hsup : gammaMapSubspace ⟨g, hgGL⟩ (eK' u₀).1.1 ⊔ gammaMapSubspace ⟨g, hgGL⟩ (eK' w₀).1.1 =
                gammaMapSubspace ⟨g, hgGL⟩ ((eK' u₀).1.1 ⊔ (eK' w₀).1.1) := by
              ext v; simp only [Submodule.mem_sup, mem_gammaMapSubspace]
              constructor
              · rintro ⟨a, ha, b, hb, rfl⟩
                have hinv_add : g⁻¹ (a + b) = g⁻¹ a + g⁻¹ b := by
                  apply g.injective; rw [hadd, perm_apply_inv_self g, perm_apply_inv_self g, perm_apply_inv_self g]
                rw [hinv_add]; exact ⟨g⁻¹ a, ha, g⁻¹ b, hb, rfl⟩
              · rintro ⟨a, ha, b, hb, hab⟩
                exact ⟨g a, by rwa [perm_inv_apply_self g], g b, by rwa [perm_inv_apply_self g], by rw [← hadd, hab, perm_apply_inv_self g]⟩
            rw [hsup, finrank_gammaMapSubspace]; simpa using hcol0'.2.1
          · intro a ha b hb
            rw [mem_gammaMapSubspace] at ha hb
            have h0 : B (g⁻¹ a) (g⁻¹ b) = 0 := by
              have hc' : IsCollinearTS ctx (eK' u₀).1 (eK' w₀).1 := by simpa using hcol0'
              exact hc'.2.2 _ ha _ hb
            have h1 := hgB (g⁻¹ a) (g⁻¹ b); rw [perm_apply_inv_self g, perm_apply_inv_self g, h0, map_zero, mul_zero] at h1
            exact h1
      · intro hcol
        have hxy : x ≠ y := fun h => hcol.1 (by rw [h])
        refine ⟨hxy, ?_⟩
        obtain ⟨φP, hφU, hφW⟩ := exists_collinear_linearEquiv ctx hk2 (by simpa using hcol0') hcol
        have hPi1 := ts_sup_isTS ctx (eK' u₀).2.1 (eK' u₀).2.2 (eK' w₀).2.1 (eK' w₀).2.2 (by simpa using hcol0'.2.2)
        have hPi2 := ts_sup_isTS ctx (eK' x).2.1 (eK' x).2.2 (eK' y).2.1 (eK' y).2.2 hcol.2.2
        obtain ⟨gL, hgB, hgu⟩ := hLit.wittSymplectic K d B hAlt hNd
          ((eK' u₀).1.1 ⊔ (eK' w₀).1.1) ((eK' x).1.1 ⊔ (eK' y).1.1) φP
          (fun a b => by rw [hPi2.2 (φP a).1 (φP a).2 (φP b).1 (φP b).2, hPi1.2 a.1 a.2 b.1 b.2])
        have hgSp : gL.toEquiv ∈ Sp K V B := ⟨gL, hgB, rfl⟩
        have hgGL : gL.toEquiv ∈ GammaL K V := GLV_le_GammaL K V (Sp_le_GLV K V B hgSp)
        let σ := projHom K V ⟨gL.toEquiv, hgGL⟩
        have hσH : σ ∈ H := hPSp ⟨gL.toEquiv, hgSp, fun v hv => ⟨GammaL_apply_ne_zero ⟨gL.toEquiv, hgGL⟩ hv, projPerm_mk ⟨gL.toEquiv, hgGL⟩ v hv _⟩⟩
        have hmem_r : restrictPermSub (TSAlt B k) hinv ⟨subspaceActHom K V h2 k ⟨σ, (hH_le.trans (PGammaSp_le_PGammaL B)) hσH⟩,
            Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 hσH)⟩ ∈ (GalLab f ℓ).map (Equiv.permCongrHom eK).toMonoidHom := by
          rw [hGmap]; exact ⟨_, rfl⟩
        obtain ⟨π, hπG, hπeq⟩ := hmem_r
        have hπ_img : ∀ z : Fin n, (eK' (π z)).1.1 = gammaMapSubspace ⟨gL.toEquiv, hgGL⟩ (eK' z).1.1 := fun z => by
          have h1 := Equiv.congr_fun hπeq (eK z)
          have hperm : Equiv.permCongr eK π (eK z) = eK (π z) := by simp [Equiv.permCongr_apply]
          have h3 := congrArg (fun w : {W : SubspaceK K V k // W ∈ TSAlt B k} => w.1.1) (hperm.symm.trans h1)
          exact h3.trans (subspaceActHom_apply h2 k ⟨gL.toEquiv, hgGL⟩ (eK z).1)
        have hπu : π u₀ = x := eK'.injective (Subtype.ext (Subtype.ext (by
          rw [hπ_img u₀]
          apply Submodule.eq_of_le_of_finrank_eq _ (by rw [finrank_gammaMapSubspace, (eK' u₀).1.2, (eK' x).1.2])
          intro v hv; rw [mem_gammaMapSubspace] at hv
          have h1 := hgu ⟨gL.symm v, Submodule.mem_sup_left hv⟩
          have h2 : gL (gL.symm v) = v := gL.apply_symm_apply v
          rw [← h2, h1]; exact hφU (gL.symm v) hv)))
        have hπw : π w₀ = y := eK'.injective (Subtype.ext (Subtype.ext (by
          rw [hπ_img w₀]
          apply Submodule.eq_of_le_of_finrank_eq _ (by rw [finrank_gammaMapSubspace, (eK' w₀).1.2, (eK' y).1.2])
          intro v hv; rw [mem_gammaMapSubspace] at hv
          have h1 := hgu ⟨gL.symm v, Submodule.mem_sup_right hv⟩
          have h2 : gL (gL.symm v) = v := gL.apply_symm_apply v
          rw [← h2, h1]; exact hφW (gL.symm v) hv)))
        exact ⟨ω₀.trans π.toEmbedding, (tupleOrbFastP_block_closed hO hg 2 O₂ hO₂_mem ω₀ hω₀_in _).2 ⟨π, hπG, rfl⟩,
          Or.inl ⟨hπu, hπw⟩⟩
    -- Run `polarGrassDescent_complete_ctx` on `pairOrbGraph n O₂`:
    let res := polarGrassDescent (n := n) (pairOrbGraph n O₂).adj
    have hmain : ∃ φ0 : Fin res.1 ≃ {P : ℙ K V // ctx.isSing P.rep},
        4 ≤ res.1 ∧ res.1 ≤ n ∧
        (∀ (s : Fin res.1) (u : Fin n), u ∈ res.2.2 s ↔ (φ0 s).1.rep ∈ (eK' u).1.1) ∧
        isIncInjectiveB res.2.2 = true :=
      polarGrassDescent_complete_ctx ctx hk2 (by rw [Module.finrank_fin_fun]; omega)
        (by rw [Module.finrank_fin_fun]; omega) eK' (pairOrbGraph n O₂).adj hadj_iff
    obtain ⟨φ0, hM4, hMn, hB_iff₀, hinc⟩ := hmain
    have hMn' : res.1 ≤ n := hMn
    have hM6n : res.1 ≤ 6 * f.natDegree := by omega
    let φ : Fin res.1 ≃ ℙ K V := φ0.trans { toFun := Subtype.val, invFun := fun P => ⟨P, trivial⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have hB_iff : ∀ (s : Fin res.1) (u : Fin n), u ∈ res.2.2 s ↔ (φ s).rep ∈ (eK' u).1.1 := by
      intro s u
      exact hB_iff₀ s u
    have hB_fam : IsSubsetFamily (GalLab f ℓ) res.2.2 := by
      have hadj_inv : ∀ π ∈ GalLab f ℓ, ∀ x y : Fin n, (pairOrbGraph n O₂).adj (π x) (π y) = (pairOrbGraph n O₂).adj x y := fun π hπ x y => by
        apply Bool.eq_iff_iff.2; simp only [pairOrbGraph, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
        constructor
        · rintro ⟨hne, ω, hωO, hcase⟩
          refine ⟨fun h => hne (by rw [h]), ω.trans π⁻¹.toEmbedding,
            (tupleOrbFastP_block_closed hO hg 2 O₂ hO₂_mem ω hωO _).2 ⟨π⁻¹, (GalLab f ℓ).inv_mem hπ, rfl⟩, ?_⟩
          rcases hcase with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · exact Or.inl ⟨by change π⁻¹ (ω 0) = x; rw [h0]; exact perm_inv_apply_self π x, by change π⁻¹ (ω 1) = y; rw [h1]; exact perm_inv_apply_self π y⟩
          · exact Or.inr ⟨by change π⁻¹ (ω 0) = y; rw [h0]; exact perm_inv_apply_self π y, by change π⁻¹ (ω 1) = x; rw [h1]; exact perm_inv_apply_self π x⟩
        · rintro ⟨hne, ω, hωO, hcase⟩
          refine ⟨fun h => hne (π.injective h), ω.trans π.toEmbedding,
            (tupleOrbFastP_block_closed hO hg 2 O₂ hO₂_mem ω hωO _).2 ⟨π, hπ, rfl⟩, ?_⟩
          rcases hcase with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · exact Or.inl ⟨by change π (ω 0) = π x; rw [h0], by change π (ω 1) = π y; rw [h1]⟩
          · exact Or.inr ⟨by change π (ω 0) = π y; rw [h0], by change π (ω 1) = π x; rw [h1]⟩
      have hsym : ∀ x y : Fin n, (pairOrbGraph n O₂).adj x y = (pairOrbGraph n O₂).adj y x :=
        fun x y => by simp [pairOrbGraph, Bool.or_comm, bne_comm]
      have hirr : ∀ x : Fin n, (pairOrbGraph n O₂).adj x x = false := fun x => by simp [pairOrbGraph]
      exact (polarGrassDescent_sound (adj := (pairOrbGraph n O₂).adj) hsym hirr hadj_inv).2.2.2.1
    -- Prove `hconj : (subsetFamilyHom ℓ hB_fam).range.map (permCongrHom φ) = H`:
    have hconj : (subsetFamilyHom ℓ hB_fam).range.map (Equiv.permCongrHom φ).toMonoidHom = H := by
      have hact_eq : ∀ (π : Perm (Fin n)) (hπG : π ∈ GalLab f ℓ) (σ : Perm (ℙ K V)) (hσH : σ ∈ H),
          Equiv.permCongr eK π = restrictPermSub (TSAlt B k) hinv ⟨subspaceActHom K V h2 k ⟨σ, (hH_le.trans (PGammaSp_le_PGammaL B)) hσH⟩,
            Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 hσH)⟩ →
          Equiv.permCongr φ (permOnSubsetFamily res.2.2 π) = σ := by
        intro π hπG σ hσH hσeq
        obtain ⟨g, ⟨τ, _, _, hadd, hsmul, _⟩, hproj⟩ := hH_le hσH
        have hgGL : g ∈ GammaL K V := ⟨τ, hadd, hsmul⟩
        have hσ_eq : σ = projHom K V ⟨g, hgGL⟩ := by
          ext P; induction P using Projectivization.ind with
          | h v hv => obtain ⟨hne, hmk⟩ := hproj v hv; change σ _ = projPerm ⟨g, hgGL⟩ _; rw [show σ (Projectivization.mk K v hv) = Projectivization.mk K (g v) hne from hmk]; exact (projPerm_mk ⟨g, hgGL⟩ v hv hne).symm
        ext P; let s := φ.symm P
        change φ (permOnSubsetFamily res.2.2 π s) = σ P
        have hPt : ∀ Q : ℙ K V, (∀ u : Fin n, Q.rep ∈ (eK' u).1.1 ↔ (σ P).rep ∈ (eK' u).1.1) → Q = σ P := fun Q hQ => by
          by_contra hneQ
          have hnot_in : Q.rep ∉ K ∙ (σ P).rep := fun hm => by
            obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hm
            have hc0 : c ≠ 0 := fun h0 => Q.rep_ne_zero (by rw [← hc, h0, zero_smul])
            exact hneQ ((Projectivization.mk_rep Q).symm.trans (((Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨Units.mk0 c hc0, hc⟩).trans (Projectivization.mk_rep (σ P))))
          obtain ⟨U, hUs, hPU, hQnU⟩ := exists_ts_sup_notMem (k := k) ctx (by rw [Module.finrank_fin_fun]; omega) (k - 1) (K ∙ (σ P).rep)
            (fun _ _ => trivial) (fun a ha b hb => by
              obtain ⟨ca, rfl⟩ := Submodule.mem_span_singleton.1 ha; obtain ⟨cb, rfl⟩ := Submodule.mem_span_singleton.1 hb
              change B (ca • (σ P).rep) (cb • (σ P).rep) = 0
              rw [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hAlt (σ P).rep, mul_zero, mul_zero]) (by rw [finrank_span_singleton (σ P).rep_ne_zero]; omega) Q.rep hnot_in
          exact hQnU (by simpa [eK'.apply_symm_apply] using (hQ (eK'.symm ⟨U, hUs⟩)).2 (by simpa using hPU (Submodule.mem_span_singleton_self _)))
        apply hPt; intro u
        rw [← hB_iff (permOnSubsetFamily res.2.2 π s) u]
        have hspec := permOnSubsetFamily_apply hB_fam hπG s
        have h1 : u ∈ (res.2.2 (permOnSubsetFamily res.2.2 π s)).toFinset ↔ u ∈ (res.2.2 s).toFinset.map π.toEmbedding := by rw [← hspec]
        simp only [List.mem_toFinset, Finset.mem_map, Equiv.coe_toEmbedding] at h1
        rw [h1]
        have hmap_sub : ∀ z : Fin n, (eK' (π z)).1.1 = gammaMapSubspace ⟨g, hgGL⟩ (eK' z).1.1 := fun z => by
          have ha := Equiv.congr_fun hσeq (eK z); have hb : Equiv.permCongr eK π (eK z) = eK (π z) := by simp [Equiv.permCongr_apply]
          exact (congrArg (fun w : {W : SubspaceK K V k // W ∈ TSAlt B k} => w.1.1) (hb.symm.trans ha)).trans
            (subspaceActHom_apply_of_eq h2 k hσ_eq (eK z).1)
        have hσP : ∃ c : Kˣ, (σ P).rep = (c : K) • g P.rep := by
          obtain ⟨hne, hmk⟩ := hproj P.rep P.rep_ne_zero
          have h2' : Projectivization.mk K (σ P).rep (σ P).rep_ne_zero = Projectivization.mk K (g P.rep) hne := by
            rw [Projectivization.mk_rep]; conv_lhs => rw [← Projectivization.mk_rep P]; exact hmk
          obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 h2'; exact ⟨c, hc.symm⟩
        obtain ⟨c, hc⟩ := hσP
        constructor
        · rintro ⟨z, hz, rfl⟩
          rw [hmap_sub z, mem_gammaMapSubspace, hc]
          have hgv : g⁻¹ ((c : K) • g P.rep) = (τ.symm c) • P.rep := by
            apply g.injective; rw [perm_apply_inv_self g, hsmul, RingEquiv.apply_symm_apply]
          rw [hgv]; exact (eK' z).1.1.smul_mem _ (by simpa [φ, s] using (hB_iff s z).1 hz)
        · intro hmemU
          refine ⟨π⁻¹ u, (hB_iff s (π⁻¹ u)).2 ?_, perm_apply_inv_self π u⟩
          have h1' : (eK' u).1.1 = gammaMapSubspace ⟨g, hgGL⟩ (eK' (π⁻¹ u)).1.1 := by
            have := hmap_sub (π⁻¹ u); rwa [perm_apply_inv_self π] at this
          rw [h1', mem_gammaMapSubspace, hc] at hmemU
          have hgv : g⁻¹ ((c : K) • g P.rep) = (τ.symm c) • P.rep := by
            apply g.injective; rw [perm_apply_inv_self g, hsmul, RingEquiv.apply_symm_apply]
          rw [hgv] at hmemU
          have hc' : τ.symm (c : K) ≠ 0 := fun h0 => c.ne_zero (by have := congrArg τ h0; rwa [RingEquiv.apply_symm_apply, map_zero] at this)
          have := (eK' (π⁻¹ u)).1.1.smul_mem (τ.symm (c : K))⁻¹ hmemU
          rw [smul_smul, inv_mul_cancel₀ hc', one_smul] at this
          simpa [φ, s] using this
      ext σ; simp only [Subgroup.mem_map, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe]
      constructor
      · rintro ⟨_, ⟨⟨π, hπG⟩, rfl⟩, rfl⟩
        have hmem : Equiv.permCongr eK π ∈ (restrictPermSub (TSAlt B k) hinv).range := hGmap ▸ Subgroup.mem_map_of_mem _ hπG
        obtain ⟨⟨_, ⟨⟨σ', hσ'⟩, hσ'H, rfl⟩⟩, hσ'eq⟩ := hmem
        change Equiv.permCongr φ (permOnSubsetFamily res.2.2 π) ∈ H
        rw [hact_eq π hπG σ' hσ'H hσ'eq.symm]; exact hσ'H
      · intro hσH
        have hmem : restrictPermSub (TSAlt B k) hinv ⟨subspaceActHom K V h2 k ⟨σ, (hH_le.trans (PGammaSp_le_PGammaL B)) hσH⟩,
            Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 hσH)⟩ ∈ (GalLab f ℓ).map (Equiv.permCongrHom eK).toMonoidHom := by
          rw [hGmap]; exact ⟨_, rfl⟩
        obtain ⟨π, hπG, hπeq⟩ := hmem
        exact ⟨permOnSubsetFamily res.2.2 π, ⟨⟨π, hπG⟩, rfl⟩, hact_eq π hπG σ hσH hπeq⟩
    obtain ⟨mdl, hmdl, hk', hp', he', hd'⟩ :=
      trySingCandP_of_sing_match_sp hLit hO hg he (by omega) hEven B hAlt hNd hPSp hH_le hB_fam hM4 hM6n hinc φ hconj
    exact ⟨mdl, g4RecogCandsP_mem_of_tsCand hO hg hbig hO₂_mem hO₂_ne hmdl, hk', hp', he', hd'⟩
  | su =>
    let K := GaloisField p e; let V := Fin d → K
    letI : Fintype K := Fintype.ofFinite K
    letI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
    have h2 : 2 ≤ Module.finrank K V := by rw [Module.finrank_fin_fun]; omega
    rcases hbody with ⟨f0, rfl, hf0, σ, B, hσ, hne, hB, H, hPSU, hH_le, hk2, h2k, hinv, eK, hGmap, hinjH⟩
    have hn_eq : n = Nat.card (TSHerm B k) := by rw [← Nat.card_congr eK, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hbigPG : g4Cutoff n < Nat.card (PGammaU K V B) := by
      have hcard_map : Nat.card (GalLab f ℓ) = Nat.card H := by
        have h1 : Nat.card (GalLab f ℓ) = Nat.card ((GalLab f ℓ).map (Equiv.permCongrHom eK).toMonoidHom) :=
          Nat.card_congr (Subgroup.equivMapOfInjective (GalLab f ℓ)
            (Equiv.permCongrHom eK).toMonoidHom (Equiv.permCongrHom eK).injective)
        rw [h1, hGmap]
        let φH : H → (restrictPermSub (H := (H.subgroupOf (PGammaL K V)).map (subspaceActHom K V h2 k)) (TSHerm B k) hinv).range :=
          fun π => ⟨restrictPermSub (TSHerm B k) hinv ⟨subspaceActHom K V h2 k ⟨π.1, (hH_le.trans (PGammaU_le_PGammaL B)) π.2⟩,
            Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 π.2)⟩, ⟨_, rfl⟩⟩
        have hbij : Function.Bijective φH :=
          ⟨fun a b hab => hinjH (Subtype.ext_iff.1 hab),
           fun ⟨y, hy⟩ => by
             obtain ⟨⟨σ, hσ_mem⟩, hσy⟩ := hy
             obtain ⟨π, hπ, hπσ⟩ := Subgroup.mem_map.1 hσ_mem
             refine ⟨⟨π.1, Subgroup.mem_subgroupOf.1 hπ⟩, ?_⟩
             apply Subtype.ext
             dsimp only [φH]
             have harg : (⟨subspaceActHom K V h2 k
                 ⟨π.1, (hH_le.trans (PGammaU_le_PGammaL B)) (Subgroup.mem_subgroupOf.1 hπ)⟩,
                 Subgroup.mem_map_of_mem _
                   (Subgroup.mem_subgroupOf.2 (Subgroup.mem_subgroupOf.1 hπ))⟩ :
                 (H.subgroupOf (PGammaL K V)).map (subspaceActHom K V h2 k)) = ⟨σ, hσ_mem⟩ :=
               Subtype.ext hπσ
             rw [harg]
             exact hσy⟩
        exact (Nat.card_congr (Equiv.ofBijective φH hbij)).symm
      rw [hcard_map] at hbig
      exact hbig.trans_le (Nat.card_le_card_of_injective (Subgroup.inclusion hH_le) (Subgroup.inclusion_injective hH_le))
    obtain ⟨hd24, h3k6, hS_le⟩ := ts_bounds_of_large_su hf0 hd4 hk2 h2k σ hσ hne B hB hn_eq hbigPG
    let ctx := polarTSCtx_su hf0 hd4 σ hσ hne B hB
    have hTS_eq : TSOf ctx k = TSHerm B k := by
      ext W; simp only [TSOf, TSHerm, ctx, polarTSCtx_su, Set.mem_setOf_eq]
      exact ⟨fun h => h.2, fun h => ⟨fun v hv => h v hv v hv, h⟩⟩
    let eK' : Fin n ≃ {U : SubspaceK K V k // U ∈ TSOf ctx k} :=
      eK.trans { toFun := fun U => ⟨U.1, hTS_eq.symm ▸ U.2⟩, invFun := fun U => ⟨U.1, hTS_eq ▸ U.2⟩,
                 left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    obtain ⟨H0, hH0, -⟩ := exists_ts_sup ctx (r := k - 1) (by rw [Module.finrank_fin_fun]; omega) (k - 1) (⊥ : Submodule K V)
      (fun x hx => by rw [(Submodule.mem_bot K).1 hx]; exact hermitian_zero_left hB 0)
      (fun a ha _ _ => by rw [(Submodule.mem_bot K).1 ha]; exact hermitian_zero_left hB _) (by simp)
    obtain ⟨U₀, W₀, hcol0, -⟩ := exists_collinear_edge_with_inter ctx (by omega) (by rw [Module.finrank_fin_fun]; omega) H0 hH0
    let u₀ := eK'.symm U₀; let w₀ := eK'.symm W₀
    have hcol0' : IsCollinearTS ctx (eK' u₀).1 (eK' w₀).1 := by
      simpa [u₀, w₀, eK'.apply_symm_apply] using hcol0
    have huw0_ne : u₀ ≠ w₀ := fun h => hcol0.1 (congrArg Subtype.val (eK'.symm.injective h))
    let ω₀ : Fin 2 ↪ Fin n := ⟨![u₀, w₀], fun i j h => by
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd h huw0_ne
        | exact absurd h.symm huw0_ne⟩
    obtain ⟨O₂, hO₂_mem, hω₀_in⟩ := (tupleOrbFastP_spec hO hg 2).1 ω₀
    have hO₂_ne : (!O₂.isEmpty) = true := by cases O₂ with | nil => cases hω₀_in | cons _ _ => rfl
    have hadj_iff : ∀ x y : Fin n, (pairOrbGraph n O₂).adj x y = true ↔ IsCollinearTS ctx (eK' x).1 (eK' y).1 := by
      intro x y
      simp only [pairOrbGraph, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨hxy, ω, hωO, hcase⟩
        obtain ⟨π, hπG, hπ_eq⟩ := (tupleOrbFastP_block_closed hO hg 2 O₂ hO₂_mem ω₀ hω₀_in ω).1 hωO
        have hmem : Equiv.permCongr eK π ∈ (restrictPermSub (TSHerm B k) hinv).range := hGmap ▸ Subgroup.mem_map_of_mem _ hπG
        obtain ⟨⟨_, ⟨⟨τp, hτp⟩, hτpH, rfl⟩⟩, hτpeq⟩ := hmem
        obtain ⟨g, ⟨hgGL, τ, c, hc0, hsmul, hgB⟩, hproj⟩ := hH_le hτpH
        have hadd : ∀ x y, g (x + y) = g x + g y := by obtain ⟨_, ha, _⟩ := hgGL; exact ha
        have hτp_eq : τp = projHom K V ⟨g, hgGL⟩ := by
          ext P; induction P using Projectivization.ind with
          | h v hv => obtain ⟨hne', hmk⟩ := hproj v hv; change τp _ = projPerm ⟨g, hgGL⟩ _; rw [show τp (Projectivization.mk K v hv) = Projectivization.mk K (g v) hne' from hmk]; exact (projPerm_mk ⟨g, hgGL⟩ v hv hne').symm
        have hmap_sub : ∀ z : Fin n, (eK' (π z)).1.1 = gammaMapSubspace ⟨g, hgGL⟩ (eK' z).1.1 := fun z => by
          have h1 := Equiv.congr_fun hτpeq.symm (eK z); have hperm : eK (π z) = Equiv.permCongr eK π (eK z) := by simp [Equiv.permCongr_apply]
          have h3 := congrArg (fun w : {W : SubspaceK K V k // W ∈ TSHerm B k} => w.1.1) (hperm.trans h1)
          change (eK' (π z)).1.1 = (subspaceActHom K V h2 k ⟨τp, _⟩ (eK z).1).1 at h3
          rw [h3, subspaceActHom_apply_of_eq h2 k hτp_eq (eK z).1]
          rfl
        have hpres : IsCollinearTS ctx (eK' (π u₀)).1 (eK' (π w₀)).1 := by
          refine ⟨fun h => huw0_ne (π.injective (eK'.injective (Subtype.ext h))), ?_, ?_⟩
          · rw [hmap_sub u₀, hmap_sub w₀]
            have hsup : gammaMapSubspace ⟨g, hgGL⟩ (eK' u₀).1.1 ⊔ gammaMapSubspace ⟨g, hgGL⟩ (eK' w₀).1.1 =
                gammaMapSubspace ⟨g, hgGL⟩ ((eK' u₀).1.1 ⊔ (eK' w₀).1.1) := by
              ext v; simp only [Submodule.mem_sup, mem_gammaMapSubspace]
              constructor
              · rintro ⟨a, ha, b, hb, rfl⟩
                have hinv_add : g⁻¹ (a + b) = g⁻¹ a + g⁻¹ b := by
                  apply g.injective; rw [hadd, perm_apply_inv_self g, perm_apply_inv_self g, perm_apply_inv_self g]
                rw [hinv_add]; exact ⟨g⁻¹ a, ha, g⁻¹ b, hb, rfl⟩
              · rintro ⟨a, ha, b, hb, hab⟩
                exact ⟨g a, by rwa [perm_inv_apply_self g], g b, by rwa [perm_inv_apply_self g], by rw [← hadd, hab, perm_apply_inv_self g]⟩
            rw [hsup, finrank_gammaMapSubspace]; simpa using hcol0'.2.1
          · intro a ha b hb
            rw [hmap_sub u₀, mem_gammaMapSubspace] at ha; rw [hmap_sub w₀, mem_gammaMapSubspace] at hb
            have h0 : B (g⁻¹ a) (g⁻¹ b) = 0 := (by simpa using hcol0' : IsCollinearTS ctx (eK' u₀).1 (eK' w₀).1).2.2 _ ha _ hb
            have h1 := hgB (g⁻¹ a) (g⁻¹ b); rw [perm_apply_inv_self g, perm_apply_inv_self g, h0, map_zero, mul_zero] at h1
            exact h1
        rcases hcase with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · have hx_eq : π u₀ = x := (congrArg (fun g : Fin 2 ↪ Fin n => g 0) hπ_eq).trans h0
          have hy_eq : π w₀ = y := (congrArg (fun g : Fin 2 ↪ Fin n => g 1) hπ_eq).trans h1
          rwa [hx_eq, hy_eq] at hpres
        · have hx_eq : π w₀ = x := (congrArg (fun g : Fin 2 ↪ Fin n => g 1) hπ_eq).trans h1
          have hy_eq : π u₀ = y := (congrArg (fun g : Fin 2 ↪ Fin n => g 0) hπ_eq).trans h0
          rw [hx_eq, hy_eq] at hpres; exact isCollinearTS_symm ctx hpres
      · intro hcol
        have hxy : x ≠ y := fun h => hcol.1 (by rw [h])
        refine ⟨hxy, ?_⟩
        obtain ⟨φP, hφU, hφW⟩ := exists_collinear_linearEquiv ctx hk2 (by simpa using hcol0') hcol
        have hPi1 := ts_sup_isTS ctx (eK' u₀).2.1 (eK' u₀).2.2 (eK' w₀).2.1 (eK' w₀).2.2 (by simpa using hcol0'.2.2)
        have hPi2 := ts_sup_isTS ctx (eK' x).2.1 (eK' x).2.2 (eK' y).2.1 (eK' y).2.2 hcol.2.2
        obtain ⟨gL, hgB, hgu⟩ := hPrimLit.wittGeneral.1 K σ d B hσ hne hB
          ((eK' u₀).1.1 ⊔ (eK' w₀).1.1) ((eK' x).1.1 ⊔ (eK' y).1.1) φP
          (fun a b => by rw [hPi2.2 (φP a).1 (φP a).2 (φP b).1 (φP b).2, hPi1.2 a.1 a.2 b.1 b.2])
        -- Adjust `gL ∈ GUV` into `SUV` by scaling a non-isotropic line `K∙v` inside `Pi₁^⊥` (`dim C ≥ d - 2(k+1) ≥ 4`):
        obtain ⟨C, hPC, hdisj, hCdim, hndC⟩ := exists_nondeg_compl_herm hB ((eK' u₀).1.1 ⊔ (eK' w₀).1.1)
        have hPi1_dim : Module.finrank K ((eK' u₀).1.1 ⊔ (eK' w₀).1.1 : Submodule K V) = k + 1 := by simpa using hcol0'.2.1
        have hCdim' : d - 2 * (k + 1) ≤ Module.finrank K C := by
          rw [Module.finrank_fin_fun, hPi1_dim] at hCdim; exact hCdim
        have hCpos : 0 < Module.finrank K C := by omega
        obtain ⟨v, hvC, hBvv⟩ : ∃ v ∈ C, B v v ≠ 0 := by
          by_contra hall; push Not at hall
          let bC := Module.finBasis K C; let x0 := (bC ⟨0, hCpos⟩).1
          have hx0 : x0 ≠ 0 := fun h0 => bC.ne_zero ⟨0, hCpos⟩ (Subtype.ext h0)
          obtain ⟨y0, hy0C, hxy0⟩ : ∃ y0 ∈ C, B x0 y0 ≠ 0 := by
            by_contra h; push Not at h; exact hx0 (hndC x0 (bC ⟨0, hCpos⟩).2 h)
          obtain ⟨t, ht⟩ : ∃ t : K, σ t + t ≠ 0 := by
            obtain ⟨c, hc⟩ := (hermitian_norm_trace_surjective σ hσ hne).2 1 (map_one σ)
            exact ⟨c, by rw [add_comm, hc]; exact one_ne_zero⟩
          let w := x0 + (t * (B x0 y0)⁻¹) • y0
          have hBww := hall w (C.add_mem (bC ⟨0, hCpos⟩).2 (C.smul_mem _ hy0C))
          rw [hermitian_add_left hB, hB.1, hB.1, hermitian_smul_left hB, hB.2.1, hB.2.1, hermitian_smul_left hB,
            hall x0 (bC ⟨0, hCpos⟩).2, hall y0 hy0C, show B y0 x0 = σ (B x0 y0) from hB.2.2.1 y0 x0,
            map_mul, map_inv₀] at hBww
          have hsimp : t * (B x0 y0)⁻¹ * B x0 y0 + σ t * (σ (B x0 y0))⁻¹ * σ (B x0 y0) = σ t + t := by
            rw [mul_assoc, inv_mul_cancel₀ hxy0, mul_one, mul_assoc,
              inv_mul_cancel₀ (fun h => hxy0 (σ.injective (h.trans (map_zero σ).symm))), mul_one, add_comm]
          exact ht (by linear_combination hBww - hsimp)
        have hdet_norm : σ (LinearMap.det (gL : V →ₗ[K] V)) * LinearMap.det (gL : V →ₗ[K] V) = 1 := by
          let G_mat : Matrix (Fin d) (Fin d) K := Matrix.of fun i j => B (Pi.single i 1) (Pi.single j 1)
          let M_mat : Matrix (Fin d) (Fin d) K := LinearMap.toMatrix (Pi.basisFun K (Fin d)) (Pi.basisFun K (Fin d)) (gL : V →ₗ[K] V)
          have hG_det : G_mat.det ≠ 0 := by
            intro h0
            obtain ⟨w, hw0, hGw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
            have hwB : ∀ y, B y w = 0 := fun y => by
              have hy : y = ∑ i, y i • Pi.single i (1 : K) := by funext j; simp [Finset.sum_apply, Pi.single_apply]
              rw [hy, hermitian_sum_left hB]
              refine Finset.sum_eq_zero fun i _ => ?_
              rw [hermitian_smul_left hB]
              have hwi : B (Pi.single i 1) w = 0 := by
                have hw' : w = ∑ j, w j • Pi.single j (1 : K) := by funext r; simp [Finset.sum_apply, Pi.single_apply]
                have h1 := congrFun hGw i; simp only [Matrix.mulVec, dotProduct, G_mat, Matrix.of_apply, Pi.zero_apply] at h1
                conv_lhs => rw [hw', hermitian_sum_right hB]
                simpa [hB.2.1, mul_comm] using h1
              rw [hwi, mul_zero]
            exact hw0 (hB.2.2.2 w fun y => by rw [hB.2.2.1, hwB y, map_zero])
          have hMM : (M_mat.map σ).transpose * G_mat * M_mat = G_mat := by
            ext i j
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, G_mat, Matrix.of_apply]
            have hgi : gL (Pi.single i 1) = ∑ a, M_mat a i • Pi.single a (1 : K) := by
              funext r
              rw [Finset.sum_apply]
              have hval : M_mat r i = gL (Pi.single i 1) r := by
                rw [show M_mat r i = LinearMap.toMatrix (Pi.basisFun K (Fin d)) (Pi.basisFun K (Fin d))
                  (gL : V →ₗ[K] V) r i from rfl, LinearMap.toMatrix_apply]
                simp [Pi.basisFun_apply, Pi.basisFun_repr]
              rw [← hval]
              simp [Pi.single_apply, Finset.sum_ite_eq']
            have hgj : gL (Pi.single j 1) = ∑ b, M_mat b j • Pi.single b (1 : K) := by
              funext r
              rw [Finset.sum_apply]
              have hval : M_mat r j = gL (Pi.single j 1) r := by
                rw [show M_mat r j = LinearMap.toMatrix (Pi.basisFun K (Fin d)) (Pi.basisFun K (Fin d))
                  (gL : V →ₗ[K] V) r j from rfl, LinearMap.toMatrix_apply]
                simp [Pi.basisFun_apply, Pi.basisFun_repr]
              rw [← hval]
              simp [Pi.single_apply, Finset.sum_ite_eq']
            have hEq := hgB (Pi.single i 1) (Pi.single j 1)
            rw [hgi, hgj, hermitian_sum_left hB] at hEq
            have hEq2 : ∑ a, ∑ b, σ (M_mat a i) * B (Pi.single a 1) (Pi.single b 1) * M_mat b j = B (Pi.single i 1) (Pi.single j 1) := by
              rw [← hEq]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [hermitian_smul_left hB, hermitian_sum_right hB, Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => by rw [hB.2.1]; ring
            rw [← hEq2]; simp only [Finset.sum_mul]
            rw [Finset.sum_comm]
          have hdet_eq := congrArg Matrix.det hMM
          rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
            show (M_mat.map ⇑σ).det = σ M_mat.det from by
              simpa using (RingHom.map_det σ.toRingHom M_mat).symm,
            LinearMap.det_toMatrix] at hdet_eq
          exact mul_right_cancel₀ hG_det (by linear_combination hdet_eq)
        let δ := (LinearMap.det (gL : V →ₗ[K] V))⁻¹
        have hδ_norm : σ δ * δ = 1 := by
          have hdet0 : LinearMap.det (gL : V →ₗ[K] V) ≠ 0 := fun h0 => one_ne_zero (by rw [← hdet_norm, h0, mul_zero])
          simp only [δ, map_inv₀, ← mul_inv, hdet_norm, inv_one]
        let vP : Submodule K V :=
          { carrier := {w | B v w = 0}
            add_mem' := fun ha hb => by change B v (_ + _) = 0; rw [hB.1, ha, hb, add_zero]
            zero_mem' := hermitian_zero_right hB v
            smul_mem' := fun r _ ha => by change B v (r • _) = 0; rw [hB.2.1, ha, mul_zero] }
        have hv_ne : v ≠ 0 := fun h0 => hBvv (by rw [h0, hermitian_zero_left hB])
        have hcompl_v : IsCompl (K ∙ v) vP := ⟨by
          rw [Submodule.disjoint_def]; intro z hz1 hz2; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz1
          have h0 : c * B v v = 0 := by change B v (c • v) = 0 at hz2; rwa [hB.2.1] at hz2
          rw [(mul_eq_zero.1 h0).resolve_right hBvv, zero_smul], by
          rw [codisjoint_iff, eq_top_iff]; intro z _
          let t := B v z / B v v
          have hz2 : z - t • v ∈ vP := by
            change B v (z - t • v) = 0; rw [hermitian_sub_right hB, hB.2.1, div_mul_cancel₀ _ hBvv, sub_self]
          rw [show z = t • v + (z - t • v) by abel]
          exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)) hz2⟩
        let eSplit : (K × vP) ≃ₗ[K] V :=
          ((LinearEquiv.toSpanNonzeroSingleton K V v hv_ne).prodCongr (LinearEquiv.refl K vP)).trans
            (Submodule.prodEquivOfIsCompl (K ∙ v) vP hcompl_v)
        have hδ0 : δ ≠ 0 := fun h0 => one_ne_zero (by rw [← hδ_norm, h0, mul_zero])
        let sL : V ≃ₗ[K] V := (eSplit.symm.trans ((LinearEquiv.smulOfNeZero K K δ hδ0).prodCongr (LinearEquiv.refl K vP))).trans eSplit
        have hsL_B : ∀ x y, B (sL x) (sL y) = B x y := fun x y => by
          obtain ⟨⟨cx, wx⟩, rfl⟩ := eSplit.surjective x; obtain ⟨⟨cy, wy⟩, rfl⟩ := eSplit.surjective y
          have hew : ∀ c (w : vP), eSplit (c, w) = c • v + w.1 := fun c w => by simp [eSplit, LinearEquiv.toSpanNonzeroSingleton]
          have hsw : ∀ c (w : vP), sL (eSplit (c, w)) = (δ * c) • v + w.1 := fun c w => by
            have h1 : sL (eSplit (c, w)) = eSplit ((LinearEquiv.smulOfNeZero K K δ hδ0) c, w) := by
              simp [sL, LinearEquiv.prodCongr_apply, LinearEquiv.smulOfNeZero_apply]
            rw [h1, hew]; simp [smul_eq_mul]
          rw [hsw, hsw, hew, hew]
          have hvw : ∀ w : vP, B w.1 v = 0 := fun w => by rw [hB.2.2.1, w.2, map_zero]
          have hwx : B v wx.1 = 0 := wx.2
          have hwy : B v wy.1 = 0 := wy.2
          simp only [hermitian_add_left hB, hB.1, hermitian_smul_left hB, hB.2.1, hwx, hwy, hvw wx, hvw wy,
            mul_zero, add_zero, zero_add, map_mul]
          congr 1; calc σ δ * σ cx * (δ * cy * B v v) = (σ δ * δ) * (σ cx * (cy * B v v)) := by ring
            _ = σ cx * (cy * B v v) := by rw [hδ_norm, one_mul]
        have hsL_fix : ∀ x ∈ (eK' u₀).1.1 ⊔ (eK' w₀).1.1, sL x = x := fun x hx => by
          have hxP : x ∈ vP := by change B v x = 0; rw [hB.2.2.1, hPC x hx v hvC, map_zero]
          have h1 : eSplit (0, ⟨x, hxP⟩) = x := by simp [eSplit]
          rw [← h1]; simp [sL]
        have hsL_det : LinearMap.det (sL : V →ₗ[K] V) = δ := by
          have hconj_s : eSplit.symm.toLinearMap.comp ((sL : V →ₗ[K] V).comp eSplit.toLinearMap) =
              LinearMap.prodMap (δ • LinearMap.id) LinearMap.id := by
            ext ⟨c, w⟩ <;> simp [sL]
          rw [← LinearMap.det_conj (sL : V →ₗ[K] V) eSplit.symm]
          change LinearMap.det (eSplit.symm.toLinearMap.comp ((sL : V →ₗ[K] V).comp eSplit.toLinearMap)) = δ
          rw [hconj_s, LinearMap.det_prodMap,
            LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one, LinearMap.det_id, mul_one]
        let g1 : V ≃ₗ[K] V := sL.trans gL
        have hg1_SU : g1.toEquiv ∈ SUV K V B :=
          ⟨⟨g1, rfl, fun x y => by simp [g1, hgB, hsL_B]⟩,
           ⟨g1, by
             have hdet0 : LinearMap.det (gL : V →ₗ[K] V) ≠ 0 := fun h0 => one_ne_zero (by rw [← hdet_norm, h0, mul_zero])
             have hg1_det : LinearEquiv.det (g1 : V ≃ₗ[K] V) = 1 := by
               apply Units.ext
               rw [LinearEquiv.coe_det, Units.val_one]
               show LinearMap.det ((gL : V →ₗ[K] V).comp (sL : V →ₗ[K] V)) = 1
               rw [LinearMap.det_comp, hsL_det, mul_inv_cancel₀ hdet0]
             simpa using hg1_det, rfl⟩⟩
        have hg1_GL : g1.toEquiv ∈ GammaL K V := GLV_le_GammaL K V (SLV_le_GLV K V hg1_SU.2)
        let τp := projHom K V ⟨g1.toEquiv, hg1_GL⟩
        have hτpH : τp ∈ H := hPSU ⟨g1.toEquiv, hg1_SU, fun z hz => ⟨GammaL_apply_ne_zero ⟨g1.toEquiv, hg1_GL⟩ hz, projPerm_mk ⟨g1.toEquiv, hg1_GL⟩ z hz _⟩⟩
        have hmem_r : restrictPermSub (TSHerm B k) hinv ⟨subspaceActHom K V h2 k ⟨τp, (hH_le.trans (PGammaU_le_PGammaL B)) hτpH⟩,
            Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 hτpH)⟩ ∈ (GalLab f ℓ).map (Equiv.permCongrHom eK).toMonoidHom := by
          rw [hGmap]; exact ⟨_, rfl⟩
        obtain ⟨π, hπG, hπeq⟩ := hmem_r
        have hπ_img : ∀ z : Fin n, (eK' (π z)).1.1 = gammaMapSubspace ⟨g1.toEquiv, hg1_GL⟩ (eK' z).1.1 := fun z => by
          have h1 := Equiv.congr_fun hπeq (eK z); have hperm : Equiv.permCongr eK π (eK z) = eK (π z) := by simp [Equiv.permCongr_apply]
          exact (congrArg (fun w : {W : SubspaceK K V k // W ∈ TSHerm B k} => w.1.1) (hperm.symm.trans h1)).trans
            (subspaceActHom_apply h2 k ⟨g1.toEquiv, hg1_GL⟩ (eK z).1)
        have hπu : π u₀ = x := eK'.injective (Subtype.ext (Subtype.ext (by
          rw [hπ_img u₀]
          apply Submodule.eq_of_le_of_finrank_eq _ (by rw [finrank_gammaMapSubspace, (eK' u₀).1.2, (eK' x).1.2])
          intro z hz; rw [mem_gammaMapSubspace] at hz
          have h2 : g1 (g1.symm z) = z := g1.apply_symm_apply z
          rw [← h2]; change gL (sL (g1.symm z)) ∈ (eK' x).1.1
          rw [hsL_fix (g1.symm z) (Submodule.mem_sup_left hz), hgu ⟨g1.symm z, Submodule.mem_sup_left hz⟩]; exact hφU _ hz)))
        have hπw : π w₀ = y := eK'.injective (Subtype.ext (Subtype.ext (by
          rw [hπ_img w₀]
          apply Submodule.eq_of_le_of_finrank_eq _ (by rw [finrank_gammaMapSubspace, (eK' w₀).1.2, (eK' y).1.2])
          intro z hz; rw [mem_gammaMapSubspace] at hz
          have h2 : g1 (g1.symm z) = z := g1.apply_symm_apply z
          rw [← h2]; change gL (sL (g1.symm z)) ∈ (eK' y).1.1
          rw [hsL_fix (g1.symm z) (Submodule.mem_sup_right hz), hgu ⟨g1.symm z, Submodule.mem_sup_right hz⟩]; exact hφW _ hz)))
        exact ⟨ω₀.trans π.toEmbedding, (tupleOrbFastP_block_closed hO hg 2 O₂ hO₂_mem ω₀ hω₀_in _).2 ⟨π, hπG, rfl⟩,
          Or.inl ⟨hπu, hπw⟩⟩
    let res := polarGrassDescent (n := n) (pairOrbGraph n O₂).adj
    have hmain : ∃ φ : Fin res.1 ≃ {P : ℙ K V // ctx.isSing P.rep},
        4 ≤ res.1 ∧ res.1 ≤ n ∧
        (∀ (s : Fin res.1) (u : Fin n), u ∈ res.2.2 s ↔ (φ s).1.rep ∈ (eK' u).1.1) ∧
        isIncInjectiveB res.2.2 = true :=
      polarGrassDescent_complete_ctx ctx hk2 (by rw [Module.finrank_fin_fun]; omega)
        (by rw [Module.finrank_fin_fun]; omega) eK' (pairOrbGraph n O₂).adj hadj_iff
    obtain ⟨φ, hM4, hMn, hB_iff, hinc⟩ := hmain
    have hMn' : res.1 ≤ n := hMn
    have hM6n : res.1 ≤ 6 * f.natDegree := by omega
    have hB_fam : IsSubsetFamily (GalLab f ℓ) res.2.2 := by
      have hadj_inv : ∀ π ∈ GalLab f ℓ, ∀ x y : Fin n, (pairOrbGraph n O₂).adj (π x) (π y) = (pairOrbGraph n O₂).adj x y := fun π hπ x y => by
        apply Bool.eq_iff_iff.2; simp only [pairOrbGraph, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
        constructor
        · rintro ⟨hne', ω, hωO, hcase⟩
          refine ⟨fun h => hne' (by rw [h]), ω.trans π⁻¹.toEmbedding,
            (tupleOrbFastP_block_closed hO hg 2 O₂ hO₂_mem ω hωO _).2 ⟨π⁻¹, (GalLab f ℓ).inv_mem hπ, rfl⟩, ?_⟩
          rcases hcase with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · exact Or.inl ⟨by change π⁻¹ (ω 0) = x; rw [h0]; exact perm_inv_apply_self π x, by change π⁻¹ (ω 1) = y; rw [h1]; exact perm_inv_apply_self π y⟩
          · exact Or.inr ⟨by change π⁻¹ (ω 0) = y; rw [h0]; exact perm_inv_apply_self π y, by change π⁻¹ (ω 1) = x; rw [h1]; exact perm_inv_apply_self π x⟩
        · rintro ⟨hne', ω, hωO, hcase⟩
          refine ⟨fun h => hne' (π.injective h), ω.trans π.toEmbedding,
            (tupleOrbFastP_block_closed hO hg 2 O₂ hO₂_mem ω hωO _).2 ⟨π, hπ, rfl⟩, ?_⟩
          rcases hcase with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · exact Or.inl ⟨by change π (ω 0) = π x; rw [h0], by change π (ω 1) = π y; rw [h1]⟩
          · exact Or.inr ⟨by change π (ω 0) = π y; rw [h0], by change π (ω 1) = π x; rw [h1]⟩
      have hsym : ∀ x y : Fin n, (pairOrbGraph n O₂).adj x y = (pairOrbGraph n O₂).adj y x :=
        fun x y => by simp [pairOrbGraph, Bool.or_comm, bne_comm]
      have hirr : ∀ x : Fin n, (pairOrbGraph n O₂).adj x x = false := fun x => by simp [pairOrbGraph]
      exact (polarGrassDescent_sound (adj := (pairOrbGraph n O₂).adj) hsym hirr hadj_inv).2.2.2.1
    have hinvS : ∀ π ∈ H, ∀ P, P ∈ SingPtsU B ↔ π P ∈ SingPtsU B := fun π hπ P => by
      obtain ⟨g, ⟨_, τ, c, hc0, _, hgB⟩, hproj⟩ := hH_le hπ
      obtain ⟨hne', hmk⟩ := hproj P.rep P.rep_ne_zero
      have h2' : Projectivization.mk K (π P).rep (π P).rep_ne_zero = Projectivization.mk K (g P.rep) hne' := by
        rw [Projectivization.mk_rep]; conv_lhs => rw [← Projectivization.mk_rep P]; exact hmk
      obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 h2'
      have hB_eq : B (π P).rep (π P).rep = σ (t : K) * ((t : K) * (c * τ (B P.rep P.rep))) := by
        rw [← ht, Units.smul_def, hermitian_smul_left hB, hB.2.1, hgB]
      simp only [SingPtsU, Set.mem_setOf_eq]
      constructor
      · intro h0
        rw [hB_eq, h0, map_zero, mul_zero, mul_zero, mul_zero]
      · intro h0
        have h1 : σ (t : K) * ((t : K) * (c * τ (B P.rep P.rep))) = 0 := by
          rw [← hB_eq]; exact h0
        have h2 : (t : K) * (c * τ (B P.rep P.rep)) = 0 :=
          (mul_eq_zero.1 h1).resolve_left (fun h0 => t.ne_zero (σ.injective (h0.trans (map_zero σ).symm)))
        have h3 : c * τ (B P.rep P.rep) = 0 := (mul_eq_zero.1 h2).resolve_left t.ne_zero
        have h4 : τ (B P.rep P.rep) = 0 := (mul_eq_zero.1 h3).resolve_left hc0
        exact τ.injective (h4.trans (map_zero τ).symm)
    have hconj : (subsetFamilyHom ℓ hB_fam).range.map (Equiv.permCongrHom φ).toMonoidHom =
        (restrictPermSub (H := H) (SingPtsU B) hinvS).range := by
      have hact_eq : ∀ (π : Perm (Fin n)) (hπG : π ∈ GalLab f ℓ) (τp : Perm (ℙ K V)) (hτpH : τp ∈ H),
          Equiv.permCongr eK π = restrictPermSub (TSHerm B k) hinv ⟨subspaceActHom K V h2 k ⟨τp, (hH_le.trans (PGammaU_le_PGammaL B)) hτpH⟩,
            Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 hτpH)⟩ →
          Equiv.permCongr φ (permOnSubsetFamily res.2.2 π) = restrictPermSub (SingPtsU B) hinvS ⟨τp, hτpH⟩ := by
        intro π hπG τp hτpH hτpeq
        obtain ⟨g, ⟨hgGL, τ, _, _, hsmul, _⟩, hproj⟩ := hH_le hτpH
        have hadd : ∀ x y, g (x + y) = g x + g y := by obtain ⟨_, ha, _⟩ := hgGL; exact ha
        have hτp_eq : τp = projHom K V ⟨g, hgGL⟩ := by
          ext P; induction P using Projectivization.ind with
          | h v hv => obtain ⟨hne', hmk⟩ := hproj v hv; change τp _ = projPerm ⟨g, hgGL⟩ _; rw [show τp (Projectivization.mk K v hv) = Projectivization.mk K (g v) hne' from hmk]; exact (projPerm_mk ⟨g, hgGL⟩ v hv hne').symm
        ext P; let s := φ.symm P
        change (φ (permOnSubsetFamily res.2.2 π s)).1 = τp P.1
        have hPt : ∀ Q₁ Q₂ : {P : ℙ K V // B P.rep P.rep = 0},
            (∀ u : Fin n, Q₁.1.rep ∈ (eK' u).1.1 ↔ Q₂.1.rep ∈ (eK' u).1.1) → Q₁.1 = Q₂.1 := fun Q₁ Q₂ hQ => by
          by_contra hneQ
          have hnot_in : Q₁.1.rep ∉ K ∙ Q₂.1.rep := fun hm => by
            obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hm
            have hc0 : c ≠ 0 := fun h0 => Q₁.1.rep_ne_zero (by rw [← hc, h0, zero_smul])
            exact hneQ ((Projectivization.mk_rep Q₁.1).symm.trans (((Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨Units.mk0 c hc0, hc⟩).trans (Projectivization.mk_rep Q₂.1)))
          obtain ⟨U, hUs, hPU, hQnU⟩ := exists_ts_sup_notMem (k := k) ctx (by rw [Module.finrank_fin_fun]; omega) (k - 1) (K ∙ Q₂.1.rep)
            (fun v hv => by obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv; change B (c • Q₂.1.rep) (c • Q₂.1.rep) = 0; rw [hermitian_smul_left hB, hB.2.1, Q₂.2, mul_zero, mul_zero])
            (fun a ha b hb => by
              obtain ⟨ca, rfl⟩ := Submodule.mem_span_singleton.1 ha; obtain ⟨cb, rfl⟩ := Submodule.mem_span_singleton.1 hb
              change B (ca • Q₂.1.rep) (cb • Q₂.1.rep) = 0
              rw [hermitian_smul_left hB, hB.2.1, Q₂.2, mul_zero, mul_zero])
            (by rw [finrank_span_singleton Q₂.1.rep_ne_zero]; omega) Q₁.1.rep hnot_in
          exact hQnU (by simpa [eK'.apply_symm_apply] using (hQ (eK'.symm ⟨U, hUs⟩)).2 (by simpa using hPU (Submodule.mem_span_singleton_self _)))
        apply hPt (φ (permOnSubsetFamily res.2.2 π s)) ⟨τp P.1, (hinvS τp hτpH P.1).1 P.2⟩
        intro u
        rw [← hB_iff (permOnSubsetFamily res.2.2 π s) u]
        have hspec := permOnSubsetFamily_apply hB_fam hπG s
        have h1 : u ∈ (res.2.2 (permOnSubsetFamily res.2.2 π s)).toFinset ↔ u ∈ (res.2.2 s).toFinset.map π.toEmbedding := by rw [← hspec]
        simp only [List.mem_toFinset, Finset.mem_map, Equiv.coe_toEmbedding] at h1
        rw [h1]
        have hmap_sub : ∀ z : Fin n, (eK' (π z)).1.1 = gammaMapSubspace ⟨g, hgGL⟩ (eK' z).1.1 := fun z => by
          have ha := Equiv.congr_fun hτpeq (eK z); have hb : Equiv.permCongr eK π (eK z) = eK (π z) := by simp [Equiv.permCongr_apply]
          exact (congrArg (fun w : {W : SubspaceK K V k // W ∈ TSHerm B k} => w.1.1) (hb.symm.trans ha)).trans
            (subspaceActHom_apply_of_eq h2 k hτp_eq (eK z).1)
        have hτP : ∃ c : Kˣ, (τp P.1).rep = (c : K) • g P.1.rep := by
          obtain ⟨hne', hmk⟩ := hproj P.1.rep P.1.rep_ne_zero
          have h2' : Projectivization.mk K (τp P.1).rep (τp P.1).rep_ne_zero = Projectivization.mk K (g P.1.rep) hne' := by
            rw [Projectivization.mk_rep]; conv_lhs => rw [← Projectivization.mk_rep P.1]; exact hmk
          obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 h2'; exact ⟨c, hc.symm⟩
        obtain ⟨c, hc⟩ := hτP
        constructor
        · rintro ⟨z, hz, rfl⟩
          rw [hmap_sub z, mem_gammaMapSubspace, hc]
          have hgv : g⁻¹ ((c : K) • g P.1.rep) = (τ.symm c) • P.1.rep := by
            apply g.injective; rw [perm_apply_inv_self g, hsmul, RingEquiv.apply_symm_apply]
          rw [hgv]; exact (eK' z).1.1.smul_mem _ (by simpa [s] using (hB_iff s z).1 hz)
        · intro hmemU
          refine ⟨π⁻¹ u, (hB_iff s (π⁻¹ u)).2 ?_, perm_apply_inv_self π u⟩
          have h1' : (eK' u).1.1 = gammaMapSubspace ⟨g, hgGL⟩ (eK' (π⁻¹ u)).1.1 := by
            have := hmap_sub (π⁻¹ u); rwa [perm_apply_inv_self π] at this
          rw [h1', mem_gammaMapSubspace, hc] at hmemU
          have hgv : g⁻¹ ((c : K) • g P.1.rep) = (τ.symm c) • P.1.rep := by
            apply g.injective; rw [perm_apply_inv_self g, hsmul, RingEquiv.apply_symm_apply]
          rw [hgv] at hmemU
          have hc' : τ.symm (c : K) ≠ 0 := fun h0 => c.ne_zero (by have := congrArg τ h0; rwa [RingEquiv.apply_symm_apply, map_zero] at this)
          have := (eK' (π⁻¹ u)).1.1.smul_mem (τ.symm (c : K))⁻¹ hmemU
          rw [smul_smul, inv_mul_cancel₀ hc', one_smul] at this
          simpa [s] using this
      ext τs; simp only [Subgroup.mem_map, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe]
      constructor
      · rintro ⟨_, ⟨⟨π, hπG⟩, rfl⟩, rfl⟩
        have hmem : Equiv.permCongr eK π ∈ (restrictPermSub (TSHerm B k) hinv).range := hGmap ▸ Subgroup.mem_map_of_mem _ hπG
        obtain ⟨⟨_, ⟨⟨τp, _⟩, hτpH, rfl⟩⟩, hτpeq⟩ := hmem
        exact ⟨⟨τp, hτpH⟩, (hact_eq π hπG τp hτpH hτpeq.symm).symm⟩
      · rintro ⟨⟨τp, hτpH⟩, rfl⟩
        have hmem : restrictPermSub (TSHerm B k) hinv ⟨subspaceActHom K V h2 k ⟨τp, (hH_le.trans (PGammaU_le_PGammaL B)) hτpH⟩,
            Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 hτpH)⟩ ∈ (GalLab f ℓ).map (Equiv.permCongrHom eK).toMonoidHom := by
          rw [hGmap]; exact ⟨_, rfl⟩
        obtain ⟨π, hπG, hπeq⟩ := hmem
        exact ⟨permOnSubsetFamily res.2.2 π, ⟨⟨π, hπG⟩, rfl⟩, hact_eq π hπG τp hτpH hπeq⟩
    obtain ⟨mdl, hmdl, hk', hp', he', hd'⟩ :=
      trySingCandP_of_sing_match_su hPrimLit hO hg hf0 (by omega) σ hσ hne B hB hPSU hH_le hinvS hB_fam hM4 hM6n hinc φ hconj
    exact ⟨mdl, g4RecogCandsP_mem_of_tsCand hO hg hbig hO₂_mem hO₂_ne hmdl, hk', hp', he', hd'⟩
  | orth =>
    let K := GaloisField p e; let V := Fin d → K
    letI : Fintype K := Fintype.ofFinite K
    letI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
    have h2 : 2 ≤ Module.finrank K V := by rw [Module.finrank_fin_fun]; omega
    rcases hbody with ⟨hd5, Q, hQ, H, hOm, hH_le, hk2, h2k, Ω_sub, hΩ_sub, hM⟩
    obtain ⟨hinv, eΩ, hGmap, hinjH⟩ := hM
    have hΩ_ne : Ω_sub.Nonempty := ⟨(eΩ ⟨0, by omega⟩).1, (eΩ ⟨0, by omega⟩).2⟩
    have hbigPG : g4Cutoff n < Nat.card (PGammaO K V Q) := by
      have hcard_map : Nat.card (GalLab f ℓ) = Nat.card H := by
        have h1 : Nat.card (GalLab f ℓ) = Nat.card ((GalLab f ℓ).map (Equiv.permCongrHom eΩ).toMonoidHom) :=
          Nat.card_congr (Subgroup.equivMapOfInjective (GalLab f ℓ)
            (Equiv.permCongrHom eΩ).toMonoidHom (Equiv.permCongrHom eΩ).injective)
        rw [h1, hGmap]
        let φH : H → (restrictPermSub (H := (H.subgroupOf (PGammaL K V)).map (subspaceActHom K V h2 k)) Ω_sub hinv).range :=
          fun π => ⟨restrictPermSub Ω_sub hinv ⟨subspaceActHom K V h2 k ⟨π.1, (hH_le.trans (PGammaO_le_PGammaL Q)) π.2⟩,
            Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 π.2)⟩, ⟨_, rfl⟩⟩
        have hbij : Function.Bijective φH :=
          ⟨fun a b hab => hinjH (Subtype.ext_iff.1 hab),
           fun ⟨y, hy⟩ => by
             obtain ⟨⟨σ, hσ_mem⟩, hσy⟩ := hy
             obtain ⟨π, hπ, hπσ⟩ := Subgroup.mem_map.1 hσ_mem
             refine ⟨⟨π.1, Subgroup.mem_subgroupOf.1 hπ⟩, ?_⟩
             apply Subtype.ext
             dsimp only [φH]
             have harg : (⟨subspaceActHom K V h2 k
                 ⟨π.1, (hH_le.trans (PGammaO_le_PGammaL Q)) (Subgroup.mem_subgroupOf.1 hπ)⟩,
                 Subgroup.mem_map_of_mem _
                   (Subgroup.mem_subgroupOf.2 (Subgroup.mem_subgroupOf.1 hπ))⟩ :
                 (H.subgroupOf (PGammaL K V)).map (subspaceActHom K V h2 k)) = ⟨σ, hσ_mem⟩ :=
               Subtype.ext hπσ
             rw [harg]
             exact hσy⟩
        exact (Nat.card_congr (Equiv.ofBijective φH hbij)).symm
      rw [hcard_map] at hbig
      exact hbig.trans_le (Nat.card_le_card_of_injective (Subgroup.inclusion hH_le) (Subgroup.inclusion_injective hH_le))
    obtain ⟨hd24, h3k6, hS_le, hΩ_eq⟩ :=
      ts_bounds_of_large_orth hPrimLit he hd5 hk2 h2k Q hQ H hOm hH_le Ω_sub hΩ_sub hΩ_ne h2 ⟨hinv, eΩ, hGmap, hinjH⟩ hbigPG
    let ctx := polarTSCtx_orth hd5 Q hQ
    have hTS_eq : TSOf ctx k = TSQuad Q k := by
      ext W; simp only [TSOf, TSQuad, ctx, polarTSCtx_orth, Set.mem_setOf_eq]
      exact ⟨fun h => h.1, fun h => ⟨h, fun u hu v hv => by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, h (u + v) (W.1.add_mem hu hv), h u hu, h v hv]; ring⟩⟩
    let eK' : Fin n ≃ {U : SubspaceK K V k // U ∈ TSOf ctx k} :=
      eΩ.trans { toFun := fun U => ⟨U.1, (hTS_eq.trans hΩ_eq.symm).symm ▸ U.2⟩,
                 invFun := fun U => ⟨U.1, (hTS_eq.trans hΩ_eq.symm) ▸ U.2⟩,
                 left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    obtain ⟨H0, hH0, -⟩ := exists_ts_sup ctx (r := k - 1) (by rw [Module.finrank_fin_fun]; omega) (k - 1) (⊥ : Submodule K V)
      (fun x hx => by rw [(Submodule.mem_bot K).1 hx]; exact map_zero Q)
      (fun a ha b hb => by rw [(Submodule.mem_bot K).1 ha]; change QuadraticMap.polarBilin Q 0 b = 0; simp) (by simp)
    obtain ⟨U₀, W₀, hcol0, -⟩ := exists_collinear_edge_with_inter ctx (by omega) (by rw [Module.finrank_fin_fun]; omega) H0 hH0
    let u₀ := eK'.symm U₀; let w₀ := eK'.symm W₀
    have hcol0' : IsCollinearTS ctx (eK' u₀).1 (eK' w₀).1 := by
      simpa [u₀, w₀, eK'.apply_symm_apply] using hcol0
    have huw0_ne : u₀ ≠ w₀ := fun h => hcol0.1 (congrArg Subtype.val (eK'.symm.injective h))
    let ω₀ : Fin 2 ↪ Fin n := ⟨![u₀, w₀], fun i j h => by
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd h huw0_ne
        | exact absurd h.symm huw0_ne⟩
    obtain ⟨O₂, hO₂_mem, hω₀_in⟩ := (tupleOrbFastP_spec hO hg 2).1 ω₀
    have hO₂_ne : (!O₂.isEmpty) = true := by cases O₂ with | nil => cases hω₀_in | cons _ _ => rfl
    have hadj_iff : ∀ x y : Fin n, (pairOrbGraph n O₂).adj x y = true ↔ IsCollinearTS ctx (eK' x).1 (eK' y).1 := by
      intro x y
      simp only [pairOrbGraph, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨hxy, ω, hωO, hcase⟩
        obtain ⟨π, hπG, hπ_eq⟩ := (tupleOrbFastP_block_closed hO hg 2 O₂ hO₂_mem ω₀ hω₀_in ω).1 hωO
        have hmem : Equiv.permCongr eΩ π ∈ (restrictPermSub Ω_sub hinv).range := hGmap ▸ Subgroup.mem_map_of_mem _ hπG
        obtain ⟨⟨_, ⟨⟨τp, _⟩, hτpH, rfl⟩⟩, hτpeq⟩ := hmem
        obtain ⟨g, ⟨hgGL, τ, c, hc0, hsmul, hgQ⟩, hproj⟩ := hH_le hτpH
        have hadd : ∀ x y, g (x + y) = g x + g y := by obtain ⟨_, ha, _⟩ := hgGL; exact ha
        have hτp_eq : τp = projHom K V ⟨g, hgGL⟩ := by
          ext P; induction P using Projectivization.ind with
          | h v hv => obtain ⟨hne', hmk⟩ := hproj v hv; change τp _ = projPerm ⟨g, hgGL⟩ _; rw [show τp (Projectivization.mk K v hv) = Projectivization.mk K (g v) hne' from hmk]; exact (projPerm_mk ⟨g, hgGL⟩ v hv hne').symm
        have hmap_sub : ∀ z : Fin n, (eK' (π z)).1.1 = gammaMapSubspace ⟨g, hgGL⟩ (eK' z).1.1 := fun z => by
          have h1 := Equiv.congr_fun hτpeq.symm (eΩ z); have hperm : eΩ (π z) = Equiv.permCongr eΩ π (eΩ z) := by simp [Equiv.permCongr_apply]
          have h3 := congrArg (fun w : {W : SubspaceK K V k // W ∈ Ω_sub} => w.1.1) (hperm.trans h1)
          change (eK' (π z)).1.1 = (subspaceActHom K V h2 k ⟨τp, _⟩ (eΩ z).1).1 at h3
          rw [h3, subspaceActHom_apply_of_eq h2 k hτp_eq (eΩ z).1]
          rfl
        have hpres : IsCollinearTS ctx (eK' (π u₀)).1 (eK' (π w₀)).1 := by
          refine ⟨fun h => huw0_ne (π.injective (eK'.injective (Subtype.ext h))), ?_, ?_⟩
          · rw [hmap_sub u₀, hmap_sub w₀]
            have hsup : gammaMapSubspace ⟨g, hgGL⟩ (eK' u₀).1.1 ⊔ gammaMapSubspace ⟨g, hgGL⟩ (eK' w₀).1.1 =
                gammaMapSubspace ⟨g, hgGL⟩ ((eK' u₀).1.1 ⊔ (eK' w₀).1.1) := by
              ext v; simp only [Submodule.mem_sup, mem_gammaMapSubspace]
              constructor
              · rintro ⟨a, ha, b, hb, rfl⟩
                have hinv_add : g⁻¹ (a + b) = g⁻¹ a + g⁻¹ b := by
                  apply g.injective; rw [hadd, perm_apply_inv_self g, perm_apply_inv_self g, perm_apply_inv_self g]
                rw [hinv_add]; exact ⟨g⁻¹ a, ha, g⁻¹ b, hb, rfl⟩
              · rintro ⟨a, ha, b, hb, hab⟩
                exact ⟨g a, by rwa [perm_inv_apply_self g], g b, by rwa [perm_inv_apply_self g], by rw [← hadd, hab, perm_apply_inv_self g]⟩
            rw [hsup, finrank_gammaMapSubspace]; simpa using hcol0'.2.1
          · intro a ha b hb
            rw [hmap_sub u₀, mem_gammaMapSubspace] at ha; rw [hmap_sub w₀, mem_gammaMapSubspace] at hb
            have h0 : QuadraticMap.polarBilin Q (g⁻¹ a) (g⁻¹ b) = 0 :=
              (by simpa using hcol0' : IsCollinearTS ctx (eK' u₀).1 (eK' w₀).1).2.2 _ ha _ hb
            have hpol : QuadraticMap.polarBilin Q a b = c * τ (QuadraticMap.polarBilin Q (g⁻¹ a) (g⁻¹ b)) := by
              have hinv_add : g (g⁻¹ a + g⁻¹ b) = a + b := by rw [hadd, perm_apply_inv_self g, perm_apply_inv_self g]
              rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← hinv_add, hgQ,
                show Q a = c * τ (Q (g⁻¹ a)) from by simpa [perm_apply_inv_self g] using hgQ (g⁻¹ a),
                show Q b = c * τ (Q (g⁻¹ b)) from by simpa [perm_apply_inv_self g] using hgQ (g⁻¹ b),
                QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, map_sub, map_sub]; ring
            change QuadraticMap.polarBilin Q a b = 0
            rw [hpol, h0, map_zero, mul_zero]
        rcases hcase with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · have hx_eq : π u₀ = x := (congrArg (fun g : Fin 2 ↪ Fin n => g 0) hπ_eq).trans h0
          have hy_eq : π w₀ = y := (congrArg (fun g : Fin 2 ↪ Fin n => g 1) hπ_eq).trans h1
          rwa [hx_eq, hy_eq] at hpres
        · have hx_eq : π w₀ = x := (congrArg (fun g : Fin 2 ↪ Fin n => g 1) hπ_eq).trans h1
          have hy_eq : π u₀ = y := (congrArg (fun g : Fin 2 ↪ Fin n => g 0) hπ_eq).trans h0
          rw [hx_eq, hy_eq] at hpres; exact isCollinearTS_symm ctx hpres
      · intro hcol
        have hxy : x ≠ y := fun h => hcol.1 (by rw [h])
        refine ⟨hxy, ?_⟩
        obtain ⟨φP, hφU, hφW⟩ := exists_collinear_linearEquiv ctx hk2 (by simpa using hcol0') hcol
        have hPi1 := ts_sup_isTS ctx (eK' u₀).2.1 (eK' u₀).2.2 (eK' w₀).2.1 (eK' w₀).2.2 (by simpa using hcol0'.2.2)
        have hPi2 := ts_sup_isTS ctx (eK' x).2.1 (eK' x).2.2 (eK' y).2.1 (eK' y).2.2 hcol.2.2
        obtain ⟨gL, hgQ, hgu⟩ := hPrimLit.wittGeneral.2 K d Q hQ
          ((eK' u₀).1.1 ⊔ (eK' w₀).1.1) ((eK' x).1.1 ⊔ (eK' y).1.1) φP
          (fun a => by rw [hPi2.1 (φP a).1 (φP a).2, hPi1.1 a.1 a.2])
        -- Adjust `gL ∈ GOV` into `OmegaV` in a nondegenerate complement `C` of `Pi₁` inside `Pi₁^⊥` (`dim C ≥ d - 2(k+1) ≥ 4`):
        have hSym : ∀ u v : V, QuadraticMap.polarBilin Q u v = 0 ↔ QuadraticMap.polarBilin Q v u = 0 := fun u v => by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
        obtain ⟨C, hPC, hdisj, hCdim, hndC⟩ := exists_nondeg_compl_bilin (QuadraticMap.polarBilin Q) hQ hSym ((eK' u₀).1.1 ⊔ (eK' w₀).1.1)
        have hPi1_dim : Module.finrank K ((eK' u₀).1.1 ⊔ (eK' w₀).1.1 : Submodule K V) = k + 1 := by simpa using hcol0'.2.1
        have hCdimB : d - 2 * (k + 1) ≤ Module.finrank K C := by
          rw [Module.finrank_fin_fun, hPi1_dim] at hCdim; exact hCdim
        have hC3 : 3 ≤ Module.finrank K C := by omega
        have hC_nd : (QuadraticMap.polarBilin (Q.comp C.subtype)).Nondegenerate :=
          ⟨fun z hz => Subtype.ext (hndC z.1 z.2 fun c hc => hz ⟨c, hc⟩),
           fun z hz => Subtype.ext (hndC z.1 z.2 fun c hc => (hSym _ _).1 (hz ⟨c, hc⟩))⟩
        have htrans := hPrimLit.classicalPolarTrans.2 p e d Q he hd5 hQ
        have hgGOV : gL.toEquiv ∈ GOV K V Q := ⟨gL, rfl, hgQ⟩
        have hex_om : ∃ g ∈ OmegaV K V Q, ∀ z ∈ (eK' u₀).1.1 ⊔ (eK' w₀).1.1, g z = gL z := by
          by_cases hp2 : p = 2
          · by_cases hm : gL.toEquiv ∈ OmegaV K V Q
            · exact ⟨gL.toEquiv, hm, fun _ _ => rfl⟩
            · let _ : Fintype K := Fintype.ofFinite K
              have hc1 := PhaseC_HA.card_quad_eq_c_ge (Q.comp C.subtype) hC_nd hC3 (1 : K)
              have hpos : 0 < Nat.card {w : C // w ≠ 0 ∧ Q w.1 = 1} :=
                lt_of_lt_of_le (Nat.mul_pos (Nat.sub_pos_of_lt (Fintype.one_lt_card (α := K))) (pow_pos Fintype.card_pos _)) hc1
              obtain ⟨⟨v, -, hQv⟩⟩ := (Nat.card_pos_iff.1 hpos).1
              obtain ⟨t, htGOV, htOm, htv⟩ := (htrans.2.2.2.2.1 hp2).2 v.1 (by rw [hQv]; exact one_ne_zero)
              have hidx2 := (htrans.2.2.2.2.1 hp2).1
              let N := (OmegaV K V Q).subgroupOf (GOV K V Q)
              haveI : N.Normal := Subgroup.normal_of_index_eq_two hidx2
              have hcardQ : Nat.card (GOV K V Q ⧸ N) = 2 := by rw [← Subgroup.index_eq_card, hidx2]
              have hg1 : QuotientGroup.mk (s := N) ⟨gL.toEquiv, hgGOV⟩ ≠ 1 := fun h =>
                hm ((QuotientGroup.eq_one_iff (⟨gL.toEquiv, hgGOV⟩ : GOV K V Q)).1 h)
              have ht1 : QuotientGroup.mk (s := N) ⟨t, htGOV⟩ ≠ 1 := fun h =>
                htOm ((QuotientGroup.eq_one_iff (⟨t, htGOV⟩ : GOV K V Q)).1 h)
              have h2p : (QuotientGroup.mk (s := N) ⟨t, htGOV⟩) ^ 2 = 1 := by rw [← hcardQ]; exact pow_card_eq_one'
              have heq : QuotientGroup.mk (s := N) ⟨gL.toEquiv, hgGOV⟩ = QuotientGroup.mk (s := N) ⟨t, htGOV⟩ := by
                let _ : Fintype (GOV K V Q ⧸ N) := Fintype.ofFinite _
                have hfc : Fintype.card (GOV K V Q ⧸ N) = 2 := by rw [← Nat.card_eq_fintype_card, hcardQ]
                by_contra hne'
                have h3 : ({1, QuotientGroup.mk (s := N) ⟨gL.toEquiv, hgGOV⟩,
                    QuotientGroup.mk (s := N) ⟨t, htGOV⟩} : Finset (GOV K V Q ⧸ N)).card ≤ 2 := by
                  rw [← hfc]; exact Finset.card_le_univ _
                rw [Finset.card_insert_of_notMem (by simp [hg1.symm, ht1.symm]),
                  Finset.card_insert_of_notMem (by simp [hne']), Finset.card_singleton] at h3; omega
              have hmul : gL.toEquiv * t ∈ OmegaV K V Q :=
                (QuotientGroup.eq_one_iff (⟨gL.toEquiv, hgGOV⟩ * ⟨t, htGOV⟩ : GOV K V Q)).1 (by
                  change (QuotientGroup.mk' N) (⟨gL.toEquiv, hgGOV⟩ * ⟨t, htGOV⟩) = 1
                  rw [(QuotientGroup.mk' N).map_mul]
                  change QuotientGroup.mk (s := N) ⟨gL.toEquiv, hgGOV⟩ * QuotientGroup.mk (s := N) ⟨t, htGOV⟩ = 1
                  rw [heq, ← sq]; exact h2p)
              exact ⟨gL.toEquiv * t, hmul, fun z hz => by
                rw [Perm.mul_apply, htv z, hPC z hz v.1 v.2, zero_div, zero_smul, add_zero]; rfl⟩
          · let _ : Fintype K := Fintype.ofFinite K
            have h2ne : (2 : K) ≠ 0 := by
              intro h20; have hdvd := (CharP.cast_eq_zero_iff K p 2).1 (by simpa using h20)
              rcases (Nat.dvd_prime Nat.prime_two).1 hdvd with h1 | h2'
              · exact (Fact.out : p.Prime).ne_one h1
              · exact hp2 h2'
            have hrc : ringChar K ≠ 2 := by rw [ringChar.eq K p]; exact hp2
            obtain ⟨η, hηnsq⟩ := FiniteField.exists_nonsquare (F := K) hrc
            have hη0 : η ≠ 0 := fun h0 => hηnsq (h0 ▸ ⟨0, by simp⟩)
            have hc1 := PhaseC_HA.card_quad_eq_c_ge (Q.comp C.subtype) hC_nd hC3 (1 : K)
            have hcη := PhaseC_HA.card_quad_eq_c_ge (Q.comp C.subtype) hC_nd hC3 η
            have hpos : 0 < (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K C - 2) :=
              Nat.mul_pos (Nat.sub_pos_of_lt (Fintype.one_lt_card (α := K))) (pow_pos Fintype.card_pos _)
            obtain ⟨⟨v₁, -, hv1Q⟩⟩ := (Nat.card_pos_iff.1 (lt_of_lt_of_le hpos hc1)).1
            obtain ⟨⟨v₂, -, hv2Q⟩⟩ := (Nat.card_pos_iff.1 (lt_of_lt_of_le hpos hcη)).1
            have hQv1 : Q v₁.1 = 1 := hv1Q; have hQv2 : Q v₂.1 = η := hv2Q
            let r₁L : V ≃ₗ[K] V :=
              { toFun := fun z => z - (QuadraticMap.polarBilin Q z v₁.1 / Q v₁.1) • v₁.1
                invFun := fun z => z - (QuadraticMap.polarBilin Q z v₁.1 / Q v₁.1) • v₁.1
                map_add' := fun a b => by simp [map_add, add_div, add_smul]; abel
                map_smul' := fun c z => by simp [map_smul, mul_div_assoc, smul_smul, smul_sub]
                left_inv := fun z => by
                  have hBv1 : QuadraticMap.polarBilin Q v₁.1 v₁.1 = 2 * Q v₁.1 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul]; norm_num
                  have hQ1 : Q v₁.1 ≠ 0 := by rw [hQv1]; exact one_ne_zero
                  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hBv1]
                  have hsc : (QuadraticMap.polarBilin Q z v₁.1 - QuadraticMap.polarBilin Q z v₁.1 / Q v₁.1 * (2 * Q v₁.1)) / Q v₁.1 =
                      -(QuadraticMap.polarBilin Q z v₁.1 / Q v₁.1) := by field_simp [hQ1]; ring
                  rw [hsc, neg_smul, sub_neg_eq_add, sub_add_cancel]
                right_inv := fun z => by
                  have hBv1 : QuadraticMap.polarBilin Q v₁.1 v₁.1 = 2 * Q v₁.1 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul]; norm_num
                  have hQ1 : Q v₁.1 ≠ 0 := by rw [hQv1]; exact one_ne_zero
                  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hBv1]
                  have hsc : (QuadraticMap.polarBilin Q z v₁.1 - QuadraticMap.polarBilin Q z v₁.1 / Q v₁.1 * (2 * Q v₁.1)) / Q v₁.1 =
                      -(QuadraticMap.polarBilin Q z v₁.1 / Q v₁.1) := by field_simp [hQ1]; ring
                  rw [hsc, neg_smul, sub_neg_eq_add, sub_add_cancel] }
            have hr1_Q : ∀ z, Q (r₁L z) = Q z := fun z => by
              have hQ1 : Q v₁.1 ≠ 0 := by rw [hQv1]; exact one_ne_zero
              change Q (z - (QuadraticMap.polarBilin Q z v₁.1 / Q v₁.1) • v₁.1) = Q z
              rw [sub_eq_add_neg, ← neg_smul, QuadraticMap.map_add Q, QuadraticMap.map_smul Q,
                ← QuadraticMap.polarBilin_apply_apply, map_smul, smul_eq_mul, smul_eq_mul]
              field_simp [hQ1]; ring
            have hr1_GOV : r₁L.toEquiv ∈ GOV K V Q := ⟨r₁L, rfl, hr1_Q⟩
            have hr1_nSOV : r₁L.toEquiv ∉ SOV K V Q := by
              intro hSOV; obtain ⟨L, hL, hLdet⟩ := hSOV.2
              have h2L : (r₁L : V ≃ₗ[K] V) = L := linearToPerm_injective K V hLdet.symm
              have hL1 : LinearMap.det (L : V →ₗ[K] V) = 1 := by
                simpa using congrArg Units.val hL
              have hdet1 : LinearMap.det (r₁L : V →ₗ[K] V) = 1 := by rw [h2L]; exact hL1
              have hv1_ne : v₁.1 ≠ 0 := fun h0 => one_ne_zero (by rw [← hQv1, h0, map_zero])
              let v1P : Submodule K V := LinearMap.ker (QuadraticMap.polarBilin Q v₁.1)
              have hBv1 : QuadraticMap.polarBilin Q v₁.1 v₁.1 ≠ 0 := by
                rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul, hQv1, mul_one]; exact h2ne
              have hcompl : IsCompl (K ∙ v₁.1) v1P := ⟨by
                rw [Submodule.disjoint_def]; intro z hz1 hz2; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz1
                have h0 : c * QuadraticMap.polarBilin Q v₁.1 v₁.1 = 0 := by
                  have := hz2; change QuadraticMap.polarBilin Q v₁.1 (c • v₁.1) = 0 at this; rwa [map_smul, smul_eq_mul] at this
                rw [(mul_eq_zero.1 h0).resolve_right hBv1, zero_smul], by
                rw [codisjoint_iff, eq_top_iff]; intro z _
                let t := QuadraticMap.polarBilin Q v₁.1 z / QuadraticMap.polarBilin Q v₁.1 v₁.1
                have hz2 : z - t • v₁.1 ∈ v1P := by
                  change QuadraticMap.polarBilin Q v₁.1 (z - t • v₁.1) = 0; rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hBv1, sub_self]
                rw [show z = t • v₁.1 + (z - t • v₁.1) by abel]
                exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) hz2⟩
              let eSplit : (K × v1P) ≃ₗ[K] V :=
                ((LinearEquiv.toSpanNonzeroSingleton K V v₁.1 hv1_ne).prodCongr (LinearEquiv.refl K v1P)).trans
                  (Submodule.prodEquivOfIsCompl (K ∙ v₁.1) v1P hcompl)
              have hr1_conj : eSplit.symm.toLinearMap.comp ((r₁L : V →ₗ[K] V).comp eSplit.toLinearMap) =
                  LinearMap.prodMap (-LinearMap.id) LinearMap.id := by
                apply LinearMap.ext
                intro x
                obtain ⟨c, w'⟩ := x
                apply eSplit.injective
                simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
                  LinearMap.prodMap_apply, LinearMap.neg_apply, LinearMap.id_apply]
                have hw1 : QuadraticMap.polarBilin Q w'.1 v₁.1 = 0 := by
                  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact w'.2
                have hBv1' : QuadraticMap.polarBilin Q v₁.1 v₁.1 = 2 * Q v₁.1 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul]; norm_num
                have hQ1 : Q v₁.1 ≠ 0 := by rw [hQv1]; exact one_ne_zero
                change (c • v₁.1 + w'.1) - (QuadraticMap.polarBilin Q (c • v₁.1 + w'.1) v₁.1 / Q v₁.1) • v₁.1 = (-c) • v₁.1 + w'.1
                rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hw1, add_zero, hBv1']
                rw [show c * (2 * Q v₁.1) / Q v₁.1 = 2 * c from by field_simp [hQ1], two_mul, add_smul, neg_smul]; abel
              have hdet_neg_id : LinearMap.det (-LinearMap.id : K →ₗ[K] K) = -1 := by
                rw [show (-LinearMap.id : K →ₗ[K] K) = (-1 : K) • LinearMap.id from by ext; simp,
                  LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one]
              have hdet_eq : LinearMap.det (r₁L : V →ₗ[K] V) = -1 := by
                rw [← LinearMap.det_conj (r₁L : V →ₗ[K] V) eSplit.symm]
                change LinearMap.det (eSplit.symm.toLinearMap.comp ((r₁L : V →ₗ[K] V).comp eSplit.toLinearMap)) = -1
                rw [hr1_conj, LinearMap.det_prodMap, hdet_neg_id, LinearMap.det_id, mul_one]
              rw [hdet_eq] at hdet1; exact h2ne (by linear_combination -hdet1)
            have hex_so : ∃ g1 ∈ SOV K V Q, ∀ z ∈ (eK' u₀).1.1 ⊔ (eK' w₀).1.1, g1 z = gL z := by
              by_cases hgSO : gL.toEquiv ∈ SOV K V Q
              · exact ⟨gL.toEquiv, hgSO, fun _ _ => rfl⟩
              · have hSO_idx2 := (htrans.2.2.2.2.2 hp2).1
                let N := (SOV K V Q).subgroupOf (GOV K V Q)
                haveI : N.Normal := Subgroup.normal_of_index_eq_two hSO_idx2
                have hcardQ : Nat.card (GOV K V Q ⧸ N) = 2 := by rw [← Subgroup.index_eq_card, hSO_idx2]
                have hg1 : QuotientGroup.mk (s := N) ⟨gL.toEquiv, hgGOV⟩ ≠ 1 := fun h =>
                  hgSO ((QuotientGroup.eq_one_iff (⟨gL.toEquiv, hgGOV⟩ : GOV K V Q)).1 h)
                have hr1 : QuotientGroup.mk (s := N) ⟨r₁L.toEquiv, hr1_GOV⟩ ≠ 1 := fun h =>
                  hr1_nSOV ((QuotientGroup.eq_one_iff (⟨r₁L.toEquiv, hr1_GOV⟩ : GOV K V Q)).1 h)
                have h2p : (QuotientGroup.mk (s := N) ⟨r₁L.toEquiv, hr1_GOV⟩) ^ 2 = 1 := by rw [← hcardQ]; exact pow_card_eq_one'
                have heq : QuotientGroup.mk (s := N) ⟨gL.toEquiv, hgGOV⟩ = QuotientGroup.mk (s := N) ⟨r₁L.toEquiv, hr1_GOV⟩ := by
                  let _ : Fintype (GOV K V Q ⧸ N) := Fintype.ofFinite _
                  have hfc : Fintype.card (GOV K V Q ⧸ N) = 2 := by rw [← Nat.card_eq_fintype_card, hcardQ]
                  by_contra hne'
                  have h3 : ({1, QuotientGroup.mk (s := N) ⟨gL.toEquiv, hgGOV⟩,
                      QuotientGroup.mk (s := N) ⟨r₁L.toEquiv, hr1_GOV⟩} : Finset (GOV K V Q ⧸ N)).card ≤ 2 := by
                    rw [← hfc]; exact Finset.card_le_univ _
                  rw [Finset.card_insert_of_notMem (by simp [hg1.symm, hr1.symm]),
                    Finset.card_insert_of_notMem (by simp [hne']), Finset.card_singleton] at h3; omega
                have hmul : gL.toEquiv * r₁L.toEquiv ∈ SOV K V Q :=
                  (QuotientGroup.eq_one_iff (⟨gL.toEquiv, hgGOV⟩ * ⟨r₁L.toEquiv, hr1_GOV⟩ : GOV K V Q)).1 (by
                    change (QuotientGroup.mk' N) (⟨gL.toEquiv, hgGOV⟩ * ⟨r₁L.toEquiv, hr1_GOV⟩) = 1
                    rw [(QuotientGroup.mk' N).map_mul]
                    change QuotientGroup.mk (s := N) ⟨gL.toEquiv, hgGOV⟩ * QuotientGroup.mk (s := N) ⟨r₁L.toEquiv, hr1_GOV⟩ = 1
                    rw [heq, ← sq]; exact h2p)
                exact ⟨gL.toEquiv * r₁L.toEquiv, hmul, fun z hz => by
                  rw [Perm.mul_apply]; change gL (z - (QuadraticMap.polarBilin Q z v₁.1 / Q v₁.1) • v₁.1) = gL z
                  rw [hPC z hz v₁.1 v₁.2, zero_div, zero_smul, sub_zero]⟩
            obtain ⟨g1, hg1SOV, hg1_eq⟩ := hex_so
            by_cases hg1Om : g1 ∈ OmegaV K V Q
            · exact ⟨g1, hg1Om, hg1_eq⟩
            · obtain ⟨r12, hr12SOV, hr12_eq, hr12_om⟩ :=
                (htrans.2.2.2.2.2 hp2).2.2 v₁.1 v₂.1 (by rw [hQv1]; exact one_ne_zero) (by rw [hQv2]; exact hη0)
              have hr12_nOm : r12 ∉ OmegaV K V Q := by
                rw [hr12_om, hQv1, hQv2]; rintro ⟨t, ht⟩; apply hηnsq; refine ⟨t⁻¹, ?_⟩
                have ht0 : t ≠ 0 := fun h0 => by rw [h0, mul_zero] at ht; exact (div_ne_zero one_ne_zero hη0) ht
                field_simp [hη0, ht0] at ht ⊢; linear_combination -ht
              have hOm_idx2 := (htrans.2.2.2.2.2 hp2).2.1
              let N := (OmegaV K V Q).subgroupOf (SOV K V Q)
              haveI : N.Normal := Subgroup.normal_of_index_eq_two hOm_idx2
              have hcardQ : Nat.card (SOV K V Q ⧸ N) = 2 := by rw [← Subgroup.index_eq_card, hOm_idx2]
              have hg1' : QuotientGroup.mk (s := N) ⟨g1, hg1SOV⟩ ≠ 1 := fun h =>
                hg1Om ((QuotientGroup.eq_one_iff (⟨g1, hg1SOV⟩ : SOV K V Q)).1 h)
              have hr12' : QuotientGroup.mk (s := N) ⟨r12, hr12SOV⟩ ≠ 1 := fun h =>
                hr12_nOm ((QuotientGroup.eq_one_iff (⟨r12, hr12SOV⟩ : SOV K V Q)).1 h)
              have h2p : (QuotientGroup.mk (s := N) ⟨r12, hr12SOV⟩) ^ 2 = 1 := by rw [← hcardQ]; exact pow_card_eq_one'
              have heq : QuotientGroup.mk (s := N) ⟨g1, hg1SOV⟩ = QuotientGroup.mk (s := N) ⟨r12, hr12SOV⟩ := by
                let _ : Fintype (SOV K V Q ⧸ N) := Fintype.ofFinite _
                have hfc : Fintype.card (SOV K V Q ⧸ N) = 2 := by rw [← Nat.card_eq_fintype_card, hcardQ]
                by_contra hne'
                have h3 : ({1, QuotientGroup.mk (s := N) ⟨g1, hg1SOV⟩,
                    QuotientGroup.mk (s := N) ⟨r12, hr12SOV⟩} : Finset (SOV K V Q ⧸ N)).card ≤ 2 := by
                  rw [← hfc]; exact Finset.card_le_univ _
                rw [Finset.card_insert_of_notMem (by simp [hg1'.symm, hr12'.symm]),
                  Finset.card_insert_of_notMem (by simp [hne']), Finset.card_singleton] at h3; omega
              have hmul : g1 * r12 ∈ OmegaV K V Q :=
                (QuotientGroup.eq_one_iff (⟨g1, hg1SOV⟩ * ⟨r12, hr12SOV⟩ : SOV K V Q)).1 (by
                  change (QuotientGroup.mk' N) (⟨g1, hg1SOV⟩ * ⟨r12, hr12SOV⟩) = 1
                  rw [(QuotientGroup.mk' N).map_mul]
                  change QuotientGroup.mk (s := N) ⟨g1, hg1SOV⟩ * QuotientGroup.mk (s := N) ⟨r12, hr12SOV⟩ = 1
                  rw [heq, ← sq]; exact h2p)
              exact ⟨g1 * r12, hmul, fun z hz => by
                rw [Perm.mul_apply, hr12_eq z, hPC z hz v₂.1 v₂.2, zero_div, zero_smul, sub_zero,
                  hPC z hz v₁.1 v₁.2, zero_div, zero_smul, sub_zero]; exact hg1_eq z hz⟩
        obtain ⟨g, hgOm, hg_eq⟩ := hex_om
        have hgGL : g ∈ GammaL K V := GLV_le_GammaL K V (OmegaV_le_GLV K V Q hgOm)
        let τp := projHom K V ⟨g, hgGL⟩
        have hτpH : τp ∈ H := hOm ⟨g, hgOm, fun z hz => ⟨GammaL_apply_ne_zero ⟨g, hgGL⟩ hz, projPerm_mk ⟨g, hgGL⟩ z hz _⟩⟩
        have hmem_r : restrictPermSub Ω_sub hinv ⟨subspaceActHom K V h2 k ⟨τp, (hH_le.trans (PGammaO_le_PGammaL Q)) hτpH⟩,
            Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 hτpH)⟩ ∈ (GalLab f ℓ).map (Equiv.permCongrHom eΩ).toMonoidHom := by
          rw [hGmap]; exact ⟨_, rfl⟩
        obtain ⟨π, hπG, hπeq⟩ := hmem_r
        have hπ_img : ∀ z : Fin n, (eK' (π z)).1.1 = gammaMapSubspace ⟨g, hgGL⟩ (eK' z).1.1 := fun z => by
          have h1 := Equiv.congr_fun hπeq (eΩ z); have hperm : Equiv.permCongr eΩ π (eΩ z) = eΩ (π z) := by simp [Equiv.permCongr_apply]
          exact (congrArg (fun w : {W : SubspaceK K V k // W ∈ Ω_sub} => w.1.1) (hperm.symm.trans h1)).trans
            (subspaceActHom_apply h2 k ⟨g, hgGL⟩ (eΩ z).1)
        have hπu : π u₀ = x := eK'.injective (Subtype.ext (Subtype.ext (by
          rw [hπ_img u₀]
          apply Submodule.eq_of_le_of_finrank_eq _ (by rw [finrank_gammaMapSubspace, (eK' u₀).1.2, (eK' x).1.2])
          intro z hz; rw [mem_gammaMapSubspace] at hz
          have h2 : g (g⁻¹ z) = z := perm_apply_inv_self g z
          rw [← h2, hg_eq _ (Submodule.mem_sup_left hz), hgu ⟨g⁻¹ z, Submodule.mem_sup_left hz⟩]; exact hφU _ hz)))
        have hπw : π w₀ = y := eK'.injective (Subtype.ext (Subtype.ext (by
          rw [hπ_img w₀]
          apply Submodule.eq_of_le_of_finrank_eq _ (by rw [finrank_gammaMapSubspace, (eK' w₀).1.2, (eK' y).1.2])
          intro z hz; rw [mem_gammaMapSubspace] at hz
          have h2 : g (g⁻¹ z) = z := perm_apply_inv_self g z
          rw [← h2, hg_eq _ (Submodule.mem_sup_right hz), hgu ⟨g⁻¹ z, Submodule.mem_sup_right hz⟩]; exact hφW _ hz)))
        exact ⟨ω₀.trans π.toEmbedding, (tupleOrbFastP_block_closed hO hg 2 O₂ hO₂_mem ω₀ hω₀_in _).2 ⟨π, hπG, rfl⟩,
          Or.inl ⟨hπu, hπw⟩⟩
    let res := polarGrassDescent (n := n) (pairOrbGraph n O₂).adj
    have hmain : ∃ φ : Fin res.1 ≃ {P : ℙ K V // ctx.isSing P.rep},
        4 ≤ res.1 ∧ res.1 ≤ n ∧
        (∀ (s : Fin res.1) (u : Fin n), u ∈ res.2.2 s ↔ (φ s).1.rep ∈ (eK' u).1.1) ∧
        isIncInjectiveB res.2.2 = true :=
      polarGrassDescent_complete_ctx ctx hk2 (by rw [Module.finrank_fin_fun]; omega)
        (by rw [Module.finrank_fin_fun]; omega) eK' (pairOrbGraph n O₂).adj hadj_iff
    obtain ⟨φ, hM4, hMn, hB_iff, hinc⟩ := hmain
    have hMn' : res.1 ≤ n := hMn
    have hM6n : res.1 ≤ 6 * f.natDegree := by omega
    have hB_fam : IsSubsetFamily (GalLab f ℓ) res.2.2 := by
      have hadj_inv : ∀ π ∈ GalLab f ℓ, ∀ x y : Fin n, (pairOrbGraph n O₂).adj (π x) (π y) = (pairOrbGraph n O₂).adj x y := fun π hπ x y => by
        apply Bool.eq_iff_iff.2; simp only [pairOrbGraph, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
        constructor
        · rintro ⟨hne', ω, hωO, hcase⟩
          refine ⟨fun h => hne' (by rw [h]), ω.trans π⁻¹.toEmbedding,
            (tupleOrbFastP_block_closed hO hg 2 O₂ hO₂_mem ω hωO _).2 ⟨π⁻¹, (GalLab f ℓ).inv_mem hπ, rfl⟩, ?_⟩
          rcases hcase with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · exact Or.inl ⟨by change π⁻¹ (ω 0) = x; rw [h0]; exact perm_inv_apply_self π x, by change π⁻¹ (ω 1) = y; rw [h1]; exact perm_inv_apply_self π y⟩
          · exact Or.inr ⟨by change π⁻¹ (ω 0) = y; rw [h0]; exact perm_inv_apply_self π y, by change π⁻¹ (ω 1) = x; rw [h1]; exact perm_inv_apply_self π x⟩
        · rintro ⟨hne', ω, hωO, hcase⟩
          refine ⟨fun h => hne' (π.injective h), ω.trans π.toEmbedding,
            (tupleOrbFastP_block_closed hO hg 2 O₂ hO₂_mem ω hωO _).2 ⟨π, hπ, rfl⟩, ?_⟩
          rcases hcase with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · exact Or.inl ⟨by change π (ω 0) = π x; rw [h0], by change π (ω 1) = π y; rw [h1]⟩
          · exact Or.inr ⟨by change π (ω 0) = π y; rw [h0], by change π (ω 1) = π x; rw [h1]⟩
      have hsym : ∀ x y : Fin n, (pairOrbGraph n O₂).adj x y = (pairOrbGraph n O₂).adj y x :=
        fun x y => by simp [pairOrbGraph, Bool.or_comm, bne_comm]
      have hirr : ∀ x : Fin n, (pairOrbGraph n O₂).adj x x = false := fun x => by simp [pairOrbGraph]
      exact (polarGrassDescent_sound (adj := (pairOrbGraph n O₂).adj) hsym hirr hadj_inv).2.2.2.1
    have hinvS : ∀ π ∈ H, ∀ P, P ∈ SingPtsO Q ↔ π P ∈ SingPtsO Q := fun π hπ P => by
      obtain ⟨g, ⟨_, τ, c, hc0, _, hgQ⟩, hproj⟩ := hH_le hπ
      obtain ⟨hne', hmk⟩ := hproj P.rep P.rep_ne_zero
      have h2' : Projectivization.mk K (π P).rep (π P).rep_ne_zero = Projectivization.mk K (g P.rep) hne' := by
        rw [Projectivization.mk_rep]; conv_lhs => rw [← Projectivization.mk_rep P]; exact hmk
      obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 h2'
      have hQ_eq : Q (π P).rep = (t : K) * (t : K) * (c * τ (Q P.rep)) := by
        rw [← ht, Units.smul_def, QuadraticMap.map_smul, smul_eq_mul, hgQ]
      simp only [SingPtsO, Set.mem_setOf_eq]
      constructor
      · intro h0
        rw [hQ_eq, h0, map_zero, mul_zero, mul_zero]
      · intro h0
        have h1 : (t : K) * (t : K) * (c * τ (Q P.rep)) = 0 := by
          rw [← hQ_eq]; exact h0
        have h2 : c * τ (Q P.rep) = 0 :=
          (mul_eq_zero.1 h1).resolve_left (mul_ne_zero t.ne_zero t.ne_zero)
        have h3 : τ (Q P.rep) = 0 := (mul_eq_zero.1 h2).resolve_left hc0
        exact τ.injective (h3.trans (map_zero τ).symm)
    have hconj : (subsetFamilyHom ℓ hB_fam).range.map (Equiv.permCongrHom φ).toMonoidHom =
        (restrictPermSub (H := H) (SingPtsO Q) hinvS).range := by
      have hact_eq : ∀ (π : Perm (Fin n)) (hπG : π ∈ GalLab f ℓ) (τp : Perm (ℙ K V)) (hτpH : τp ∈ H),
          Equiv.permCongr eΩ π = restrictPermSub Ω_sub hinv ⟨subspaceActHom K V h2 k ⟨τp, (hH_le.trans (PGammaO_le_PGammaL Q)) hτpH⟩,
            Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 hτpH)⟩ →
          Equiv.permCongr φ (permOnSubsetFamily res.2.2 π) = restrictPermSub (SingPtsO Q) hinvS ⟨τp, hτpH⟩ := by
        intro π hπG τp hτpH hτpeq
        obtain ⟨g, ⟨hgGL, τ, _, _, hsmul, _⟩, hproj⟩ := hH_le hτpH
        have hadd : ∀ x y, g (x + y) = g x + g y := by obtain ⟨_, ha, _⟩ := hgGL; exact ha
        have hτp_eq : τp = projHom K V ⟨g, hgGL⟩ := by
          ext P; induction P using Projectivization.ind with
          | h v hv => obtain ⟨hne', hmk⟩ := hproj v hv; change τp _ = projPerm ⟨g, hgGL⟩ _; rw [show τp (Projectivization.mk K v hv) = Projectivization.mk K (g v) hne' from hmk]; exact (projPerm_mk ⟨g, hgGL⟩ v hv hne').symm
        ext P; let s := φ.symm P
        change (φ (permOnSubsetFamily res.2.2 π s)).1 = τp P.1
        have hPt : ∀ Q₁ Q₂ : {P : ℙ K V // Q P.rep = 0},
            (∀ u : Fin n, Q₁.1.rep ∈ (eK' u).1.1 ↔ Q₂.1.rep ∈ (eK' u).1.1) → Q₁.1 = Q₂.1 := fun Q₁ Q₂ hQ' => by
          by_contra hneQ
          have hnot_in : Q₁.1.rep ∉ K ∙ Q₂.1.rep := fun hm => by
            obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hm
            have hc0 : c ≠ 0 := fun h0 => Q₁.1.rep_ne_zero (by rw [← hc, h0, zero_smul])
            exact hneQ ((Projectivization.mk_rep Q₁.1).symm.trans (((Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨Units.mk0 c hc0, hc⟩).trans (Projectivization.mk_rep Q₂.1)))
          obtain ⟨U, hUs, hPU, hQnU⟩ := exists_ts_sup_notMem (k := k) ctx (by rw [Module.finrank_fin_fun]; omega) (k - 1) (K ∙ Q₂.1.rep)
            (fun v hv => by obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv; change Q (c • Q₂.1.rep) = 0; rw [QuadraticMap.map_smul, Q₂.2, smul_zero])
            (fun a ha b hb => by
              obtain ⟨ca, rfl⟩ := Submodule.mem_span_singleton.1 ha; obtain ⟨cb, rfl⟩ := Submodule.mem_span_singleton.1 hb
              change QuadraticMap.polarBilin Q (ca • Q₂.1.rep) (cb • Q₂.1.rep) = 0
              simp [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, Q₂.2])
            (by rw [finrank_span_singleton Q₂.1.rep_ne_zero]; omega) Q₁.1.rep hnot_in
          exact hQnU (by simpa [eK'.apply_symm_apply] using (hQ' (eK'.symm ⟨U, hUs⟩)).2 (by simpa using hPU (Submodule.mem_span_singleton_self _)))
        apply hPt (φ (permOnSubsetFamily res.2.2 π s)) ⟨τp P.1, (hinvS τp hτpH P.1).1 P.2⟩
        intro u
        rw [← hB_iff (permOnSubsetFamily res.2.2 π s) u]
        have hspec := permOnSubsetFamily_apply hB_fam hπG s
        have h1 : u ∈ (res.2.2 (permOnSubsetFamily res.2.2 π s)).toFinset ↔ u ∈ (res.2.2 s).toFinset.map π.toEmbedding := by rw [← hspec]
        simp only [List.mem_toFinset, Finset.mem_map, Equiv.coe_toEmbedding] at h1
        rw [h1]
        have hmap_sub : ∀ z : Fin n, (eK' (π z)).1.1 = gammaMapSubspace ⟨g, hgGL⟩ (eK' z).1.1 := fun z => by
          have ha := Equiv.congr_fun hτpeq (eΩ z); have hb : Equiv.permCongr eΩ π (eΩ z) = eΩ (π z) := by simp [Equiv.permCongr_apply]
          exact (congrArg (fun w : {W : SubspaceK K V k // W ∈ Ω_sub} => w.1.1) (hb.symm.trans ha)).trans
            (subspaceActHom_apply_of_eq h2 k hτp_eq (eΩ z).1)
        have hτP : ∃ c : Kˣ, (τp P.1).rep = (c : K) • g P.1.rep := by
          obtain ⟨hne', hmk⟩ := hproj P.1.rep P.1.rep_ne_zero
          have h2' : Projectivization.mk K (τp P.1).rep (τp P.1).rep_ne_zero = Projectivization.mk K (g P.1.rep) hne' := by
            rw [Projectivization.mk_rep]; conv_lhs => rw [← Projectivization.mk_rep P.1]; exact hmk
          obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 h2'; exact ⟨c, hc.symm⟩
        obtain ⟨c, hc⟩ := hτP
        constructor
        · rintro ⟨z, hz, rfl⟩
          rw [hmap_sub z, mem_gammaMapSubspace, hc]
          have hgv : g⁻¹ ((c : K) • g P.1.rep) = (τ.symm c) • P.1.rep := by
            apply g.injective; rw [perm_apply_inv_self g, hsmul, RingEquiv.apply_symm_apply]
          rw [hgv]; exact (eK' z).1.1.smul_mem _ (by simpa [s] using (hB_iff s z).1 hz)
        · intro hmemU
          refine ⟨π⁻¹ u, (hB_iff s (π⁻¹ u)).2 ?_, perm_apply_inv_self π u⟩
          have h1' : (eK' u).1.1 = gammaMapSubspace ⟨g, hgGL⟩ (eK' (π⁻¹ u)).1.1 := by
            have := hmap_sub (π⁻¹ u); rwa [perm_apply_inv_self π] at this
          rw [h1', mem_gammaMapSubspace, hc] at hmemU
          have hgv : g⁻¹ ((c : K) • g P.1.rep) = (τ.symm c) • P.1.rep := by
            apply g.injective; rw [perm_apply_inv_self g, hsmul, RingEquiv.apply_symm_apply]
          rw [hgv] at hmemU
          have hc' : τ.symm (c : K) ≠ 0 := fun h0 => c.ne_zero (by have := congrArg τ h0; rwa [RingEquiv.apply_symm_apply, map_zero] at this)
          have := (eK' (π⁻¹ u)).1.1.smul_mem (τ.symm (c : K))⁻¹ hmemU
          rw [smul_smul, inv_mul_cancel₀ hc', one_smul] at this
          simpa [s] using this
      ext τs; simp only [Subgroup.mem_map, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe]
      constructor
      · rintro ⟨_, ⟨⟨π, hπG⟩, rfl⟩, rfl⟩
        have hmem : Equiv.permCongr eΩ π ∈ (restrictPermSub Ω_sub hinv).range := hGmap ▸ Subgroup.mem_map_of_mem _ hπG
        obtain ⟨⟨_, ⟨⟨τp, _⟩, hτpH, rfl⟩⟩, hτpeq⟩ := hmem
        exact ⟨⟨τp, hτpH⟩, (hact_eq π hπG τp hτpH hτpeq.symm).symm⟩
      · rintro ⟨⟨τp, hτpH⟩, rfl⟩
        have hmem : restrictPermSub Ω_sub hinv ⟨subspaceActHom K V h2 k ⟨τp, (hH_le.trans (PGammaO_le_PGammaL Q)) hτpH⟩,
            Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 hτpH)⟩ ∈ (GalLab f ℓ).map (Equiv.permCongrHom eΩ).toMonoidHom := by
          rw [hGmap]; exact ⟨_, rfl⟩
        obtain ⟨π, hπG, hπeq⟩ := hmem
        exact ⟨permOnSubsetFamily res.2.2 π, ⟨⟨π, hπG⟩, rfl⟩, hact_eq π hπG τp hτpH hπeq⟩
    obtain ⟨mdl, hmdl, hk', hp', he', hd'⟩ :=
      trySingCandP_of_sing_match_orth hPrimLit hO hg he (by omega) Q hQ hOm hH_le hinvS hB_fam hM4 hM6n hinc φ hconj
    exact ⟨mdl, g4RecogCandsP_mem_of_tsCand hO hg hbig hO₂_mem hO₂_ne hmdl, hk', hp', he', hd'⟩

end G4ActionCompleteTSMain

end GaloisGroups.E2E.Primitive
