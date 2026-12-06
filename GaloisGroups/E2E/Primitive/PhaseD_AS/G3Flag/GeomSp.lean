import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.Geom

/-!
# Family `G3` Orbital `E₁` Geometry & Symplectic Exclusion (`PhaseD_AS.G3Flag.GeomE1`)

Proves the geometric engine behind `FlagK_Reduce` and symplectic exclusion for Family `G3`
(`PSL_d(q) ≤ G ≤ PΓL_d(q).⟨γ⟩`, `G ≰ PΓL_d(q)`, `d ≥ 3`, `1 ≤ k < d / 2`, flags & antiflags):

1. `sl_trans_dotInc` and `not_trans_dotInc_of_le_PGammaSp`: `SL_d(K)` is transitive on incident
   point–hyperplane pairs `dotInc`, whereas no subgroup of `PΓSp(V, B)` can be.
2. `flagE1Rel`: the canonical symmetric `G`-orbital on `FlagGeom K d k isAnti`, transitive under
   any `G` with `FlagPSL ≤ G ≤ FlagPGammaLGamma`, `G ≰ FlagPGammaL`.
3. `flagE1_nbr_split`: for every `v = (U, W)`, `N_{E₁}(v) = C_U(v) ⊔ C_W(v)` splits into two
   nonempty, disjoint connected components (each of diameter `≤ 2`) with no cross-edges.
4. `flagE1_fiber_conn` and `flagE1_cross_adj_iff`: every `U`-fiber (and `W`-fiber) is connected
   under `E₁`, and two distinct `U`-fibers have a cross-`E₁` edge iff `finrank (U₁ ⊓ U₂) = k - 1`
   (including `q = 2` and antiflags).
5. `flagK_inter_card_iff` and `flag_inc_unique`: `|B_PG P ∩ B_PGstar Q|` takes exactly two values
   across `Q`, with `dotInc P Q` always the strict minority (`[d - 1]_q < q^(d - 1)`), and
   distinct flags/antiflags have distinct `PG ⊔ PG^*` incidence signatures.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization Matrix

noncomputable section SpExclusion

/-- `SL_d(K)` (`d ≥ 3`) acts transitively on incident point-hyperplane pairs `(P, Q)` (`dotInc P Q`). -/
theorem sl_trans_dotInc {K : Type*} [Field K] {d : ℕ} (hd : 3 ≤ d)
    {P₁ Q₁ P₂ Q₂ : ℙ K (Fin d → K)} (h1 : dotInc P₁ Q₁) (h2 : dotInc P₂ Q₂) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ g : GammaL K (Fin d → K), (g : Perm (Fin d → K)) ∈ SLV K (Fin d → K) ∧
      projHom K (Fin d → K) g P₁ = P₂ ∧
      projHom K (Fin d → K) (dualGammaL g) Q₁ = Q₂ := by
  let _ : NeZero d := ⟨by omega⟩
  have hbase : ∀ (P Q : ℙ K (Fin d → K)), dotInc P Q →
      ∃ L : (Fin d → K) ≃ₗ[K] (Fin d → K),
        LinearEquiv.det L = 1 ∧
        projHom K (Fin d → K) ⟨linearToPerm K _ L, GLV_le_GammaL K _ ⟨L, rfl⟩⟩
          (Projectivization.mk K (Pi.single ⟨0, by omega⟩ 1) (by
            intro h; exact one_ne_zero (α := K) (by simpa using congrFun h ⟨0, by omega⟩))) = P ∧
        projHom K (Fin d → K) (dualGammaL ⟨linearToPerm K _ L, GLV_le_GammaL K _ ⟨L, rfl⟩⟩)
          (Projectivization.mk K (Pi.single ⟨1, by omega⟩ 1) (by
            intro h; exact one_ne_zero (α := K) (by simpa using congrFun h ⟨1, by omega⟩))) = Q := by
    intro P Q hPQ
    let W : Submodule K (Fin d → K) := dotPerp (K ∙ Q.rep)
    have hP_mem : P.rep ∈ W := fun w hw => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
      rw [map_smul, smul_eq_mul, hPQ, mul_zero]
    have hW_dim : Module.finrank K W = d - 1 := by
      rw [finrank_dotPerp, finrank_span_singleton Q.rep_ne_zero]
    have hW_ne_top : W ≠ ⊤ := fun htop => by
      rw [htop, finrank_top, Module.finrank_fin_fun] at hW_dim; omega
    obtain ⟨z, hzW⟩ : ∃ z : Fin d → K, z ∉ W := by
      by_contra h; push Not at h; exact hW_ne_top (Submodule.eq_top_iff'.2 h)
    have hQZ_ne : dotBilin K d z Q.rep ≠ 0 := fun h0 => hzW fun w hw => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
      rw [map_smul, smul_eq_mul, h0, mul_zero]
    let z' := (dotBilin K d z Q.rep)⁻¹ • z
    have hQz' : dotBilin K d z' Q.rep = 1 := by
      dsimp only [z']; rw [LinearMap.BilinForm.smul_left, inv_mul_cancel₀ hQZ_ne]
    let Psub : Submodule K W := K ∙ (⟨P.rep, hP_mem⟩ : W)
    obtain ⟨U, hU⟩ := Submodule.exists_isCompl Psub
    have hU_dim : Module.finrank K U = d - 2 := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq Psub U
      rw [hU.sup_eq_top, hU.inf_eq_bot, finrank_top, finrank_bot, add_zero, hW_dim,
        finrank_span_singleton (fun h => P.rep_ne_zero (congrArg Subtype.val h))] at h1
      omega
    let _ : Module.Free K U := Module.Free.of_divisionRing K U
    let eU : (Fin (d - 2) → K) ≃ₗ[K] U :=
      LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hU_dim])
    let bU : Module.Basis (Fin (d - 2)) K U := (Pi.basisFun K (Fin (d - 2))).map eU
    let fvec : Fin d → Fin d → K := fun i =>
      if h0 : i.1 = 0 then P.rep
      else if h1 : i.1 = 1 then z'
      else (bU ⟨i.1 - 2, by omega⟩).1.1
    have hf_span : Submodule.span K (Set.range fvec) = ⊤ := by
      rw [eq_top_iff]; intro v _
      let c1 : K := dotBilin K d v Q.rep
      have hsubW : v - c1 • z' ∈ W := fun w hw => by
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
        rw [map_sub, LinearMap.sub_apply, LinearMap.BilinForm.smul_left,
          LinearMap.BilinForm.smul_right, LinearMap.BilinForm.smul_right, hQz', mul_one]
        dsimp only [c1]; ring
      have hdec := Submodule.projection_add_projection_eq_self hU ⟨v - c1 • z', hsubW⟩
      obtain ⟨c0, hc0⟩ := Submodule.mem_span_singleton.1 (Psub.projectionOnto U hU ⟨v - c1 • z', hsubW⟩).2
      set u : U := U.projectionOnto Psub hU.symm ⟨v - c1 • z', hsubW⟩
      have hv_eq : v = c1 • z' + c0 • P.rep + u.1.1 := by
        have h1 : (Psub.projectionOnto U hU ⟨v - c1 • z', hsubW⟩).1.1 + u.1.1 = v - c1 • z' :=
          congrArg Subtype.val hdec
        have h2 : c0 • P.rep = (Psub.projectionOnto U hU ⟨v - c1 • z', hsubW⟩).1.1 :=
          congrArg Subtype.val hc0
        rw [← h2] at h1
        calc v = c1 • z' + (v - c1 • z') := by abel
          _ = c1 • z' + (c0 • P.rep + u.1.1) := by rw [← h1]
          _ = c1 • z' + c0 • P.rep + u.1.1 := by abel
      have hv0 : fvec ⟨0, by omega⟩ = P.rep := by simp [fvec]
      have hv1 : fvec ⟨1, by omega⟩ = z' := by
        dsimp only [fvec]; rw [dite_eq_right (by omega), dite_eq_left rfl]
      have hu_mem : u.1.1 ∈ Submodule.span K (Set.range fvec) := by
        have hu' : u.1.1 = ∑ j : Fin (d - 2), bU.repr u j • (bU j).1.1 := by
          conv_lhs => rw [show u.1.1 = (W.subtype.comp U.subtype) u from rfl, ← bU.sum_repr u]
          simp only [map_sum, map_smul]; rfl
        rw [hu']
        refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        refine ⟨⟨j.1 + 2, by clear *- hd j; omega⟩, ?_⟩
        dsimp only [fvec]
        rw [dite_eq_right (by clear *- hd j; omega), dite_eq_right (by clear *- hd j; omega)]
        have hj' : (⟨j.1 + 2 - 2, by clear *- hd j; omega⟩ : Fin (d - 2)) = j :=
          Fin.ext (by dsimp only; clear *- hd j; omega)
        rw [hj']
      rw [hv_eq, ← hv1, ← hv0]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))) hu_mem
    obtain ⟨B, hB⟩ : ∃ B : Module.Basis (Fin d) K (Fin d → K), ∀ i, B i = fvec i :=
      ⟨basisOfTopLeSpanOfCardEqFinrank fvec (by rw [hf_span]) (by rw [Fintype.card_fin, Module.finrank_fin_fun]),
        fun i => by simp⟩
    obtain ⟨L0, hL0⟩ : ∃ L0 : (Fin d → K) ≃ₗ[K] (Fin d → K), ∀ i : Fin d, L0 (Pi.single i (1 : K)) = fvec i :=
      ⟨(Pi.basisFun K (Fin d)).equiv B (Equiv.refl _), fun i => by
        rw [← Pi.basisFun_apply K (Fin d) i, Module.Basis.equiv_apply, Equiv.refl_apply, hB]⟩
    let L : (Fin d → K) ≃ₗ[K] (Fin d → K) := L0 * diag0Lin ⟨0, by omega⟩ (LinearEquiv.det L0)⁻¹
    have hLdet : LinearEquiv.det L = 1 := by rw [map_mul, det_diag0Lin, mul_inv_cancel]
    have hL_e0 : L (Pi.single (⟨0, by omega⟩ : Fin d) 1) = (((LinearEquiv.det L0)⁻¹ : Kˣ) : K) • P.rep := by
      change L0 (diag0Lin ⟨0, by omega⟩ (LinearEquiv.det L0)⁻¹ (Pi.single (⟨0, by omega⟩ : Fin d) 1)) = _
      have hd0 : diag0Lin ⟨0, by omega⟩ (LinearEquiv.det L0)⁻¹ (Pi.single (⟨0, by omega⟩ : Fin d) (1 : K)) =
          (((LinearEquiv.det L0)⁻¹ : Kˣ) : K) • Pi.single (⟨0, by omega⟩ : Fin d) (1 : K) := by
        ext j
        by_cases hj : j = ⟨0, by omega⟩
        · subst hj; simp [diag0Lin]
        · have hj0 : j ≠ 0 := fun h => hj (h.trans (Fin.ext rfl))
          simp [diag0Lin, Pi.single_eq_of_ne hj0]
      rw [hd0, LinearEquiv.map_smul, hL0]; simp [fvec]
    have hDL_e1 : dualLin L (Pi.single (⟨1, by omega⟩ : Fin d) 1) = Q.rep := by
      apply sub_eq_zero.1; apply (dotBilin_nondegenerate K d).2; intro v
      rw [map_sub, sub_eq_zero]
      obtain ⟨u, rfl⟩ := L.surjective v
      rw [dotBilin_dualLin]
      have hu : u = ∑ i : Fin d, u i • Pi.single i (1 : K) := by ext j; simp [Finset.sum_apply, Pi.single_apply]
      have hdot_e1 : dotBilin K d u (Pi.single (⟨1, by omega⟩ : Fin d) (1 : K)) = u ⟨1, by omega⟩ := by
        simp only [dotBilin_apply]
        rw [Finset.sum_eq_single ⟨1, by omega⟩]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hdot_e1]
      conv_rhs => rw [hu, map_sum, map_sum, LinearMap.sum_apply]
      rw [Finset.sum_eq_single ⟨1, by omega⟩]
      · rw [map_smul, LinearMap.BilinForm.smul_left]
        have hLe1 : L (Pi.single (⟨1, by omega⟩ : Fin d) (1 : K)) = z' := by
          change L0 (diag0Lin ⟨0, by omega⟩ (LinearEquiv.det L0)⁻¹ (Pi.single (⟨1, by omega⟩ : Fin d) 1)) = z'
          have hd1 : diag0Lin ⟨0, by omega⟩ (LinearEquiv.det L0)⁻¹ (Pi.single (⟨1, by omega⟩ : Fin d) (1 : K)) =
              Pi.single (⟨1, by omega⟩ : Fin d) (1 : K) := by
            ext j; by_cases hj : j = 0
            · subst hj; simp [diag0Lin]
            · simp [diag0Lin, hj]
          rw [hd1, hL0]; simp [fvec]
        rw [hLe1, hQz', mul_one]
      · intro i _ hi
        rw [map_smul, LinearMap.BilinForm.smul_left]
        have hLi_W : L (Pi.single i (1 : K)) ∈ W := by
          by_cases hi0 : i = ⟨0, by omega⟩
          · subst hi0; rw [hL_e0]; exact W.smul_mem _ hP_mem
          · change L0 (diag0Lin ⟨0, by omega⟩ (LinearEquiv.det L0)⁻¹ (Pi.single i 1)) ∈ W
            have h0i : (0 : Fin d) ≠ i := fun h => hi0 (h.symm.trans (Fin.ext rfl))
            have hdi : diag0Lin ⟨0, by omega⟩ (LinearEquiv.det L0)⁻¹ (Pi.single i (1 : K)) =
                Pi.single i (1 : K) := by
              ext j; by_cases hj : j = 0
              · subst hj; simp [diag0Lin, Pi.single_eq_of_ne h0i]
              · simp [diag0Lin, hj]
            rw [hdi, hL0]
            have h0 : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
            have h1 : i.1 ≠ 1 := fun h => hi (Fin.ext h)
            simp only [fvec, h0, h1, ↓reduceDIte]
            exact (bU _).1.2
        rw [hLi_W Q.rep (Submodule.mem_span_singleton_self _), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hca1 : coordAut d (1 : RingAut K) = 1 := Equiv.ext fun x => funext fun i => by simp [coordAut]
    have he0_ne : (Pi.single (⟨0, by omega⟩ : Fin d) (1 : K) : Fin d → K) ≠ 0 := fun h =>
      one_ne_zero (α := K) (by simpa using congrFun h ⟨0, by omega⟩)
    have he1_ne : (Pi.single (⟨1, by omega⟩ : Fin d) (1 : K) : Fin d → K) ≠ 0 := fun h =>
      one_ne_zero (α := K) (by simpa using congrFun h ⟨1, by omega⟩)
    refine ⟨L, hLdet, ?_, ?_⟩
    · let gL : GammaL K (Fin d → K) := ⟨linearToPerm K _ L, GLV_le_GammaL K _ ⟨L, rfl⟩⟩
      have hpm : projHom K (Fin d → K) gL (Projectivization.mk K (Pi.single (⟨0, by omega⟩ : Fin d) 1) he0_ne) =
          Projectivization.mk K ((gL : Perm (Fin d → K)) (Pi.single (⟨0, by omega⟩ : Fin d) 1))
            (GammaL_apply_ne_zero gL he0_ne) := projPerm_mk gL _ he0_ne (GammaL_apply_ne_zero gL he0_ne)
      rw [hpm, ← Projectivization.mk_rep P, Projectivization.mk_eq_mk_iff]
      exact ⟨(LinearEquiv.det L0)⁻¹, by rw [Units.smul_def]; exact hL_e0.symm⟩
    · let gL : GammaL K (Fin d → K) := ⟨linearToPerm K _ L, GLV_le_GammaL K _ ⟨L, rfl⟩⟩
      have hdual_eq : (dualGammaL gL : Perm (Fin d → K)) = linearToPerm K _ (dualLin L) := by
        have hσ : gammaSigma K (Fin d → K) gL = 1 := by
          rw [← MonoidHom.mem_ker, ker_gammaSigma]; exact ⟨L, rfl⟩
        have hLP : gammaLinPart gL = L := by
          apply linearToPerm_injective K _
          have hsp := gammaLinPart_spec gL
          rw [hσ, hca1, one_mul] at hsp; exact hsp.symm
        change coordAut d (gammaSigma K (Fin d → K) gL) * linearToPerm K _ (dualLin (gammaLinPart gL)) = _
        rw [hσ, hLP, hca1, one_mul]
      have hpm : projHom K (Fin d → K) (dualGammaL gL) (Projectivization.mk K (Pi.single (⟨1, by omega⟩ : Fin d) 1) he1_ne) =
          Projectivization.mk K ((dualGammaL gL : Perm (Fin d → K)) (Pi.single (⟨1, by omega⟩ : Fin d) 1))
            (GammaL_apply_ne_zero (dualGammaL gL) he1_ne) :=
        projPerm_mk (dualGammaL gL) _ he1_ne (GammaL_apply_ne_zero (dualGammaL gL) he1_ne)
      rw [hpm]
      refine Eq.trans ?_ (Projectivization.mk_rep Q)
      rw [Projectivization.mk_eq_mk_iff]
      refine ⟨1, ?_⟩; simp only [one_smul, hdual_eq]; exact hDL_e1.symm
  obtain ⟨L₁, hdet₁, hP1, hQ1⟩ := hbase P₁ Q₁ h1
  obtain ⟨L₂, hdet₂, hP2, hQ2⟩ := hbase P₂ Q₂ h2
  let g₁ : GammaL K (Fin d → K) := ⟨linearToPerm K _ L₁, GLV_le_GammaL K _ ⟨L₁, rfl⟩⟩
  let g₂ : GammaL K (Fin d → K) := ⟨linearToPerm K _ L₂, GLV_le_GammaL K _ ⟨L₂, rfl⟩⟩
  have hca1 : coordAut d (1 : RingAut K) = 1 := Equiv.ext fun x => funext fun i => by simp [coordAut]
  refine ⟨g₂ * g₁⁻¹, ⟨L₂ * L₁⁻¹, by rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hdet₁, hdet₂]; simp,
    by change linearToPerm K _ (L₂ * L₁⁻¹) = (g₂ : Perm (Fin d → K)) * (g₁ : Perm (Fin d → K))⁻¹
       rw [map_mul, map_inv]⟩, ?_, ?_⟩
  · have hP1' : projHom K (Fin d → K) g₁ (Projectivization.mk K (Pi.single (⟨0, by omega⟩ : Fin d) 1) _) = P₁ := hP1
    have hP2' : projHom K (Fin d → K) g₂ (Projectivization.mk K (Pi.single (⟨0, by omega⟩ : Fin d) 1) _) = P₂ := hP2
    rw [map_mul, map_inv, ← hP1', Perm.mul_apply]
    change (projHom K (Fin d → K) g₂) ((projHom K (Fin d → K) g₁).symm ((projHom K (Fin d → K) g₁) _)) = P₂
    rw [Equiv.symm_apply_apply, hP2']
  · have hdu : dualGammaL (g₂ * g₁⁻¹) = dualGammaL g₂ * (dualGammaL g₁)⁻¹ := by
      apply Subtype.ext; apply Equiv.ext; intro v
      have hlin_dual : ∀ (L : (Fin d → K) ≃ₗ[K] (Fin d → K)) (g : GammaL K (Fin d → K)),
          (g : Perm (Fin d → K)) = linearToPerm K _ L →
            (dualGammaL g : Perm (Fin d → K)) = linearToPerm K _ (dualLin L) := by
        intro L g hg
        have hσ : gammaSigma K _ g = 1 := by rw [← MonoidHom.mem_ker, ker_gammaSigma]; exact ⟨L, hg.symm⟩
        have hLP : gammaLinPart g = L := linearToPerm_injective K _ (by
          have hsp := gammaLinPart_spec g; rw [hσ, hca1, one_mul] at hsp; exact hsp.symm.trans hg)
        change coordAut d (gammaSigma K _ g) * linearToPerm K _ (dualLin (gammaLinPart g)) = _
        rw [hσ, hLP, hca1, one_mul]
      have h12 : ((g₂ * g₁⁻¹ : GammaL K (Fin d → K)) : Perm (Fin d → K)) = linearToPerm K _ (L₂ * L₁⁻¹) := by
        change (g₂ : Perm (Fin d → K)) * (g₁ : Perm (Fin d → K))⁻¹ = _; rw [map_mul, map_inv]
      have hcomp : dualLin (L₂ * L₁⁻¹) = dualLin L₂ * (dualLin L₁)⁻¹ := by
        apply LinearEquiv.ext; intro y; apply sub_eq_zero.1; apply (dotBilin_nondegenerate K d).2; intro x
        rw [map_sub, sub_eq_zero]
        obtain ⟨u, rfl⟩ := (L₂ * L₁⁻¹).surjective x
        rw [dotBilin_dualLin]; symm
        change dotBilin K d (L₂ (L₁⁻¹ u)) (dualLin L₂ ((dualLin L₁).symm y)) = _
        rw [dotBilin_dualLin]
        simpa using (dotBilin_dualLin L₁ (L₁⁻¹ u) ((dualLin L₁).symm y)).symm
      change (dualGammaL (g₂ * g₁⁻¹) : Perm (Fin d → K)) v =
        ((dualGammaL g₂ : Perm (Fin d → K)) * (dualGammaL g₁ : Perm (Fin d → K))⁻¹) v
      rw [hlin_dual _ _ h12, hlin_dual _ _ rfl, hlin_dual _ _ rfl, hcomp, map_mul, map_inv]
    have hQ1' : projHom K (Fin d → K) (dualGammaL g₁) (Projectivization.mk K (Pi.single (⟨1, by omega⟩ : Fin d) 1) _) = Q₁ := hQ1
    have hQ2' : projHom K (Fin d → K) (dualGammaL g₂) (Projectivization.mk K (Pi.single (⟨1, by omega⟩ : Fin d) 1) _) = Q₂ := hQ2
    rw [hdu, map_mul, map_inv, ← hQ1', Perm.mul_apply]
    change (projHom K (Fin d → K) (dualGammaL g₂)) ((projHom K (Fin d → K) (dualGammaL g₁)).symm ((projHom K (Fin d → K) (dualGammaL g₁)) _)) = Q₂
    rw [Equiv.symm_apply_apply, hQ2']

/-- Any subgroup `H ≤ PΓSp(V, B)` (`d ≥ 3`, `B` alternating nondegenerate) leaves invariant the
proper subset `{(P, [A_B P])}` of `dotInc`, and therefore cannot act transitively on `dotInc`. -/
theorem not_trans_dotInc_of_le_PGammaSp {K : Type*} [Field K] {d : ℕ} (hd : 3 ≤ d)
    (B : LinearMap.BilinForm K (Fin d → K)) (hAlt : B.IsAlt) (hNd : B.Nondegenerate)
    (H : Subgroup (Perm (ℙ K (Fin d → K)))) (hH : H ≤ PGammaSp K (Fin d → K) B) :
    haveI : NeZero d := ⟨by omega⟩
    ¬ (∀ P₁ Q₁ P₂ Q₂ : ℙ K (Fin d → K), dotInc P₁ Q₁ → dotInc P₂ Q₂ →
        ∃ g : GammaL K (Fin d → K), projHom K (Fin d → K) g ∈ H ∧
          projHom K (Fin d → K) g P₁ = P₂ ∧
          projHom K (Fin d → K) (dualGammaL g) Q₁ = Q₂) := by
  let _ : NeZero d := ⟨by omega⟩
  intro htrans
  let toDualB : (Fin d → K) →ₗ[K] Module.Dual K (Fin d → K) :=
    { toFun := fun v => (B.flip v), map_add' := fun _ _ => by ext _; simp, map_smul' := fun _ _ => by ext _; simp }
  let toDualDot : (Fin d → K) ≃ₗ[K] Module.Dual K (Fin d → K) :=
    LinearEquiv.ofBijective
      { toFun := fun v => dotBilin K d v, map_add' := fun _ _ => by ext _; simp, map_smul' := fun _ _ => by ext _; simp }
      ⟨fun u v h => sub_eq_zero.1 ((dotBilin_nondegenerate K d).1 (u - v) fun w => by
        have hw := LinearMap.congr_fun h w
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk] at hw
        rw [map_sub, LinearMap.sub_apply, hw, sub_self]),
       fun φ => ⟨fun i => φ (Pi.single i 1), LinearMap.ext fun w => by
        have hw : w = ∑ i : Fin d, w i • Pi.single i (1 : K) := by ext j; simp [Finset.sum_apply, Pi.single_apply]
        change dotBilin K d (fun i => φ (Pi.single i 1)) w = φ w
        conv_rhs => rw [hw]; rw [map_sum]
        simp only [dotBilin_apply, map_smul, smul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _⟩⟩
  let AB_lin : (Fin d → K) →ₗ[K] (Fin d → K) := toDualDot.symm.toLinearMap.comp toDualB
  have hAB_spec : ∀ u v : Fin d → K, dotBilin K d u (AB_lin v) = B u v := fun u v => by
    rw [dotBilin_symm]; exact LinearMap.congr_fun (toDualDot.apply_symm_apply (toDualB v)) u
  have hAB_inj : Function.Injective AB_lin := fun u v h => by
    apply sub_eq_zero.1; apply hNd.2; intro w
    have h1 := hAB_spec w (u - v)
    rw [map_sub, h, sub_self, map_zero] at h1; exact h1.symm
  let AB : (Fin d → K) ≃ₗ[K] (Fin d → K) := LinearEquiv.ofInjectiveEndo AB_lin hAB_inj
  have hAB_spec' : ∀ u v : Fin d → K, dotBilin K d u (AB v) = B u v := fun u v => hAB_spec u v
  have he0_ne : (Pi.single ⟨0, by omega⟩ (1 : K) : Fin d → K) ≠ 0 := fun h =>
    one_ne_zero (α := K) (by simpa using congrFun h ⟨0, by omega⟩)
  let P₀ : ℙ K (Fin d → K) := Projectivization.mk K (Pi.single ⟨0, by omega⟩ 1) he0_ne
  let Q₀ : ℙ K (Fin d → K) := Projectivization.mk K (AB (Pi.single ⟨0, by omega⟩ 1))
    (fun h => he0_ne (AB.injective (h.trans (map_zero AB).symm)))
  have hinc0 : dotInc P₀ Q₀ := (dotInc_mk_iff _ _).2 (by rw [hAB_spec']; exact hAlt _)
  have hexQ1 : ∃ Q₁ : ℙ K (Fin d → K), dotInc P₀ Q₁ ∧ Q₁ ≠ Q₀ := by
    have hdim : Module.finrank K (dotPerp (K ∙ (Pi.single ⟨0, by omega⟩ (1 : K) : Fin d → K))) = d - 1 := by
      rw [finrank_dotPerp, finrank_span_singleton he0_ne]
    have hlt : (K ∙ AB (Pi.single ⟨0, by omega⟩ 1)) <
        dotPerp (K ∙ (Pi.single ⟨0, by omega⟩ (1 : K) : Fin d → K)) := by
      refine lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem _ _).2 fun w hw => ?_) (fun h => by
        have := congrArg (fun S : Submodule K (Fin d → K) => Module.finrank K S) h
        rw [finrank_span_singleton (fun h0 => he0_ne (AB.injective (h0.trans (map_zero AB).symm))), hdim] at this
        omega)
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
      rw [map_smul, smul_eq_mul, dotBilin_symm, hAB_spec', hAlt, mul_zero]
    obtain ⟨v, hvP, hvNot⟩ : ∃ v ∈ dotPerp (K ∙ (Pi.single ⟨0, by omega⟩ (1 : K) : Fin d → K)),
        v ∉ (K ∙ AB (Pi.single ⟨0, by omega⟩ 1)) := by
      by_contra h; push Not at h; exact hlt.ne (le_antisymm hlt.le h)
    have hv0 : v ≠ 0 := fun h => hvNot (h ▸ Submodule.zero_mem _)
    refine ⟨Projectivization.mk K v hv0, ?_, fun heq => hvNot ?_⟩
    · rw [dotInc_mk_iff, dotBilin_symm]; exact hvP _ (Submodule.mem_span_singleton_self _)
    · rw [Projectivization.mk_eq_mk_iff] at heq
      obtain ⟨c, hc⟩ := heq
      rw [← hc]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  obtain ⟨Q₁, hinc1, hne1⟩ := hexQ1
  obtain ⟨g, hgH, hPeq, hQeq⟩ := htrans P₀ Q₀ P₀ Q₁ hinc0 hinc1
  have hgSp : projHom K (Fin d → K) g ∈ PGammaSp K (Fin d → K) B := hH hgH
  rw [PGammaSp, projImage_eq_map (GammaSp K _ B) (fun _ h => GammaSp_le_GammaL B h)] at hgSp
  obtain ⟨g', hg'Sp, hgg'⟩ := hgSp
  have hg_ker : g'⁻¹ * g ∈ (projHom K (Fin d → K)).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hgg', inv_mul_cancel]
  rw [gammaL_ker_projHom_eq_scalars (by rw [Module.finrank_fin_fun]; omega)] at hg_ker
  obtain ⟨c, hc⟩ := hg_ker
  obtain ⟨σ₀, μ, hμ0, -, hsmul0, hBsim⟩ := hg'Sp
  have hsmul0' : ∀ (a : K) (x : Fin d → K), (g' : Perm (Fin d → K)) (a • x) = σ₀ a • (g' : Perm (Fin d → K)) x := hsmul0
  have hBsim' : ∀ x y : Fin d → K, B ((g' : Perm (Fin d → K)) x) ((g' : Perm (Fin d → K)) y) = μ * σ₀ (B x y) := hBsim
  have hσ0 : σ₀ = gammaSigma K (Fin d → K) g' := by
    ext x
    have h1 := hsmul0' x (Pi.single ⟨0, by omega⟩ (1 : K))
    have h2 := gammaSigma_spec g' x (Pi.single ⟨0, by omega⟩ (1 : K))
    have hne : (g' : Perm (Fin d → K)) (Pi.single ⟨0, by omega⟩ (1 : K)) ≠ 0 := fun h0 =>
      he0_ne (g'.1.injective (h0.trans (GammaL_map_zero K _ g'.2).symm))
    have heq := h1.symm.trans h2
    have hsub : (σ₀ x - gammaSigma K (Fin d → K) g' x) • (g' : Perm (Fin d → K)) (Pi.single ⟨0, by omega⟩ (1 : K)) = 0 := by
      rw [sub_smul, heq, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 hsub).resolve_right hne)
  subst hσ0
  have hg_eq : g = g' * scalarHom K (Fin d → K) c := by rw [hc, mul_inv_cancel_left]
  have hg_apply : ∀ v : Fin d → K, (g : Perm (Fin d → K)) v = (g' : Perm (Fin d → K)) ((c : K) • v) := fun v => by
    rw [hg_eq]; rfl
  let σ' := gammaSigma K (Fin d → K) g'
  have hσ_eq : gammaSigma K (Fin d → K) g = σ' := by
    rw [hg_eq, map_mul]
    have hs : gammaSigma K (Fin d → K) (scalarHom K (Fin d → K) c) = 1 := by
      rw [← MonoidHom.mem_ker, ker_gammaSigma]; exact ⟨LinearEquiv.smulOfUnit c, rfl⟩
    rw [hs, mul_one]
  let μ' := μ * σ' (c : K) * σ' (c : K)
  have hμ'0 : μ' ≠ 0 := mul_ne_zero (mul_ne_zero hμ0 (by simp [c.ne_zero])) (by simp [c.ne_zero])
  have hBg : ∀ u v : Fin d → K,
      B ((g : Perm (Fin d → K)) u) ((g : Perm (Fin d → K)) v) = μ' * gammaSigma K _ g (B u v) := fun u v => by
    rw [hg_apply u, hg_apply v, gammaSigma_spec g', gammaSigma_spec g',
      LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hBsim', hσ_eq]
    dsimp only [μ']; ring
  have hdual_AB : ∀ u : Fin d → K,
      (dualGammaL g : Perm (Fin d → K)) (AB u) = μ'⁻¹ • AB ((g : Perm (Fin d → K)) u) := fun u => by
    apply sub_eq_zero.1; apply (dotBilin_nondegenerate K d).2; intro w
    rw [map_sub, sub_eq_zero]
    obtain ⟨x, rfl⟩ := (g : Perm (Fin d → K)).surjective w
    rw [dotBilin_dualGammaL, hAB_spec', LinearMap.BilinForm.smul_right, hAB_spec', hBg, inv_mul_cancel_left₀ hμ'0]
  have hPeq' : Projectivization.mk K ((g : Perm (Fin d → K)) (Pi.single (⟨0, by omega⟩ : Fin d) 1))
      (GammaL_apply_ne_zero g he0_ne) = Projectivization.mk K (Pi.single (⟨0, by omega⟩ : Fin d) 1) he0_ne :=
    (projPerm_mk g _ he0_ne (GammaL_apply_ne_zero g he0_ne)).symm.trans hPeq
  rw [Projectivization.mk_eq_mk_iff] at hPeq'
  obtain ⟨c', hc'⟩ := hPeq'
  have hQ0_fix : projHom K (Fin d → K) (dualGammaL g) Q₀ = Q₀ := by
    have hq0_ne : AB (Pi.single (⟨0, by omega⟩ : Fin d) 1) ≠ 0 :=
      fun h => he0_ne (AB.injective (h.trans (map_zero AB).symm))
    rw [show projHom K (Fin d → K) (dualGammaL g) Q₀ =
      Projectivization.mk K ((dualGammaL g : Perm (Fin d → K)) (AB (Pi.single (⟨0, by omega⟩ : Fin d) 1)))
        (GammaL_apply_ne_zero (dualGammaL g) hq0_ne) from projPerm_mk (dualGammaL g) _ hq0_ne _]
    change Projectivization.mk K _ _ = Projectivization.mk K (AB (Pi.single (⟨0, by omega⟩ : Fin d) 1)) hq0_ne
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 (μ'⁻¹ * (c' : K)) (mul_ne_zero (inv_ne_zero hμ'0) c'.ne_zero), ?_⟩
    rw [hdual_AB, ← hc', Units.smul_def, Units.smul_def, LinearEquiv.map_smul, smul_smul]; rfl
  exact hne1 (hQeq.symm.trans hQ0_fix)

end SpExclusion

/-! ## 2. Canonical Orbital `E₁` on `FlagGeom` -/

end GaloisGroups.E2E.Primitive
