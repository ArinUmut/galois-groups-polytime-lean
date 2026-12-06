import Mathlib
import GaloisGroups.E2E.Primitive.Spec
import GaloisGroups.E2E.Primitive.FrontEnd
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.PhaseD_AS.CoreHelpers
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Branch
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.Geom
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.GeomCount
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.GeomSp
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.GeomE1
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.GeomInter
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogDefs
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogSupport
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogGrassEquiv
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogSound
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogSoundLift
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogSoundMain
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogCost
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogCompAux
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogCompStep
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogCompFib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogComp
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogProjComp
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.OuterTower
import GaloisGroups.E2E.Geometry.CompP5

/-!
# Family `G3` Recognition Barrel, Completeness, & Cost (`PhaseD_AS.G3Flag.Recog`)

Thin barrel re-exporting all Family `G3` recognition submodules (`G3Model`, `IsG3FlagGroup`,
`IsG3FlagQRHFree`, `IsG3Flag`, `IsG3FlagComplexPoly`, computable `g3RecogP`, `G3Model.Valid`,
`g3RecogP_sound`) and proving:
1. `tryG3GraphP_complete`: on the canonical `E₁` orbital graph of an `IsG3FlagGroup` Galois group (`9 ≤ d`), `tryG3GraphP` succeeds and returns `some m`.
2. `g3RecogP_complete`: `g3RecogP` succeeds on every `IsG3FlagGroup (GalLab f ℓ)` input (`3 ≤ d ≤ 8` via `frontEndP_complete_of_card_le`; `9 ≤ d` via `symOrbitalGraphsP` + `tryG3GraphP`).
3. `g3RecogP_cost`: polynomial `PolyB` oracle cost bound on `g3RecogP`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Core
open GaloisGroups.E2E.Geometry (tr mem_tr LR IsLineIso FrameC gFrame baseList addP mulP
  zeroP oneP cvec projEqV sv PData permV opElem opDiag opPow charT i0 transvList diagList
  mem_transvList mem_diagList permV_elem permV_diag permV_frob mem_baseList permCongr_mem_tr OnBase)
open scoped LinearAlgebra.Projectivization Matrix

noncomputable section RecogComplete
/-- Helper: `SL_d(K)` (`d ≥ 3`) is 2-transitive on `ℙ K (Fin d → K)`. -/
private theorem sl_twoTrans_PG {K : Type*} [Field K] {d : ℕ} (hd : 3 ≤ d)
    {P₁ P₂ R₁ R₂ : ℙ K (Fin d → K)} (h12 : P₁ ≠ P₂) (hR : R₁ ≠ R₂) :
    let _ : NeZero d := ⟨by omega⟩
    ∃ g : GammaL K (Fin d → K), (g : Perm (Fin d → K)) ∈ SLV K (Fin d → K) ∧
      projHom K (Fin d → K) g P₁ = R₁ ∧ projHom K (Fin d → K) g P₂ = R₂ := by
  let _ : NeZero d := ⟨by omega⟩
  have hdiag : ∀ (i : Fin d) (c : Kˣ) (v : Fin d → K) (j : Fin d),
      diag0Lin i c v j = if j = i then (c : K) * v j else v j := by
    intro i c v j; rfl
  let e0 : Fin d → K := Pi.single (⟨0, by omega⟩ : Fin d) 1
  let e1 : Fin d → K := Pi.single (⟨1, by omega⟩ : Fin d) 1
  have he0 : e0 ≠ 0 := by
    intro h
    have h0 := congrFun h (⟨0, by omega⟩ : Fin d)
    simp [e0] at h0
  have he1 : e1 ≠ 0 := by
    intro h
    have h1 := congrFun h (⟨1, by omega⟩ : Fin d)
    simp [e1] at h1
  let q0 : ℙ K (Fin d → K) := Projectivization.mk K e0 he0
  let q1 : ℙ K (Fin d → K) := Projectivization.mk K e1 he1
  let toG : ((Fin d → K) ≃ₗ[K] (Fin d → K)) → GammaL K (Fin d → K) := fun L =>
    ⟨linearToPerm K _ L, GLV_le_GammaL K _ ⟨L, rfl⟩⟩
  have hbase : ∀ (A B : ℙ K (Fin d → K)), A ≠ B →
      ∃ L : (Fin d → K) ≃ₗ[K] (Fin d → K), LinearEquiv.det L = 1 ∧
        projHom K (Fin d → K) (toG L) q0 = A ∧
        projHom K (Fin d → K) (toG L) q1 = B := by
    intro A B hAB
    have hinf : A.submodule ⊓ B.submodule = ⊥ := by
      rw [Submodule.eq_bot_iff]; rintro v ⟨h1, h2⟩; by_contra hv; apply hAB
      simp only [Projectivization.submodule_eq, SetLike.mem_coe, Submodule.mem_span_singleton] at h1 h2
      obtain ⟨c1, hc1⟩ := h1; obtain ⟨c2, hc2⟩ := h2
      have hc10 : c1 ≠ 0 := fun h => hv (by rw [← hc1, h, zero_smul])
      have hc20 : c2 ≠ 0 := fun h => hv (by rw [← hc2, h, zero_smul])
      rw [← Projectivization.mk_rep A, ← Projectivization.mk_rep B, Projectivization.mk_eq_mk_iff]
      exact ⟨Units.mk0 (c1⁻¹ * c2) (mul_ne_zero (inv_ne_zero hc10) hc20), by
        change (c1⁻¹ * c2) • B.rep = A.rep; rw [mul_smul, hc2, ← hc1, inv_smul_smul₀ hc10]⟩
    have hAB_dim : Module.finrank K (A.submodule ⊔ B.submodule : Submodule K (Fin d → K)) = 2 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq A.submodule B.submodule
      have hA1 : Module.finrank K A.submodule = 1 := by
        rw [Projectivization.submodule_eq]; exact finrank_span_singleton A.rep_ne_zero
      have hB1 : Module.finrank K B.submodule = 1 := by
        rw [Projectivization.submodule_eq]; exact finrank_span_singleton B.rep_ne_zero
      rw [hinf, finrank_bot, add_zero, hA1, hB1] at h; omega
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (A.submodule ⊔ B.submodule)
    have hCdim : Module.finrank K C = d - 2 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq (A.submodule ⊔ B.submodule) C
      rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, Module.finrank_fin_fun, hAB_dim] at h; omega
    let bC : Module.Basis (Fin (d - 2)) K C :=
      (Pi.basisFun K (Fin (d - 2))).map (LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hCdim]))
    let fv : Fin d → Fin d → K := fun i =>
      if h0 : i.1 = 0 then A.rep else if h1 : i.1 = 1 then B.rep else (bC ⟨i.1 - 2, by omega⟩).1
    have hspan_top : Submodule.span K (Set.range fv) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ (A.submodule ⊔ B.submodule) ⊔ C := by
        rw [hC.sup_eq_top]; exact Submodule.mem_top
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
      rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at ha hb
      obtain ⟨ca, rfl⟩ := ha
      obtain ⟨cb, rfl⟩ := hb
      have hzrepr : z = ∑ j : Fin (d - 2), bC.repr ⟨z, hz⟩ j • (bC j).1 := by
        have h := congrArg (Subtype.val) (bC.sum_repr ⟨z, hz⟩)
        simpa only [Submodule.coe_sum, Submodule.coe_smul, SetLike.val_smul] using h.symm
      rw [hzrepr]
      refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
      · refine Submodule.add_mem _ ?_ ?_
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, by omega⟩, by simp [fv]⟩)
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨1, by omega⟩, by simp [fv]⟩)
      · refine ⟨⟨j.1 + 2, by omega⟩, ?_⟩
        dsimp only [fv]
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        congr 1
    let b := basisOfTopLeSpanOfCardEqFinrank fv (by rw [hspan_top]) (by rw [Fintype.card_fin, Module.finrank_fin_fun])
    have hb_coe : ⇑b = fv := coe_basisOfTopLeSpanOfCardEqFinrank fv _ _
    let L0 : (Fin d → K) ≃ₗ[K] (Fin d → K) := (Pi.basisFun K (Fin d)).equiv b (Equiv.refl _)
    have hL0_0 : L0 e0 = b ⟨0, by omega⟩ := by
      simpa [e0] using (Module.Basis.equiv_apply (b := Pi.basisFun K (Fin d)) (b' := b)
        (e := Equiv.refl _) (i := ⟨0, by omega⟩))
    have hL0_1 : L0 e1 = b ⟨1, by omega⟩ := by
      simpa [e1] using (Module.Basis.equiv_apply (b := Pi.basisFun K (Fin d)) (b' := b)
        (e := Equiv.refl _) (i := ⟨1, by omega⟩))
    let L : (Fin d → K) ≃ₗ[K] (Fin d → K) := L0 * diag0Lin ⟨0, by omega⟩ (LinearEquiv.det L0)⁻¹
    refine ⟨L, by rw [map_mul, det_diag0Lin, mul_inv_cancel], ?_, ?_⟩
    · dsimp only [toG, q0]
      change projPerm ⟨linearToPerm K _ L, GLV_le_GammaL K _ ⟨L, rfl⟩⟩
        (Projectivization.mk K e0 he0) = A
      rw [projPerm_mk _ _ he0 (GammaL_apply_ne_zero _ he0), ← Projectivization.mk_rep A,
        Projectivization.mk_eq_mk_iff]
      refine ⟨(LinearEquiv.det L0)⁻¹, ?_⟩
      change _ = L0 (diag0Lin ⟨0, by omega⟩ (LinearEquiv.det L0)⁻¹ e0)
      have hd0 : diag0Lin (d := d) (⟨0, by omega⟩ : Fin d) (LinearEquiv.det L0)⁻¹ e0 =
          ((LinearEquiv.det L0)⁻¹ : Kˣ) • e0 := by
        ext j
        by_cases hj : j = (⟨0, by omega⟩ : Fin d)
        · subst hj
          rw [hdiag, if_pos rfl, Pi.smul_apply]
          simp [e0, Pi.single_eq_same, Units.smul_def, smul_eq_mul]
        · have h0j : (⟨0, by omega⟩ : Fin d) ≠ j := fun h => hj h.symm
          rw [hdiag, if_neg hj]
          dsimp only [e0, Pi.smul_apply]
          rw [Pi.single_eq_of_ne (Ne.symm h0j)]
          simp
      rw [hd0]
      simp only [Units.smul_def]
      rw [map_smul]; congr 1
      rw [hL0_0]
      rw [congrFun hb_coe ⟨0, by omega⟩]
      simp [fv]
    · dsimp only [toG, q1]
      change projPerm ⟨linearToPerm K _ L, GLV_le_GammaL K _ ⟨L, rfl⟩⟩
        (Projectivization.mk K e1 he1) = B
      rw [projPerm_mk _ _ he1 (GammaL_apply_ne_zero _ he1), ← Projectivization.mk_rep B,
        Projectivization.mk_eq_mk_iff]
      refine ⟨1, ?_⟩; simp only [Units.val_one, one_smul]
      change _ = L0 (diag0Lin ⟨0, by omega⟩ (LinearEquiv.det L0)⁻¹ e1)
      have h10 : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      have hd1 : diag0Lin (d := d) (⟨0, by omega⟩ : Fin d) (LinearEquiv.det L0)⁻¹ e1 = e1 := by
        ext j
        by_cases hj : j = (⟨0, by omega⟩ : Fin d)
        · subst hj
          rw [hdiag, if_pos rfl]
          simp [e1, Pi.single_eq_of_ne h10.symm]
        · have h0j : (⟨0, by omega⟩ : Fin d) ≠ j := fun h => hj h.symm
          rw [hdiag, if_neg hj]
      rw [hd1]
      rw [hL0_1]
      rw [congrFun hb_coe ⟨1, by omega⟩]
      simp [fv]
  obtain ⟨L1, hd1, h1A, h1B⟩ := hbase P₁ P₂ h12
  obtain ⟨L2, hd2, h2A, h2B⟩ := hbase R₁ R₂ hR
  let g1 : GammaL K (Fin d → K) := toG L1
  let g2 : GammaL K (Fin d → K) := toG L2
  refine ⟨g2 * g1⁻¹, ⟨L2 * L1⁻¹, by
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hd1, hd2]; simp,
    by dsimp only [g1, g2, toG]; simp⟩,
    by
      rw [map_mul, Perm.mul_apply, map_inv, ← h1A]
      have hsymm : ((projHom K (Fin d → K)) (toG L1))⁻¹ (((projHom K (Fin d → K)) (toG L1)) q0) = q0 := by
        simp
      rw [hsymm]
      dsimp only [g2]
      exact h2A,
    by
      rw [map_mul, Perm.mul_apply, map_inv, ← h1B]
      have hsymm : ((projHom K (Fin d → K)) (toG L1))⁻¹ (((projHom K (Fin d → K)) (toG L1)) q1) = q1 := by
        simp
      rw [hsymm]
      dsimp only [g2]
      exact h2B⟩

private theorem flagKExtractPure_unfoldLocal {n : ℕ} {Γ : GraphData} {D : FlagKData n}
    (hD : flagKExtractPure n Γ = some D) :
    (∀ x y z : Fin D.M, D.linePG x y z = ((x != y) && (List.finRange D.M).all fun Q =>
      !D.incPG x Q || !D.incPG y Q || D.incPG z Q)) ∧
    3 * D.M ≤ n ∧ ((List.finRange n).map fun r => canonFinList (D.inc r)).Nodup := by
  have hite_opt : ∀ {α : Type _} (b : Bool) (o : Option α) (y : α),
      (if b = true then o else none) = some y → b = true ∧ o = some y := fun b o y h => by
    cases b with | false => cases h | true => exact ⟨rfl, h⟩
  have hite_some : ∀ {α : Type _} (b : Bool) (x y : α),
      (if b = true then some x else none) = some y → b = true ∧ x = y := fun b x y h => by
    cases b with | false => cases h | true => exact ⟨rfl, Option.some.inj h⟩
  have hfinish : ∀ {M k : ℕ} {B_PG B_PGstar : Fin M → List (Fin n)},
      (if hM : 0 < M then
        if 3 * M ≤ n then
          let cnt (P Q : Fin M) : ℕ := (interFinList (B_PG P) (B_PGstar Q)).length
          let allVals := (List.finRange M).flatMap fun P => (List.finRange M).map fun Q => cnt P Q
          match allVals.eraseDups with
          | [v1, v2] =>
            let n1 := (allVals.filter (· == v1)).length
            let n2 := (allVals.filter (· == v2)).length
            if 0 < n1 && 0 < n2 && n1 != n2 then
              let cMin := if n1 < n2 then v1 else v2
              let incPG : Fin M → Fin M → Bool := fun P Q => cnt P Q == cMin
              let linePG : Fin M → Fin M → Fin M → Bool := fun x y z =>
                (x != y) && (List.finRange M).all fun Q => !incPG x Q || !incPG y Q || incPG z Q
              let D0 : FlagKData n := ⟨M, hM, k, B_PG, B_PGstar, incPG, linePG, cMin⟩
              let incNd := ((List.finRange n).map fun r => canonFinList (D0.inc r)).Nodup
              if isInjectiveSubsetsB D0.B_all && incNd then some D0 else none
            else none
          | _ => none
        else none
      else none) = some D →
      (∀ x y z : Fin D.M, D.linePG x y z = ((x != y) && (List.finRange D.M).all fun Q =>
        !D.incPG x Q || !D.incPG y Q || D.incPG z Q)) ∧
      3 * D.M ≤ n ∧ ((List.finRange n).map fun r => canonFinList (D.inc r)).Nodup := by
    intro M k B_PG B_PGstar h
    by_cases hM : 0 < M
    · rw [dite_eq_left hM] at h
      by_cases h3M : 3 * M ≤ n
      · rw [ite_eq_left h3M] at h
        dsimp only at h
        split at h
        · obtain ⟨_, h⟩ := hite_opt _ _ _ h
          obtain ⟨hok, hEq⟩ := hite_some _ _ _ h
          subst hEq
          exact ⟨fun _ _ _ => rfl, h3M, of_decide_eq_true (Bool.and_eq_true_iff.1 hok).2⟩
        · cases h
      · rw [ite_eq_right h3M] at h; cases h
    · rw [dite_eq_right hM] at h; cases h
  unfold flagKExtractPure at hD
  cases hEF : extractFibersPure n Γ with
  | none => rw [hEF] at hD; cases hD
  | some ef =>
    rcases ef with ⟨NK, F1, F2, G1, G2⟩
    rw [hEF] at hD; dsimp only at hD
    by_cases h1 : (isCompleteGraphB G1 && isCompleteGraphB G2) = true
    · rw [ite_eq_left h1] at hD; exact hfinish hD
    · rw [ite_eq_right h1] at hD
      by_cases h2 : (isStrictGrassB G1 && isStrictGrassB G2) = true
      · rw [ite_eq_left h2] at hD
        cases hg1 : grassDescent G1 with
        | none => simp [hg1] at hD
        | some g1 =>
          cases hg2 : grassDescent G2 with
          | none => simp [hg1, hg2] at hD
          | some g2 =>
            rcases g1 with ⟨q1, M1, lines1, psi1⟩; rcases g2 with ⟨q2, M2, lines2, psi2⟩
            simp only [hg1, hg2] at hD
            cases hv1 : verifyGrassB G1 q1 M1 lines1 psi1 with
            | none => simp [hv1] at hD
            | some v1 =>
              cases hv2 : verifyGrassB G2 q2 M2 lines2 psi2 with
              | none => simp [hv1, hv2] at hD
              | some v2 =>
                rcases v1 with ⟨d1, k1⟩; rcases v2 with ⟨d2, k2⟩
                simp only [hv1, hv2] at hD
                by_cases hEq : q1 = q2 ∧ d1 = d2 ∧ k1 = k2 ∧ M1 = M2
                · rw [dite_eq_left hEq] at hD; exact hfinish hD
                · rw [dite_eq_right hEq] at hD; cases hD
      · rw [ite_eq_right h2] at hD; cases hD

private theorem flagKExtractPure_propsLocal {n : ℕ} {Γ : GraphData} {D : FlagKData n}
    (hD : flagKExtractPure n Γ = some D) :
    3 * D.M ≤ n ∧ ((List.finRange n).map fun r => canonFinList (D.inc r)).Nodup :=
  (flagKExtractPure_unfoldLocal hD).2
private theorem length_flatMap_le_mul {α β : Type*} (l : List α) (g : α → List β) (c : ℕ)
    (h : ∀ a ∈ l, (g a).length ≤ c) : (l.flatMap g).length ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [Nat.succ_mul]; omega
set_option maxHeartbeats 1000000 in
/-- Completeness of `tryG3GraphP` on the canonical `E₁` orbital graph `Γ` of a Family `G3` Galois group (`d ≥ 9`). -/
theorem tryG3GraphP_complete {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {p e d k : ℕ} [Fact p.Prime] [NeZero d] {isAnti : Bool}
    (he : 1 ≤ e) (hd9 : 9 ≤ d) (hk : 1 ≤ k) (h2k : 2 * k < d)
    (eF : Fin f.natDegree ≃ FlagGeom (GaloisField p e) d k isAnti)
    (hS : FlagPSL (GaloisField p e) d k isAnti ≤ tr eF (GalLab f ℓ))
    (hA : tr eF (GalLab f ℓ) ≤ FlagPGammaLGamma (GaloisField p e) d k (by omega) isAnti)
    (hN : ¬ tr eF (GalLab f ℓ) ≤ FlagPGammaL (GaloisField p e) d k isAnti)
    (Γ : GraphData) (hGN : Γ.N = f.natDegree)
    (hΓ : ∀ u v : Fin f.natDegree, Γ.adj (Fin.cast hGN.symm u) (Fin.cast hGN.symm v) = true ↔ flagE1Rel (eF u) (eF v)) :
    ∃ m : G3Model f.natDegree, (tryG3GraphP f a Γ).run O = some m ∧
      m.p = p ∧ m.e = e ∧ m.q = p ^ e ∧ m.kd + 3 = d ∧
      m.tGens.length ≤ f.natDegree ^ 3 ∧ m.zGens.length ≤ 2 * f.natDegree ^ 3 ∧
      m.aGens.length ≤ 2 * f.natDegree ^ 3 + 2 ∧
      genGroup m.aGens = tr eF.symm (FlagPGammaLGamma (GaloisField p e) d k (by omega) isAnti) := by
  classical
  obtain ⟨kd, rfl⟩ : ∃ kd, d = kd + 3 := ⟨d - 3, by omega⟩
  have hkd6 : 6 ≤ kd := by omega
  let K := GaloisField p e
  let _ : Fintype K := Fintype.ofFinite K
  have hp : p.Prime := Fact.out
  -- Step 1: `flagKExtractPure` succeeds and returns `D`, `swapped`, `ePG`, `ePGstar`.
  obtain ⟨D, swapped, ePG, ePGstar, hD_eq, hDk, hB1, hB2, hinc, hline⟩ :=
    flagKExtractPure_complete p he (by omega) hk h2k isAnti eF Γ hGN hΓ
  let eF' : Fin f.natDegree ≃ FlagGeom K (kd + 3) k isAnti :=
    if swapped then eF.trans (flagDual K (by omega) isAnti) else eF
  have hB_all_inl : ∀ P : Fin D.M, D.B_all (inl2M D.M P) = D.B_PG P :=
    FlagKData.B_all_inl D
  have hB_all_inr : ∀ Q : Fin D.M, D.B_all (inr2M D.M Q) = D.B_PGstar Q :=
    FlagKData.B_all_inr D
  have hpc_inv : ∀ (e : Fin f.natDegree ≃ FlagGeom K (kd + 3) k isAnti)
      (p : Perm (FlagGeom K (kd + 3) k isAnti)),
      (e.symm.permCongr p)⁻¹ = e.symm.permCongr p⁻¹ := fun e p => permCongr_symm_inv e p
  have hinv_apply : ∀ {α : Type} (e : Perm α) (x : α), e⁻¹ (e x) = x :=
    fun e x => inv_apply_self e x
  have hprojSub : ∀ (g : GammaL K (Fin (kd + 3) → K)) (P : ℙ K (Fin (kd + 3) → K)),
      mapSubmodule g P.submodule = (projHom K _ g P).submodule :=
    fun g P => mapSubmodule_projHom_submodule g P
  have hconj_eF' : ∀ x : Perm (FlagGeom K (kd + 3) k isAnti),
      (eF.trans (flagDual K (by omega) isAnti)).symm.permCongr x =
      eF.symm.permCongr (flagDual K (by omega) isAnti * x * (flagDual K (by omega) isAnti)⁻¹) := fun x => by
    ext r
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.trans_apply, Equiv.symm_trans_apply,
      Perm.mul_apply]
    have hinv : (flagDual K (d := kd + 3) (k := k) (by omega) isAnti)⁻¹ =
        flagDual K (d := kd + 3) (k := k) (by omega) isAnti :=
      flagDual_inv K (d := kd + 3) (k := k) (by omega) isAnti
    have hsym : (flagDual K (d := kd + 3) (k := k) (by omega) isAnti).symm =
        flagDual K (d := kd + 3) (k := k) (by omega) isAnti := hinv
    rw [hinv, hsym]
  have hS' : FlagPSL K (kd + 3) k isAnti ≤ tr eF' (GalLab f ℓ) := by
    cases swapped
    · exact hS
    · intro x hx
      have hconj : flagDual K (by omega) isAnti * x * (flagDual K (by omega) isAnti)⁻¹ ∈ FlagPSL K (kd + 3) k isAnti :=
        FlagPSL_normal_FlagPGammaLGamma (K := K) (d := kd + 3) (k := k) (by omega) isAnti
          _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)) x hx
      have hmem := hS hconj
      simp only [eF', ↓reduceIte, mem_tr] at hmem ⊢
      rwa [hconj_eF']
  have hA' : tr eF' (GalLab f ℓ) ≤ FlagPGammaLGamma K (kd + 3) k (by omega) isAnti := by
    cases swapped
    · exact hA
    · intro x hx
      have hmem : flagDual K (by omega) isAnti * x * (flagDual K (by omega) isAnti)⁻¹ ∈ tr eF (GalLab f ℓ) := by
        simp only [eF', ↓reduceIte, mem_tr] at hx ⊢
        rwa [← hconj_eF']
      have h1 := hA hmem
      have h2 := (FlagPGammaLGamma K (kd + 3) k (by omega) isAnti).mul_mem
        ((FlagPGammaLGamma K (kd + 3) k (by omega) isAnti).mul_mem
          (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)) h1)
        (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
      have hsimp : flagDual K (by omega) isAnti *
          (flagDual K (by omega) isAnti * x * (flagDual K (by omega) isAnti)⁻¹) *
          flagDual K (by omega) isAnti = x := by
        have hγ : flagDual K (d := kd + 3) (k := k) (by omega) isAnti *
            flagDual K (d := kd + 3) (k := k) (by omega) isAnti = 1 :=
          flagDual_mul_self K (d := kd + 3) (k := k) (by omega) isAnti
        have hγinv : (flagDual K (d := kd + 3) (k := k) (by omega) isAnti)⁻¹ =
            flagDual K (d := kd + 3) (k := k) (by omega) isAnti :=
          flagDual_inv K (d := kd + 3) (k := k) (by omega) isAnti
        calc flagDual K (by omega) isAnti *
              (flagDual K (by omega) isAnti * x * (flagDual K (by omega) isAnti)⁻¹) *
              flagDual K (by omega) isAnti
            = (flagDual K (by omega) isAnti * flagDual K (by omega) isAnti) * x *
                ((flagDual K (by omega) isAnti)⁻¹ * flagDual K (by omega) isAnti) := by group
          _ = 1 * x * 1 := by rw [hγ, hγinv, hγ]
          _ = x := by simp
      rwa [hsimp] at h2
  have hN' : ¬ tr eF' (GalLab f ℓ) ≤ FlagPGammaL K (kd + 3) k isAnti := by
    cases swapped
    · exact hN
    · intro hle; apply hN; intro x hx
      have hmem : flagDual K (by omega) isAnti * x * (flagDual K (by omega) isAnti)⁻¹ ∈ tr eF' (GalLab f ℓ) := by
        simp only [eF', ↓reduceIte, mem_tr] at hx ⊢
        rw [hconj_eF']
        have hsimp : flagDual K (by omega) isAnti *
            (flagDual K (by omega) isAnti * x * (flagDual K (by omega) isAnti)⁻¹) *
            (flagDual K (by omega) isAnti)⁻¹ = x := by
          have hγ : flagDual K (d := kd + 3) (k := k) (by omega) isAnti *
              flagDual K (d := kd + 3) (k := k) (by omega) isAnti = 1 :=
            flagDual_mul_self K (d := kd + 3) (k := k) (by omega) isAnti
          have hγinv : (flagDual K (d := kd + 3) (k := k) (by omega) isAnti)⁻¹ =
              flagDual K (d := kd + 3) (k := k) (by omega) isAnti :=
            flagDual_inv K (d := kd + 3) (k := k) (by omega) isAnti
          calc flagDual K (by omega) isAnti *
                (flagDual K (by omega) isAnti * x * (flagDual K (by omega) isAnti)⁻¹) *
                (flagDual K (by omega) isAnti)⁻¹
              = (flagDual K (by omega) isAnti * flagDual K (by omega) isAnti) * x *
                  ((flagDual K (by omega) isAnti)⁻¹ * (flagDual K (by omega) isAnti)⁻¹) := by group
            _ = 1 * x * 1 := by rw [hγ, hγinv, hγ]
            _ = x := by simp
        rwa [hsimp]
      obtain ⟨g, hg⟩ := hle hmem
      refine ⟨dualGammaL g, ?_⟩
      rw [← flagDual_conj_flagGammaLHom (K := K) (by omega) isAnti g, hg, flagDual_inv,
        ← mul_assoc, ← mul_assoc, flagDual_mul_self, one_mul, mul_assoc, flagDual_mul_self, mul_one]
  -- Step 2: Unfold `tryG3GraphP` through `flagKReduceP`, `findProjParams`, and `verifyProjDualB`.
  have hred_run : (flagKReduceP f.natDegree Γ).run O = some D := by
    unfold flagKReduceP stepsP
    simp only [Prog.run_bind, Prog.run_pure']
    cases hext : extractFibersPure f.natDegree Γ with
    | none => unfold flagKExtractPure at hD_eq; rw [hext] at hD_eq; cases hD_eq
    | some fib =>
      simp only [hext]
      split_ifs <;> simp only [Prog.run_bind, Prog.run_pure', hD_eq]
  unfold tryG3GraphP
  simp only [Prog.run_bind, hred_run]
  let _ : NeZero D.M := ⟨Nat.ne_of_gt D.hM⟩
  have hparams := findProjParams_complete p he hd9 ePG D.linePG hline
  rw [show kd + 3 - 3 = kd by omega] at hparams
  rw [hparams]
  have hLine : IsLineIso (LR D.linePG) OnLine ePG := fun x y z hxy => by
    change D.linePG x y z = true ↔ OnLine (ePG x) (ePG y) (ePG z)
    rw [hline x y z, and_iff_right hxy]
  obtain ⟨σ, ι, h_base, hPData, hιLine, hePG_eq⟩ := exists_pdata_with_gammaL D.linePG ePG hLine
  let ιStar : Fin D.M ≃ ℙ K (Fin (kd + 3) → K) :=
    ePGstar.trans (projHom K (Fin (kd + 3) → K) (dualGammaL h_base))⁻¹
  have hinc_ι : ∀ P Q : Fin D.M, D.incPG P Q = true ↔ dotInc (ι P) (ιStar Q) := fun P Q => by
    rw [hinc P Q, hePG_eq P]
    have hdot_dual : ∀ (g : GammaL K (Fin (kd + 3) → K)) (X Y : ℙ K (Fin (kd + 3) → K)),
        dotInc (projHom K _ g X) (projHom K _ (dualGammaL g) Y) ↔ dotInc X Y := fun g X Y => by
      rw [← Projectivization.mk_rep X, ← Projectivization.mk_rep Y]
      change dotInc (projPerm g (Projectivization.mk K X.rep X.rep_ne_zero))
          (projPerm (dualGammaL g) (Projectivization.mk K Y.rep Y.rep_ne_zero)) ↔ _
      rw [projPerm_mk g _ X.rep_ne_zero (GammaL_apply_ne_zero g X.rep_ne_zero),
        projPerm_mk (dualGammaL g) _ Y.rep_ne_zero (GammaL_apply_ne_zero (dualGammaL g) Y.rep_ne_zero),
        dotInc_mk_iff, dotInc_mk_iff, dotBilin_dualGammaL]
      exact map_eq_zero_iff (gammaSigma K _ g) (RingEquiv.injective _)
    have h1 := hdot_dual h_base (ι P) (ιStar Q)
    simpa [ιStar] using h1
  have hLb_ι : ∀ x y z : Fin D.M, D.linePG x y z = true ↔ x ≠ y ∧ OnLine (ι x) (ι y) (ι z) := fun x y z => by
    by_cases hxy : x = y
    · subst hxy; simp [hline]
    · rw [and_iff_right hxy]; exact hιLine x y z hxy
  obtain ⟨_, hdualBij_spec, hdualBij_bij, hver_ok⟩ :=
    verifyProjDualB_complete p he hkd6 D.linePG D.incPG hPData hLb_ι hinc_ι
  dsimp only
  simp only [hver_ok]
  -- Step 3: `G_A := tr eF'.symm FlagPGammaLGamma` leaves `Γ` invariant, hence `IsSubsetFamily G_A D.B_all`!
  let G_A : Subgroup (Perm (Fin f.natDegree)) := tr eF'.symm (FlagPGammaLGamma K (kd + 3) k (by omega) isAnti)
  have hGA_inv : ∀ g ∈ G_A, ∀ u v : Fin f.natDegree,
      Γ.adj (Fin.cast hGN.symm (g u)) (Fin.cast hGN.symm (g v)) =
        Γ.adj (Fin.cast hGN.symm u) (Fin.cast hGN.symm v) := fun g hg u v => by
    rw [Bool.eq_iff_iff, hΓ, hΓ]
    have hgA : eF'.permCongr g ∈ FlagPGammaLGamma K (kd + 3) k (by omega) isAnti := by
      simpa [G_A, mem_tr, ← Equiv.permCongr_symm, Equiv.symm_symm, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using hg
    have hE' : ∀ a b : Fin f.natDegree, flagE1Rel (eF a) (eF b) ↔ flagE1Rel (eF' a) (eF' b) := fun a b => by
      cases swapped
      · rfl
      · exact (flagE1Rel_map_dual hk (by omega)).symm
    rw [hE', hE']
    simpa using flagE1Rel_map_mem_A hk (by omega) hgA (x := eF' u) (y := eF' v)
  have hGA_fam : IsSubsetFamily G_A D.B_all := flagKExtractPure_invariant hGN hGA_inv hD_eq
  have hG_le_GA : GalLab f ℓ ≤ G_A := fun g hg => by
    have : eF'.permCongr g ∈ FlagPGammaLGamma K (kd + 3) k (by omega) isAnti :=
      hA' (by simpa [mem_tr, ← Equiv.permCongr_symm, Equiv.symm_symm, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using hg)
    simpa [G_A, mem_tr, ← Equiv.permCongr_symm, Equiv.symm_symm, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using this
  have hG_fam : IsSubsetFamily (GalLab f ℓ) D.B_all := ⟨hGA_fam.1, fun g hg => hGA_fam.2 g (hG_le_GA hg)⟩
  have hperm_one : permOnSubsetFamily D.B_all (1 : Perm (Fin f.natDegree)) = 1 :=
    permOnSubsetFamily_one hG_fam
  have hInc_nd : ((List.finRange f.natDegree).map fun r => canonFinList (D.inc r)).Nodup :=
    (flagKExtractPure_propsLocal hD_eq).2
  have hlift_spec := liftPermViaInc?_spec hGA_fam hInc_nd
  -- Helper: any `g_ι : GammaL` lifts through `liftPGTo2M?` AND `liftPermViaInc?`!
  have hlift_gammaL : ∀ (g_ι : GammaL K (Fin (kd + 3) → K)),
      ∃ (π2 : Perm (Fin (2 * D.M))) (α : Perm (Fin f.natDegree)),
        liftPGTo2M? D.incPG (ι.symm.permCongr (projHom K _ g_ι)) = some π2 ∧
        liftPermViaInc? D.inc π2 = some α ∧ α ∈ G_A := by
    intro g_ι
    obtain ⟨π2, hπ2, hπ2_L, hπ2_R⟩ := liftPGTo2M?_of_gammaL hinc_ι g_ι
    let g_e : GammaL K (Fin (kd + 3) → K) := h_base * g_ι * h_base⁻¹
    let α : Perm (Fin f.natDegree) := eF'.symm.permCongr (flagGammaLHom K (kd + 3) k isAnti g_e)
    have hα_mem : α ∈ G_A := by
      have : flagGammaLHom K (kd + 3) k isAnti g_e ∈ FlagPGammaLGamma K (kd + 3) k (by omega) isAnti :=
        Subgroup.mem_sup_left ⟨g_e, rfl⟩
      simpa [α, G_A, mem_tr, ← Equiv.permCongr_symm, Equiv.symm_symm, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using this
    have hperm_eq : permOnSubsetFamily D.B_all α = π2 := by
      ext j; by_cases hj : j.1 < D.M
      · have hj' : j = inl2M D.M ⟨j.1, hj⟩ := Fin.ext rfl
        rw [hj', hπ2_L]
        rw [← Fin.ext_iff]
        apply hGA_fam.1; dsimp only; rw [← permOnSubsetFamily_apply hGA_fam hα_mem]
        simp only [hB_all_inl]
        ext r; simp only [Finset.mem_map, Equiv.coe_toEmbedding, List.mem_toFinset, hB1]
        have heP : ePG (ι.symm (projHom K _ g_ι (ι ⟨j.1, hj⟩))) = projHom K _ g_e (ePG ⟨j.1, hj⟩) := by
          rw [hePG_eq, Equiv.apply_symm_apply, hePG_eq]
          dsimp only [K]
          simp [g_e, map_mul, map_inv]
        simp only [Equiv.permCongr_apply, Equiv.symm_symm]
        rw [heP]
        constructor
        · rintro ⟨r0, hr0, rfl⟩
          have hsub : mapSubmodule g_e (ePG ⟨j.1, hj⟩).submodule = (projHom K _ g_e (ePG ⟨j.1, hj⟩)).submodule :=
            hprojSub g_e (ePG ⟨j.1, hj⟩)
          rw [← hsub]
          have hαr : (eF' (α r0)).1.1 = mapSubmodule g_e (eF' r0).1.1 := by simp [α, flagGammaLHom]
          rw [hαr]; rintro _ ⟨v, hv, rfl⟩; exact ⟨v, hr0 hv, rfl⟩
        · intro hr
          refine ⟨α⁻¹ r, ?_, α.apply_symm_apply r⟩
          have hαr : (eF' (α⁻¹ r)).1.1 = mapSubmodule g_e⁻¹ (eF' r).1.1 := by
            have hαinv : α⁻¹ = eF'.symm.permCongr ((flagGammaLHom K (kd + 3) k isAnti g_e)⁻¹) := by
              show (eF'.symm.permCongr (flagGammaLHom K (kd + 3) k isAnti g_e))⁻¹
                = eF'.symm.permCongr ((flagGammaLHom K (kd + 3) k isAnti g_e)⁻¹)
              exact hpc_inv eF' _
            rw [hαinv, ← map_inv]
            simp [flagGammaLHom]
          rw [hαr]; intro v hv
          have hv' : (g_e : Perm _) v ∈ (eF' r).1.1 := hr (by
            rw [← hprojSub g_e (ePG ⟨j.1, hj⟩)]
            exact ⟨v, hv, rfl⟩)
          exact ⟨(g_e : Perm _) v, hv', Equiv.symm_apply_apply (g_e : Perm _) v⟩
      · have hj' : j = inr2M D.M ⟨j.1 - D.M, by omega⟩ := Fin.ext (by dsimp [inr2M]; omega)
        rw [hj', hπ2_R]
        rw [← Fin.ext_iff]
        apply hGA_fam.1; dsimp only; rw [← permOnSubsetFamily_apply hGA_fam hα_mem]
        simp only [hB_all_inr]
        ext r; simp only [Finset.mem_map, Equiv.coe_toEmbedding, List.mem_toFinset, hB2]
        have heQ : ePGstar (ιStar.symm (projHom K _ (dualGammaL g_ι) (ιStar ⟨j.1 - D.M, by omega⟩))) =
            projHom K _ (dualGammaL g_e) (ePGstar ⟨j.1 - D.M, by omega⟩) := by
          have h1 : ∀ Q : Fin D.M, ePGstar Q = projHom K _ (dualGammaL h_base) (ιStar Q) := fun Q => by
            simp [ιStar]
          rw [h1, Equiv.apply_symm_apply, h1]
          dsimp only [K]
          simp [g_e, dualGammaL_mul, dualGammaL_inv, map_mul, map_inv]
        simp only [Equiv.permCongr_apply, Equiv.symm_symm]
        rw [heQ]
        have hsub : mapSubmodule (dualGammaL g_e) (ePGstar ⟨j.1 - D.M, by omega⟩).submodule =
            (projHom K _ (dualGammaL g_e) (ePGstar ⟨j.1 - D.M, by omega⟩)).submodule :=
          hprojSub (dualGammaL g_e) (ePGstar ⟨j.1 - D.M, by omega⟩)
        have hperp : dotPerp (projHom K _ (dualGammaL g_e) (ePGstar ⟨j.1 - D.M, by omega⟩)).submodule =
            mapSubmodule g_e (dotPerp (ePGstar ⟨j.1 - D.M, by omega⟩).submodule) := by
          rw [← hsub, ← mapSubmodule_dualGammaL_dotPerp (dualGammaL g_e), dualGammaL_invol]
        rw [hperp]
        constructor
        · rintro ⟨r0, hr0, rfl⟩
          have hαr : (eF' (α r0)).1.2 = mapSubmodule g_e (eF' r0).1.2 := by simp [α, flagGammaLHom]
          rw [hαr]; rintro _ ⟨v, hv, rfl⟩; exact ⟨v, hr0 hv, rfl⟩
        · intro hr
          refine ⟨α⁻¹ r, ?_, α.apply_symm_apply r⟩
          have hαr : (eF' (α⁻¹ r)).1.2 = mapSubmodule g_e⁻¹ (eF' r).1.2 := by
            have hαinv : α⁻¹ = eF'.symm.permCongr ((flagGammaLHom K (kd + 3) k isAnti g_e)⁻¹) := by
              show (eF'.symm.permCongr (flagGammaLHom K (kd + 3) k isAnti g_e))⁻¹
                = eF'.symm.permCongr ((flagGammaLHom K (kd + 3) k isAnti g_e)⁻¹)
              exact hpc_inv eF' _
            rw [hαinv, ← map_inv]
            simp [flagGammaLHom]
          rw [hαr]; rintro _ ⟨v, hv, rfl⟩
          obtain ⟨w, hw, hwg⟩ := hr hv
          have this : gammaSemilinear g_e⁻¹ (gammaSemilinear g_e w) = w :=
            Equiv.symm_apply_apply (g_e : Perm (Fin (kd + 3) → K)) w
          rw [← hwg, this]; exact hw
    exact ⟨π2, α, hπ2, hperm_eq ▸ hlift_spec.2 α hα_mem, hα_mem⟩
  -- Lift `tPG`, `dPG`, `fPG`, `gDiagPG`, and `dualSwap2M dualBij`!
  have htPG_lift : ∃ tGens, liftPGList? D.incPG D.inc (transvList D.linePG (gFrame D.linePG kd)) = some tGens ∧
      ∀ g ∈ tGens, g ∈ G_A := by
    suffices h : ∀ L : List (Perm (Fin D.M)), (∀ π ∈ L, ∃ g : GammaL K (Fin (kd + 3) → K), π = ι.symm.permCongr (projHom K _ g)) →
        ∃ out, liftPGList? D.incPG D.inc L = some out ∧ ∀ g ∈ out, g ∈ G_A by
      apply h; intro π hπ
      obtain ⟨i, j, hij, a, ha, rfl⟩ := mem_transvList.1 hπ
      have haB := (mem_baseList D.linePG (gFrame D.linePG kd)).1 ha
      rw [permV_elem hPData hij haB]
      exact ⟨_, rfl⟩
    intro L; induction L with
    | nil => intro _; exact ⟨[], rfl, fun _ h => by cases h⟩
    | cons π rest ih =>
      intro hall
      obtain ⟨g, rfl⟩ := hall π List.mem_cons_self
      obtain ⟨π2, α, h1, h2, hαA⟩ := hlift_gammaL g
      obtain ⟨out, hout, houtA⟩ := ih fun p hp => hall p (List.mem_cons_of_mem _ hp)
      have hout' : List.mapM (fun π => (liftPGTo2M? D.incPG π).bind fun π2 =>
          liftPermViaInc? D.inc π2) rest = some out := hout
      exact ⟨α :: out, by
        unfold liftPGList?
        simp [h1, h2, hout'],
        fun x hx => (List.mem_cons.1 hx).elim (fun h => h ▸ hαA) (houtA x)⟩
  have hdPG_lift : ∃ dGens, liftPGList? D.incPG D.inc (diagList D.linePG (gFrame D.linePG kd)) = some dGens ∧
      ∀ g ∈ dGens, g ∈ G_A := by
    suffices h : ∀ L : List (Perm (Fin D.M)), (∀ π ∈ L, ∃ g : GammaL K (Fin (kd + 3) → K), π = ι.symm.permCongr (projHom K _ g)) →
        ∃ out, liftPGList? D.incPG D.inc L = some out ∧ ∀ g ∈ out, g ∈ G_A by
      apply h; intro π hπ
      obtain ⟨a, ha, ha0, rfl⟩ := mem_diagList.1 hπ
      have haB := (mem_baseList D.linePG (gFrame D.linePG kd)).1 ha
      have hσ0 : σ a ≠ 0 := fun h0 => ha0 (hPData.inj _ _ haB hPData.zeroB (h0.trans hPData.zero.symm))
      rw [permV_diag hPData haB hσ0]
      exact ⟨_, rfl⟩
    intro L; induction L with
    | nil => intro _; exact ⟨[], rfl, fun _ h => by cases h⟩
    | cons π rest ih =>
      intro hall
      obtain ⟨g, rfl⟩ := hall π List.mem_cons_self
      obtain ⟨π2, α, h1, h2, hαA⟩ := hlift_gammaL g
      obtain ⟨out, hout, houtA⟩ := ih fun p hp => hall p (List.mem_cons_of_mem _ hp)
      have hout' : List.mapM (fun π => (liftPGTo2M? D.incPG π).bind fun π2 =>
          liftPermViaInc? D.inc π2) rest = some out := hout
      exact ⟨α :: out, by
        unfold liftPGList?
        simp [h1, h2, hout'],
        fun x hx => (List.mem_cons.1 hx).elim (fun h => h ▸ hαA) (houtA x)⟩
  have hfPG_lift : ∃ frobGen, (liftPGTo2M? D.incPG (permV D.linePG (gFrame D.linePG kd)
      (opPow D.linePG (gFrame D.linePG kd) (charT D.linePG (gFrame D.linePG kd))))).bind (liftPermViaInc? D.inc) = some frobGen ∧
      frobGen ∈ G_A := by
    rw [permV_frob hPData p]
    obtain ⟨π2, α, h1, h2, hαA⟩ := hlift_gammaL ⟨coordAut (kd + 3) (Geometry.frobAut K p), coordAut_mem _ _⟩
    exact ⟨α, by rw [h1]; simpa using h2, hαA⟩
  have hgDiag_lift : ∃ diagGen, (liftPGTo2M? D.incPG (permV D.linePG (gFrame D.linePG kd)
      (opDiag D.linePG (gFrame D.linePG kd) (i0 kd) (findPrimBase D.linePG (gFrame D.linePG kd))))).bind (liftPermViaInc? D.inc) = some diagGen := by
    have hprim := verifyProjDualB_spec hver_ok
    have hgB : OnBase (LR D.linePG) (gFrame D.linePG kd).e (findPrimBase D.linePG (gFrame D.linePG kd)) := by
      have := hPData.base
      -- `gPrim ∈ baseList` directly from `verifyProjDualB = true`!
      unfold verifyProjDualB at hver_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hver_ok
      exact (mem_baseList D.linePG (gFrame D.linePG kd)).1 hver_ok.2.1.1
    have hg0 : σ (findPrimBase D.linePG (gFrame D.linePG kd)) ≠ 0 := by
      unfold verifyProjDualB at hver_ok
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hver_ok
      intro h0; exact hver_ok.2.1.2 (hPData.inj _ _ hgB hPData.zeroB (h0.trans hPData.zero.symm))
    rw [permV_diag hPData hgB hg0]
    obtain ⟨π2, α, h1, h2, -⟩ := hlift_gammaL _
    exact ⟨α, by rw [h1]; simpa using h2⟩
  -- Lift `dualSwap2M dualBij` via `γ_flag = flagGammaLHom M_sym⁻¹ * flagDual` (`γ_flag² = 1`)!
  let M_sym : GammaL K (Fin (kd + 3) → K) := dualGammaL h_base * h_base⁻¹
  have hM_dual : dualGammaL M_sym = M_sym⁻¹ := by
    dsimp only [M_sym]; rw [dualGammaL_mul, dualGammaL_invol, dualGammaL_inv, mul_inv_rev, inv_inv]
  let γ_flag : Perm (FlagGeom K (kd + 3) k isAnti) :=
    flagGammaLHom K (kd + 3) k isAnti M_sym⁻¹ * flagDual K (by omega) isAnti
  have hγ_flag_mem : γ_flag ∈ FlagPGammaLGamma K (kd + 3) k (by omega) isAnti :=
    (mem_FlagPGammaLGamma_iff (by omega) isAnti).2 (Or.inr ⟨M_sym⁻¹, rfl⟩)
  have hγ_flag_sq : γ_flag * γ_flag = 1 := by
    dsimp only [γ_flag]
    have hconj := flagDual_conj_flagGammaLHom (K := K) (d := kd + 3) (k := k) (by omega) isAnti M_sym⁻¹
    have hswap : flagDual K (by omega) isAnti * flagGammaLHom K (kd + 3) k isAnti M_sym⁻¹ =
        flagGammaLHom K (kd + 3) k isAnti (dualGammaL M_sym⁻¹) * flagDual K (by omega) isAnti := by
      calc flagDual K (by omega) isAnti * flagGammaLHom K (kd + 3) k isAnti M_sym⁻¹
          = (flagDual K (by omega) isAnti * flagGammaLHom K (kd + 3) k isAnti M_sym⁻¹ *
              (flagDual K (by omega) isAnti)⁻¹) * flagDual K (by omega) isAnti := by group
        _ = flagGammaLHom K (kd + 3) k isAnti (dualGammaL M_sym⁻¹) * flagDual K (by omega) isAnti := by rw [hconj]
    calc flagGammaLHom K (kd + 3) k isAnti M_sym⁻¹ * flagDual K (by omega) isAnti *
          (flagGammaLHom K (kd + 3) k isAnti M_sym⁻¹ * flagDual K (by omega) isAnti)
        = flagGammaLHom K (kd + 3) k isAnti M_sym⁻¹ *
            (flagDual K (by omega) isAnti * flagGammaLHom K (kd + 3) k isAnti M_sym⁻¹) *
            flagDual K (by omega) isAnti := by group
      _ = flagGammaLHom K (kd + 3) k isAnti M_sym⁻¹ *
            flagGammaLHom K (kd + 3) k isAnti (dualGammaL M_sym⁻¹) *
            (flagDual K (by omega) isAnti * flagDual K (by omega) isAnti) := by rw [hswap]; group
      _ = 1 := by
            rw [← map_mul, dualGammaL_inv, hM_dual, inv_inv, inv_mul_cancel, map_one,
              flagDual_mul_self K (d := kd + 3) (k := k) (by omega) isAnti, mul_one]
  let γ_n : Perm (Fin f.natDegree) := eF'.symm.permCongr γ_flag
  have hγ_n_mem : γ_n ∈ G_A := by simpa [γ_n, G_A, mem_tr, ← Equiv.permCongr_symm, Equiv.symm_symm, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using hγ_flag_mem
  have hγ_n_sq : γ_n * γ_n = 1 := by
    dsimp only [γ_n]
    rw [← Equiv.permCongr_mul, hγ_flag_sq]
    exact Equiv.permCongr_refl _
  have hγ_perm : permOnSubsetFamily D.B_all γ_n =
      dualSwap2M (findDualBij D.linePG (gFrame D.linePG kd) (findDualCoords D.linePG D.incPG (gFrame D.linePG kd))) := by
    let db := findDualBij D.linePG (gFrame D.linePG kd) (findDualCoords D.linePG D.incPG (gFrame D.linePG kd))
    have hds := dualSwap2M_spec hdualBij_bij
    ext j; by_cases hj : j.1 < D.M
    · have hj' : j = inl2M D.M ⟨j.1, hj⟩ := Fin.ext rfl
      rw [hj', hds.1]
      rw [← Fin.ext_iff]
      apply hGA_fam.1; dsimp only; rw [← permOnSubsetFamily_apply hGA_fam hγ_n_mem]
      simp only [hB_all_inl, hB_all_inr]
      ext r; simp only [Finset.mem_map, Equiv.coe_toEmbedding, List.mem_toFinset, hB1, hB2]
      have hM_P : ePGstar (db ⟨j.1, hj⟩) = projHom K _ M_sym (ePG ⟨j.1, hj⟩) := by
        have h1 : ePGstar (db ⟨j.1, hj⟩) = projHom K _ (dualGammaL h_base) (ιStar (db ⟨j.1, hj⟩)) := by simp [ιStar]
        rw [h1, hdualBij_spec, hePG_eq]
        dsimp only [K]
        simp [M_sym, map_mul, map_inv, hinv_apply]
      have hsub : mapSubmodule M_sym (ePG ⟨j.1, hj⟩).submodule = (ePGstar (db ⟨j.1, hj⟩)).submodule := by
        rw [hM_P]
        exact hprojSub M_sym (ePG ⟨j.1, hj⟩)
      have hperp : dotPerp (ePGstar (db ⟨j.1, hj⟩)).submodule =
          mapSubmodule M_sym⁻¹ (dotPerp (ePG ⟨j.1, hj⟩).submodule) := by
        rw [← hsub, ← mapSubmodule_dualGammaL_dotPerp, hM_dual]
      rw [hperp]
      constructor
      · rintro ⟨r0, hr0, rfl⟩
        have hγr : (eF' (γ_n r0)).1.2 = mapSubmodule M_sym⁻¹ (dotPerp (eF' r0).1.1) := by
          simp [γ_n, γ_flag, flagGammaLHom, flagDual]
        rw [hγr]; rintro _ ⟨v, hv, rfl⟩; exact ⟨v, dotPerp_antitone hr0 hv, rfl⟩
      · intro hr
        refine ⟨γ_n r, ?_, by rw [← Perm.mul_apply, hγ_n_sq]; rfl⟩
        have hγr : (eF' (γ_n r)).1.1 = mapSubmodule M_sym⁻¹ (dotPerp (eF' r).1.2) := by
          simp [γ_n, γ_flag, flagGammaLHom, flagDual]
        rw [hγr]
        have hle : mapSubmodule M_sym (ePG ⟨j.1, hj⟩).submodule ≤ dotPerp (eF' r).1.2 := by
          rw [hsub, ← dotPerp_dotPerp (ePGstar (db ⟨j.1, hj⟩)).submodule]
          exact dotPerp_antitone (by rwa [hperp])
        intro v hv
        have hv' : (M_sym : Perm _) v ∈ dotPerp (eF' r).1.2 := hle ⟨v, hv, rfl⟩
        exact ⟨(M_sym : Perm _) v, hv', Equiv.symm_apply_apply (M_sym : Perm _) v⟩
    · have hj' : j = inr2M D.M ⟨j.1 - D.M, by omega⟩ := Fin.ext (by dsimp [inr2M]; omega)
      rw [hj', hds.2.1]
      let P0 : Fin D.M := ((List.finRange D.M).find? fun P => db P == ⟨j.1 - D.M, by omega⟩).getD ⟨j.1 - D.M, by omega⟩
      have hdbP0 : db P0 = ⟨j.1 - D.M, by omega⟩ := hds.2.2.1 _
      have hinv_γ : permOnSubsetFamily D.B_all γ_n (inl2M D.M P0) = inr2M D.M (db P0) := by
        have h1 : permOnSubsetFamily D.B_all γ_n (inl2M D.M P0) = dualSwap2M db (inl2M D.M P0) := by
          -- Already proved above for every `inl2M D.M P`!
          apply hGA_fam.1; dsimp only; rw [← permOnSubsetFamily_apply hGA_fam hγ_n_mem, hds.1]
          simp only [hB_all_inl, hB_all_inr]
          ext r; simp only [Finset.mem_map, Equiv.coe_toEmbedding, List.mem_toFinset, hB1, hB2]
          have hM_P : ePGstar (db P0) = projHom K _ M_sym (ePG P0) := by
            have h1 : ePGstar (db P0) = projHom K _ (dualGammaL h_base) (ιStar (db P0)) := by simp [ιStar]
            rw [h1, hdualBij_spec, hePG_eq]
            dsimp only [K]
            simp [M_sym, map_mul, map_inv, hinv_apply]
          have hsub : mapSubmodule M_sym (ePG P0).submodule = (ePGstar (db P0)).submodule := by
            rw [hM_P]
            exact hprojSub M_sym (ePG P0)
          have hperp : dotPerp (ePGstar (db P0)).submodule = mapSubmodule M_sym⁻¹ (dotPerp (ePG P0).submodule) := by
            rw [← hsub, ← mapSubmodule_dualGammaL_dotPerp, hM_dual]
          rw [hperp]; constructor
          · rintro ⟨r0, hr0, rfl⟩
            have hγr : (eF' (γ_n r0)).1.2 = mapSubmodule M_sym⁻¹ (dotPerp (eF' r0).1.1) := by
              simp [γ_n, γ_flag, flagGammaLHom, flagDual]
            rw [hγr]; rintro _ ⟨v, hv, rfl⟩; exact ⟨v, dotPerp_antitone hr0 hv, rfl⟩
          · intro hr
            refine ⟨γ_n r, ?_, by rw [← Perm.mul_apply, hγ_n_sq]; rfl⟩
            have hγr : (eF' (γ_n r)).1.1 = mapSubmodule M_sym⁻¹ (dotPerp (eF' r).1.2) := by
              simp [γ_n, γ_flag, flagGammaLHom, flagDual]
            rw [hγr]
            have hle : mapSubmodule M_sym (ePG P0).submodule ≤ dotPerp (eF' r).1.2 := by
              rw [hsub, ← dotPerp_dotPerp (ePGstar (db P0)).submodule]
              exact dotPerp_antitone (by rwa [hperp])
            intro v hv; exact ⟨(M_sym : Perm _) v, hle ⟨v, hv, rfl⟩, Equiv.symm_apply_apply (M_sym : Perm _) v⟩
        rw [h1, hds.1]
      have hsq_act : permOnSubsetFamily D.B_all γ_n * permOnSubsetFamily D.B_all γ_n = 1 := by
        have hmul_n : permOnSubsetFamily D.B_all (γ_n * γ_n) =
            permOnSubsetFamily D.B_all γ_n * permOnSubsetFamily D.B_all γ_n := by
          ext k
          refine congrArg Fin.val (hGA_fam.1 ?_)
          have h12 := permOnSubsetFamily_apply hGA_fam (G_A.mul_mem hγ_n_mem hγ_n_mem) k
          have h2 := permOnSubsetFamily_apply hGA_fam hγ_n_mem k
          have h1 := permOnSubsetFamily_apply hGA_fam hγ_n_mem (permOnSubsetFamily D.B_all γ_n k)
          have hcomp : (D.B_all k).toFinset.map (γ_n * γ_n).toEmbedding =
              ((D.B_all k).toFinset.map γ_n.toEmbedding).map γ_n.toEmbedding := by
            rw [Finset.map_map]; rfl
          have hcomp' := hcomp
          rw [h2, h1] at hcomp'
          exact h12.symm.trans hcomp'
        have hone : permOnSubsetFamily D.B_all (1 : Perm (Fin f.natDegree)) = 1 := by
          ext k
          refine congrArg Fin.val (hGA_fam.1 ?_)
          have h12 := permOnSubsetFamily_apply hGA_fam (G_A.one_mem) k
          have h1 : (D.B_all k).toFinset.map (1 : Perm (Fin f.natDegree)).toEmbedding = (D.B_all k).toFinset := by
            ext z
            simp only [Finset.mem_map, Equiv.coe_toEmbedding]
            exact ⟨fun ⟨u, hu, he⟩ => by simp only [Perm.coe_one, id_eq] at he; exact he ▸ hu,
              fun hz => ⟨z, hz, rfl⟩⟩
          exact h12.symm.trans h1
        rw [← hmul_n, hγ_n_sq, hone]
      conv_lhs => rw [← hdbP0]
      conv_rhs => rw [← hdbP0]
      rw [hds.2.2.2 P0]
      rw [← hinv_γ, ← Perm.mul_apply, hsq_act]
      rfl
  obtain ⟨tGens, htGens, htA⟩ := htPG_lift
  obtain ⟨dGens, hdGens, hdA⟩ := hdPG_lift
  obtain ⟨frobGen, hfrobGen, hfA⟩ := hfPG_lift
  obtain ⟨diagGen, hdiagGen⟩ := hgDiag_lift
  have hγ_lift : liftPermViaInc? D.inc (dualSwap2M (findDualBij D.linePG (gFrame D.linePG kd)
      (findDualCoords D.linePG D.incPG (gFrame D.linePG kd)))) = some γ_n :=
    hγ_perm ▸ hlift_spec.2 γ_n hγ_n_mem
  rw [htGens, hdGens, hfrobGen, hdiagGen, hγ_lift]; dsimp only
  -- Step 4: `subsetFamilyResolventP` succeeds and passes `facs.length = 1`, `blockOK`, `incOrbOK`, `primOK`!
  obtain ⟨H2M, b2M, hres⟩ := subsetFamilyResolventP_complete hO hg (2 * D.M) D.B_all hG_fam
  have hguard : (γ_n * γ_n != 1) = false := by simp [hγ_n_sq]
  simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.run_bind, hres]
  obtain ⟨cR, hvR, hHR, hHm, hHs, hdeg, hLab, hGalH⟩ :=
    subsetFamilyResolventP_galois_hom hO hg (2 * D.M) D.B_all hG_fam hres
  let ℓ2 : Labelling H2M := labelOfProd hvR hHR
  have hgal_eq : ∀ π : Perm (Fin H2M.natDegree), π ∈ GalLab H2M ℓ2 ↔
      ∃ α ∈ GalLab f ℓ, π = Equiv.permCongr (finCongr hdeg).symm (permOnSubsetFamily D.B_all α) :=
    fun π => by simpa [ℓ2] using hGalH π
  rw [dite_eq_left hdeg]
  -- `GalLab f ℓ` acts transitively on `Fin (2 * D.M)` (via `FlagPSL` on `PG` + a duality element in `GalLab f ℓ`)!
  have hact_gammaL : ∀ (g : GammaL K (Fin (kd + 3) → K)),
      let α : Perm (Fin f.natDegree) := eF'.symm.permCongr (flagGammaLHom K (kd + 3) k isAnti g)
      α ∈ G_A ∧
      (∀ P : Fin D.M, permOnSubsetFamily D.B_all α (inl2M D.M P) = inl2M D.M (ePG.symm (projHom K _ g (ePG P)))) ∧
      (∀ Q : Fin D.M, permOnSubsetFamily D.B_all α (inr2M D.M Q) = inr2M D.M (ePGstar.symm (projHom K _ (dualGammaL g) (ePGstar Q)))) := by
    intro g; let α := eF'.symm.permCongr (flagGammaLHom K (kd + 3) k isAnti g)
    have hα : α ∈ G_A := by
      have hmem : ((flagGammaLHom K (kd + 3) k isAnti) g) ∈ FlagPGammaLGamma K (kd + 3) k (by omega) isAnti :=
        Subgroup.mem_sup_left ⟨g, rfl⟩
      simpa [α, G_A, mem_tr, ← Equiv.permCongr_symm, Equiv.symm_symm, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using hmem
    refine ⟨hα, fun P => ?_, fun Q => ?_⟩
    · apply hGA_fam.1; dsimp only; rw [← permOnSubsetFamily_apply hGA_fam hα]
      ext r; simp only [Finset.mem_map, Equiv.coe_toEmbedding, List.mem_toFinset, FlagKData.B_all, Fin.eta,
        inl2M, P.2, (ePG.symm _).2, Fin.eta, ↓reduceDIte, hB1, Equiv.apply_symm_apply]
      have hsub : mapSubmodule g (ePG P).submodule = (projHom K _ g (ePG P)).submodule :=
        hprojSub g (ePG P)
      rw [← hsub]; constructor
      · rintro ⟨r0, hr0, rfl⟩; have h1 : (eF' (α r0)).1.1 = mapSubmodule g (eF' r0).1.1 := by simp [α, flagGammaLHom]
        rw [h1]; rintro _ ⟨v, hv, rfl⟩; exact ⟨v, hr0 hv, rfl⟩
      · intro hr; refine ⟨α⁻¹ r, ?_, α.apply_symm_apply r⟩
        have h1 : (eF' (α⁻¹ r)).1.1 = mapSubmodule g⁻¹ (eF' r).1.1 := by
          have hαinv : α⁻¹ = eF'.symm.permCongr ((flagGammaLHom K (kd + 3) k isAnti g)⁻¹) := by
            show (eF'.symm.permCongr (flagGammaLHom K (kd + 3) k isAnti g))⁻¹
              = eF'.symm.permCongr ((flagGammaLHom K (kd + 3) k isAnti g)⁻¹)
            exact hpc_inv eF' _
          rw [hαinv, ← map_inv]
          simp [flagGammaLHom]
        rw [h1]; intro v hv; exact ⟨(g : Perm _) v, hr ⟨v, hv, rfl⟩, Equiv.symm_apply_apply (g : Perm _) v⟩
    · apply hGA_fam.1; dsimp only; rw [← permOnSubsetFamily_apply hGA_fam hα]
      have hidx2 : D.M + (ePGstar.symm (((projHom K (Fin (kd + 3) → K)) (dualGammaL g)) (ePGstar Q))).1 - D.M
          = (ePGstar.symm (((projHom K (Fin (kd + 3) → K)) (dualGammaL g)) (ePGstar Q))).1 :=
        Nat.add_sub_cancel_left _ _
      have hlt2 : ¬ D.M + (ePGstar.symm (((projHom K (Fin (kd + 3) → K)) (dualGammaL g)) (ePGstar Q))).1 < D.M := by
        omega
      ext r; simp only [Finset.mem_map, Equiv.coe_toEmbedding, List.mem_toFinset, FlagKData.B_all, Fin.eta,
        inr2M, show ¬ D.M + Q.1 < D.M by omega, hlt2,
        ↓reduceDIte, show D.M + Q.1 - D.M = Q.1 by omega, hidx2,
        hB2, Equiv.apply_symm_apply]
      have hsub : mapSubmodule (dualGammaL g) (ePGstar Q).submodule = (projHom K _ (dualGammaL g) (ePGstar Q)).submodule :=
        hprojSub (dualGammaL g) (ePGstar Q)
      have hperp : dotPerp (projHom K _ (dualGammaL g) (ePGstar Q)).submodule =
          mapSubmodule g (dotPerp (ePGstar Q).submodule) := by
        rw [← hsub, ← mapSubmodule_dualGammaL_dotPerp (dualGammaL g), dualGammaL_invol]
      rw [hperp]; constructor
      · rintro ⟨r0, hr0, rfl⟩; have h1 : (eF' (α r0)).1.2 = mapSubmodule g (eF' r0).1.2 := by simp [α, flagGammaLHom]
        rw [h1]; rintro _ ⟨v, hv, rfl⟩; exact ⟨v, hr0 hv, rfl⟩
      · intro hr; refine ⟨α⁻¹ r, ?_, α.apply_symm_apply r⟩
        have h1 : (eF' (α⁻¹ r)).1.2 = mapSubmodule g⁻¹ (eF' r).1.2 := by
          have hαinv : α⁻¹ = eF'.symm.permCongr ((flagGammaLHom K (kd + 3) k isAnti g)⁻¹) := by
            show (eF'.symm.permCongr (flagGammaLHom K (kd + 3) k isAnti g))⁻¹
              = eF'.symm.permCongr ((flagGammaLHom K (kd + 3) k isAnti g)⁻¹)
            exact hpc_inv eF' _
          rw [hαinv, ← map_inv]
          simp [flagGammaLHom]
        rw [h1]; rintro _ ⟨v, hv, rfl⟩; obtain ⟨w, hw, hwg⟩ := hr hv
        have this : gammaSemilinear g⁻¹ (gammaSemilinear g w) = w :=
          Equiv.symm_apply_apply (g : Perm (Fin (kd + 3) → K)) w
        rw [← hwg, this]; exact hw
  have hact_dual : ∀ (g : GammaL K (Fin (kd + 3) → K)),
      let α : Perm (Fin f.natDegree) := eF'.symm.permCongr (flagGammaLHom K (kd + 3) k isAnti g * flagDual K (by omega) isAnti)
      α ∈ G_A ∧
      (∀ P : Fin D.M, permOnSubsetFamily D.B_all α (inl2M D.M P) = inr2M D.M (ePGstar.symm (projHom K _ (dualGammaL g) (ePG P)))) ∧
      (∀ Q : Fin D.M, permOnSubsetFamily D.B_all α (inr2M D.M Q) = inl2M D.M (ePG.symm (projHom K _ g (ePGstar Q)))) := by
    intro g; let α := eF'.symm.permCongr (flagGammaLHom K (kd + 3) k isAnti g * flagDual K (by omega) isAnti)
    have hα : α ∈ G_A := by simpa [α, G_A, mem_tr, ← Equiv.permCongr_symm, Equiv.symm_symm, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using ((mem_FlagPGammaLGamma_iff (by omega) isAnti).2 (Or.inr ⟨g, rfl⟩))
    refine ⟨hα, fun P => ?_, fun Q => ?_⟩
    · apply hGA_fam.1; dsimp only; rw [← permOnSubsetFamily_apply hGA_fam hα]
      have hidx2 : D.M + (ePGstar.symm (((projHom K (Fin (kd + 3) → K)) (dualGammaL g)) (ePG P))).1 - D.M
          = (ePGstar.symm (((projHom K (Fin (kd + 3) → K)) (dualGammaL g)) (ePG P))).1 :=
        Nat.add_sub_cancel_left _ _
      have hlt2 : ¬ D.M + (ePGstar.symm (((projHom K (Fin (kd + 3) → K)) (dualGammaL g)) (ePG P))).1 < D.M := by
        omega
      ext r; simp only [Finset.mem_map, Equiv.coe_toEmbedding, List.mem_toFinset, FlagKData.B_all, Fin.eta,
        inl2M, inr2M, P.2, hlt2, ↓reduceDIte,
        hidx2, hB1, hB2, Equiv.apply_symm_apply]
      have hsub : mapSubmodule (dualGammaL g) (ePG P).submodule = (projHom K _ (dualGammaL g) (ePG P)).submodule :=
        hprojSub (dualGammaL g) (ePG P)
      have hperp : dotPerp (projHom K _ (dualGammaL g) (ePG P)).submodule =
          mapSubmodule g (dotPerp (ePG P).submodule) := by
        rw [← hsub, ← mapSubmodule_dualGammaL_dotPerp (dualGammaL g), dualGammaL_invol]
      rw [hperp]; constructor
      · rintro ⟨r0, hr0, rfl⟩
        have h1 : (eF' (α r0)).1.2 = mapSubmodule g (dotPerp (eF' r0).1.1) := by simp [α, flagGammaLHom, flagDual]
        rw [h1]; rintro _ ⟨v, hv, rfl⟩; exact ⟨v, dotPerp_antitone hr0 hv, rfl⟩
      · intro hr; refine ⟨α⁻¹ r, ?_, α.apply_symm_apply r⟩
        have hαinv : α⁻¹ = eF'.symm.permCongr (flagDual K (by omega) isAnti * flagGammaLHom K (kd + 3) k isAnti g⁻¹) := by
          show (eF'.symm.permCongr (flagGammaLHom K (kd + 3) k isAnti g * flagDual K (by omega) isAnti))⁻¹
            = eF'.symm.permCongr (flagDual K (by omega) isAnti * flagGammaLHom K (kd + 3) k isAnti g⁻¹)
          rw [hpc_inv, mul_inv_rev, flagDual_inv, ← map_inv]
        have h1 : (eF' (α⁻¹ r)).1.1 = dotPerp (mapSubmodule g⁻¹ (eF' r).1.2) := by
          rw [hαinv]; simp [flagGammaLHom, flagDual]
        rw [h1, ← mapSubmodule_dualGammaL_dotPerp, dualGammaL_inv]
        have hle : (projHom K _ (dualGammaL g) (ePG P)).submodule ≤ dotPerp (eF' r).1.2 := by
          rw [← dotPerp_dotPerp (projHom K _ (dualGammaL g) (ePG P)).submodule]
          exact dotPerp_antitone (by rwa [hperp])
        intro v hv; exact ⟨(dualGammaL g : Perm _) v, hle (hsub ▸ ⟨v, hv, rfl⟩), Equiv.symm_apply_apply (dualGammaL g : Perm _) v⟩
    · apply hGA_fam.1; dsimp only; rw [← permOnSubsetFamily_apply hGA_fam hα]
      ext r; simp only [Finset.mem_map, Equiv.coe_toEmbedding, List.mem_toFinset, FlagKData.B_all, Fin.eta,
        inl2M, inr2M, show ¬ D.M + Q.1 < D.M by omega, (ePG.symm _).2, ↓reduceDIte,
        show D.M + Q.1 - D.M = Q.1 by omega, hB1, hB2, Equiv.apply_symm_apply]
      have hsub : mapSubmodule g (ePGstar Q).submodule = (projHom K _ g (ePGstar Q)).submodule :=
        hprojSub g (ePGstar Q)
      rw [← hsub]; constructor
      · rintro ⟨r0, hr0, rfl⟩
        have h1 : (eF' (α r0)).1.1 = mapSubmodule g (dotPerp (eF' r0).1.2) := by simp [α, flagGammaLHom, flagDual]
        rw [h1]; rintro _ ⟨v, hv, rfl⟩
        exact ⟨v, by rw [← dotPerp_dotPerp (ePGstar Q).submodule] at hv; exact dotPerp_antitone hr0 hv, rfl⟩
      · intro hr; refine ⟨α⁻¹ r, ?_, α.apply_symm_apply r⟩
        have hαinv : α⁻¹ = eF'.symm.permCongr (flagDual K (by omega) isAnti * flagGammaLHom K (kd + 3) k isAnti g⁻¹) := by
          show (eF'.symm.permCongr (flagGammaLHom K (kd + 3) k isAnti g * flagDual K (by omega) isAnti))⁻¹
            = eF'.symm.permCongr (flagDual K (by omega) isAnti * flagGammaLHom K (kd + 3) k isAnti g⁻¹)
          rw [hpc_inv, mul_inv_rev, flagDual_inv, ← map_inv]
        have h1 : (eF' (α⁻¹ r)).1.2 = dotPerp (mapSubmodule g⁻¹ (eF' r).1.1) := by
          rw [hαinv]; simp [flagGammaLHom, flagDual]
        rw [h1]
        have hle : (ePGstar Q).submodule ≤ mapSubmodule g⁻¹ (eF' r).1.1 := fun v hv =>
          ⟨(g : Perm _) v, hr ⟨v, hv, rfl⟩, Equiv.symm_apply_apply (g : Perm _) v⟩
        exact dotPerp_antitone hle
  -- Extract a duality element `α_d ∈ GalLab f ℓ` (exists since `¬ tr eF' (GalLab f ℓ) ≤ FlagPGammaL`)!
  have hdual_G : ∃ (g_d : GammaL K (Fin (kd + 3) → K)),
      eF'.symm.permCongr (flagGammaLHom K (kd + 3) k isAnti g_d * flagDual K (by omega) isAnti) ∈ GalLab f ℓ := by
    have hnot : ∃ x ∈ tr eF' (GalLab f ℓ), x ∉ FlagPGammaL K (kd + 3) k isAnti := by
      by_contra h; push Not at h; exact hN' h
    obtain ⟨x, hxG, hxN⟩ := hnot
    rcases (mem_FlagPGammaLGamma_iff (by omega) isAnti).1 (hA' hxG) with ⟨g, rfl⟩ | ⟨g, rfl⟩
    · exact absurd ⟨g, rfl⟩ hxN
    · exact ⟨g, by simpa [mem_tr] using hxG⟩
  obtain ⟨g_d, hg_d_G⟩ := hdual_G
  -- `M ≥ 2` and `GalLab H2M ℓ2` is transitive on `Fin H2M.natDegree` ⇒ `(factorQP H2M).run O` has length 1!
  have hM2 : 2 ≤ D.M := by
    have h1 := Nat.card_congr ePG
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, card_PG_eq_qBinom,
      Fintype.card_eq_nat_card, GaloisField.card p e (by omega)] at h1
    have hq2 : 2 ≤ p ^ e := by
      have := Fintype.one_lt_card (α := K)
      rw [Fintype.card_eq_nat_card, GaloisField.card p e (by omega)] at this; omega
    rw [h1]; calc 2 ≤ p ^ e := hq2
      _ ≤ p ^ e + 1 := by omega
      _ = qBinom (p ^ e) 2 1 := by rw [qBinom_one_eq_sum]; simp [Finset.sum_range_succ]; omega
      _ ≤ qBinom (p ^ e) (kd + 3) 1 := le_of_lt (qBinom_one_strictMono hq2 (by omega))
  have hPG_trans : ∀ P₁ P₂ : Fin D.M, ∃ π ∈ GalLab f ℓ, permOnSubsetFamily D.B_all π (inl2M D.M P₁) = inl2M D.M P₂ := by
    intro P₁ P₂
    by_cases h12 : P₁ = P₂
    · subst h12; exact ⟨1, (GalLab f ℓ).one_mem, by rw [hperm_one]; rfl⟩
    · obtain ⟨g, hgSL, hgP, _⟩ := sl_twoTrans_PG (by omega) (ePG.injective.ne h12) (ePG.injective.ne (Ne.symm h12))
      let α := eF'.symm.permCongr (flagGammaLHom K (kd + 3) k isAnti g)
      have hαG : α ∈ GalLab f ℓ := by
        have : flagGammaLHom K (kd + 3) k isAnti g ∈ tr eF' (GalLab f ℓ) := hS' ⟨g, hgSL, rfl⟩
        simpa [α, mem_tr] using this
      refine ⟨α, hαG, ?_⟩
      rw [(hact_gammaL g).2.1 P₁, hgP, Equiv.symm_apply_apply]
  have h2M_trans : ∀ x y : Fin (2 * D.M), ∃ π ∈ GalLab f ℓ, permOnSubsetFamily D.B_all π x = y := by
    -- Suffices to move any `x` to `inl2M D.M ⟨0, D.hM⟩`!
    have hto0 : ∀ x : Fin (2 * D.M), ∃ π ∈ GalLab f ℓ, permOnSubsetFamily D.B_all π x = inl2M D.M ⟨0, D.hM⟩ := by
      intro x; by_cases hx : x.1 < D.M
      · have hx' : x = inl2M D.M ⟨x.1, hx⟩ := Fin.ext rfl
        rw [hx']; exact hPG_trans ⟨x.1, hx⟩ ⟨0, D.hM⟩
      · have hx' : x = inr2M D.M ⟨x.1 - D.M, by omega⟩ := Fin.ext (by dsimp [inr2M]; omega)
        rw [hx']
        let α_d := eF'.symm.permCongr (flagGammaLHom K (kd + 3) k isAnti g_d * flagDual K (by omega) isAnti)
        let P' := ePG.symm (projHom K _ g_d (ePGstar ⟨x.1 - D.M, by omega⟩))
        obtain ⟨π1, hπ1, hP'⟩ := hPG_trans P' ⟨0, D.hM⟩
        refine ⟨π1 * α_d, (GalLab f ℓ).mul_mem hπ1 hg_d_G, ?_⟩
        have hmul := (subsetFamilyHom ℓ hG_fam).map_mul ⟨π1, hπ1⟩ ⟨α_d, hg_d_G⟩
        change (subsetFamilyHom ℓ hG_fam (⟨π1, hπ1⟩ * ⟨α_d, hg_d_G⟩)) _ = _
        rw [hmul, Perm.mul_apply]
        change permOnSubsetFamily D.B_all π1 (permOnSubsetFamily D.B_all α_d _) = _
        rw [(hact_dual g_d).2.2, hP']
    intro x y
    obtain ⟨π1, hπ1, hx⟩ := hto0 x; obtain ⟨π2, hπ2, hy⟩ := hto0 y
    refine ⟨π2⁻¹ * π1, (GalLab f ℓ).mul_mem ((GalLab f ℓ).inv_mem hπ2) hπ1, ?_⟩
    have hmul := (subsetFamilyHom ℓ hG_fam).map_mul ⟨π2⁻¹, (GalLab f ℓ).inv_mem hπ2⟩ ⟨π1, hπ1⟩
    change (subsetFamilyHom ℓ hG_fam (⟨π2⁻¹, (GalLab f ℓ).inv_mem hπ2⟩ * ⟨π1, hπ1⟩)) x = y
    rw [hmul, Perm.mul_apply]
    have hinv := (subsetFamilyHom ℓ hG_fam).map_inv ⟨π2, hπ2⟩
    change permOnSubsetFamily D.B_all π2⁻¹ (permOnSubsetFamily D.B_all π1 x) = y
    rw [hx, ← hy]
    change (subsetFamilyHom ℓ hG_fam ⟨π2, hπ2⟩⁻¹) ((subsetFamilyHom ℓ hG_fam ⟨π2, hπ2⟩) y) = y
    rw [map_inv, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
  have hirr : Irreducible H2M := by
    refine GaloisGroups.irreducible_of_transitive hvR hHR (by have := D.hM; omega) fun x y => ?_
    obtain ⟨π, hπ, hxy⟩ := h2M_trans (Fin.cast hdeg x) (Fin.cast hdeg y)
    refine ⟨(finCongr hdeg).symm.permCongr (permOnSubsetFamily D.B_all π), (hgal_eq _).2 ⟨π, hπ, rfl⟩, ?_⟩
    change (finCongr hdeg).symm (permOnSubsetFamily D.B_all π (Fin.cast hdeg x)) = y
    rw [hxy]; simp
  have hg2 : GoodInput H2M b2M ℓ2 := ⟨hHm, hirr, hLab⟩
  have hfac_len : ((Core.factorQP H2M).run O).length = 1 := by
    obtain ⟨hF1, hF2⟩ := hO.lll H2M hHm
    cases hf : (Core.factorQP H2M).run O with
    | nil =>
      rw [← show (Core.factorQP H2M).run O = ansFactorQ O H2M from rfl, hf, List.prod_nil] at hF2
      exact absurd (hF2 ▸ isUnit_one) hirr.not_isUnit
    | cons q1 rest =>
      cases rest with
      | nil => rfl
      | cons q2 rest' =>
        exfalso
        rw [← show (Core.factorQP H2M).run O = ansFactorQ O H2M from rfl, hf, List.prod_cons] at hF2
        have hu := hirr.isUnit_or_isUnit hF2.symm
        have hf' : ansFactorQ O H2M = q1 :: q2 :: rest' := hf
        have hq1_irr := (hF1 q1 (hf' ▸ List.mem_cons_self)).2
        have hq2_irr := (hF1 q2 (hf' ▸ List.mem_cons_of_mem _ List.mem_cons_self)).2
        rcases hu with hu1 | hu2
        · exact hq1_irr.not_isUnit hu1
        · rw [List.prod_cons] at hu2
          exact hq2_irr.not_isUnit (isUnit_of_mul_isUnit_left hu2)
  simp only [Prog.run_bind, hfac_len, Bool.false_eq_true, ↓reduceIte]
  -- Check `blockOK`, `incOrbOK`, `primOK` using `tupleOrbFastP_block_closed hO hg2 2`!
  have hbc := tupleOrbFastP_block_closed hO hg2 2
  have hcov := (tupleOrbFastP_spec hO hg2 2).1
  set orbs2 : List (List (Fin 2 ↪ Fin H2M.natDegree)) := (tupleOrbFastP H2M b2M 2).run O
  have hmem_gal2 : ∀ π ∈ GalLab H2M ℓ2, ∃ α ∈ GalLab f ℓ,
      ∀ x : Fin H2M.natDegree, Fin.cast hdeg (π x) = permOnSubsetFamily D.B_all α (Fin.cast hdeg x) := by
    intro π hπ
    obtain ⟨α, hα, rfl⟩ := (hgal_eq π).1 hπ
    refine ⟨α, hα, fun x => ?_⟩
    simp [Equiv.permCongr_apply]
  have hblockOK : orbs2.all (fun (B : List (Fin 2 ↪ Fin H2M.natDegree)) =>
        !(B.any (fun t => decide ((t 0).1 < D.M) == decide ((t 1).1 < D.M)) &&
          B.any (fun t => decide ((t 0).1 < D.M) != decide ((t 1).1 < D.M)))) = true := by
    rw [List.all_eq_true]; intro B hB
    rw [Bool.not_eq_true']
    by_contra hcon
    rw [Bool.eq_false_iff, ne_eq, not_not] at hcon
    rw [Bool.and_eq_true, List.any_eq_true, List.any_eq_true] at hcon
    obtain ⟨⟨t1, ht1, hs1⟩, ⟨t2, ht2, hs2⟩⟩ := hcon
    have hs2' : decide ((t2 0).1 < D.M) ≠ decide ((t2 1).1 < D.M) := by simpa using hs2
    obtain ⟨π, hπ, hπeq⟩ := (hbc B hB t1 ht1 t2).1 ht2
    obtain ⟨α, hαG, hαact⟩ := hmem_gal2 π hπ
    have ht0 : Fin.cast hdeg (t2 0) = permOnSubsetFamily D.B_all α (Fin.cast hdeg (t1 0)) := by
      rw [← hαact (t1 0)]
      exact (congrArg (Fin.cast hdeg) (congrArg (fun e : Fin 2 ↪ _ => e 0) hπeq)).symm
    have ht1' : Fin.cast hdeg (t2 1) = permOnSubsetFamily D.B_all α (Fin.cast hdeg (t1 1)) := by
      rw [← hαact (t1 1)]
      exact (congrArg (Fin.cast hdeg) (congrArg (fun e : Fin 2 ↪ _ => e 1) hπeq)).symm
    have hside_pres : ∀ a b : Fin (2 * D.M),
        decide ((permOnSubsetFamily D.B_all α a).1 < D.M) = decide ((permOnSubsetFamily D.B_all α b).1 < D.M) ↔
        decide (a.1 < D.M) = decide (b.1 < D.M) := by
      have hαA : eF'.permCongr α ∈ FlagPGammaLGamma K (kd + 3) k (by omega) isAnti :=
        hA' (by simpa [mem_tr, ← Equiv.permCongr_symm, Equiv.symm_symm,
          Equiv.symm_apply_apply, Equiv.apply_symm_apply] using hαG)
      rcases (mem_FlagPGammaLGamma_iff (by omega) isAnti).1 hαA with ⟨g, hg⟩ | ⟨g, hg⟩
      · have hαeq : α = eF'.symm.permCongr (flagGammaLHom K (kd + 3) k isAnti g) := by
          refine Equiv.ext fun r => eF'.eq_symm_apply.2 ?_ <;>
            simpa using congrArg (fun p : Perm _ => p (eF' r)) hg
        intro a b; rw [hαeq]
        have ha : decide ((permOnSubsetFamily D.B_all (eF'.symm.permCongr (flagGammaLHom K (kd + 3) k isAnti g)) a).1 < D.M) = decide (a.1 < D.M) := by
          by_cases h : a.1 < D.M
          · rw [show a = inl2M D.M ⟨a.1, h⟩ from Fin.ext rfl, (hact_gammaL g).2.1]; simp [inl2M, h]
          · rw [show a = inr2M D.M ⟨a.1 - D.M, by omega⟩ from Fin.ext (by dsimp [inr2M]; omega), (hact_gammaL g).2.2]
            simp [inr2M, h, show ¬ D.M + (ePGstar.symm _).1 < D.M by omega]
        have hb : decide ((permOnSubsetFamily D.B_all (eF'.symm.permCongr (flagGammaLHom K (kd + 3) k isAnti g)) b).1 < D.M) = decide (b.1 < D.M) := by
          by_cases h : b.1 < D.M
          · rw [show b = inl2M D.M ⟨b.1, h⟩ from Fin.ext rfl, (hact_gammaL g).2.1]; simp [inl2M, h]
          · rw [show b = inr2M D.M ⟨b.1 - D.M, by omega⟩ from Fin.ext (by dsimp [inr2M]; omega), (hact_gammaL g).2.2]
            simp [inr2M, h, show ¬ D.M + (ePGstar.symm _).1 < D.M by omega]
        rw [ha, hb]
      · have hαeq : α = eF'.symm.permCongr (flagGammaLHom K (kd + 3) k isAnti g * flagDual K (by omega) isAnti) := by
          refine Equiv.ext fun r => eF'.eq_symm_apply.2 ?_ <;>
            simpa using congrArg (fun p : Perm _ => p (eF' r)) hg
        intro a b; rw [hαeq]
        have ha : decide ((permOnSubsetFamily D.B_all (eF'.symm.permCongr (flagGammaLHom K (kd + 3) k isAnti g * flagDual K (by omega) isAnti)) a).1 < D.M) = !decide (a.1 < D.M) := by
          by_cases h : a.1 < D.M
          · rw [show a = inl2M D.M ⟨a.1, h⟩ from Fin.ext rfl, (hact_dual g).2.1]
            simp [inl2M, inr2M, h, show ¬ D.M + (ePGstar.symm _).1 < D.M by omega]
          · rw [show a = inr2M D.M ⟨a.1 - D.M, by omega⟩ from Fin.ext (by dsimp [inr2M]; omega), (hact_dual g).2.2]
            simp [inl2M, inr2M, h]
        have hb : decide ((permOnSubsetFamily D.B_all (eF'.symm.permCongr (flagGammaLHom K (kd + 3) k isAnti g * flagDual K (by omega) isAnti)) b).1 < D.M) = !decide (b.1 < D.M) := by
          by_cases h : b.1 < D.M
          · rw [show b = inl2M D.M ⟨b.1, h⟩ from Fin.ext rfl, (hact_dual g).2.1]
            simp [inl2M, inr2M, h, show ¬ D.M + (ePGstar.symm _).1 < D.M by omega]
          · rw [show b = inr2M D.M ⟨b.1 - D.M, by omega⟩ from Fin.ext (by dsimp [inr2M]; omega), (hact_dual g).2.2]
            simp [inl2M, inr2M, h]
        rw [ha, hb]; cases decide (a.1 < D.M) <;> cases decide (b.1 < D.M) <;> simp
    have hcontra := (hside_pres (Fin.cast hdeg (t1 0)) (Fin.cast hdeg (t1 1))).2 (by simpa using hs1)
    rw [← ht0, ← ht1'] at hcontra
    exact hs2' (by simpa using hcontra)
  have hincOrbOK : orbs2.any (fun (B : List (Fin 2 ↪ Fin H2M.natDegree)) =>
      !B.isEmpty && B.all (fun t =>
        let x := Fin.cast hdeg (t 0); let y := Fin.cast hdeg (t 1)
        if hx : x.1 < D.M then if hy : y.1 < D.M then false else D.incPG ⟨x.1, hx⟩ ⟨y.1 - D.M, by omega⟩
        else if hy : y.1 < D.M then D.incPG ⟨y.1, hy⟩ ⟨x.1 - D.M, by omega⟩ else false) &&
      (List.finRange D.M).all fun P => (List.finRange D.M).all fun Q =>
        !D.incPG P Q || B.any fun t => (t 0).1 == P.1 && (t 1).1 == D.M + Q.1) = true := by
    -- Pick an incident pair `(P₀, Q₀)` (`e₀, e₁`), take its `orbs2` block `B₀`!
    have he0_ne : (Pi.single ⟨0, by omega⟩ (1 : K) : Fin (kd + 3) → K) ≠ 0 := fun h =>
      one_ne_zero (α := K) (by simpa using congrFun h ⟨0, by omega⟩)
    have he1_ne : (Pi.single ⟨1, by omega⟩ (1 : K) : Fin (kd + 3) → K) ≠ 0 := fun h =>
      one_ne_zero (α := K) (by simpa using congrFun h ⟨1, by omega⟩)
    let P₀ : Fin D.M := ePG.symm (Projectivization.mk K (Pi.single ⟨0, by omega⟩ 1) he0_ne)
    let Q₀ : Fin D.M := ePGstar.symm (Projectivization.mk K (Pi.single ⟨1, by omega⟩ 1) he1_ne)
    have hinc0 : dotInc (ePG P₀) (ePGstar Q₀) := by
      simp only [P₀, Q₀, Equiv.apply_symm_apply]
      rw [dotInc_mk_iff he0_ne he1_ne, dotBilin_apply]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (kd + 3))]
      · simp [Pi.single_eq_of_ne (show (⟨0, by omega⟩ : Fin (kd + 3)) ≠ ⟨1, by omega⟩ by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
      · intro i _ hi; rw [Pi.single_eq_of_ne hi, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    let t0 : Fin 2 ↪ Fin H2M.natDegree :=
      ⟨fun i => Fin.cast hdeg.symm (if i = 0 then inl2M D.M P₀ else inr2M D.M Q₀),
       fun i j h => by
         have h' := congrArg Fin.val h
         fin_cases i <;> fin_cases j <;> simp_all [inl2M, inr2M]; all_goals omega⟩
    obtain ⟨B0, hB0_mem, ht0_mem⟩ := hcov t0
    rw [List.any_eq_true]; refine ⟨B0, hB0_mem, ?_⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
      List.mem_finRange, true_implies, Bool.or_eq_true, Bool.eq_false_iff, List.any_eq_true, beq_iff_eq]
    refine ⟨⟨?_, fun t ht => ?_⟩, fun P Q => ?_⟩
    · rw [← Bool.eq_false_iff, List.isEmpty_eq_false_iff]
      exact List.ne_nil_of_mem ht0_mem
    · obtain ⟨π, hπ, hπeq⟩ := (hbc B0 hB0_mem t0 ht0_mem t).1 ht
      obtain ⟨α, hαG, hαact⟩ := hmem_gal2 π hπ
      have hαA : eF'.permCongr α ∈ FlagPGammaLGamma K (kd + 3) k (by omega) isAnti :=
        hA' (by simpa [mem_tr, ← Equiv.permCongr_symm, Equiv.symm_symm,
          Equiv.symm_apply_apply, Equiv.apply_symm_apply] using hαG)
      have ht00 : (t0 : Fin 2 → Fin H2M.natDegree) 0 = Fin.cast hdeg.symm (inl2M D.M P₀) := rfl
      have ht01 : (t0 : Fin 2 → Fin H2M.natDegree) 1 = Fin.cast hdeg.symm (inr2M D.M Q₀) := rfl
      have ht0_0 : Fin.cast hdeg (t 0) = permOnSubsetFamily D.B_all α (inl2M D.M P₀) := by
        have := congrArg (Fin.cast hdeg) (congrArg (fun e : Fin 2 ↪ _ => e 0) hπeq)
        simpa [ht00, hαact, Function.Embedding.coe_trans] using this.symm
      have ht0_1 : Fin.cast hdeg (t 1) = permOnSubsetFamily D.B_all α (inr2M D.M Q₀) := by
        have := congrArg (Fin.cast hdeg) (congrArg (fun e : Fin 2 ↪ _ => e 1) hπeq)
        simpa [ht01, hαact, Function.Embedding.coe_trans] using this.symm
      rcases (mem_FlagPGammaLGamma_iff (by omega) isAnti).1 hαA with ⟨g, hg⟩ | ⟨g, hg⟩
      · have hαeq : α = eF'.symm.permCongr (flagGammaLHom K (kd + 3) k isAnti g) := by
          refine Equiv.ext fun r => eF'.eq_symm_apply.2 ?_ <;>
            simpa using congrArg (fun p : Perm _ => p (eF' r)) hg
        simp only [ht0_0, ht0_1, hαeq, (hact_gammaL g).2.1 P₀, (hact_gammaL g).2.2 Q₀]
        dsimp only [inl2M, inr2M]
        by_cases hx : (↑(ePG.symm ((projHom K (Fin (kd + 3) → K)) g (ePG P₀))) : ℕ) < D.M
        · by_cases hy : D.M + (↑(ePGstar.symm ((projHom K (Fin (kd + 3) → K)) (dualGammaL g) (ePGstar Q₀))) : ℕ) < D.M
          · exact absurd hy (by omega)
          · have hgoal : D.incPG (ePG.symm ((projHom K (Fin (kd + 3) → K)) g (ePG P₀))) (ePGstar.symm ((projHom K (Fin (kd + 3) → K)) (dualGammaL g) (ePGstar Q₀))) = true := by
              rw [hinc]
              simpa [Equiv.apply_symm_apply] using (dotInc_projHom_dual g (ePG P₀) (ePGstar Q₀)).2 hinc0
            convert hgoal using 2 <;>
              simp [hx, hy, Fin.eta, Nat.add_sub_cancel_left, Equiv.apply_symm_apply]
        · exact absurd (ePG.symm ((projHom K (Fin (kd + 3) → K)) g (ePG P₀))).2 hx
      · have hαeq : α = eF'.symm.permCongr (flagGammaLHom K (kd + 3) k isAnti g * flagDual K (by omega) isAnti) := by
          refine Equiv.ext fun r => eF'.eq_symm_apply.2 ?_ <;>
            simpa using congrArg (fun p : Perm _ => p (eF' r)) hg
        simp only [ht0_0, ht0_1, hαeq, (hact_dual g).2.1 P₀, (hact_dual g).2.2 Q₀]
        dsimp only [inl2M, inr2M]
        by_cases hx : D.M + (↑(ePGstar.symm ((projHom K (Fin (kd + 3) → K)) (dualGammaL g) (ePG P₀))) : ℕ) < D.M
        · exact absurd hx (by omega)
        · by_cases hy : (↑(ePG.symm ((projHom K (Fin (kd + 3) → K)) g (ePGstar Q₀))) : ℕ) < D.M
          · have hgoal : D.incPG (ePG.symm ((projHom K (Fin (kd + 3) → K)) g (ePGstar Q₀))) (ePGstar.symm ((projHom K (Fin (kd + 3) → K)) (dualGammaL g) (ePG P₀))) = true := by
              rw [hinc]
              simpa [Equiv.apply_symm_apply] using (dotInc_projHom_dual g (ePGstar Q₀) (ePG P₀)).2 ((dotInc_symm _ _).1 hinc0)
            convert hgoal using 2 <;>
              simp [hx, hy, Fin.eta, Nat.add_sub_cancel_left, Equiv.apply_symm_apply]
          · exact absurd (ePG.symm ((projHom K (Fin (kd + 3) → K)) g (ePGstar Q₀))).2 hy
    · by_cases hPQ : D.incPG P Q = true
      · right
        obtain ⟨g, hgSL, hgP, hgQ⟩ := sl_trans_dotInc (by omega) hinc0 ((hinc P Q).1 hPQ)
        let α := eF'.symm.permCongr (flagGammaLHom K (kd + 3) k isAnti g)
        have hαG : α ∈ GalLab f ℓ := by
          have : flagGammaLHom K (kd + 3) k isAnti g ∈ tr eF' (GalLab f ℓ) := hS' ⟨g, hgSL, rfl⟩
          simpa [α, mem_tr] using this
        let π : Perm (Fin H2M.natDegree) := (finCongr hdeg.symm).permCongr (permOnSubsetFamily D.B_all α)
        have hπG : π ∈ GalLab H2M ℓ2 := (hgal_eq π).2 ⟨α, hαG, rfl⟩
        let t := t0.trans π.toEmbedding
        refine ⟨t, (hbc B0 hB0_mem t0 ht0_mem t).2 ⟨π, hπG, rfl⟩, ?_, ?_⟩
        · change ((finCongr hdeg.symm) (permOnSubsetFamily D.B_all α (inl2M D.M P₀))).1 = P.1
          rw [(hact_gammaL g).2.1 P₀, hgP, Equiv.symm_apply_apply]; rfl
        · change ((finCongr hdeg.symm) (permOnSubsetFamily D.B_all α (inr2M D.M Q₀))).1 = D.M + Q.1
          rw [(hact_gammaL g).2.2 Q₀, hgQ, Equiv.symm_apply_apply]; rfl
      · exact Or.inl hPQ
  have hprimOK : let pgOrbs := orbs2.filter fun B => B.any fun t => (t 0).1 < D.M && (t 1).1 < D.M
      (!pgOrbs.isEmpty && ((pgOrbs.mapM fun (B : List (Fin 2 ↪ Fin H2M.natDegree)) => do
        let G_O : GraphData := ⟨D.M, fun u v =>
          B.any fun t => ((t 0).1 == u.1 && (t 1).1 == v.1) || ((t 0).1 == v.1 && (t 1).1 == u.1)⟩
        let cs ← graphComponentsP G_O
        pure (cs.length == 1)).run O).all id) = true := by
    set pgOrbs := orbs2.filter fun B => B.any fun t => (t 0).1 < D.M && (t 1).1 < D.M
    rw [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
    constructor
    · let t0 : Fin 2 ↪ Fin H2M.natDegree :=
        ⟨fun i => Fin.cast hdeg.symm (if i = 0 then inl2M D.M ⟨0, by omega⟩ else inl2M D.M ⟨1, by omega⟩),
         fun i j h => by
           fin_cases i <;> fin_cases j
           · rfl
           · exfalso
             have h' := congrArg Fin.val h
             simpa [inl2M] using h'
           · exfalso
             have h' := congrArg Fin.val h
             simpa [inl2M] using h'
           · rfl⟩
      obtain ⟨B0, hB0, ht0⟩ := hcov t0
      refine List.ne_nil_of_mem (List.mem_filter.2 ⟨hB0, List.any_eq_true.2 ⟨t0, ht0, ?_⟩⟩)
      simp [t0, inl2M, hM2, show 0 < D.M by omega, show 1 < D.M by omega]
    · -- Every `B ∈ pgOrbs` produces a complete graph on `Fin D.M` (by `sl_twoTrans_PG`), hence 1 component!
      have hmapM : ∀ (ls : List (List (Fin 2 ↪ Fin H2M.natDegree))),
          (∀ B ∈ ls, B ∈ pgOrbs) →
          ((ls.mapM fun (B : List (Fin 2 ↪ Fin H2M.natDegree)) => do
            let G_O : GraphData := ⟨D.M, fun u v =>
              B.any fun t => ((t 0).1 == u.1 && (t 1).1 == v.1) || ((t 0).1 == v.1 && (t 1).1 == u.1)⟩
            let cs ← graphComponentsP G_O
            pure (cs.length == 1)).run O).all id = true := by
        intro ls; induction ls with
        | nil => intro _; simp [Prog.run_pure']
        | cons B rest ih =>
          intro hls
          have hBpg := hls B List.mem_cons_self
          rw [List.mem_filter, List.any_eq_true] at hBpg
          obtain ⟨hB_in, t0, ht0, ht0_lt⟩ := hBpg
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ht0_lt
          let P₀ : Fin D.M := ⟨(t0 0).1, ht0_lt.1⟩
          let P₁ : Fin D.M := ⟨(t0 1).1, ht0_lt.2⟩
          have hP01 : P₀ ≠ P₁ := fun heq => by
            have hval := congrArg Fin.val heq
            exact (show (0 : Fin 2) ≠ 1 by decide) (t0.injective (Fin.ext hval))
          let G_O : GraphData := ⟨D.M, fun u v =>
            B.any fun t => ((t 0).1 == u.1 && (t 1).1 == v.1) || ((t 0).1 == v.1 && (t 1).1 == u.1)⟩
          have hconn : G_O.toGraph.Connected := by
            refine SimpleGraph.Connected.mk fun u v => ?_
            by_cases huv : u = v
            · rw [huv]
            · apply SimpleGraph.Adj.reachable
              refine ⟨huv, Or.inl ?_⟩
              obtain ⟨g, hgSL, hg0, hg1⟩ := sl_twoTrans_PG (by omega) (ePG.injective.ne hP01) (ePG.injective.ne huv)
              let α := eF'.symm.permCongr (flagGammaLHom K (kd + 3) k isAnti g)
              have hαG : α ∈ GalLab f ℓ := by
                have : flagGammaLHom K (kd + 3) k isAnti g ∈ tr eF' (GalLab f ℓ) := hS' ⟨g, hgSL, rfl⟩
                simpa [α, mem_tr] using this
              let π : Perm (Fin H2M.natDegree) := (finCongr hdeg.symm).permCongr (permOnSubsetFamily D.B_all α)
              have hπG : π ∈ GalLab H2M ℓ2 := (hgal_eq π).2 ⟨α, hαG, rfl⟩
              let t := t0.trans π.toEmbedding
              rw [List.any_eq_true]
              refine ⟨t, (hbc B hB_in t0 ht0 t).2 ⟨π, hπG, rfl⟩, Eq.mpr (Bool.or_eq_true _ _) (Or.inl ?_)⟩
              rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
              have h0 : Fin.cast hdeg (t0 0) = inl2M D.M P₀ := Fin.ext rfl
              have h1 : Fin.cast hdeg (t0 1) = inl2M D.M P₁ := Fin.ext rfl
              constructor
              · change ((finCongr hdeg.symm) (permOnSubsetFamily D.B_all α (Fin.cast hdeg (t0 0)))).1 = u.1
                rw [h0, (hact_gammaL g).2.1 P₀, hg0, Equiv.symm_apply_apply]; rfl
              · change ((finCongr hdeg.symm) (permOnSubsetFamily D.B_all α (Fin.cast hdeg (t0 1)))).1 = v.1
                rw [h1, (hact_gammaL g).2.1 P₁, hg1, Equiv.symm_apply_apply]; rfl
          simp only [List.mapM_cons, Prog.run_bind, Prog.run_pure', List.all_cons, id_eq,
            Bool.and_eq_true, beq_iff_eq]
          constructor
          · rw [run_graphComponentsP, graphComp_len_eq_one_iff]
            exact hconn
          · exact ih fun B' hB' => hls B' (List.mem_cons_of_mem _ hB')
      exact hmapM pgOrbs fun _ h => h
  have horbs : orbs2 = (tupleOrbFastP H2M b2M 2).run O := rfl
  rw [horbs] at hblockOK hincOrbOK hprimOK; dsimp only at hprimOK
  rw [show ((1 : ℕ) != 1) = false from by decide, if_neg Bool.false_ne_true, Prog.run_bind]
  rw [Prog.run_bind]
  rw [if_pos ((Bool.and_eq_true_iff).2 ⟨(Bool.and_eq_true_iff).2 ⟨hblockOK, hincOrbOK⟩, hprimOK⟩)]; rw [Prog.run_pure']
  have hmapM_len : ∀ {α β : Type} (f' : α → Option β) (l : List α) (out : List β),
      l.mapM f' = some out → out.length = l.length := by
    intro α β f' l; induction l with
    | nil => intro out h; simp at h; subst h; rfl
    | cons a rest ih =>
      intro out h; simp only [List.mapM_cons] at h
      rcases hf' : f' a with _ | b
      · rw [hf'] at h; simp at h
      · rw [hf'] at h
        rcases hr' : rest.mapM f' with _ | out'
        · rw [hr'] at h; simp at h
        · rw [hr'] at h; simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at h
          cases h; simp [ih out' hr']
  have hbase_le : (baseList D.linePG (gFrame D.linePG kd)).length ≤ D.M := by
    have hnd := (List.nodup_finRange D.M).filter (fun x : Fin D.M => GaloisGroups.E2E.Geometry.OnJb D.linePG ((gFrame D.linePG kd).e (GaloisGroups.E2E.Geometry.i0 kd)) ((gFrame D.linePG kd).e (GaloisGroups.E2E.Geometry.i1 kd)) x && decide (x ≠ (gFrame D.linePG kd).e (GaloisGroups.E2E.Geometry.i1 kd)))
    exact (List.Nodup.length_le_card (by unfold baseList; exact hnd)).trans (by simp)
  have htLen : tGens.length ≤ f.natDegree ^ 3 := by
    have hlen : List.mapM (fun π => (liftPGTo2M? D.incPG π).bind (liftPermViaInc? D.inc)) (transvList D.linePG (gFrame D.linePG kd)) = some tGens := by
      exact htGens
    have h1 : tGens.length = (transvList D.linePG (gFrame D.linePG kd)).length := hmapM_len _ _ _ hlen
    have h2 : (transvList D.linePG (gFrame D.linePG kd)).length ≤ (kd + 3) * ((kd + 3) * D.M) := by
      unfold transvList
      refine (length_flatMap_le_mul _ _ ((kd + 3) * D.M) fun i _ => ?_).trans (by rw [List.length_finRange])
      refine (length_flatMap_le_mul _ _ D.M fun j _ => ?_).trans (by rw [List.length_finRange])
      split_ifs
      · exact Nat.zero_le _
      · rw [List.length_map]; exact hbase_le
    have h3M := (flagKExtractPure_propsLocal hD_eq).1
    have hd_le_M : kd + 3 ≤ D.M := by
      have hcard := Nat.card_congr ePG
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, card_PG_eq_qBinom,
        Fintype.card_eq_nat_card, GaloisField.card p e (by omega), qBinom_one_eq_sum] at hcard
      rw [hcard]
      calc kd + 3 = ∑ _j ∈ Finset.range (kd + 3), 1 := by simp
        _ ≤ ∑ j ∈ Finset.range (kd + 3), (p ^ e) ^ j :=
          Finset.sum_le_sum fun j _ => Nat.one_le_pow j _ (pow_pos (Fact.out : p.Prime).pos e)
    have hMn : D.M ≤ f.natDegree := by omega
    calc tGens.length ≤ (kd + 3) * ((kd + 3) * D.M) := h1 ▸ h2
      _ ≤ f.natDegree * (f.natDegree * f.natDegree) :=
          Nat.mul_le_mul (hd_le_M.trans hMn) (Nat.mul_le_mul (hd_le_M.trans hMn) hMn)
      _ = f.natDegree ^ 3 := by ring
  have hdLen : dGens.length ≤ f.natDegree ^ 3 := by
    have hlen : List.mapM (fun π => (liftPGTo2M? D.incPG π).bind (liftPermViaInc? D.inc)) (diagList D.linePG (gFrame D.linePG kd)) = some dGens := by
      exact hdGens
    have h1 : dGens.length = (diagList D.linePG (gFrame D.linePG kd)).length := hmapM_len _ _ _ hlen
    have h2 : (diagList D.linePG (gFrame D.linePG kd)).length ≤ D.M := by
      unfold diagList; rw [List.length_map]; exact (List.length_filter_le _ _).trans hbase_le
    have h3M := (flagKExtractPure_propsLocal hD_eq).1
    have hMn : D.M ≤ f.natDegree := by omega
    calc dGens.length ≤ D.M := h1 ▸ h2
      _ ≤ f.natDegree := hMn
      _ ≤ f.natDegree ^ 3 := Nat.le_self_pow (by norm_num) _
  have haGens_eq : genGroup (tGens ++ dGens ++ [frobGen] ++ [γ_n]) =
      tr eF.symm (FlagPGammaLGamma K (kd + 3) k (by omega) isAnti) := by
    have hGA_eq : G_A = tr eF.symm (FlagPGammaLGamma K (kd + 3) k (by omega) isAnti) := by
      ext x; simp only [G_A, mem_tr, ← Equiv.permCongr_symm, Equiv.symm_symm, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      cases swapped
      · rfl
      · simp only [eF', ↓reduceIte, Equiv.symm_trans_apply, Equiv.permCongr_apply,
          Equiv.symm_symm, Equiv.trans_apply]
        have hdual_mem : flagDual K (by omega) isAnti ∈ FlagPGammaLGamma K (kd + 3) k (by omega) isAnti :=
          Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
        have hconj_eq : (eF.trans (flagDual K (by omega) isAnti)).permCongr x =
            flagDual K (by omega) isAnti * eF.permCongr x * (flagDual K (by omega) isAnti)⁻¹ := by
          let hsymm : ∀ {hk : k ≤ kd + 3}, Equiv.symm (flagDual K hk isAnti) = flagDual K hk isAnti := fun {hk} => flagDual_inv K hk isAnti
          refine Equiv.ext fun y => ?_; simp [Equiv.permCongr_apply, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.Perm.mul_apply, flagDual_inv, hsymm]
        rw [hconj_eq]
        constructor
        · intro hx
          have h1 := (FlagPGammaLGamma K (kd + 3) k (by omega) isAnti).mul_mem ((FlagPGammaLGamma K (kd + 3) k (by omega) isAnti).mul_mem hdual_mem hx) hdual_mem
          have h1' : (flagDual K (by omega) isAnti * flagDual K (by omega) isAnti) * eF.permCongr x * (flagDual K (by omega) isAnti * flagDual K (by omega) isAnti) ∈ FlagPGammaLGamma K (kd + 3) k (by omega) isAnti := by
            simpa only [flagDual_inv, mul_assoc] using h1
          simpa [flagDual_mul_self] using h1'
        · intro hx
          have h1 := (FlagPGammaLGamma K (kd + 3) k (by omega) isAnti).mul_mem
            ((FlagPGammaLGamma K (kd + 3) k (by omega) isAnti).mul_mem hdual_mem hx) hdual_mem
          simpa [flagDual_inv, mul_assoc, flagDual_mul_self] using h1
    rw [← hGA_eq]
    have hle : genGroup (tGens ++ dGens ++ [frobGen] ++ [γ_n]) ≤ G_A :=
      (Subgroup.closure_le G_A).2 fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with ((h | h) | rfl) | rfl
        · exact htA x h
        · exact hdA x h
        · exact hfA
        · exact hγ_n_mem
    refine le_antisymm hle fun x hx => ?_
    have hL := g3LiftedGens_spec hGA_fam.1 hInc_nd hver_ok hPData hinc_ι hdualBij_spec
      htGens hdGens hfrobGen hdiagGen hγ_lift
    have hplus : ∀ y ∈ G_A, eF'.permCongr y ∈ FlagPGammaL K (kd + 3) k isAnti →
        y ∈ genGroup (tGens ++ dGens ++ [frobGen] ++ [γ_n]) := by
      intro y hy ⟨g_e, hge⟩
      let g_ι : GammaL K (Fin (kd + 3) → K) := h_base⁻¹ * g_e * h_base
      obtain ⟨a, haAp, haP, haQ⟩ := hL.hPGammaL_surj g_ι
      have ha_mem : a ∈ genGroup (tGens ++ dGens ++ [frobGen] ++ [γ_n]) := hL.hAp_le_A haAp
      have hact_eq : permOnSubsetFamily D.B_all a = permOnSubsetFamily D.B_all y := by
        have hy_eq : y = eF'.symm.permCongr (flagGammaLHom K (kd + 3) k isAnti g_e) := by
          rw [← Equiv.permCongr_symm]; exact (Equiv.eq_symm_apply (e := eF'.permCongr)).mpr hge.symm
        ext j; by_cases hj : j.1 < D.M
        · have hj' : j = inl2M D.M ⟨j.1, hj⟩ := Fin.ext rfl
          rw [hj', haP, hy_eq, (hact_gammaL g_e).2.1]
          have hePG_symm : ∀ X : ℙ K (Fin (kd + 3) → K), ePG.symm X = ι.symm ((projHom K (Fin (kd + 3) → K) h_base)⁻¹ X) := by
            intro X; rw [Equiv.symm_apply_eq, hePG_eq, Equiv.apply_symm_apply]; exact (Equiv.apply_symm_apply _ X).symm
          rw [hePG_symm]
          have hX : ∀ P' : Fin D.M, ι.symm ((projHom K (Fin (kd + 3) → K) g_ι) (ι P')) = ι.symm ((projHom K (Fin (kd + 3) → K) h_base)⁻¹ ((projHom K (Fin (kd + 3) → K) g_e) (ePG P'))) := by
            intro P'; refine congrArg ι.symm ?_; rw [hePG_eq]; simp [g_ι, map_mul, map_inv]; rfl
          rw [hX]
        · have hj' : j = inr2M D.M ⟨j.1 - D.M, by omega⟩ := Fin.ext (by dsimp [inr2M]; omega)
          rw [hj', haQ, hy_eq, (hact_gammaL g_e).2.2]
          have h1 : ∀ Q : Fin D.M, ePGstar Q = projHom K _ (dualGammaL h_base) (ιStar Q) := fun Q => by simp [ιStar]
          have hePGstar_symm : ∀ X : ℙ K (Fin (kd + 3) → K), ePGstar.symm X = ιStar.symm ((projHom K (Fin (kd + 3) → K) (dualGammaL h_base))⁻¹ X) := by
            intro X; rw [Equiv.symm_apply_eq, h1, Equiv.apply_symm_apply]; exact (Equiv.apply_symm_apply _ X).symm
          rw [hePGstar_symm]
          have hX : ∀ Q' : Fin D.M, ιStar.symm ((projHom K (Fin (kd + 3) → K) (dualGammaL g_ι)) (ιStar Q')) = ιStar.symm ((projHom K (Fin (kd + 3) → K) (dualGammaL h_base))⁻¹ ((projHom K (Fin (kd + 3) → K) (dualGammaL g_e)) (ePGstar Q'))) := by
            intro Q'; refine congrArg ιStar.symm ?_; rw [h1]; simp [g_ι, dualGammaL_mul, dualGammaL_inv, map_mul, map_inv]
          rw [hX]
      exact (hlift_spec.1 a (hle ha_mem) y hy hact_eq) ▸ ha_mem
    have hxA : eF'.permCongr x ∈ FlagPGammaLGamma K (kd + 3) k (by omega) isAnti := by
      simpa [G_A, mem_tr, ← Equiv.permCongr_symm, Equiv.symm_symm, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using hx
    rcases (mem_FlagPGammaLGamma_iff (by omega) isAnti).1 hxA with ⟨g, hg⟩ | ⟨g, hg⟩
    · exact hplus x hx ⟨g, hg.symm⟩
    · have hγx_mem : γ_n * x ∈ G_A := G_A.mul_mem hγ_n_mem hx
      have hγx_plus : eF'.permCongr (γ_n * x) ∈ FlagPGammaL K (kd + 3) k isAnti := by
        have hγn : eF'.permCongr γ_n = flagGammaLHom K (kd + 3) k isAnti M_sym⁻¹ * flagDual K (by omega) isAnti := by
          dsimp only [γ_n, γ_flag]; rw [← Equiv.permCongr_symm]; exact Equiv.apply_symm_apply _ _
        rw [Equiv.permCongr_mul, hγn, hg]
        have hconj := flagDual_conj_flagGammaLHom (K := K) (d := kd + 3) (k := k) (by omega) isAnti g
        have hswap : flagDual K (by omega) isAnti * flagGammaLHom K (kd + 3) k isAnti g =
            flagGammaLHom K (kd + 3) k isAnti (dualGammaL g) * flagDual K (by omega) isAnti := by
          rw [← hconj]; group
        refine ⟨M_sym⁻¹ * dualGammaL g, ?_⟩
        rw [map_mul]
        calc flagGammaLHom K (kd + 3) k isAnti M_sym⁻¹ * flagGammaLHom K (kd + 3) k isAnti (dualGammaL g)
            = flagGammaLHom K (kd + 3) k isAnti M_sym⁻¹ *
                (flagGammaLHom K (kd + 3) k isAnti (dualGammaL g) *
                  (flagDual K (by omega) isAnti * flagDual K (by omega) isAnti)) := by rw [flagDual_mul_self, mul_one]
          _ = flagGammaLHom K (kd + 3) k isAnti M_sym⁻¹ *
                (flagDual K (by omega) isAnti * flagGammaLHom K (kd + 3) k isAnti g) *
                flagDual K (by omega) isAnti := by
              rw [hswap]; group
          _ = _ := by group
      have h1 := hplus (γ_n * x) hγx_mem hγx_plus
      have hγ_in : γ_n ∈ genGroup (tGens ++ dGens ++ [frobGen] ++ [γ_n]) :=
        Subgroup.subset_closure (by simp)
      have hx_eq : x = γ_n * (γ_n * x) := by rw [← mul_assoc, hγ_n_sq, one_mul]
      exact hx_eq ▸ (genGroup _).mul_mem hγ_in h1
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, htLen, by simp only [List.length_append]; omega, by simp only [List.length_append, List.length_singleton]; omega, haGens_eq⟩

/-- The canonical E₁ orbital graph of a Family G3 Galois group occurs among symOrbitalGraphsP. -/
theorem g3_exists_e1Graph {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {p e d k : ℕ} [Fact p.Prime] [NeZero d] {isAnti : Bool}
    (hd9 : 9 ≤ d) (hk : 1 ≤ k) (h2k : 2 * k < d)
    (eF : Fin f.natDegree ≃ FlagGeom (GaloisField p e) d k isAnti)
    (hS : FlagPSL (GaloisField p e) d k isAnti ≤ tr eF (GalLab f ℓ))
    (hA : tr eF (GalLab f ℓ) ≤ FlagPGammaLGamma (GaloisField p e) d k (by omega) isAnti)
    (hN : ¬ tr eF (GalLab f ℓ) ≤ FlagPGammaL (GaloisField p e) d k isAnti) :
    ∃ Γ : GraphData, Γ ∈ (symOrbitalGraphsP f a).run O ∧ ∃ hGN : Γ.N = f.natDegree,
      ∀ u v : Fin f.natDegree,
        Γ.adj (Fin.cast hGN.symm u) (Fin.cast hGN.symm v) = true ↔ flagE1Rel (eF u) (eF v) := by
  have hn_pos : 0 < f.natDegree := hg.1.natDegree_pos.2 (fun h1 => hg.2.1.not_isUnit (h1 ▸ isUnit_one))
  obtain ⟨_, _, _, hCU_ne, _, _, _⟩ := flagE1_nbr_split hk h2k isAnti (eF ⟨0, hn_pos⟩)
  obtain ⟨y0, hyU, hyW⟩ := hCU_ne
  let r0 : Fin f.natDegree := ⟨0, hn_pos⟩
  let r1 : Fin f.natDegree := eF.symm y0
  have hE0 : flagE1Rel (eF r0) (eF r1) := by
    rw [show eF r1 = y0 from eF.apply_symm_apply y0]
    exact Or.inl ⟨hyU.symm, hyW⟩
  have hr01 : r0 ≠ r1 := fun h => flagE1Rel_irrefl hk h2k (eF r1) (h ▸ hE0)
  let x0 : Fin 2 ↪ Fin f.natDegree :=
    ⟨Fin.cases r0 (fun _ => r1), fun i j h => by
      fin_cases i <;> fin_cases j <;>
        first
          | rfl
          | exact absurd h hr01
          | exact absurd h.symm hr01⟩
  obtain ⟨-, horb⟩ := symOrbitalGraphsP_spec hO hg
  obtain ⟨Γ, hΓ_mem, hGN, hsym, hirr, hΓ_adj⟩ := horb x0
  have hΓ_iff : ∀ u v : Fin f.natDegree,
      Γ.adj (Fin.cast hGN.symm u) (Fin.cast hGN.symm v) = true ↔ flagE1Rel (eF u) (eF v) := fun u v => by
    have hadj := hΓ_adj u v
    simp only [GraphData.toGraph, SimpleGraph.fromRel_adj, hsym, or_self, finCongr_apply,
      Fin.cast_inj, x0, Function.Embedding.coeFn_mk, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide] at hadj
    constructor
    · intro h
      have huv : u ≠ v := fun heq => by subst heq; simp [hirr] at h
      rcases hadj.1 ⟨fun hc => huv (Fin.cast_injective _ hc), h⟩ with ⟨π, hπ, hr0u, hr1v⟩ | ⟨π, hπ, hr0v, hr1u⟩
      · have hπA := hA (permCongr_mem_tr hπ)
        have h1 := (flagE1Rel_map_mem_A hk (by omega) hπA (x := eF r0) (y := eF r1)).2 hE0
        have h1' : flagE1Rel (eF (π r0)) (eF (π r1)) := by
          simpa [Equiv.permCongr_apply, Equiv.symm_apply_apply] using h1
        rw [← hr0u, ← hr1v]
        show flagE1Rel (eF (π r0)) (eF (π r1))
        exact h1'
      · have hπA := hA (permCongr_mem_tr hπ)
        have h1 := (flagE1Rel_map_mem_A hk (by omega) hπA (x := eF r0) (y := eF r1)).2 hE0
        have h1' : flagE1Rel (eF (π r0)) (eF (π r1)) := by
          simpa [Equiv.permCongr_apply, Equiv.symm_apply_apply] using h1
        refine flagE1Rel_symm ?_
        rw [← hr0v, ← hr1u]
        show flagE1Rel (eF (π r0)) (eF (π r1))
        exact h1'
    · intro hE
      obtain ⟨g, hgG, hgx, hgy⟩ := flagE1Rel_trans hk h2k isAnti (tr eF (GalLab f ℓ)) hS hA hN hE0 hE
      let π : Perm (Fin f.natDegree) := eF.symm.permCongr g
      have hπG : π ∈ GalLab f ℓ := by simpa [π, mem_tr] using hgG
      have h0u : π r0 = u := by simp [π, hgx]
      have h1v : π r1 = v := by simp [π, hgy]
      exact (hadj.2 (Or.inl ⟨π, hπG, h0u, h1v⟩)).2

  exact ⟨Γ, hΓ_mem, hGN, hΓ_iff⟩
set_option maxHeartbeats 1000000 in
/-- **Full completeness of `g3RecogP`** on every `IsG3FlagGroup (GalLab f ℓ)` input. -/
theorem g3RecogP_complete {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hG : IsG3FlagGroup (GalLab f ℓ)) :
    ∃ out, (g3RecogP f a).run O = some out := by
  obtain ⟨p, e, d, k, hp, hd0, isAnti, eF, he, hd, hk, h2k, hS, hA, hN⟩ := hG
  let _ : Fact p.Prime := hp
  let _ : NeZero d := hd0
  unfold g3RecogP
  simp only [Prog.run_bind]
  rcases hfe : (frontEndP f a).run O with _ | gens
  · by_cases hd8 : d ≤ 8
    · exfalso
      have hcard : Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 8 := by
        have h1 : Nat.card (GalLab f ℓ) = Nat.card (tr eF (GalLab f ℓ)) :=
          Nat.card_congr { toFun := fun g => ⟨eF.permCongr g.1, permCongr_mem_tr g.2⟩
                           invFun := fun g => ⟨eF.symm.permCongr g.1,
                              (mem_tr (ι := eF) (G := GalLab f ℓ)).1 g.2⟩
                           left_inv := fun g => Subtype.ext (by
                             change eF.symm.permCongr (eF.permCongr (g : Perm _)) = (g : Perm _)
                             rw [← Equiv.permCongr_symm]
                             exact Equiv.symm_apply_apply _ _)
                           right_inv := fun g => Subtype.ext (by
                             change eF.permCongr (eF.symm.permCongr (g : Perm _)) = (g : Perm _)
                             rw [← Equiv.permCongr_symm]
                             exact Equiv.apply_symm_apply _ _) }
        have h2 : Nat.card (tr eF (GalLab f ℓ)) ≤ Nat.card (FlagPGammaLGamma (GaloisField p e) d k (by omega) isAnti) :=
          Subgroup.card_le_of_le hA
        have h3 := card_flagPGammaLGamma_le_pow_eight_of_le_eight p he hd hd8 hk h2k isAnti
        have h4 : Nat.card (FlagGeom (GaloisField p e) d k isAnti) = f.natDegree := by
          have := Nat.card_congr eF; rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this; exact this.symm
        rw [h4] at h3; omega
      obtain ⟨g, hfg⟩ := frontEndP_complete_of_card_le hO hg hcard
      rw [hfe] at hfg; cases hfg
    · have hd9 : 9 ≤ d := by omega
      obtain ⟨Γ, hΓ_mem, hGN, hΓ_iff⟩ := g3_exists_e1Graph hO hg hd9 hk h2k eF hS hA hN
      obtain ⟨m0, hm0, -⟩ := tryG3GraphP_complete hO hg he hd9 hk h2k eF hS hA hN Γ hGN hΓ_iff
      have hloop : ∀ gs : List GraphData, Γ ∈ gs → ∃ m, (g3RecogP.loop f a gs).run O = some m := by
        intro gs; induction gs with
        | nil => intro h; cases h
        | cons G rest ih =>
          intro hmem; simp only [g3RecogP.loop, Prog.run_bind]
          rcases ht : (tryG3GraphP f a G).run O with _ | m'
          · rcases List.mem_cons.1 hmem with rfl | hrest
            · rw [hm0] at ht; cases ht
            · exact ih hrest
          · exact ⟨m', rfl⟩
      obtain ⟨m, hm⟩ := hloop _ hΓ_mem
      exact ⟨Sum.inr m, by simp [Prog.run_bind, Prog.run_pure', hm]⟩
  · exact ⟨Sum.inl gens, by simp [Prog.run_pure']⟩

end RecogComplete

end GaloisGroups.E2E.Primitive
