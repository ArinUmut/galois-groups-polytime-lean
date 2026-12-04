import Mathlib
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.NormAlt
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.OuterEquiv
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.CertAcVAlg

set_option autoImplicit false

/-!
# `F3.alt` Model Bridge (`GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.ModelBridge`)

Shared `b ≥ 1` algebraic bridge lemmas reused by both `B1Branch.lean` and `BGe2Branch.lean`:
1. `delTensorEquivVec`: linear equivalence `DeletedPermModule (ZMod p) c ⊗ (Fin b → ZMod p) ≃ₗ (Fin (altDim p c * b) → ZMod p)`;
2. `f3AltParams_to_model`: translates `IsInF3AltParams` into concrete model coordinates
   `e_model : Fin f.natDegree ≃ Fin (p ^ (altDim p c * b))` with `V ≤ G`, `A_c × 1 ≤ G₀`,
   and `G ≤ V ⋊ (S_c × GL_b(p))`;
3. `orbitalGraph_is_modelGraph` & `orbitalGraph_OB_spans`: identifies the symmetrized `G`-orbital
   graph of `(0, rootVecA 0 1 ⊗ w₀)` with `modelGraphOfGenList p c b hp (genW2Tensor p c b OB₀)`
   and proves `span(OB₀) = ⊤` when `GalLab f ℓ` is primitive;
4. `ac_in_phi_of_ac_in_model`: transfers `A_c × 1 ≤ G₀` from `e_model` to any recovered
   coordinate system `(φ, φ_inv)` whenever `G ≤ φ⁻¹ (V ⋊ (S_c × GL_b(p))) φ` and `p ^ (b^2) < c!/2`.
-/

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial IntermediateField Equiv MulAction Finset BigOperators
open scoped TensorProduct Pointwise
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section ModelBridgeProofs

/-- `gAdj Γ u v = true` coincides with `Γ.toGraph.Adj u v`. -/
lemma gAdj_eq_true_iff_toGraph {Γ : GraphData} (u v : Fin Γ.N) :
    gAdj Γ u v = true ↔ Γ.toGraph.Adj u v := by
  simp [gAdj, GraphData.toGraph]

/-- Canonical linear equivalence `DeletedPermModule (ZMod p) c ⊗ (Fin b → ZMod p) ≃ₗ (Fin (altDim p c * b) → ZMod p)`. -/
def delTensorEquivVec (p c b : ℕ) [Fact p.Prime] (hc : 3 ≤ c) (hb : 1 ≤ b) :
    (DeletedPermModule (ZMod p) c ⊗[ZMod p] (Fin b → ZMod p)) ≃ₗ[ZMod p]
      (Fin (altDim p c * b) → ZMod p) :=
  let e1 : (DeletedPermModule (ZMod p) c ⊗[ZMod p] (Fin b → ZMod p)) ≃ₗ[ZMod p]
      (Fin b → DeletedPermModule (ZMod p) c) :=
    TensorProduct.piScalarRight (ZMod p) (ZMod p) (DeletedPermModule (ZMod p) c) (Fin b)
  let e2 : (Fin b → DeletedPermModule (ZMod p) c) ≃ₗ[ZMod p]
      (Fin b → Fin (altDim p c) → ZMod p) :=
    LinearEquiv.piCongrRight fun _ => (altVecEquivDeletedPerm p c hc).symm
  let e3 : (Fin b → Fin (altDim p c) → ZMod p) ≃ₗ[ZMod p]
      (Fin (altDim p c * b) → ZMod p) :=
    { toFun := fun M => matToVec p (altDim p c) b (fun i j => M j i)
      invFun := fun v j i => vecToMat p (altDim p c) b v i j
      left_inv := fun M => by
        funext j i; exact congrFun (congrFun (vecToMat_matToVec hb (fun i j => M j i)) i) j
      right_inv := fun v => matToVec_vecToMat hb v
      map_add' := fun M₁ M₂ => by funext k; simp [matToVec]
      map_smul' := fun r M => by funext k; simp [matToVec] }
  e1.trans (e2.trans e3)

lemma delTensorEquivVec_tmul {p c b : ℕ} [Fact p.Prime] (hc : 3 ≤ c) (hb : 1 ≤ b)
    (u : Fin (altDim p c) → ZMod p) (w : Fin b → ZMod p) :
    delTensorEquivVec p c b hc hb (altVecEquivDeletedPerm p c hc u ⊗ₜ[ZMod p] w) =
      tensorVec p (altDim p c) b u w := by
  funext k
  simp only [delTensorEquivVec, LinearEquiv.trans_apply, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, LinearEquiv.piCongrRight_apply, TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul, map_smul, LinearEquiv.symm_apply_apply,
    Pi.smul_apply, smul_eq_mul, tensorVec, matToVec, mul_comm]

lemma delTensorEquivVec_action {p c b : ℕ} [Fact p.Prime] (hc : 3 ≤ c) (hb : 1 ≤ b)
    (σ : Perm (Fin c)) (T : (Fin b → ZMod p) ≃ₗ[ZMod p] (Fin b → ZMod p))
    (L : (DeletedPermModule (ZMod p) c ⊗[ZMod p] (Fin b → ZMod p)) ≃ₗ[ZMod p]
      (DeletedPermModule (ZMod p) c ⊗[ZMod p] (Fin b → ZMod p)))
    (hL : ∀ u w, L (u ⊗ₜ[ZMod p] w) = deletedPermLinear (ZMod p) c σ u ⊗ₜ[ZMod p] T w) :
    let Tmat : Fin b → Fin b → ZMod p := fun j k => T (Pi.single k 1) j
    ∀ v : Fin (altDim p c * b) → ZMod p,
      delTensorEquivVec p c b hc hb (L ((delTensorEquivVec p c b hc hb).symm v)) =
        tensorActVec p c b σ Tmat v := by
  intro Tmat v
  have hTmat : ∀ w : Fin b → ZMod p, T w = fun j => ∑ k : Fin b, Tmat j k * w k := fun w => by
    funext j
    have hw : w = ∑ k : Fin b, w k • Pi.single k (1 : ZMod p) := by
      funext s; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => by simp [Tmat, mul_comm]
  set x := (delTensorEquivVec p c b hc hb).symm v
  have hv : v = delTensorEquivVec p c b hc hb x := ((delTensorEquivVec p c b hc hb).apply_symm_apply v).symm
  rw [hv]
  induction x using TensorProduct.inductionOn with
  | tmul u w =>
    obtain ⟨u₀, rfl⟩ := (altVecEquivDeletedPerm p c hc).surjective u
    rw [hL, delTensorEquivVec_tmul hc hb, ← permActA_eq_equiv hc σ u₀, delTensorEquivVec_tmul hc hb,
      tensorActVec_tensorVec hc hb, hTmat w]
  | add x₁ x₂ ih1 ih2 =>
    rw [map_add, map_add, map_add, tensorActVec_add hc, ih1, ih2]

/-- Translate `IsInF3AltParams` (for any `b ≥ 1`, `7 ≤ c`) into concrete model coordinates
`e_model : Fin f.natDegree ≃ Fin (p ^ (altDim p c * b))` satisfying `V ≤ G`, `A_c × 1 ≤ G₀`,
and `G ≤ V ⋊ (S_c × GL_b(p))`. -/
theorem f3AltParams_to_model {f : ℤ[X]} {ℓ : Labelling f} {p a b c : ℕ} [Fact p.Prime]
    (hp : 2 ≤ p) (hc : 7 ≤ c) (hb : 1 ≤ b) (_hn : f.natDegree = p ^ (a * b))
    (hpos : 0 < f.natDegree) (ψ : Fin f.natDegree ≃ (Fin (a * b) → ZMod p))
    (hψ0 : ψ ⟨0, hpos⟩ = 0)
    (hV_in : ∀ v : Fin (a * b) → ZMod p, (Equiv.permCongr ψ).symm (Equiv.addLeft v) ∈ GalLab f ℓ)
    (hAlt : IsInF3AltParams p (a * b) a b c (((GalLab f ℓ).map (permCongrHom ψ).toMonoidHom) ⊓
      MulAction.stabilizer (Perm (Fin (a * b) → ZMod p)) (0 : Fin (a * b) → ZMod p))) :
    ∃ (hdim : altDim p c = a) (e_model : Fin f.natDegree ≃ Fin (p ^ (altDim p c * b))),
      e_model ⟨0, hpos⟩ = zvecEquivFin p (altDim p c * b) hp 0 ∧
      (∀ v : Fin (altDim p c * b) → ZMod p,
        e_model.symm.permCongr (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v) ∈ GalLab f ℓ) ∧
      (∀ σ ∈ alternatingGroup (Fin c),
        e_model.symm.permCongr (modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ (idMatZMod p b) (idMatZMod p b)) ∈ GalLab f ℓ) ∧
      (∀ g ∈ GalLab f ℓ, ∃ (v₀ : Fin (altDim p c * b) → ZMod p) (σ : Perm (Fin c))
        (T Tinv : Fin b → Fin b → ZMod p),
        isIdMatZMod p b (matMulZMod p b T Tinv) = true ∧
        isIdMatZMod p b (matMulZMod p b Tinv T) = true ∧
        g = e_model.symm.permCongr
          (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v₀ *
           modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv)) := by
  classical
  obtain ⟨ha3, hb1, _, hc5, hdim_or, A, B, _, _, _, _, ι, hfinA, hfinB, hGL, X, Xtilde,
    hXt_le, hXt_norm, ⟨ψ_X, hψX_bij, hψX_act⟩, ⟨φ_X, eA, heA⟩⟩ := hAlt
  have hdim : altDim p c = a := by
    unfold altDim
    rcases hdim_or with ⟨hnd, rfl⟩ | ⟨hd, rfl⟩
    · simp [hnd]
    · simp [hd]
  have : Module.Finite (ZMod p) B := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank (ZMod p) B)
  let eB : B ≃ₗ[ZMod p] (Fin b → ZMod p) :=
    LinearEquiv.ofFinrankEq B (Fin b → ZMod p) (by rw [hfinB, Module.finrank_fin_fun])
  let eAB_del : TensorProduct (ZMod p) A B ≃ₗ[ZMod p]
      (DeletedPermModule (ZMod p) c ⊗[ZMod p] (Fin b → ZMod p)) :=
    TensorProduct.congr eA eB
  let eDel : (DeletedPermModule (ZMod p) c ⊗[ZMod p] (Fin b → ZMod p)) ≃ₗ[ZMod p]
      (Fin (altDim p c * b) → ZMod p) :=
    delTensorEquivVec p c b (by omega) hb
  let ι_lin : (Fin (a * b) → ZMod p) ≃ₗ[ZMod p] TensorProduct (ZMod p) A B :=
    { toAddEquiv := ι
      map_smul' := fun r x => by
        have : NeZero p := ⟨by omega⟩
        change ι (r • x) = r • ι x
        rw [← ZMod.natCast_zmod_val r]
        induction r.val with
        | zero => simp
        | succ k ih => rw [Nat.cast_succ, add_smul, one_smul, add_smul, one_smul, map_add, ih] }
  let e_lin : (Fin (a * b) → ZMod p) ≃ₗ[ZMod p] (Fin (altDim p c * b) → ZMod p) :=
    ι_lin.trans (eAB_del.trans eDel)
  let e := zvecEquivFin p (altDim p c * b) hp
  let e_model : Fin f.natDegree ≃ Fin (p ^ (altDim p c * b)) :=
    ψ.trans (e_lin.toEquiv.trans e)
  have he_model_zero : e_model ⟨0, hpos⟩ = e 0 := by
    simp [e_model, hψ0]
  have hV_model : ∀ v : Fin (altDim p c * b) → ZMod p,
      e_model.symm.permCongr (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v) ∈ GalLab f ℓ := by
    intro v
    have heq : e_model.symm.permCongr (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v) =
        (Equiv.permCongr ψ).symm (Equiv.addLeft (e_lin.symm v)) := by
      apply Equiv.ext; intro u
      change ψ.symm (e_lin.symm (e.symm (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v
        (e (e_lin (ψ u)))))) = ψ.symm (e_lin.symm v + ψ u)
      have htr := modelTransPerm_apply p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v (e_lin (ψ u))
      simp only [finCongr_refl, Equiv.refl_apply] at htr
      rw [htr, e.symm_apply_apply, map_add, e_lin.symm_apply_apply]
    rw [heq]; exact hV_in (e_lin.symm v)
  have hmat_inv_of_lin : ∀ T : (Fin b → ZMod p) ≃ₗ[ZMod p] (Fin b → ZMod p),
      let Tm : Fin b → Fin b → ZMod p := fun j k => T (Pi.single k 1) j
      let Tinv : Fin b → Fin b → ZMod p := fun j k => T.symm (Pi.single k 1) j
      isIdMatZMod p b (matMulZMod p b Tm Tinv) = true ∧
      isIdMatZMod p b (matMulZMod p b Tinv Tm) = true := fun T => by
    intro Tm Tinv
    have hTapp : ∀ w, T w = fun j => ∑ k : Fin b, Tm j k * w k := fun w => by
      funext j
      have hw : w = ∑ k : Fin b, w k • Pi.single k (1 : ZMod p) := by
        funext s; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => by simp [Tm, mul_comm]
    have hTiapp : ∀ w, T.symm w = fun j => ∑ k : Fin b, Tinv j k * w k := fun w => by
      funext j
      have hw : w = ∑ k : Fin b, w k • Pi.single k (1 : ZMod p) := by
        funext s; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => by simp [Tinv, mul_comm]
    constructor
    · unfold isIdMatZMod; rw [List.all_eq_true]; intro i _; rw [List.all_eq_true]; intro j _
      rw [decide_eq_true_eq]
      have := congrFun (hTapp (T.symm (Pi.single j 1))) i
      rw [T.apply_symm_apply] at this
      simpa [matMulZMod, Tinv, Pi.single_apply, eq_comm] using this.symm
    · unfold isIdMatZMod; rw [List.all_eq_true]; intro i _; rw [List.all_eq_true]; intro j _
      rw [decide_eq_true_eq]
      have := congrFun (hTiapp (T (Pi.single j 1))) i
      rw [T.symm_apply_apply] at this
      simpa [matMulZMod, Tm, Pi.single_apply, eq_comm] using this.symm
  have hXt_del : ∀ (σ : Perm (Fin c)) (hσ : σ ∈ alternatingGroup (Fin c))
      (t : DeletedPermModule (ZMod p) c ⊗[ZMod p] (Fin b → ZMod p)),
      eAB_del ((ψ_X (φ_X.symm ⟨σ, hσ⟩) : Perm _) (eAB_del.symm t)) =
        ((deletedPermLinear (ZMod p) c σ).toLinearMap.rTensor (Fin b → ZMod p)) t := by
    intro σ hσ t
    obtain ⟨Lσ, hLσ⟩ := mem_gammaL_zmod_linearEquiv (hGL (hXt_le (ψ_X (φ_X.symm ⟨σ, hσ⟩)).2))
    induction t using TensorProduct.inductionOn with
    | tmul u w =>
      obtain ⟨u₀, rfl⟩ := eA.surjective u; obtain ⟨w₀, rfl⟩ := eB.surjective w
      have hsym : eAB_del.symm (eA u₀ ⊗ₜ[ZMod p] eB w₀) = u₀ ⊗ₜ[ZMod p] w₀ := by
        apply eAB_del.injective; rw [eAB_del.apply_symm_apply]; rfl
      rw [hsym, hψX_act (φ_X.symm ⟨σ, hσ⟩) u₀ w₀]
      simp only [eAB_del, TensorProduct.congr_tmul, heA, MulEquiv.apply_symm_apply, LinearMap.rTensor_tmul,
        LinearEquiv.coe_coe]
    | add t₁ t₂ ih1 ih2 =>
      rw [map_add, hLσ, map_add, map_add, ← hLσ, ← hLσ, ih1, ih2, map_add]
  have hAc_model : ∀ σ ∈ alternatingGroup (Fin c),
      e_model.symm.permCongr (modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ (idMatZMod p b) (idMatZMod p b)) ∈ GalLab f ℓ := by
    intro σ hσ
    have hmemG' : (ψ_X (φ_X.symm ⟨σ, hσ⟩) : Perm _) ∈
        (((GalLab f ℓ).map (permCongrHom ψ).toMonoidHom) ⊓
          MulAction.stabilizer (Perm (Fin (a * b) → ZMod p)) (0 : Fin (a * b) → ZMod p)).map
          (permCongrHom ι.toEquiv).toMonoidHom :=
      hXt_le (ψ_X (φ_X.symm ⟨σ, hσ⟩)).2
    obtain ⟨π0, ⟨⟨g, hg, hgπ⟩, _⟩, hπ0⟩ := hmemG'
    have hgeq : g = e_model.symm.permCongr
        (modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ (idMatZMod p b) (idMatZMod p b)) := by
      apply Equiv.ext; intro u
      obtain ⟨v, rfl⟩ : ∃ v, u = e_model.symm (e v) := ⟨e.symm (e_model u), by simp [e]⟩
      have hLσ_eq : ∀ y : DeletedPermModule (ZMod p) c ⊗[ZMod p] (Fin b → ZMod p),
          eAB_del ((ψ_X (φ_X.symm ⟨σ, hσ⟩) : Perm _) (eAB_del.symm y)) =
            (LinearEquiv.rTensor (Fin b → ZMod p) (deletedPermLinear (ZMod p) c σ)) y := fun y =>
        hXt_del σ hσ y
      have hact := delTensorEquivVec_action (by omega) hb σ (LinearEquiv.refl (ZMod p) (Fin b → ZMod p))
        (LinearEquiv.rTensor (Fin b → ZMod p) (deletedPermLinear (ZMod p) c σ))
        (fun a₀ w₀ => by simp) v
      have hTm_id : (fun j k : Fin b => (LinearEquiv.refl (ZMod p) (Fin b → ZMod p)) (Pi.single k 1) j) =
          idMatZMod p b := by funext j k; simp [idMatZMod, Pi.single_apply]
      rw [hTm_id] at hact
      have hlin := modelLinPerm_apply_vec (by omega) hb hp rfl σ (idMatZMod p b) (idMatZMod p b)
        (by rw [matMulZMod_id_left]; exact isIdMatZMod_idMat p b)
        (by rw [matMulZMod_id_left]; exact isIdMatZMod_idMat p b) v
      simp only [finCongr_refl, Equiv.refl_apply] at hlin
      apply e_model.injective
      rw [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hlin]
      have hg_via : e_model (g (e_model.symm (e v))) =
          e (eDel (eAB_del ((ψ_X (φ_X.symm ⟨σ, hσ⟩) : Perm _) (eAB_del.symm (eDel.symm v))))) := by
        have h1 : (permCongrHom ι.toEquiv).toMonoidHom ((permCongrHom ψ).toMonoidHom g) =
            (ψ_X (φ_X.symm ⟨σ, hσ⟩) : Perm _) := by
          rw [hgπ]; exact hπ0
        have h2 := congrArg (fun ρ : Perm _ => e (eDel (eAB_del (ρ (eAB_del.symm (eDel.symm v)))))) h1
        have hι1 : ∀ z, ι_lin z = ι z := fun _ => rfl
        have hι2 : ∀ z, ι_lin.symm z = ι.symm z := fun _ => rfl
        simpa [e_model, e_lin, hι1, hι2, permCongrHom, Equiv.permCongr_apply] using h2
      rw [hg_via, hLσ_eq, hact]
    rwa [← hgeq]
  have hG_lin : ∀ g ∈ GalLab f ℓ, ∃ (v₀ : Fin (altDim p c * b) → ZMod p) (σ : Perm (Fin c))
      (T Tinv : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T Tinv) = true ∧
      isIdMatZMod p b (matMulZMod p b Tinv T) = true ∧
      g = e_model.symm.permCongr
        (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v₀ *
         modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv) := by
    intro g hg
    let v₀ : Fin (altDim p c * b) → ZMod p := e.symm (e_model (g ⟨0, hpos⟩))
    let g₀ : Perm (Fin f.natDegree) :=
      (e_model.symm.permCongr (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl (-v₀))) * g
    have hg₀_mem : g₀ ∈ GalLab f ℓ := (GalLab f ℓ).mul_mem (hV_model (-v₀)) hg
    have hg₀_fix : g₀ ⟨0, hpos⟩ = ⟨0, hpos⟩ := by
      apply e_model.injective
      simp only [g₀, Equiv.Perm.mul_apply, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
      have h1 : e_model (g ⟨0, hpos⟩) = e v₀ := (e.apply_symm_apply _).symm
      rw [h1, he_model_zero]
      change modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl (-v₀) ((finCongr rfl) (e v₀)) = e 0
      rw [modelTransPerm_apply, neg_add_cancel]; rfl
    set G' := (((GalLab f ℓ).map (permCongrHom ψ).toMonoidHom) ⊓
      MulAction.stabilizer (Perm (Fin (a * b) → ZMod p)) (0 : Fin (a * b) → ZMod p)).map
      (permCongrHom ι.toEquiv).toMonoidHom
    let g' : Perm (TensorProduct (ZMod p) A B) := permCongrHom ι.toEquiv (permCongrHom ψ g₀)
    have hg'_mem : g' ∈ G' := by
      refine ⟨permCongrHom ψ g₀, ⟨⟨g₀, hg₀_mem, rfl⟩, ?_⟩, rfl⟩
      show (Equiv.permCongr ψ g₀) (0 : Fin (a * b) → ZMod p) = 0
      rw [Equiv.permCongr_apply, ← hψ0, Equiv.symm_apply_apply, hg₀_fix]
    obtain ⟨L₀, hL₀⟩ := mem_gammaL_zmod_linearEquiv (hGL hg'_mem)
    let L : (DeletedPermModule (ZMod p) c ⊗[ZMod p] (Fin b → ZMod p)) ≃ₗ[ZMod p]
        (DeletedPermModule (ZMod p) c ⊗[ZMod p] (Fin b → ZMod p)) :=
      eAB_del.symm.trans (L₀.trans eAB_del)
    have hL_norm : ∀ α : alternatingGroup (Fin c), ∃ β : alternatingGroup (Fin c),
        L.toLinearMap ∘ₗ ((deletedPermLinear (ZMod p) c (α : Perm (Fin c))).toLinearMap.rTensor (Fin b → ZMod p)) =
        ((deletedPermLinear (ZMod p) c (β : Perm (Fin c))).toLinearMap.rTensor (Fin b → ZMod p)) ∘ₗ L.toLinearMap := by
      intro α
      let xα : Xtilde := ψ_X (φ_X.symm α)
      have hconj_mem : g' * xα.1 * g'⁻¹ ∈ Xtilde := by
        simpa [Subgroup.mem_subgroupOf] using hXt_norm.conj_mem (n := ⟨xα.1, hXt_le xα.2⟩) xα.2 ⟨g', hg'_mem⟩
      obtain ⟨xβ, hxβ⟩ := hψX_bij.2 ⟨g' * xα.1 * g'⁻¹, hconj_mem⟩
      refine ⟨φ_X xβ, LinearMap.ext fun t => ?_⟩
      have hxβ_val : (ψ_X (φ_X.symm (φ_X xβ)) : Perm _) = g' * xα.1 * g'⁻¹ := by
        rw [MulEquiv.symm_apply_apply, hxβ]
      have h1 := hXt_del α.1 α.2 t
      have h2 := hXt_del (φ_X xβ).1 (φ_X xβ).2 (L t)
      rw [hxβ_val] at h2
      have hLg' : ∀ y, L y = eAB_del (g' (eAB_del.symm y)) := fun y => by
        simp [L, hL₀]
      have hcomm : g' (xα.1 (eAB_del.symm t)) = (g' * xα.1 * g'⁻¹) (g' (eAB_del.symm t)) := by
        change g' (xα.1 (eAB_del.symm t)) = g' (xα.1 (g'⁻¹ (g' (eAB_del.symm t)))); simp
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [← h1, hLg', eAB_del.symm_apply_apply, hcomm]
      have hLt : g' (eAB_del.symm t) = eAB_del.symm (L t) := by rw [hLg', eAB_del.symm_apply_apply]
      rw [hLt, h2]
    obtain ⟨σ, Teq, hTeq⟩ := aut_alternating_of_linear hb hc L hL_norm
    let T : Fin b → Fin b → ZMod p := fun j k => Teq (Pi.single k 1) j
    let Tinv : Fin b → Fin b → ZMod p := fun j k => Teq.symm (Pi.single k 1) j
    obtain ⟨hT1, hT2⟩ := hmat_inv_of_lin Teq
    refine ⟨v₀, σ, T, Tinv, hT1, hT2, ?_⟩
    have hg₀_eq : g₀ = e_model.symm.permCongr (modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv) := by
      apply Equiv.ext; intro u
      obtain ⟨v, rfl⟩ : ∃ v, u = e_model.symm (e v) := ⟨e.symm (e_model u), by simp [e]⟩
      apply e_model.injective
      rw [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have hlin := modelLinPerm_apply_vec (by omega) hb hp rfl σ T Tinv hT1 hT2 v
      simp only [finCongr_refl, Equiv.refl_apply] at hlin
      rw [hlin]
      have hact := delTensorEquivVec_action (by omega) hb σ Teq L hTeq v
      have h1 : e_model (g₀ (e_model.symm (e v))) = e (eDel (L (eDel.symm v))) := by
        have hsym : e_model.symm (e v) = ψ.symm (ι.symm (eAB_del.symm (eDel.symm v))) := by
          apply e_model.injective
          rw [e_model.apply_symm_apply]
          change e v = e (eDel (eAB_del (ι (ψ (ψ.symm (ι.symm (eAB_del.symm (eDel.symm v))))))))
          simp
        rw [hsym]
        change e (eDel (eAB_del (ι (ψ (g₀ (ψ.symm (ι.symm (eAB_del.symm (eDel.symm v))))))))) =
          e (eDel (eAB_del (L₀ (eAB_del.symm (eDel.symm v)))))
        rw [← hL₀]
        simp only [g', permCongrHom, MulEquiv.coe_mk, Equiv.permCongr_apply]
        rfl
      rw [h1, hact]
    have hpc_mul : ∀ π₁ π₂ : Perm (Fin (p ^ (altDim p c * b))),
        e_model.symm.permCongr (π₁ * π₂) = e_model.symm.permCongr π₁ * e_model.symm.permCongr π₂ := fun π₁ π₂ =>
      Equiv.ext fun u => by simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply]
    have hpc_one : e_model.symm.permCongr 1 = 1 :=
      Equiv.ext fun u => by simp [Equiv.permCongr_apply]
    calc g = (e_model.symm.permCongr (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v₀)) * g₀ := by
            dsimp only [g₀]; rw [← mul_assoc, ← hpc_mul, ← modelTransPerm_add, add_neg_cancel,
              modelTransPerm_zero, hpc_one, one_mul]
      _ = _ := by rw [hg₀_eq, ← hpc_mul]
  exact ⟨hdim, e_model, he_model_zero, hV_model, hAc_model, hG_lin⟩

/-- The symmetrized `GalLab f ℓ`-orbital graph of `(0, rootVecA 0 1 ⊗ w₀)` in model coordinates
equals `modelGraphOfGenList p c b hp (genW2Tensor p c b OB₀)` for the `G₀`-orbit `OB₀` of `w₀`. -/
lemma orbitalGraph_is_modelGraph {f : ℤ[X]} {ℓ : Labelling f} {p c b : ℕ} [Fact p.Prime]
    (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b)
    (e_model : Fin f.natDegree ≃ Fin (p ^ (altDim p c * b)))
    (hV : ∀ v : Fin (altDim p c * b) → ZMod p,
      e_model.symm.permCongr (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v) ∈ GalLab f ℓ)
    (hAc : ∀ σ ∈ alternatingGroup (Fin c),
      e_model.symm.permCongr (modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ (idMatZMod p b) (idMatZMod p b)) ∈ GalLab f ℓ)
    (hG_lin : ∀ g ∈ GalLab f ℓ, ∃ (v₀ : Fin (altDim p c * b) → ZMod p) (σ : Perm (Fin c))
      (T Tinv : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T Tinv) = true ∧
      isIdMatZMod p b (matMulZMod p b Tinv T) = true ∧
      g = e_model.symm.permCongr
        (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v₀ *
         modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv))
    (w₀ : Fin b → ZMod p) (hw₀ : w₀ ≠ 0)
    (Γ : GraphData) (hN : Γ.N = f.natDegree)
    (hΓ_orb : ∀ i j : Fin f.natDegree,
      Γ.toGraph.Adj (finCongr hN.symm i) (finCongr hN.symm j) ↔
        (∃ π ∈ GalLab f ℓ, π (e_model.symm (zvecEquivFin p (altDim p c * b) hp 0)) = i ∧
          π (e_model.symm (zvecEquivFin p (altDim p c * b) hp
            (tensorVec p (altDim p c) b (rootVecA p c ⟨0, by omega⟩ ⟨1, by omega⟩) w₀))) = j) ∨
        (∃ π ∈ GalLab f ℓ, π (e_model.symm (zvecEquivFin p (altDim p c * b) hp 0)) = j ∧
          π (e_model.symm (zvecEquivFin p (altDim p c * b) hp
            (tensorVec p (altDim p c) b (rootVecA p c ⟨0, by omega⟩ ⟨1, by omega⟩) w₀))) = i)) :
    ∃ OB₀ : List (Fin b → ZMod p),
      w₀ ∈ OB₀ ∧ (∀ w ∈ OB₀, w ≠ 0) ∧
      (∀ w ∈ OB₀, ∀ (T Tinv : Fin b → Fin b → ZMod p),
        isIdMatZMod p b (matMulZMod p b T Tinv) = true →
        isIdMatZMod p b (matMulZMod p b Tinv T) = true →
        (∃ v₀ σ, e_model.symm.permCongr
          (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v₀ *
           modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv) ∈ GalLab f ℓ) →
        matVecZMod p b T w ∈ OB₀) ∧
      (∀ u v : Fin Γ.N,
        gAdj Γ u v = gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB₀))
          (e_model (finCongr hN u)) (e_model (finCongr hN v))) := by
  classical
  let m := altDim p c * b
  let e := zvecEquivFin p m hp
  let i0 : Fin c := ⟨0, by omega⟩; let i1 : Fin c := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
  let P_orb (w : Fin b → ZMod p) : Prop :=
    ∃ (σ : Perm (Fin c)) (T Tinv : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T Tinv) = true ∧
      isIdMatZMod p b (matMulZMod p b Tinv T) = true ∧
      e_model.symm.permCongr (modelLinPerm p c b (p ^ m) hp rfl σ T Tinv) ∈ GalLab f ℓ ∧
      matVecZMod p b T w₀ = w
  let OB₀ : List (Fin b → ZMod p) := (nzBVecs p b hp).filter fun w => decide (P_orb w)
  have hnz_mem := (nzBVecs_spec (p := p) (b := b) hp).2
  have hOB_mem : ∀ w, w ∈ OB₀ ↔ w ≠ 0 ∧ P_orb w := fun w => by
    simp [OB₀, hnz_mem]
  have hw₀_in : w₀ ∈ OB₀ := (hOB_mem w₀).2 ⟨hw₀, 1, idMatZMod p b, idMatZMod p b,
    by rw [matMulZMod_id_left]; exact isIdMatZMod_idMat p b,
    by rw [matMulZMod_id_left]; exact isIdMatZMod_idMat p b,
    hAc 1 (alternatingGroup (Fin c)).one_mem,
    by
      funext j; simp only [matVecZMod, idMatZMod]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj.symm]
      · intro h; exact absurd (Finset.mem_univ j) h⟩
  have hpc_mul : ∀ π₁ π₂ : Perm (Fin (p ^ m)),
      e_model.symm.permCongr (π₁ * π₂) = e_model.symm.permCongr π₁ * e_model.symm.permCongr π₂ :=
    fun π₁ π₂ => by apply Equiv.ext; intro u; simp [Equiv.permCongr_apply]
  have heval_aff : ∀ (v₀ : Fin m → ZMod p) (σ : Perm (Fin c)) (T Tinv : Fin b → Fin b → ZMod p)
      (h1 : isIdMatZMod p b (matMulZMod p b T Tinv) = true)
      (h2 : isIdMatZMod p b (matMulZMod p b Tinv T) = true) (x : Fin m → ZMod p),
      e_model.symm.permCongr (modelTransPerm p m (p ^ m) hp rfl v₀ * modelLinPerm p c b (p ^ m) hp rfl σ T Tinv)
        (e_model.symm (e x)) = e_model.symm (e (v₀ + tensorActVec p c b σ T x)) := fun v₀ σ T Tinv h1 h2 x => by
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.Perm.mul_apply]
    have hl := modelLinPerm_apply_vec (by omega) hb hp rfl σ T Tinv h1 h2 x
    have ht := modelTransPerm_apply p m (p ^ m) hp rfl v₀ (tensorActVec p c b σ T x)
    simp only [finCongr_refl, Equiv.refl_apply] at hl ht
    rw [hl, ht]
  have hlin_mul : ∀ (σ₁ σ₂ : Perm (Fin c)) (T₁ T₁' T₂ T₂' : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T₁ T₁') = true → isIdMatZMod p b (matMulZMod p b T₁' T₁) = true →
      isIdMatZMod p b (matMulZMod p b T₂ T₂') = true → isIdMatZMod p b (matMulZMod p b T₂' T₂) = true →
      modelLinPerm p c b (p ^ m) hp rfl σ₁ T₁ T₁' * modelLinPerm p c b (p ^ m) hp rfl σ₂ T₂ T₂' =
      modelLinPerm p c b (p ^ m) hp rfl (σ₁ * σ₂) (matMulZMod p b T₁ T₂) (matMulZMod p b T₂' T₁') :=
    fun σ₁ σ₂ T₁ T₁' T₂ T₂' h11 h12 h21 h22 => by
      ext z; obtain ⟨x, rfl⟩ := e.surjective z
      have h1 := modelLinPerm_apply_vec (by omega) hb hp rfl σ₂ T₂ T₂' h21 h22 x
      have h2 := modelLinPerm_apply_vec (by omega) hb hp rfl σ₁ T₁ T₁' h11 h12 (tensorActVec p c b σ₂ T₂ x)
      have h3 := modelLinPerm_apply_vec (by omega) hb hp rfl (σ₁ * σ₂) (matMulZMod p b T₁ T₂) (matMulZMod p b T₂' T₁')
        (isIdMatZMod_mul_inv h11 h21) (isIdMatZMod_mul_inv h22 h12) x
      simp only [finCongr_refl, Equiv.refl_apply] at h1 h2 h3
      rw [Equiv.Perm.mul_apply, h1, h2, h3, tensorActVec_mul (by omega) hb]
  have hmv_mul : ∀ (A B : Fin b → Fin b → ZMod p) (w : Fin b → ZMod p),
      matVecZMod p b A (matVecZMod p b B w) = matVecZMod p b (matMulZMod p b A B) w := fun A B w => by
    funext i; simp only [matVecZMod, matMulZMod, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hOB_closed : ∀ w ∈ OB₀, ∀ (T Tinv : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T Tinv) = true →
      isIdMatZMod p b (matMulZMod p b Tinv T) = true →
      (∃ v₀ σ, e_model.symm.permCongr
        (modelTransPerm p m (p ^ m) hp rfl v₀ * modelLinPerm p c b (p ^ m) hp rfl σ T Tinv) ∈ GalLab f ℓ) →
      matVecZMod p b T w ∈ OB₀ := by
    intro w hw T Tinv h1 h2 ⟨v₀, σ, hmem⟩
    obtain ⟨hw0, σ₁, T₁, T₁', h11, h12, hmem1, rfl⟩ := (hOB_mem w).1 hw
    have hlin_mem : e_model.symm.permCongr (modelLinPerm p c b (p ^ m) hp rfl σ T Tinv) ∈ GalLab f ℓ := by
      have hm := (GalLab f ℓ).mul_mem (hV (-v₀)) hmem
      rwa [← hpc_mul, ← mul_assoc, ← modelTransPerm_add, neg_add_cancel, modelTransPerm_zero, one_mul] at hm
    have hTw_nz : matVecZMod p b T (matVecZMod p b T₁ w₀) ≠ 0 := fun h0 => hw0 (by
      have hinv := congrArg (matVecZMod p b Tinv) h0
      rw [hmv_mul, isIdMatZMod_eq_idMat h2] at hinv
      have hid : ∀ u, matVecZMod p b (idMatZMod p b) u = u := fun u => by
        funext i; simp only [matVecZMod, idMatZMod]
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [hki.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hid] at hinv; rw [hinv]; funext i; simp [matVecZMod])
    refine (hOB_mem _).2 ⟨hTw_nz, σ * σ₁, matMulZMod p b T T₁, matMulZMod p b T₁' Tinv,
      isIdMatZMod_mul_inv h1 h11, isIdMatZMod_mul_inv h12 h2, ?_, (hmv_mul T T₁ w₀).symm⟩
    have hm := (GalLab f ℓ).mul_mem hlin_mem hmem1
    rwa [← hpc_mul, hlin_mul σ σ₁ T Tinv T₁ T₁' h1 h2 h11 h12] at hm
  refine ⟨OB₀, hw₀_in, fun w hw => ((hOB_mem w).1 hw).1, hOB_closed, fun u v => ?_⟩
  apply Bool.eq_iff_iff.2
  rw [gAdj_eq_true_iff_toGraph, modelGraphOfGenList_adj_iff]
  have hu_eq : finCongr hN.symm (finCongr hN u) = u := by simp
  have hv_eq : finCongr hN.symm (finCongr hN v) = v := by simp
  rw [← hu_eq, ← hv_eq, hΓ_orb]
  set x := e.symm (e_model (finCongr hN u)); set y := e.symm (e_model (finCongr hN v))
  have hx_eq : finCongr hN u = e_model.symm (e x) := by simp [x]
  have hy_eq : finCongr hN v = e_model.symm (e y) := by simp [y]
  have hmem_W : ∀ z : Fin m → ZMod p, z ∈ genW2Tensor p c b OB₀ ↔
      ∃ w ∈ OB₀, ∃ a₁ a₂ : Fin c, a₁ ≠ a₂ ∧ z = tensorVec p (altDim p c) b (rootVecA p c a₁ a₂) w := fun z => by
    simp only [genW2Tensor, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
    exact ⟨fun ⟨w, hw, a₁, a₂, h⟩ => by split_ifs at h with h12; exact ⟨w, hw, a₁, a₂, h12, (Option.some.inj h).symm⟩,
           fun ⟨w, hw, a₁, a₂, h12, h⟩ => ⟨w, hw, a₁, a₂, by simp [h12, h]⟩⟩
  have hdir : ∀ (a d : Fin m → ZMod p),
      (∃ π ∈ GalLab f ℓ, π (e_model.symm (e 0)) = e_model.symm (e a) ∧
        π (e_model.symm (e (tensorVec p (altDim p c) b (rootVecA p c i0 i1) w₀))) = e_model.symm (e d)) ↔
      d - a ∈ genW2Tensor p c b OB₀ := by
    intro a d
    constructor
    · rintro ⟨π, hπ, ha, hd⟩
      obtain ⟨v₀, σ, T, Tinv, h1, h2, rfl⟩ := hG_lin π hπ
      rw [heval_aff v₀ σ T Tinv h1 h2 0] at ha
      rw [heval_aff v₀ σ T Tinv h1 h2 _] at hd
      have ht0 : tensorActVec p c b σ T 0 = 0 := by
        have h := tensorActVec_add (p := p) (c := c) (b := b) (by omega) σ T 0 0
        rw [add_zero] at h
        exact add_left_cancel (show tensorActVec p c b σ T 0 + tensorActVec p c b σ T 0 =
          tensorActVec p c b σ T 0 + 0 by rw [add_zero]; exact h.symm)
      rw [ht0, add_zero] at ha
      have hv₀ : v₀ = a := e.injective (e_model.symm.injective ha)
      have hdeq : v₀ + tensorActVec p c b σ T (tensorVec p (altDim p c) b (rootVecA p c i0 i1) w₀) = d :=
        e.injective (e_model.symm.injective hd)
      rw [tensorActVec_tensorVec (by omega) hb, permActA_rootVecA (by omega)] at hdeq
      have hTw_in : matVecZMod p b T w₀ ∈ OB₀ := hOB_closed w₀ hw₀_in T Tinv h1 h2 ⟨v₀, σ, hπ⟩
      refine (hmem_W _).2 ⟨matVecZMod p b T w₀, hTw_in, σ i0, σ i1, σ.injective.ne h01, ?_⟩
      rw [← hdeq, hv₀, add_sub_cancel_left]; rfl
    · intro hz
      obtain ⟨w, hw, a₁, a₂, h12, hzeq⟩ := (hmem_W _).1 hz
      obtain ⟨_, σ, T, Tinv, h1, h2, hlin_mem, rfl⟩ := (hOB_mem w).1 hw
      obtain ⟨α, hα, hα1, hα2⟩ := alternatingGroup_two_trans (by omega) (σ i0) (σ i1) a₁ a₂ (σ.injective.ne h01) h12
      let g_lin := e_model.symm.permCongr (modelLinPerm p c b (p ^ m) hp rfl α (idMatZMod p b) (idMatZMod p b)) *
        e_model.symm.permCongr (modelLinPerm p c b (p ^ m) hp rfl σ T Tinv)
      let π := e_model.symm.permCongr (modelTransPerm p m (p ^ m) hp rfl a) * g_lin
      have hπ_mem : π ∈ GalLab f ℓ := (GalLab f ℓ).mul_mem (hV a) ((GalLab f ℓ).mul_mem (hAc α hα) hlin_mem)
      have hπ_eq : π = e_model.symm.permCongr
          (modelTransPerm p m (p ^ m) hp rfl a * modelLinPerm p c b (p ^ m) hp rfl (α * σ) T Tinv) := by
        dsimp only [π, g_lin]
        rw [← hpc_mul, hlin_mul α σ (idMatZMod p b) (idMatZMod p b) T Tinv
          (by rw [matMulZMod_id_left]; exact isIdMatZMod_idMat p b)
          (by rw [matMulZMod_id_left]; exact isIdMatZMod_idMat p b) h1 h2,
          matMulZMod_id_left, matMulZMod_id_right, ← hpc_mul]
      refine ⟨π, hπ_mem, ?_, ?_⟩
      · rw [hπ_eq, heval_aff a (α * σ) T Tinv h1 h2 0]
        have ht0 : tensorActVec p c b (α * σ) T 0 = 0 := by
          have h := tensorActVec_add (p := p) (c := c) (b := b) (by omega) (α * σ) T 0 0
          rw [add_zero] at h
          exact add_left_cancel (show tensorActVec p c b (α * σ) T 0 + tensorActVec p c b (α * σ) T 0 =
            tensorActVec p c b (α * σ) T 0 + 0 by rw [add_zero]; exact h.symm)
        rw [ht0, add_zero]
      · rw [hπ_eq, heval_aff a (α * σ) T Tinv h1 h2 _, tensorActVec_tensorVec (by omega) hb,
          permActA_rootVecA (by omega), Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hα1, hα2]
        congr 2; change a + tensorVec p (altDim p c) b (rootVecA p c a₁ a₂) (matVecZMod p b T w₀) = d
        rw [← hzeq, add_sub_cancel]
  rw [hx_eq, hy_eq, hdir x y, hdir y x]
  have hff : ∀ z : Fin f.natDegree, finCongr hN (finCongr hN.symm z) = z := fun z => by simp
  simp only [hff, Equiv.apply_symm_apply, e, m, Equiv.symm_apply_apply, ne_eq, Equiv.apply_eq_iff_eq]
  constructor
  · intro h
    refine ⟨fun hxy => ?_, ?_⟩
    · rw [hxy, sub_self] at h
      rcases h with h1 | h2
      · obtain ⟨w, hw, a₁, a₂, h12, heq⟩ := (hmem_W 0).1 h1
        exact tensorVec_rootVecA_ne_zero (by omega) hb h12 ((hOB_mem w).1 hw).1 heq.symm
      · obtain ⟨w, hw, a₁, a₂, h12, heq⟩ := (hmem_W 0).1 h2
        exact tensorVec_rootVecA_ne_zero (by omega) hb h12 ((hOB_mem w).1 hw).1 heq.symm
    · rcases h with h1 | h2
      · exact Or.inl h1
      · exact Or.inr h2
  · rintro ⟨_, h1 | h2⟩
    · exact Or.inl h1
    · exact Or.inr h2

/-- When `GalLab f ℓ` is primitive, the `G₀`-orbit `OB₀` of any nonzero `w₀ : Fin b → ZMod p`
spans `Fin b → ZMod p`. -/
lemma orbitalGraph_OB_spans {f : ℤ[X]} {ℓ : Labelling f} (hPrim : IsPrimitiveGal f)
    {p c b : ℕ} [Fact p.Prime] (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b)
    (e_model : Fin f.natDegree ≃ Fin (p ^ (altDim p c * b)))
    (hG_lin : ∀ g ∈ GalLab f ℓ, ∃ (v₀ : Fin (altDim p c * b) → ZMod p) (σ : Perm (Fin c))
      (T Tinv : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T Tinv) = true ∧
      isIdMatZMod p b (matMulZMod p b Tinv T) = true ∧
      g = e_model.symm.permCongr
        (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v₀ *
         modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv))
    {OB₀ : List (Fin b → ZMod p)} {w₀ : Fin b → ZMod p} (hw₀_mem : w₀ ∈ OB₀) (hw₀ : w₀ ≠ 0)
    (hOB_closed : ∀ w ∈ OB₀, ∀ (T Tinv : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T Tinv) = true →
      isIdMatZMod p b (matMulZMod p b Tinv T) = true →
      (∃ v₀ σ, e_model.symm.permCongr
        (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v₀ *
         modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv) ∈ GalLab f ℓ) →
      matVecZMod p b T w ∈ OB₀) :
    Submodule.span (ZMod p) (OB₀.toFinset : Set (Fin b → ZMod p)) = ⊤ := by
  classical
  let m := altDim p c * b
  let e := zvecEquivFin p m hp
  let W : Submodule (ZMod p) (Fin b → ZMod p) :=
    Submodule.span (ZMod p) (OB₀.toFinset : Set (Fin b → ZMod p))
  let U : Submodule (ZMod p) (Fin m → ZMod p) :=
    { carrier := {v | ∀ i : Fin (altDim p c), (fun s : Fin b => vecToMat p (altDim p c) b v i s) ∈ W}
      add_mem' := fun {u v} hu hv i => by
        have h : (fun s => vecToMat p (altDim p c) b (u + v) i s) =
            (fun s => vecToMat p (altDim p c) b u i s) + (fun s => vecToMat p (altDim p c) b v i s) := by
          funext s; simp [vecToMat]
        rw [h]; exact W.add_mem (hu i) (hv i)
      zero_mem' := fun i => by
        have h : (fun s => vecToMat p (altDim p c) b 0 i s) = 0 := by funext s; simp [vecToMat]
        rw [h]; exact W.zero_mem
      smul_mem' := fun r v hv i => by
        have h : (fun s => vecToMat p (altDim p c) b (r • v) i s) =
            r • (fun s => vecToMat p (altDim p c) b v i s) := by
          funext s; simp [vecToMat]
        rw [h]; exact W.smul_mem r (hv i) }
  let B_set : Set (Fin f.natDegree) := {x | e.symm (e_model x) ∈ U}
  have hB_block : MulAction.IsBlock (GalLab f ℓ) B_set := by
    intro g
    obtain ⟨v₀, σ, T, Tinv, h1, h2, hgeq⟩ := hG_lin g.1 g.2
    have hT_W : ∀ w ∈ W, matVecZMod p b T w ∈ W := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        exact Submodule.subset_span (List.mem_toFinset.2 (hOB_closed x (List.mem_toFinset.1 hx) T Tinv h1 h2 ⟨v₀, σ, hgeq ▸ g.2⟩))
      | zero =>
        have h0 : matVecZMod p b T 0 = 0 := by funext j; simp [matVecZMod]
        rw [h0]; exact W.zero_mem
      | add x y _ _ ihx ihy =>
        have ha : matVecZMod p b T (x + y) = matVecZMod p b T x + matVecZMod p b T y := by
          funext j; simp [matVecZMod, mul_add, Finset.sum_add_distrib]
        rw [ha]; exact W.add_mem ihx ihy
      | smul r x _ ihx =>
        have hs : matVecZMod p b T (r • x) = r • matVecZMod p b T x := by
          funext j; simp only [matVecZMod, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hs]; exact W.smul_mem r ihx
    have hact_U : ∀ u ∈ U, tensorActVec p c b σ T u ∈ U := by
      intro u hu i
      have hrow : (fun s => vecToMat p (altDim p c) b (tensorActVec p c b σ T u) i s) =
          matVecZMod p b T (fun k => permActA p c σ (fun r => vecToMat p (altDim p c) b u r k) i) := by
        funext s; unfold tensorActVec; rw [vecToMat_matToVec hb]
        simp only [matVecZMod]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [hrow]; apply hT_W
      let M_u : Fin (altDim p c) → Fin b → ZMod p := fun r k => vecToMat p (altDim p c) b u r k
      have hlinA : ∀ (v : Fin (altDim p c) → ZMod p) (j : Fin (altDim p c)),
          permActA p c σ v j = ∑ r : Fin (altDim p c), permActA p c σ (Pi.single r 1) j * v r := fun v j => by
        have hv : v = ∑ r : Fin (altDim p c), v r • Pi.single r (1 : ZMod p) := by
          funext t; simp [Finset.sum_apply, Pi.single_apply]
        have hpa_sum : ∀ (S : Finset (Fin (altDim p c))) (f_a : Fin (altDim p c) → Fin (altDim p c) → ZMod p),
            permActA p c σ (∑ r ∈ S, f_a r) = ∑ r ∈ S, permActA p c σ (f_a r) := fun S f_a => by
          induction S using Finset.cons_induction with
          | empty =>
            apply (altVecEquivDeletedPerm p c (by omega)).injective
            rw [Finset.sum_empty, Finset.sum_empty, permActA_eq_equiv (by omega), map_zero, map_zero]
          | cons r s hr ih => rw [Finset.sum_cons, Finset.sum_cons, permActA_add (by omega), ih]
        conv_lhs => rw [hv]
        rw [hpa_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun r _ => by rw [permActA_smul (by omega), Pi.smul_apply, smul_eq_mul, mul_comm]
      have hvec_eq : (fun k => permActA p c σ (fun r => M_u r k) i) =
          ∑ r : Fin (altDim p c), permActA p c σ (Pi.single r 1) i • M_u r := by
        funext k; rw [Finset.sum_apply, hlinA]; rfl
      rw [hvec_eq]; exact Submodule.sum_mem W fun r _ => W.smul_mem _ (hu r)
    have hg_vec : ∀ x : Fin f.natDegree, e.symm (e_model (g.1 x)) = v₀ + tensorActVec p c b σ T (e.symm (e_model x)) := fun x => by
      have hx : x = e_model.symm (e (e.symm (e_model x))) := by simp [e]
      conv_lhs => rw [hx, hgeq]
      simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.Perm.mul_apply]
      have hl := modelLinPerm_apply_vec (by omega) hb hp rfl σ T Tinv h1 h2 (e.symm (e_model x))
      have ht := modelTransPerm_apply p m (p ^ m) hp rfl v₀ (tensorActVec p c b σ T (e.symm (e_model x)))
      simp only [finCongr_refl, Equiv.refl_apply] at hl ht
      rw [← e.apply_symm_apply (e_model x), hl, ht, e.symm_apply_apply, e.symm_apply_apply]
    have hstep_B : ∀ g' : GalLab f ℓ, g' • B_set = B_set ∨ Disjoint (g' • B_set) B_set := fun g' => by
      obtain ⟨v₀', σ', T', Tinv', h1', h2', hgeq'⟩ := hG_lin g'.1 g'.2
      have hT_W' : ∀ w ∈ W, matVecZMod p b T' w ∈ W := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem x hx =>
          exact Submodule.subset_span (List.mem_toFinset.2 (hOB_closed x (List.mem_toFinset.1 hx) T' Tinv' h1' h2' ⟨v₀', σ', hgeq' ▸ g'.2⟩))
        | zero =>
          have h0 : matVecZMod p b T' 0 = 0 := by funext j; simp [matVecZMod]
          rw [h0]; exact W.zero_mem
        | add x y _ _ ihx ihy =>
          have ha : matVecZMod p b T' (x + y) = matVecZMod p b T' x + matVecZMod p b T' y := by
            funext j; simp [matVecZMod, mul_add, Finset.sum_add_distrib]
          rw [ha]; exact W.add_mem ihx ihy
        | smul r x _ ihx =>
          have hs : matVecZMod p b T' (r • x) = r • matVecZMod p b T' x := by
            funext j; simp only [matVecZMod, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [hs]; exact W.smul_mem r ihx
      have hact_U' : ∀ u ∈ U, tensorActVec p c b σ' T' u ∈ U := by
        intro u hu i
        have hrow : (fun s => vecToMat p (altDim p c) b (tensorActVec p c b σ' T' u) i s) =
            matVecZMod p b T' (fun k => permActA p c σ' (fun r => vecToMat p (altDim p c) b u r k) i) := by
          funext s; unfold tensorActVec; rw [vecToMat_matToVec hb]
          simp only [matVecZMod]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
        rw [hrow]; apply hT_W'
        let M_u : Fin (altDim p c) → Fin b → ZMod p := fun r k => vecToMat p (altDim p c) b u r k
        have hlinA : ∀ (v : Fin (altDim p c) → ZMod p) (j : Fin (altDim p c)),
            permActA p c σ' v j = ∑ r : Fin (altDim p c), permActA p c σ' (Pi.single r 1) j * v r := fun v j => by
          have hv : v = ∑ r : Fin (altDim p c), v r • Pi.single r (1 : ZMod p) := by
            funext t; simp [Finset.sum_apply, Pi.single_apply]
          have hpa_sum : ∀ (S : Finset (Fin (altDim p c))) (f_a : Fin (altDim p c) → Fin (altDim p c) → ZMod p),
              permActA p c σ' (∑ r ∈ S, f_a r) = ∑ r ∈ S, permActA p c σ' (f_a r) := fun S f_a => by
            induction S using Finset.cons_induction with
            | empty =>
              apply (altVecEquivDeletedPerm p c (by omega)).injective
              rw [Finset.sum_empty, Finset.sum_empty, permActA_eq_equiv (by omega), map_zero, map_zero]
            | cons r s hr ih => rw [Finset.sum_cons, Finset.sum_cons, permActA_add (by omega), ih]
          conv_lhs => rw [hv]
          rw [hpa_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun r _ => by rw [permActA_smul (by omega), Pi.smul_apply, smul_eq_mul, mul_comm]
        have hvec_eq : (fun k => permActA p c σ' (fun r => M_u r k) i) =
            ∑ r : Fin (altDim p c), permActA p c σ' (Pi.single r 1) i • M_u r := by
          funext k; rw [Finset.sum_apply, hlinA]; rfl
        rw [hvec_eq]; exact Submodule.sum_mem W fun r _ => W.smul_mem _ (hu r)
      have hg_vec' : ∀ x : Fin f.natDegree, e.symm (e_model (g'.1 x)) = v₀' + tensorActVec p c b σ' T' (e.symm (e_model x)) := fun x => by
        have hx : x = e_model.symm (e (e.symm (e_model x))) := by simp [e]
        conv_lhs => rw [hx, hgeq']
        simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.Perm.mul_apply]
        have hl := modelLinPerm_apply_vec (by omega) hb hp rfl σ' T' Tinv' h1' h2' (e.symm (e_model x))
        have ht := modelTransPerm_apply p m (p ^ m) hp rfl v₀' (tensorActVec p c b σ' T' (e.symm (e_model x)))
        simp only [finCongr_refl, Equiv.refl_apply] at hl ht
        rw [← e.apply_symm_apply (e_model x), hl, ht, e.symm_apply_apply, e.symm_apply_apply]
      by_cases hdisj : Disjoint (g' • B_set) B_set
      · exact Or.inr hdisj
      · left
        rw [Set.not_disjoint_iff] at hdisj
        obtain ⟨y, ⟨x, hxB, rfl⟩, hyB⟩ := hdisj
        have hv0_U : v₀' ∈ U := by
          have h1'' : v₀' + tensorActVec p c b σ' T' (e.symm (e_model x)) ∈ U := by
            have := hg_vec' x; rw [← this]; exact hyB
          have h2'' := hact_U' _ hxB
          simpa using U.sub_mem h1'' h2''
        ext z; constructor
        · rintro ⟨x', hx'B, rfl⟩
          change e.symm (e_model (g'.1 x')) ∈ U
          rw [hg_vec']; exact U.add_mem hv0_U (hact_U' _ hx'B)
        · intro hzB
          have hsub : g' • B_set ⊆ B_set := by
            rintro _ ⟨x', hx'B, rfl⟩; change e.symm (e_model (g'.1 x')) ∈ U
            rw [hg_vec']; exact U.add_mem hv0_U (hact_U' _ hx'B)
          have hfin : B_set.Finite := Set.toFinite B_set
          have hcard : (hfin.image (g' • ·)).toFinset.card = hfin.toFinset.card := by
            have h1 : (hfin.image (g' • ·)).toFinset = hfin.toFinset.image (g' • ·) := by
              ext; simp [Set.mem_smul_set, B_set]
            rw [h1, Finset.card_image_of_injective _ (MulAction.injective g')]
          have heq_fs : (hfin.image (g' • ·)).toFinset = hfin.toFinset :=
            Finset.eq_of_subset_of_card_le (fun a ha => hfin.mem_toFinset.2 (hsub (by simpa using ha))) hcard.ge
          have : z ∈ (hfin.image (g' • ·)).toFinset := heq_fs ▸ hfin.mem_toFinset.2 hzB
          simpa using this
    intro g₂ hne
    rcases hstep_B (g₂⁻¹ * g) with heq | hdisj
    · exfalso; apply hne
      have := congrArg (g₂ • ·) heq
      simpa [mul_smul] using this
    · rw [Set.disjoint_left] at hdisj ⊢
      intro z hz1 hz2
      exact hdisj (by rw [mul_smul]; exact Set.smul_mem_smul_set hz1)
        (by
          have : g₂⁻¹ • z ∈ g₂⁻¹ • (g₂ • B_set) := Set.smul_mem_smul_set hz2
          simpa [← mul_smul] using this)
  have hP := (isPrimitiveGal_iff ℓ).1 hPrim
  have htriv := hP.2 hB_block
  have h0_in : e_model.symm (e 0) ∈ B_set := by
    change e.symm (e_model (e_model.symm (e 0))) ∈ U; simp [U.zero_mem]
  have h1_in : e_model.symm (e (tensorVec p (altDim p c) b (rootVecA p c ⟨0, by omega⟩ ⟨1, by omega⟩) w₀)) ∈ B_set := by
    change e.symm (e_model (e_model.symm (e _))) ∈ U
    rw [e_model.apply_symm_apply, e.symm_apply_apply]
    intro i
    have hrow : (fun s => vecToMat p (altDim p c) b
        (tensorVec p (altDim p c) b (rootVecA p c ⟨0, by omega⟩ ⟨1, by omega⟩) w₀) i s) =
        rootVecA p c ⟨0, by omega⟩ ⟨1, by omega⟩ i • w₀ := by
      funext s; simp [tensorVec, vecToMat_matToVec hb]
    rw [hrow]; exact W.smul_mem _ (Submodule.subset_span (List.mem_toFinset.2 hw₀_mem))
  have hne01 : e_model.symm (e 0) ≠
      e_model.symm (e (tensorVec p (altDim p c) b (rootVecA p c ⟨0, by omega⟩ ⟨1, by omega⟩) w₀)) := fun h =>
    tensorVec_rootVecA_ne_zero (by omega) hb (by simp [Fin.ext_iff]) hw₀ (e.injective (e_model.symm.injective h)).symm
  have hB_top : B_set = Set.univ := by
    rcases htriv with hsub | htop
    · exact absurd (hsub h0_in h1_in) hne01
    · exact htop
  rw [eq_top_iff]; intro w _
  let v := tensorVec p (altDim p c) b (rootVecA p c ⟨0, by omega⟩ ⟨1, by omega⟩) w
  have hv_U : v ∈ U := by
    have : e_model.symm (e v) ∈ B_set := by rw [hB_top]; trivial
    simpa [B_set, e] using this
  have hr_ne : rootVecA p c ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0 := fun h0 => by
    have hne : (⟨0, by omega⟩ : Fin c) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    exact tensorVec_rootVecA_ne_zero (by omega) hb hne hw₀ (by funext k; simp [tensorVec, matToVec, h0])
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.1 hr_ne
  have hrow := hv_U a₀
  have hrow_eq : (fun s => vecToMat p (altDim p c) b v a₀ s) =
      rootVecA p c ⟨0, by omega⟩ ⟨1, by omega⟩ a₀ • w := by
    funext s; simp [v, tensorVec, vecToMat_matToVec hb]
  rw [hrow_eq] at hrow
  have hsc := W.smul_mem (rootVecA p c ⟨0, by omega⟩ ⟨1, by omega⟩ a₀)⁻¹ hrow
  rwa [smul_smul, inv_mul_cancel₀ ha₀, one_smul] at hsc

/-- General `b ≥ 1` transfer of `A_c × 1 ≤ G₀` from model coordinates `e_model` to any recovered
coordinate system `(φ, φ_inv)` fixing `0` with `G ≤ φ⁻¹ (V ⋊ (S_c × GL_b(p))) φ` and
`p ^ (b^2) < c!/2`. Uses simplicity of `A_c` (`alternatingGroup_normal_eq_bot_or_top`) and
`|(Matrix (Fin b) (Fin b) (ZMod p))ˣ| ≤ p ^ (b^2)`. -/
lemma ac_in_phi_of_ac_in_model {f : ℤ[X]} {ℓ : Labelling f} {p c b : ℕ} [Fact p.Prime]
    (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b) (hpb2_fac : p ^ (b ^ 2) < Nat.factorial c / 2)
    (hpos : 0 < f.natDegree)
    (e_model : Fin f.natDegree ≃ Fin (p ^ (altDim p c * b)))
    (he_zero : e_model ⟨0, hpos⟩ = zvecEquivFin p (altDim p c * b) hp 0)
    (hAc_m : ∀ σ ∈ alternatingGroup (Fin c),
      e_model.symm.permCongr (modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ (idMatZMod p b) (idMatZMod p b)) ∈ GalLab f ℓ)
    {φ : Fin f.natDegree → Fin (p ^ (altDim p c * b))}
    {φ_inv : Fin (p ^ (altDim p c * b)) → Fin f.natDegree}
    (hbij1 : ∀ u, φ_inv (φ u) = u) (hbij2 : ∀ x, φ (φ_inv x) = x)
    (hφ0 : φ ⟨0, hpos⟩ = zvecEquivFin p (altDim p c * b) hp 0)
    (hG_lin_φ : ∀ g ∈ GalLab f ℓ, ∃ (v₀ : Fin (altDim p c * b) → ZMod p) (σ : Perm (Fin c))
      (T Tinv : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T Tinv) = true ∧
      isIdMatZMod p b (matMulZMod p b Tinv T) = true ∧
      g = conjPermVia φ φ_inv
        (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v₀ *
         modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv)) :
    ∀ σ ∈ alternatingGroup (Fin c),
      conjPermVia φ φ_inv (modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ
        (fun i j => if i = j then 1 else 0) (fun i j => if i = j then 1 else 0)) ∈ GalLab f ℓ := by
  classical
  let m := altDim p c * b
  let e := zvecEquivFin p m hp
  let φE : Fin f.natDegree ≃ Fin (p ^ m) := ⟨φ, φ_inv, hbij1, hbij2⟩
  have hidB : (fun i j : Fin b => if i = j then (1 : ZMod p) else 0) = idMatZMod p b := rfl
  rw [hidB]
  have hconj_eq : ∀ π : Perm (Fin (p ^ m)), conjPermVia φ φ_inv π = φE.symm.permCongr π := fun π =>
    Equiv.ext fun u => permOfTables_apply (fun x => by simp [hbij1, hbij2]) (fun x => by simp [hbij1, hbij2]) u
  have ht0 : ∀ (σ : Perm (Fin c)) (T : Fin b → Fin b → ZMod p), tensorActVec p c b σ T 0 = 0 := fun σ T => by
    have h := tensorActVec_add (p := p) (c := c) (b := b) (by omega) σ T 0 0
    rw [add_zero] at h
    exact add_left_cancel (show tensorActVec p c b σ T 0 + tensorActVec p c b σ T 0 =
      tensorActVec p c b σ T 0 + 0 by rw [add_zero]; exact h.symm)
  have hlin_inj : ∀ (σ₁ σ₂ : Perm (Fin c)) (T₁ T₁' T₂ T₂' : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T₁ T₁') = true → isIdMatZMod p b (matMulZMod p b T₁' T₁) = true →
      isIdMatZMod p b (matMulZMod p b T₂ T₂') = true → isIdMatZMod p b (matMulZMod p b T₂' T₂) = true →
      modelLinPerm p c b (p ^ m) hp rfl σ₁ T₁ T₁' =
      modelLinPerm p c b (p ^ m) hp rfl σ₂ T₂ T₂' → σ₁ = σ₂ ∧ T₁ = T₂ := by
    intro σ₁ σ₂ T₁ T₁' T₂ T₂' h11 h12 h21 h22 heq
    have hact : ∀ x, tensorActVec p c b σ₁ T₁ x = tensorActVec p c b σ₂ T₂ x := fun x => by
      have h1 := modelLinPerm_apply_vec (by omega) hb hp rfl σ₁ T₁ T₁' h11 h12 x
      have h2 := modelLinPerm_apply_vec (by omega) hb hp rfl σ₂ T₂ T₂' h21 h22 x
      simp only [finCongr_refl, Equiv.refl_apply] at h1 h2
      exact e.injective (by rw [← h1, ← h2, heq])
    have hTnz : ∀ (T T' : Fin b → Fin b → ZMod p), isIdMatZMod p b (matMulZMod p b T' T) = true →
        ∀ k : Fin b, (fun r : Fin b => T r k) ≠ 0 := fun T T' hA k h0 => by
      have hkk : matMulZMod p b T' T k k = 1 := by rw [isIdMatZMod_eq_idMat hA]; simp [idMatZMod]
      have hz : matMulZMod p b T' T k k = 0 := by
        simp only [matMulZMod]; exact Finset.sum_eq_zero fun s _ => by rw [congrFun h0 s, Pi.zero_apply, mul_zero]
      exact one_ne_zero (hkk.symm.trans hz)
    have hprod : ∀ (i j : Fin c) (k : Fin b), i ≠ j →
        tensorVec p (altDim p c) b (rootVecA p c (σ₁ i) (σ₁ j)) (fun r => T₁ r k) =
        tensorVec p (altDim p c) b (rootVecA p c (σ₂ i) (σ₂ j)) (fun r => T₂ r k) := fun i j k hij => by
      have h := hact (tensorVec p (altDim p c) b (rootVecA p c i j) (Pi.single (M := fun _ => ZMod p) k (1 : ZMod p)))
      rw [tensorActVec_tensorVec (by omega) hb, tensorActVec_tensorVec (by omega) hb,
        permActA_rootVecA (by omega), permActA_rootVecA (by omega)] at h
      have hcol : ∀ T : Fin b → Fin b → ZMod p,
          (fun r => ∑ j : Fin b, T r j * Pi.single (M := fun _ => ZMod p) k (1 : ZMod p) j) = fun r => T r k := fun T => by
        funext r
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [Pi.single_apply, hjk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      simpa [hcol] using h
    have hσ : σ₁ = σ₂ := by
      refine Equiv.ext fun i => ?_
      let j : Fin c := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      let l : Fin c := if i.1 = 0 then ⟨2, by omega⟩ else if i.1 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
      have hij : i ≠ j := by intro h; dsimp only [j] at h; split_ifs at h <;> (have := congrArg Fin.val h; simp at this; omega)
      have hil : i ≠ l := by intro h; dsimp only [l] at h; split_ifs at h <;> (have := congrArg Fin.val h; simp at this; omega)
      have hjl : j ≠ l := by by_cases h0 : i.1 = 0 <;> by_cases h1 : i.1 = 1 <;> simp [j, l, h0, h1, Fin.ext_iff]
      have hc1 := (tensorVec_rootVecA_eq_iff (by omega) hb (σ₁.injective.ne hij) (σ₂.injective.ne hij)
        (hTnz T₁ T₁' h12 ⟨0, hb⟩) (hTnz T₂ T₂' h22 ⟨0, hb⟩)).1 (hprod i j ⟨0, hb⟩ hij)
      have hc2 := (tensorVec_rootVecA_eq_iff (by omega) hb (σ₁.injective.ne hil) (σ₂.injective.ne hil)
        (hTnz T₁ T₁' h12 ⟨0, hb⟩) (hTnz T₂ T₂' h22 ⟨0, hb⟩)).1 (hprod i l ⟨0, hb⟩ hil)
      rcases hc1 with ⟨hA, _, _⟩ | ⟨hA, _, _⟩
      · exact hA
      · rcases hc2 with ⟨hC, _, _⟩ | ⟨hC, _, _⟩
        · exact hC
        · exact absurd (σ₂.injective (hA.symm.trans hC)) hjl
    subst hσ
    have hT : T₁ = T₂ := by
      funext r k
      have h01' : (⟨0, by omega⟩ : Fin c) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      rcases (tensorVec_rootVecA_eq_iff (by omega) hb (σ₁.injective.ne h01') (σ₁.injective.ne h01')
        (hTnz T₁ T₁' h12 k) (hTnz T₂ T₂' h22 k)).1 (hprod ⟨0, by omega⟩ ⟨1, by omega⟩ k h01') with
        ⟨_, _, hw⟩ | ⟨habs, _, _⟩
      · exact congrFun hw r
      · exact absurd (σ₁.injective habs) h01'
    exact ⟨rfl, hT⟩
  have hG0_lin_φ : ∀ α : alternatingGroup (Fin c),
      ∃ (σ : Perm (Fin c)) (T Tinv : Fin b → Fin b → ZMod p),
        isIdMatZMod p b (matMulZMod p b T Tinv) = true ∧
        isIdMatZMod p b (matMulZMod p b Tinv T) = true ∧
        e_model.symm.permCongr (modelLinPerm p c b (p ^ m) hp rfl α.1 (idMatZMod p b) (idMatZMod p b)) =
          conjPermVia φ φ_inv (modelLinPerm p c b (p ^ m) hp rfl σ T Tinv) := by
    intro α
    obtain ⟨v₀, σ, T, Tinv, h1, h2, hgeq⟩ := hG_lin_φ _ (hAc_m α.1 α.2)
    have hv0 : v₀ = 0 := by
      have hfix_m : e_model.symm.permCongr
          (modelLinPerm p c b (p ^ m) hp rfl α.1 (idMatZMod p b) (idMatZMod p b)) ⟨0, hpos⟩ = ⟨0, hpos⟩ := by
        apply e_model.injective
        rw [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply, he_zero]
        have hl := modelLinPerm_apply_vec (by omega) hb hp rfl α.1 (idMatZMod p b) (idMatZMod p b)
          (by rw [matMulZMod_id_left]; exact isIdMatZMod_idMat p b)
          (by rw [matMulZMod_id_left]; exact isIdMatZMod_idMat p b) 0
        simp only [finCongr_refl, Equiv.refl_apply, ht0] at hl; exact hl
      have hval_φ : conjPermVia φ φ_inv (modelTransPerm p m (p ^ m) hp rfl v₀ *
          modelLinPerm p c b (p ^ m) hp rfl σ T Tinv) ⟨0, hpos⟩ = φ_inv (e v₀) := by
        rw [hconj_eq, Equiv.permCongr_apply, Equiv.symm_symm]
        change φ_inv ((modelTransPerm _ _ _ hp rfl v₀ * modelLinPerm _ _ _ _ hp rfl σ T Tinv) (φ ⟨0, hpos⟩)) = _
        rw [hφ0, Equiv.Perm.mul_apply]
        have hl := modelLinPerm_apply_vec (by omega) hb hp rfl σ T Tinv h1 h2 0
        simp only [finCongr_refl, Equiv.refl_apply, ht0] at hl; rw [hl]
        have ht := modelTransPerm_apply p m (p ^ m) hp rfl v₀ 0
        simp only [finCongr_refl, Equiv.refl_apply, add_zero] at ht; rw [ht]
      rw [hgeq, hval_φ] at hfix_m
      have := congrArg φ hfix_m; rw [hbij2, hφ0] at this; exact e.injective this
    subst hv0
    exact ⟨σ, T, Tinv, h1, h2, by rwa [modelTransPerm_zero, one_mul] at hgeq⟩
  let toMat (T : Fin b → Fin b → ZMod p) : Matrix (Fin b) (Fin b) (ZMod p) := Matrix.of T
  have hmat_one : toMat (idMatZMod p b) = 1 := by
    ext i j; simp [toMat, idMatZMod, Matrix.one_apply]
  have hmat_mul : ∀ A B : Fin b → Fin b → ZMod p, toMat (matMulZMod p b A B) = toMat A * toMat B := fun A B => by
    ext i j; simp [toMat, matMulZMod, Matrix.mul_apply]
  let ψ1Fun (α : alternatingGroup (Fin c)) : Perm (Fin c) := (hG0_lin_φ α).choose
  let ψ2Fun (α : alternatingGroup (Fin c)) : (Matrix (Fin b) (Fin b) (ZMod p))ˣ :=
    let T := (hG0_lin_φ α).choose_spec.choose
    let Tinv := (hG0_lin_φ α).choose_spec.choose_spec.choose
    let h1 := (hG0_lin_φ α).choose_spec.choose_spec.choose_spec.1
    let h2 := (hG0_lin_φ α).choose_spec.choose_spec.choose_spec.2.1
    ⟨toMat T, toMat Tinv,
      by rw [← hmat_mul, isIdMatZMod_eq_idMat h1, hmat_one],
      by rw [← hmat_mul, isIdMatZMod_eq_idMat h2, hmat_one]⟩
  have hlin_mul_b : ∀ (σ₁ σ₂ : Perm (Fin c)) (T₁ T₁' T₂ T₂' : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T₁ T₁') = true → isIdMatZMod p b (matMulZMod p b T₁' T₁) = true →
      isIdMatZMod p b (matMulZMod p b T₂ T₂') = true → isIdMatZMod p b (matMulZMod p b T₂' T₂) = true →
      modelLinPerm p c b (p ^ m) hp rfl σ₁ T₁ T₁' * modelLinPerm p c b (p ^ m) hp rfl σ₂ T₂ T₂' =
      modelLinPerm p c b (p ^ m) hp rfl (σ₁ * σ₂) (matMulZMod p b T₁ T₂) (matMulZMod p b T₂' T₁') :=
    fun σ₁ σ₂ T₁ T₁' T₂ T₂' h11 h12 h21 h22 => by
      ext z; obtain ⟨x, rfl⟩ := e.surjective z
      have h1 := modelLinPerm_apply_vec (by omega) hb hp rfl σ₂ T₂ T₂' h21 h22 x
      have h2 := modelLinPerm_apply_vec (by omega) hb hp rfl σ₁ T₁ T₁' h11 h12 (tensorActVec p c b σ₂ T₂ x)
      have h3 := modelLinPerm_apply_vec (by omega) hb hp rfl (σ₁ * σ₂) (matMulZMod p b T₁ T₂) (matMulZMod p b T₂' T₁')
        (isIdMatZMod_mul_inv h11 h21) (isIdMatZMod_mul_inv h22 h12) x
      simp only [finCongr_refl, Equiv.refl_apply] at h1 h2 h3
      rw [Equiv.Perm.mul_apply, h1, h2, h3, tensorActVec_mul (by omega) hb]
  have hmul_spec : ∀ α₁ α₂ : alternatingGroup (Fin c),
      ψ1Fun (α₁ * α₂) = ψ1Fun α₁ * ψ1Fun α₂ ∧ ψ2Fun (α₁ * α₂) = ψ2Fun α₁ * ψ2Fun α₂ := by
    intro α₁ α₂
    have hA := (hG0_lin_φ α₁).choose_spec.choose_spec.choose_spec
    have hB := (hG0_lin_φ α₂).choose_spec.choose_spec.choose_spec
    have hAB := (hG0_lin_φ (α₁ * α₂)).choose_spec.choose_spec.choose_spec
    have hpc_mul_φ : ∀ π₁ π₂ : Perm (Fin (p ^ m)),
        φE.symm.permCongr (π₁ * π₂) = φE.symm.permCongr π₁ * φE.symm.permCongr π₂ :=
      fun π₁ π₂ => by apply Equiv.ext; intro u; simp [Equiv.permCongr_apply]
    have hpc_mul_m : ∀ π₁ π₂ : Perm (Fin (p ^ m)),
        e_model.symm.permCongr (π₁ * π₂) = e_model.symm.permCongr π₁ * e_model.symm.permCongr π₂ :=
      fun π₁ π₂ => by apply Equiv.ext; intro u; simp [Equiv.permCongr_apply]
    set T1 := (hG0_lin_φ α₁).choose_spec.choose
    set Ti1 := (hG0_lin_φ α₁).choose_spec.choose_spec.choose
    set T2 := (hG0_lin_φ α₂).choose_spec.choose
    set Ti2 := (hG0_lin_φ α₂).choose_spec.choose_spec.choose
    set T12 := (hG0_lin_φ (α₁ * α₂)).choose_spec.choose
    set Ti12 := (hG0_lin_φ (α₁ * α₂)).choose_spec.choose_spec.choose
    have hprod_eq : conjPermVia φ φ_inv (modelLinPerm p c b (p ^ m) hp rfl (ψ1Fun (α₁ * α₂)) T12 Ti12) =
        conjPermVia φ φ_inv (modelLinPerm p c b (p ^ m) hp rfl (ψ1Fun α₁ * ψ1Fun α₂)
          (matMulZMod p b T1 T2) (matMulZMod p b Ti2 Ti1)) := by
      rw [← hAB.2.2, ← hlin_mul_b _ _ T1 Ti1 T2 Ti2 hA.1 hA.2.1 hB.1 hB.2.1,
        hconj_eq, hpc_mul_φ, ← hconj_eq, ← hconj_eq, ← hA.2.2, ← hB.2.2, ← hpc_mul_m,
        hlin_mul_b _ _ _ _ _ _ (by rw [matMulZMod_id_left]; exact isIdMatZMod_idMat p b)
          (by rw [matMulZMod_id_left]; exact isIdMatZMod_idMat p b)
          (by rw [matMulZMod_id_left]; exact isIdMatZMod_idMat p b)
          (by rw [matMulZMod_id_left]; exact isIdMatZMod_idMat p b),
        matMulZMod_id_left]; rfl
    rw [hconj_eq, hconj_eq] at hprod_eq
    have hlin_eq := (Equiv.permCongr φE.symm).injective hprod_eq
    obtain ⟨hσ, hT⟩ := hlin_inj _ _ _ _ _ _ hAB.1 hAB.2.1
      (isIdMatZMod_mul_inv hA.1 hB.1) (isIdMatZMod_mul_inv hB.2.1 hA.2.1) hlin_eq
    refine ⟨hσ, Units.ext ?_⟩
    change toMat _ = toMat _ * toMat _
    rw [← hmat_mul, hT]
  let ψ1 : alternatingGroup (Fin c) →* Perm (Fin c) :=
    { toFun := ψ1Fun,
      map_one' := mul_left_cancel (a := ψ1Fun 1) (by
        rw [mul_one]; have h := (hmul_spec 1 1).1; rw [mul_one] at h; exact h.symm),
      map_mul' := fun x y => (hmul_spec x y).1 }
  let ψ2 : alternatingGroup (Fin c) →* (Matrix (Fin b) (Fin b) (ZMod p))ˣ :=
    { toFun := ψ2Fun,
      map_one' := mul_left_cancel (a := ψ2Fun 1) (by
        rw [mul_one]; have h := (hmul_spec 1 1).2; rw [mul_one] at h; exact h.symm),
      map_mul' := fun x y => (hmul_spec x y).2 }
  have : Nontrivial (Fin c) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  have hcard_Ac : 2 * Nat.card (alternatingGroup (Fin c)) = Nat.factorial c := by
    rw [two_mul_nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hψ2_ker_top : ψ2.ker = ⊤ := by
    rcases alternatingGroup_normal_eq_bot_or_top (by omega) ψ2.ker with hbot | htop
    · exfalso
      have hinj : Function.Injective ψ2 := (MonoidHom.ker_eq_bot_iff ψ2).1 hbot
      have hle : Nat.card (alternatingGroup (Fin c)) ≤ Nat.card (Matrix (Fin b) (Fin b) (ZMod p))ˣ := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_le_of_injective ψ2 hinj
      have hu : Nat.card (Matrix (Fin b) (Fin b) (ZMod p))ˣ ≤ p ^ (b ^ 2) := by
        rw [Nat.card_eq_fintype_card]
        refine (Fintype.card_le_of_injective (Units.val : (Matrix (Fin b) (Fin b) (ZMod p))ˣ → Matrix (Fin b) (Fin b) (ZMod p))
          Units.val_injective).trans ?_
        change Fintype.card (Fin b → Fin b → ZMod p) ≤ p ^ (b ^ 2)
        rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul, sq]
      omega
    · exact htop
  have hmid : modelLinPerm p c b (p ^ m) hp rfl 1 (idMatZMod p b) (idMatZMod p b) = 1 := by
    apply Equiv.ext; intro z; obtain ⟨x, rfl⟩ := e.surjective z
    have hl := modelLinPerm_apply_vec (by omega) hb hp rfl 1 (idMatZMod p b) (idMatZMod p b)
      (by rw [matMulZMod_id_left]; exact isIdMatZMod_idMat p b)
      (by rw [matMulZMod_id_left]; exact isIdMatZMod_idMat p b) x
    have hto : tensorActVec p c b 1 (idMatZMod p b) x = x := tensorActVec_one (by omega) hb x
    simp only [finCongr_refl, Equiv.refl_apply, hto] at hl; exact hl
  have hpc_one_φ : φE.symm.permCongr 1 = 1 := by apply Equiv.ext; intro u; simp [Equiv.permCongr_apply]
  have hpc_one_m : e_model.symm.permCongr 1 = 1 := by apply Equiv.ext; intro u; simp [Equiv.permCongr_apply]
  have hψ1_inj : Function.Injective ψ1 := by
    rw [← MonoidHom.ker_eq_bot_iff]
    rcases alternatingGroup_normal_eq_bot_or_top (by omega) ψ1.ker with hbot | htop
    · exact hbot
    · exfalso
      let i0' : Fin c := ⟨0, by omega⟩; let i1' : Fin c := ⟨1, by omega⟩; let i2' : Fin c := ⟨2, by omega⟩
      have hsign3 : Perm.sign (Equiv.swap i0' i2' * Equiv.swap i0' i1') = 1 := by
        rw [map_mul, Perm.sign_swap (by simp [Fin.ext_iff, i0', i2']),
          Perm.sign_swap (by simp [Fin.ext_iff, i0', i1'])]; decide
      have hne3 : Equiv.swap i0' i2' * Equiv.swap i0' i1' ≠ 1 := fun h => by
        have hval := congrArg (fun ρ : Perm (Fin c) => ρ i0') h
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff, i0', i1']) (by simp [Fin.ext_iff, i1', i2']),
          Equiv.Perm.one_apply] at hval
        simp [i0', i1', Fin.ext_iff] at hval
      let α₀ : alternatingGroup (Fin c) := ⟨_, Perm.mem_alternatingGroup.2 hsign3⟩
      have h1k : ψ1 α₀ = 1 := by
        have hm : α₀ ∈ ψ1.ker := by rw [htop]; trivial
        exact hm
      have h2k : ψ2 α₀ = 1 := by
        have hm : α₀ ∈ ψ2.ker := by rw [hψ2_ker_top]; trivial
        exact hm
      set σ0 := (hG0_lin_φ α₀).choose
      set T0 := (hG0_lin_φ α₀).choose_spec.choose
      set Ti0 := (hG0_lin_φ α₀).choose_spec.choose_spec.choose
      have hspec0 : isIdMatZMod p b (matMulZMod p b T0 Ti0) = true ∧
          isIdMatZMod p b (matMulZMod p b Ti0 T0) = true ∧
          e_model.symm.permCongr (modelLinPerm p c b (p ^ m) hp rfl α₀.1 (idMatZMod p b) (idMatZMod p b)) =
            conjPermVia φ φ_inv (modelLinPerm p c b (p ^ m) hp rfl σ0 T0 Ti0) :=
        (hG0_lin_φ α₀).choose_spec.choose_spec.choose_spec
      have hσ0 : σ0 = 1 := h1k
      have hT0 : T0 = idMatZMod p b := by
        funext i j
        have hv := congrArg (fun M : Matrix (Fin b) (Fin b) (ZMod p) => M i j) (congrArg Units.val h2k)
        simpa [ψ2, ψ2Fun, T0, toMat, idMatZMod, Matrix.one_apply] using hv
      have hTi0 : Ti0 = idMatZMod p b := by
        have h := isIdMatZMod_eq_idMat hspec0.1
        rwa [hT0, matMulZMod_id_left] at h
      have hact0 : conjPermVia φ φ_inv (modelLinPerm p c b (p ^ m) hp rfl σ0 T0 Ti0) = 1 := by
        rw [hσ0, hT0, hTi0, hconj_eq, hmid, hpc_one_φ]
      have hm1 : modelLinPerm p c b (p ^ m) hp rfl α₀.1 (idMatZMod p b) (idMatZMod p b) =
          modelLinPerm p c b (p ^ m) hp rfl 1 (idMatZMod p b) (idMatZMod p b) := by
        apply (Equiv.permCongr e_model.symm).injective
        rw [hspec0.2.2.trans hact0, hmid, hpc_one_m]
      exact hne3 (hlin_inj α₀.1 1 _ _ _ _ (by rw [matMulZMod_id_left]; exact isIdMatZMod_idMat p b)
        (by rw [matMulZMod_id_left]; exact isIdMatZMod_idMat p b)
        (by rw [matMulZMod_id_left]; exact isIdMatZMod_idMat p b)
        (by rw [matMulZMod_id_left]; exact isIdMatZMod_idMat p b) hm1).1
  have hψ1_even : ∀ α : alternatingGroup (Fin c), ψ1 α ∈ alternatingGroup (Fin c) := by
    let sgnHom : alternatingGroup (Fin c) →* ℤˣ := Perm.sign.comp ψ1
    have hker : sgnHom.ker = ⊤ := by
      rcases alternatingGroup_normal_eq_bot_or_top (by omega) sgnHom.ker with hbot | htop
      · exfalso
        have hinj := (MonoidHom.ker_eq_bot_iff sgnHom).1 hbot
        have hle : Nat.card (alternatingGroup (Fin c)) ≤ Nat.card ℤˣ := by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_le_of_injective sgnHom hinj
        have h2 : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
        have hfac : Nat.factorial 10 ≤ Nat.factorial c := Nat.factorial_le hc
        have h10 : Nat.factorial 10 = 3628800 := by norm_num [Nat.factorial]
        omega
      · exact htop
    intro α; rw [Perm.mem_alternatingGroup]
    have : α ∈ sgnHom.ker := by rw [hker]; trivial
    exact this
  let ψ1A : alternatingGroup (Fin c) → alternatingGroup (Fin c) := fun α => ⟨ψ1 α, hψ1_even α⟩
  have hψ1A_bij : Function.Bijective ψ1A :=
    Finite.injective_iff_bijective.1 fun x y h => hψ1_inj (congrArg Subtype.val h)
  intro σ hσ
  obtain ⟨α, hα⟩ := hψ1A_bij.2 ⟨σ, hσ⟩
  set σA := (hG0_lin_φ α).choose
  set TA := (hG0_lin_φ α).choose_spec.choose
  set TiA := (hG0_lin_φ α).choose_spec.choose_spec.choose
  have h1eq : σA = σ := congrArg Subtype.val hα
  have h2k : ψ2 α = 1 := by
    have hm : α ∈ ψ2.ker := by rw [hψ2_ker_top]; trivial
    exact hm
  have hspec : isIdMatZMod p b (matMulZMod p b TA TiA) = true ∧
      isIdMatZMod p b (matMulZMod p b TiA TA) = true ∧
      e_model.symm.permCongr (modelLinPerm p c b (p ^ m) hp rfl α.1 (idMatZMod p b) (idMatZMod p b)) =
        conjPermVia φ φ_inv (modelLinPerm p c b (p ^ m) hp rfl σA TA TiA) :=
    (hG0_lin_φ α).choose_spec.choose_spec.choose_spec
  have hT0 : TA = idMatZMod p b := by
    funext i j
    have hv := congrArg (fun M : Matrix (Fin b) (Fin b) (ZMod p) => M i j) (congrArg Units.val h2k)
    simpa [ψ2, ψ2Fun, TA, toMat, idMatZMod, Matrix.one_apply] using hv
  have hTi0 : TiA = idMatZMod p b := by
    have h := isIdMatZMod_eq_idMat hspec.1
    rwa [hT0, matMulZMod_id_left] at h
  have hmem := hAc_m α.1 α.2
  rw [hspec.2.2, h1eq, hT0, hTi0] at hmem
  exact hmem

end ModelBridgeProofs

end GaloisGroups.E2E.Primitive.PhaseC_HA
