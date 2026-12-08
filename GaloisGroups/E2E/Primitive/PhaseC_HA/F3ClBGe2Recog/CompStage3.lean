import Mathlib
import GaloisGroups.E2E.Primitive.ClassicalCert
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Prog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldSound
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundAffine
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompNorm
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompOrder
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompSetA
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompGeom
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompFol
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompCoords
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompTrans
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompBasis
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompOrb
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompField
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompAlignA
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompAlignB
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompRescale
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompStage3Helper
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompStage3Prep

/-!
# Top-Level Completeness Theorem `f3ClBGe2RecogP_complete`

Assembles the Stage 1, Stage 2, and Stage 3 completeness theorems to prove that whenever
`IsF3ClBGe2Gal f ℓ` holds (under `GoodInput f a ℓ`, `Level0Spec O`, and `PrimitiveLiterature`),
`f3ClBGe2RecogP f a` succeeds and returns `some M`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Polynomial
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

/-! ### Section 1: Stage continuations matching `f3ClBGe2RecogP` definitionally -/

private abbrev c2StageTryGraph (f : ℤ[X]) (a : List (ℚ × ℚ)) (p e : ℕ) (hp : 2 ≤ p) (hn : f.natDegree = p ^ e)
    (src0 : Fin f.natDegree) (graphs : List GraphData)
    (orb2 : List (List (Fin 2 ↪ Fin f.natDegree))) (orb3 : List (List (Fin 3 ↪ Fin f.natDegree)))
    (orb4? : Option (List (List (Fin 4 ↪ Fin f.natDegree))))
    (Γ : GraphData) : GProg (Option (F3ClBGe2Model f.natDegree)) :=
  c2TryGraph f a p e hp hn src0 graphs orb2 orb3 orb4? Γ

/-! ### Section 2: Main Completeness Theorem `f3ClBGe2RecogP_complete` -/

set_option maxHeartbeats 1000000 in
/-- Exact completeness of `f3ClBGe2RecogP`: for every polynomial `f` with `IsF3ClBGe2Gal f ℓ`
(under `GoodInput f a ℓ`, `Level0Spec O`, and `PrimitiveLiterature`), `f3ClBGe2RecogP f a`
succeeds and returns `some M`. -/
theorem f3ClBGe2RecogP_complete {O : GOracle} (hO : Level0Spec O)
    (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hf : IsF3ClBGe2Gal f ℓ) :
    ∃ M : F3ClBGe2Model f.natDegree, (f3ClBGe2RecogP f a).run O = some M := by
  classical
  -- Unpack `IsF3ClBGe2Gal f ℓ`
  unfold IsF3ClBGe2Gal at hf
  set n := f.natDegree
  rcases hf with ⟨_hfMonic, _hfIrred, hprim, _hAff, hG_big,
    p, e, hp_fact, f₀, k, a₀, b, hf0, hk1, hb, hbka, hn, he_eq,
    A0, B0, instAG_A, instMod_qA, instMod_QA, alg, instTower,
    instAG_B, instMod_qB, phi, ι₀, hA_dim, hB_dim,
    hV_in₀, hG''₀_le, hG''₀_split, _Y_B, _hYB_le, _hYB_irred, _hG''_YB,
    X₀, eA0, hX_cl, Xtilde₀, hXt₀_le, hXt₀_norm, ψ₀, hψ₀_bij, hψ₀_tm⟩
  letI := hp_fact; letI := instAG_A; letI := instMod_qA; letI := instMod_QA
  letI := alg; letI := instTower; letI := instAG_B; letI := instMod_qB
  let dQ := k * f₀
  let K_q := GaloisField p f₀
  let K_Q := GaloisField p dQ
  let A := Fin a₀ → K_Q
  let B := Fin b → K_q
  let V := TensorProduct K_q A B
  haveI : Fintype K_q := Fintype.ofFinite K_q
  haveI : Fintype K_Q := Fintype.ofFinite K_Q
  have hp2 : 2 ≤ p := hp_fact.out.two_le
  have hdQ1 : 1 ≤ dQ := Nat.mul_pos hk1 hf0
  have hfdQ : f₀ ≤ dQ := Nat.le_mul_of_pos_left f₀ hk1
  have hG_prim : IsPreprimitive (GalLab f ℓ) (Fin n) := (isPrimitiveGal_iff ℓ).1 hprim
  -- Step 1: Identify `A0 ≃ₗ A`, `B0 ≃ₗ B`, shift origin to `src0 := ⟨0, _⟩`, and normalize `G'', X, Xtilde`!
  have he_pos : 0 < e := by
    have hcard_le : Nat.card (GalLab f ℓ) ≤ n.factorial := by
      calc Nat.card (GalLab f ℓ) ≤ Nat.card (Perm (Fin n)) := Subgroup.card_le_card_group _
        _ = n.factorial := by rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
    by_contra h0
    have he0 : e = 0 := by omega
    have hbig1 : p ^ (8 * e) < Nat.card (GalLab f ℓ) := by
      simpa [hn, pow_mul, Nat.mul_comm] using hG_big
    have hbig1' : 1 < Nat.card (GalLab f ℓ) := by
      have h := hbig1
      rw [he0, mul_zero, pow_zero] at h
      exact h
    have hn1 : n = 1 := by
      have hn' : f.natDegree = p ^ e := hn
      rw [he0, pow_zero] at hn'
      exact hn'
    have hcard1 : Nat.card (GalLab f ℓ) ≤ 1 := by
      have h := hcard_le
      rw [hn1, Nat.factorial_one] at h
      exact h
    omega
  let src0 : Fin n := ⟨0, by
    have h : 0 < p ^ e := Nat.pow_pos hp_fact.out.pos
    rwa [← hn] at h⟩
  haveI : Module.Finite K_q B0 := Module.finite_of_finrank_pos (by rw [hB_dim]; omega)
  let eB0 : B0 ≃ₗ[K_q] B := (Module.finBasisOfFinrankEq K_q B0 hB_dim).equivFun
  let eTen : TensorProduct K_q A0 B0 ≃ₗ[K_q] V :=
    TensorProduct.congr
      (@LinearEquiv.restrictScalars K_q K_Q A0 A _ _ _ _ instMod_qA _ instMod_QA _ _ eA0) eB0
  let τ : Fin n ≃ V := (phi.trans (Equiv.addRight (-phi src0))).trans (ι₀.toEquiv.trans eTen.toEquiv)
  have hτ_apply : ∀ x : Fin n, τ x = eTen (ι₀ (phi x - phi src0)) := fun x => by
    simp [τ, sub_eq_add_neg]
  have hτ0 : τ src0 = 0 := by simp [hτ_apply]
  let G' := (GalLab f ℓ).map (permCongrHom phi).toMonoidHom
  let G₀ := MulAction.stabilizer G' (0 : Fin e → ZMod p)
  let G''₀ : Subgroup (Perm (TensorProduct K_q A0 B0)) :=
    Subgroup.map (permCongrHom ι₀.toEquiv).toMonoidHom
      (Subgroup.map (Subgroup.map (permCongrHom phi).toMonoidHom (GalLab f ℓ)).subtype
        (MulAction.stabilizer (Subgroup.map (permCongrHom phi).toMonoidHom (GalLab f ℓ)) (0 : Fin e → ZMod p)))
  let G'' : Subgroup (Perm V) := G''₀.map (permCongrHom eTen.toEquiv).toMonoidHom
  let X : Subgroup (Perm A) := X₀.map (permCongrHom eA0.toEquiv).toMonoidHom
  let Xtilde : Subgroup (Perm V) := Xtilde₀.map (permCongrHom eTen.toEquiv).toMonoidHom
  have hV_in₀' : ∀ v : Fin e → ZMod p,
      Equiv.addLeft v ∈ Subgroup.map (permCongrHom phi).toMonoidHom (GalLab f ℓ) := hV_in₀
  have hG_trans : ∀ t : V, τ.symm.permCongr (Equiv.addLeft t) ∈ GalLab f ℓ := fun t => by
    let v : Fin e → ZMod p := ι₀.symm (eTen.symm t)
    rcases hV_in₀' v with ⟨g, hgG, hgEq⟩
    have hge : g = τ.symm.permCongr (Equiv.addLeft t) := by
      refine Equiv.ext fun x => ?_
      apply τ.injective
      have h1 := congrArg (fun π : Perm (Fin e → ZMod p) => π (phi x)) hgEq
      simp only [MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.symm_apply_apply,
        Equiv.coe_addLeft] at h1
      rw [hτ_apply (g x), h1, show v + phi x - phi src0 = v + (phi x - phi src0) by abel,
        map_add, map_add, show eTen (ι₀ v) = t by simp [v], ← hτ_apply x]
      simp [Equiv.permCongr_apply]
    exact hge ▸ hgG
  have hG_lin : ∀ g ∈ GalLab f ℓ, ∃ g'' ∈ G'', ∀ x : Fin n, τ (g x) = g'' (τ x) + τ (g src0) := by
    intro g hgG
    let g' : Perm (Fin e → ZMod p) := (permCongrHom phi) g
    let t1 : Perm (Fin e → ZMod p) := Equiv.addLeft (-g' (phi src0))
    let t2 : Perm (Fin e → ZMod p) := Equiv.addLeft (phi src0)
    let g0' : Perm (Fin e → ZMod p) := t1 * g' * t2
    have hg0'_G' : g0' ∈ G' := G'.mul_mem (G'.mul_mem (hV_in₀' (-g' (phi src0))) ⟨g, hgG, rfl⟩) (hV_in₀' (phi src0))
    have hg0'_fix : g0' 0 = 0 := by simp [g0', t1, t2]
    let g'' : Perm V := (permCongrHom eTen.toEquiv) ((permCongrHom ι₀.toEquiv) g0')
    refine ⟨g'', ⟨(permCongrHom ι₀.toEquiv) g0', ⟨g0', ⟨⟨g0', hg0'_G'⟩, hg0'_fix, rfl⟩, rfl⟩, rfl⟩, fun x => ?_⟩
    have hgx : g' (phi x) = phi (g x) := by
      simp [g', MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe, Equiv.permCongr_apply,
        Equiv.symm_apply_apply]
    have hgx0 : g' (phi src0) = phi (g src0) := by
      simp [g', MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe, Equiv.permCongr_apply,
        Equiv.symm_apply_apply]
    have hg0_app : g0' (phi x - phi src0) = phi (g x) - phi (g src0) := by
      simp [g0', t1, t2, hgx, hgx0, Equiv.coe_addLeft, sub_eq_add_neg, add_comm]
    have h1 : g'' (τ x) = eTen (ι₀ (phi (g x) - phi (g src0))) := by
      calc g'' (τ x) = g'' (eTen (ι₀ (phi x - phi src0))) := by rw [hτ_apply x]
        _ = eTen (ι₀ ((g0' : Perm _) (phi x - phi src0))) := by
            change eTen (ι₀ ((g0' : Perm _) (ι₀.symm (eTen.symm (eTen (ι₀ (phi x - phi src0)))))))
              = eTen (ι₀ ((g0' : Perm _) (phi x - phi src0)))
            rw [LinearEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
        _ = eTen (ι₀ (phi (g x) - phi (g src0))) := by rw [hg0_app]
    rw [h1, hτ_apply (g x), hτ_apply (g src0), ← map_add, ← map_add]
    congr 2; abel
  have hG_lift : ∀ g'' ∈ G'', τ.symm.permCongr g'' ∈ GalLab f ℓ := by
    rintro g'' hg''
    obtain ⟨g''₀, hg''₀, rfl⟩ := Subgroup.mem_map.1 hg''
    obtain ⟨g₀, hg₀, rfl⟩ := Subgroup.mem_map.1 hg''₀
    obtain ⟨g0', hg0'₀, rfl⟩ := Subgroup.mem_map.1 hg₀
    let h' : Perm (Fin e → ZMod p) := Equiv.addLeft (phi src0) * (g0' : Perm _) * Equiv.addLeft (-phi src0)
    have hmem : h' ∈ G' := G'.mul_mem (G'.mul_mem (hV_in₀ (phi src0)) g0'.2) (hV_in₀ (-phi src0))
    rcases Subgroup.mem_map.1 hmem with ⟨g, hgG, hgEq⟩
    have hge : g = τ.symm.permCongr ((permCongrHom eTen.toEquiv) ((permCongrHom ι₀.toEquiv) (g0' : Perm _))) := by
      refine Equiv.ext fun x => ?_
      apply τ.injective
      simp only [Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.apply_symm_apply, Equiv.symm_symm]
      rw [hτ_apply x]
      have h1 := congrArg (fun π : Perm (Fin e → ZMod p) => π (phi x)) hgEq
      simp only [MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.symm_apply_apply, h',
        Perm.mul_apply, Equiv.coe_addLeft] at h1
      suffices h : τ (g x) = eTen (ι₀ ((g0' : Perm _) (phi x - phi src0))) by
        rw [h]
        change eTen (ι₀ ((g0' : Perm _) (phi x - phi src0)))
          = eTen (ι₀ ((g0' : Perm _) (ι₀.symm (eTen.symm (eTen (ι₀ (phi x - phi src0)))))))
        rw [LinearEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
      rw [hτ_apply (g x), h1, show phi src0 + (g0' : Perm _) (-phi src0 + phi x) - phi src0 = (g0' : Perm _) (phi x - phi src0) by abel]
    exact hge ▸ hgG
  have hG''_add : ∀ g'' ∈ G'', ∀ t₁ t₂ : V, (g'' : Perm V) (t₁ + t₂) = g'' t₁ + g'' t₂ := by
    rintro g'' ⟨g''₀, hg''₀, rfl⟩ t₁ t₂
    obtain ⟨σ, hadd₀, _⟩ := hG''₀_le hg''₀
    simp [MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe, Equiv.permCongr_apply, map_add, hadd₀]
  have hG''_split : ∀ g'' ∈ G'',
      ∃ (σ : K_Q ≃+* K_Q) (σB : K_q ≃+* K_q) (gA : Perm A) (gB : Perm B),
        (∀ c, algebraMap K_q K_Q (σB c) = σ (algebraMap K_q K_Q c)) ∧
        (∀ u₁ u₂, gA (u₁ + u₂) = gA u₁ + gA u₂) ∧ (∀ (c : K_Q) u, gA (c • u) = σ c • gA u) ∧
        (∀ w₁ w₂, gB (w₁ + w₂) = gB w₁ + gB w₂) ∧ (∀ (c : K_q) w, gB (c • w) = σB c • gB w) ∧
        ∀ u w, (g'' : Perm V) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w := by
    rintro g'' ⟨g''₀, hg''₀, rfl⟩
    obtain ⟨σ, σB, gA₀, gB₀, hσc, haA, hsA, haB, hsB, htm⟩ := hG''₀_split g''₀ hg''₀
    refine ⟨σ, σB, eA0.toEquiv.permCongr gA₀, eB0.toEquiv.permCongr gB₀, hσc,
      fun u₁ u₂ => by simp [Equiv.permCongr_apply, map_add, haA],
      fun c u => by simp [Equiv.permCongr_apply, map_smul, hsA],
      fun w₁ w₂ => by simp [Equiv.permCongr_apply, map_add, haB],
      fun c w => by simp [Equiv.permCongr_apply, map_smul, hsB],
      fun u w => ?_⟩
    change eTen (g''₀ (eTen.symm (u ⊗ₜ[K_q] w))) =
      eA0 (gA₀ (eA0.symm u)) ⊗ₜ[K_q] eB0 (gB₀ (eB0.symm w))
    rw [TensorProduct.congr_symm_tmul, htm, TensorProduct.congr_tmul]
    rfl
  have hXt_le : Xtilde ≤ G'' := Subgroup.map_mono hXt₀_le
  have hXt_norm : (Xtilde.subgroupOf G'').Normal := by
    constructor; intro ⟨x, hx⟩ hxmem ⟨g, hg⟩
    rcases hxmem with ⟨x₀, hx₀, rfl⟩
    rcases hg with ⟨g₀, hg₀, rfl⟩
    have hconj : g₀ * x₀ * g₀⁻¹ ∈ Xtilde₀ :=
      (hXt₀_norm.conj_mem ⟨x₀, hXt₀_le hx₀⟩ hx₀ ⟨g₀, hg₀⟩)
    refine ⟨g₀ * x₀ * g₀⁻¹, hconj, ?_⟩
    change (permCongrHom eTen.toEquiv) (g₀ * x₀ * g₀⁻¹) =
      (permCongrHom eTen.toEquiv) g₀ * (permCongrHom eTen.toEquiv) x₀ * ((permCongrHom eTen.toEquiv) g₀)⁻¹
    simp [map_mul, map_inv]
  let eX_iso : X₀ ≃* X := MulEquiv.subgroupMap (permCongrHom eA0.toEquiv) X₀
  let eXt_iso : Xtilde₀ ≃* Xtilde := MulEquiv.subgroupMap (permCongrHom eTen.toEquiv) Xtilde₀
  let ψ : X →* Xtilde := eXt_iso.toMonoidHom.comp (ψ₀.comp eX_iso.symm.toMonoidHom)
  have hψ_bij : Function.Bijective ψ := eXt_iso.bijective.comp (hψ₀_bij.comp eX_iso.symm.bijective)
  have hψ_tm : ∀ (x : X) (u : A) (w : B), (ψ x : Perm V) (u ⊗ₜ[K_q] w) = ((x : Perm A) u) ⊗ₜ[K_q] w := by
    rintro ⟨_, ⟨x₀, hx₀, rfl⟩⟩ u w
    have hsym : eX_iso.symm ⟨(permCongrHom eA0.toEquiv) x₀, ⟨x₀, hx₀, rfl⟩⟩ = ⟨x₀, hx₀⟩ := by
      change (MulEquiv.subgroupMap (permCongrHom eA0.toEquiv) X₀).symm
        ⟨(permCongrHom eA0.toEquiv) x₀, ⟨x₀, hx₀, rfl⟩⟩ = ⟨x₀, hx₀⟩
      rw [MulEquiv.subgroupMap_symm_apply]
      apply Subtype.ext
      exact (permCongrHom eA0.toEquiv).symm_apply_apply x₀
    simp only [ψ, eXt_iso, eX_iso, MulEquiv.coe_toMonoidHom, MonoidHom.comp_apply, hsym]
    change eTen ((ψ₀ ⟨x₀, hx₀⟩ : Perm (TensorProduct K_q A0 B0)) (eTen.symm (u ⊗ₜ[K_q] w))) =
      eA0 (x₀ (eA0.symm u)) ⊗ₜ[K_q] w
    rw [TensorProduct.congr_symm_tmul, hψ₀_tm, TensorProduct.congr_tmul, LinearEquiv.apply_symm_apply]
    rfl
  have hG''_big : (p ^ dQ) ^ (7 * a₀ * b) < Nat.card G'' := by
    haveI : Fintype V := Fintype.ofEquiv (Fin n) τ
    have hmul : Nat.card (GalLab f ℓ) ≤ n * Nat.card G'' := by
      let emb : GalLab f ℓ → Fin n × G'' := fun g =>
        ⟨g.1 src0, ⟨Classical.choose (hG_lin g.1 g.2), (Classical.choose_spec (hG_lin g.1 g.2)).1⟩⟩
      have hinj : Function.Injective emb := fun g₁ g₂ h => by
        have h0 : g₁.1 src0 = g₂.1 src0 := congrArg Prod.fst h
        have h1 : Classical.choose (hG_lin g₁.1 g₁.2) = Classical.choose (hG_lin g₂.1 g₂.2) :=
          congrArg (fun p => p.2.1) h
        refine Subtype.ext (Equiv.ext fun x => τ.injective ?_)
        rw [(Classical.choose_spec (hG_lin g₁.1 g₁.2)).2 x,
          (Classical.choose_spec (hG_lin g₂.1 g₂.2)).2 x, h1]
        rw [show τ (g₁.1 src0) = τ (g₂.1 src0) from congrArg τ h0]
      calc Nat.card (GalLab f ℓ) ≤ Nat.card (Fin n × G'') := Nat.card_le_card_of_injective emb hinj
        _ = n * Nat.card G'' := by rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hn_eq : n = (p ^ dQ) ^ (a₀ * b) := by
      have h := hn
      rw [he_eq, show dQ * a₀ * b = dQ * (a₀ * b) by ring, pow_mul] at h
      exact h
    have hpow8 : n ^ 8 = n * (p ^ dQ) ^ (7 * a₀ * b) := by
      rw [show n ^ 8 = (p ^ dQ) ^ ((a₀ * b) * 8) by
        rw [hn_eq]
        simp only [pow_mul]]
      rw [show n * (p ^ dQ) ^ (7 * a₀ * b) = (p ^ dQ) ^ (a₀ * b + 7 * a₀ * b) by
        rw [hn_eq, ← pow_add]]
      congr 1
      ring
    rw [hpow8] at hG_big
    exact Nat.lt_of_mul_lt_mul_left (hG_big.trans_le hmul)
  -- Step 2: Uniform classical geometry package via `c2_unpack_geom_pkg`
  let G''_A : Set (Perm A) :=
    {gA | ∃ g'' ∈ G'', ∃ gB : Perm B, ∀ u w, (g'' : Perm V) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w}
  obtain ⟨⟨ha0_14, h6b⟩, SA, hex_orth2, hex_next, horb_big_all, hX_case⟩ :=
    c2_unpack_geom_pkg hf0 hk1 hb hbka alg hPrimLit G'' hG''_big hG''_add hG''_split
      X hX_cl Xtilde hXt_le hXt_norm ψ hψ_bij hψ_tm
  -- Step 3: Outer preamble of `f3ClBGe2RecogP` and pure-tensor orbital graph `Γ ∈ graphs`
  have hfac : c2FactorPrimePower n = some (p, e) := c2FactorPrimePower_complete hp_fact.out hn he_pos
  have hpe : 2 ≤ p ∧ n = p ^ e ∧ 0 < e := ⟨hp2, hn, he_pos⟩
  have hlBig : (Core.landauLabP f a (f.natDegree ^ 8)).run O = none :=
    (Core.landauLab_spec hO (GoodInput.sepInput hg)
      (Nat.one_le_pow 8 n (by
        have h : 0 < p ^ e := Nat.pow_pos hp_fact.out.pos
        rwa [← hn] at h))).2 hG_big
  have hG''_split_geom : ∀ g'' ∈ G'', ∃ (gA : Perm A) (gB : Perm B),
      (∀ u₁ u₂, gA (u₁ + u₂) = gA u₁ + gA u₂) ∧ (∀ w₁ w₂, gB (w₁ + w₂) = gB w₁ + gB w₂) ∧
      (∀ (c : K_q) w, ∃ σB : K_q ≃+* K_q, gB (c • w) = σB c • gB w) ∧
      ∀ u w, (g'' : Perm V) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w := by
    intro g'' hg''
    obtain ⟨_, σB, gA, gB, _, haA, _, haB, hsB, htm⟩ := hG''_split g'' hg''
    exact ⟨gA, gB, haA, haB, fun c w => ⟨σB, hsB c w⟩, htm⟩
  have hXt_in : ∀ x ∈ X, ∃ g'' ∈ G'', ∀ u w, (g'' : Perm V) (u ⊗ₜ[K_q] w) = x u ⊗ₜ[K_q] w := fun x hx =>
    ⟨(ψ ⟨x, hx⟩ : Perm V), hXt_le (ψ ⟨x, hx⟩).2, fun u w => hψ_tm ⟨x, hx⟩ u w⟩
  have hw_init : (Pi.single ⟨0, by omega⟩ 1 : B) ≠ 0 := fun h => by
    have h0 : (Pi.single ⟨0, by omega⟩ 1 : B) ⟨0, by omega⟩ = 0 := congrFun h ⟨0, by omega⟩; simp at h0
  obtain ⟨Γ, hΓ_mem, hΓN, pg, _hw_in_pg⟩ :=
    c2_pureGraph_exists (G''_A := G''_A) hO hg (by omega) hb alg hG_prim src0 τ hτ0 hG_trans hG_lin hG_lift
      hG''_add hG''_split_geom (fun g'' hg'' gA gB htm => ⟨g'', hg'', gB, htm⟩) hXt_in SA _ hw_init
  let graphs := (symOrbitalGraphsP f a).run O
  let orb2 := (tupleOrbBoundedP f a 2 (by decide)).run O
  let orb3 := (tupleOrbBoundedP f a 3 (by decide)).run O
  let orb4? := if p == 2 then some ((tupleOrbBoundedP f a 4 (by decide)).run O) else none
  -- Reduce top-level `f3ClBGe2RecogP` to `(c2StageTryGraph ... Γ).run O |>.isSome = true`
  suffices htry_isSome : ((c2StageTryGraph f a p e hp2 hn src0 graphs orb2 orb3 orb4? Γ).run O).isSome = true by
    unfold f3ClBGe2RecogP
    dsimp only
    rw [hfac]
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hpe)]
    simp only [Prog.run_bind, hlBig]
    have hif_run : ∀ (c : Bool) (m₁ : GProg (List (List (Fin 4 ↪ Fin f.natDegree))))
        (k' : Option (List (List (Fin 4 ↪ Fin f.natDegree))) → GProg (Option (F3ClBGe2Model f.natDegree))),
        (if c then (m₁ >>= fun o4 => pure (some o4) >>= k') else (pure none >>= k')).run O =
        (k' (if c then some (m₁.run O) else none)).run O := fun c m₁ k' => by
      cases c <;> simp [Prog.run_bind, Prog.run_pure']
    rw [hif_run]
    simp only [Prog.run_bind]
    simp only [src0] at htry_isSome
    cases hrun_Γ : (c2StageTryGraph f a p e hp2 hn
        (⟨0, by have h : 0 < p ^ e := Nat.pow_pos hp_fact.out.pos; rwa [← hn] at h⟩ : Fin f.natDegree)
        graphs orb2 orb3 orb4? Γ).run O with
    | none => rw [hrun_Γ] at htry_isSome; simp at htry_isSome
    | some M0 =>
      refine firstSomeM_isSome (b := M0) hΓ_mem ?_
      unfold c2StageTryGraph at hrun_Γ
      simp only [graphs, orb2, orb3, orb4?] at hrun_Γ
      convert hrun_Γ using 4
  -- Stage 1A: `rSlicesG.length ≥ 2`, `m = p ^ (dQ * a₀)`, `e / dA = b`
  unfold c2StageTryGraph c2TryGraph
  rw [dite_eq_left_of_eq_true (eq_true hΓN)]
  dsimp only
  let τG : Fin Γ.N ≃ V := (finCongr hΓN).trans τ
  let src0G : Fin Γ.N := Fin.cast hΓN.symm src0
  have hτG_src0 : τG src0G = 0 := by simp [τG, src0G, hτ0]
  have hτG_cast : ∀ x : Fin Γ.N, τ (Fin.cast hΓN x) = τG x := fun _ => rfl
  let n0G := c2Nbrs Γ src0G
  let thresh := Nat.sqrt n0G.length
  let rSlicesG := c2RootSlicesAt Γ src0G
  obtain ⟨hRS1, hRS2, _⟩ := c2RootSlicesAt_complete hf0 hfdQ ha0_14 hb h6b alg pg src0G
  obtain ⟨hRow1, hRow2⟩ := c2RowSpacesAt_complete hf0 hfdQ ha0_14 hb h6b alg pg src0G
  have hrS_ge2 : ¬ rSlicesG.length < 2 := by
    have hne1 : pg.WB.Nonempty := by
      by_contra he; rw [Set.not_nonempty_iff_eq_empty] at he
      have hdim : Module.finrank K_q B = 0 := by
        rw [← finrank_top, ← pg.wb_span_top, he, Submodule.span_empty, finrank_bot]
      rw [Module.finrank_fin_fun] at hdim; omega
    obtain ⟨w₁, hw₁⟩ := hne1
    have hne2 : ∃ w₂ ∈ pg.WB, w₂ ∉ Submodule.span K_q ({w₁} : Set B) := by
      by_contra hall; push Not at hall
      have hle : (⊤ : Submodule K_q B) ≤ Submodule.span K_q ({w₁} : Set B) := by
        rw [← pg.wb_span_top]; exact Submodule.span_le.2 hall
      have hdim := finrank_span_le_card (R := K_q) ({w₁} : Set B)
      rw [top_le_iff.1 hle, finrank_top, Module.finrank_fin_fun] at hdim
      simp at hdim; omega
    obtain ⟨w₂, hw₂, hw₂_nmem⟩ := hne2
    obtain ⟨rs₁, ⟨hrs₁_mem, hrs₁_iff⟩, _⟩ := hRS2 w₁ hw₁
    obtain ⟨rs₂, ⟨hrs₂_mem, hrs₂_iff⟩, _⟩ := hRS2 w₂ hw₂
    have hrs_ne : rs₁ ≠ rs₂ := fun heq => by
      subst heq
      obtain ⟨v₀, hv₀⟩ := SA.nonempty
      have hv₀_nz : v₀ ≠ 0 := fun h => SA.zero_nmem (h ▸ hv₀)
      have hw₂_nz : w₂ ≠ 0 := fun h => pg.wb_zero_nmem (h ▸ hw₂)
      have hmem₂ : τG.symm (τG src0G + v₀ ⊗ₜ[K_q] w₂) ∈ rs₁ :=
        (hrs₂_iff (τG.symm (τG src0G + v₀ ⊗ₜ[K_q] w₂))).2
          ⟨v₀, hv₀, by rw [Equiv.apply_symm_apply, add_sub_cancel_left]⟩
      obtain ⟨v', _, htm⟩ := (hrs₁_iff (τG.symm (τG src0G + v₀ ⊗ₜ[K_q] w₂))).1 hmem₂
      rw [Equiv.apply_symm_apply, add_sub_cancel_left] at htm
      obtain ⟨c, hc, _, hweq⟩ := (c2_tmul_eq_tmul_iff hv₀_nz hw₂_nz).1 htm
      have hcw : w₂ = c • w₁ := by
        rw [hweq, smul_smul, mul_inv_cancel₀ hc, one_smul]
      exact hw₂_nmem (hcw ▸ Submodule.smul_mem _ c (Submodule.subset_span rfl))
    have hsub : ({rs₁, rs₂} : Finset _).card ≤ rSlicesG.toFinset.card :=
      Finset.card_le_card (by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> assumption)
    have hcard2 : ({rs₁, rs₂} : Finset _).card = 2 := Finset.card_pair hrs_ne
    have hle := List.toFinset_card_le rSlicesG
    omega
  rw [if_neg hrS_ge2]
  have haSpaces_eq : (rSlicesG.map fun rs => c2CloseSliceBFS Γ src0G rs thresh) = c2RowSpacesAt Γ src0G := rfl
  have hm_eq : ((rSlicesG.map fun rs => c2CloseSliceBFS Γ src0G rs thresh).headD []).length = p ^ (dQ * a₀) := by
    rw [haSpaces_eq]
    cases hrow : c2RowSpacesAt Γ src0G with
    | nil =>
      have : rSlicesG.length = 0 := by
        have := congrArg List.length hrow; simpa [c2RowSpacesAt, rSlicesG] using this
      omega
    | cons S0 _ =>
      have hS0 := hRow1 S0 (by rw [hrow]; exact List.mem_cons_self)
      simp only [List.headD_cons, hS0.2.1, ← pow_mul]
  rw [hm_eq, c2LogExact_complete hp2]
  dsimp only
  set dA := dQ * a₀
  have hbCond : dA ≠ 0 ∧ e % dA = 0 ∧ 2 ≤ e / dA := by
    have hdA_pos : 0 < dA := Nat.mul_pos hdQ1 (by omega)
    have hmul : dA * b = e := he_eq.symm
    exact ⟨by omega, by rw [← hmul, Nat.mul_mod_right], by rw [← hmul, Nat.mul_div_cancel_left b hdA_pos]; exact hb⟩
  rw [dite_eq_left_of_eq_true (eq_true hbCond)]
  have hb_div : e / dA = b := by
    have hdA_pos : 0 < dA := Nat.mul_pos hdQ1 (by omega)
    rw [he_eq]; exact Nat.mul_div_cancel_left b hdA_pos
  suffices hb_gen : ∀ (b' : ℕ) (_ : b' = b) (hb2' : 2 ≤ b'),
      ((c2StageAfterB f a p e hp2 hn src0 graphs orb2 orb3 orb4? Γ hΓN rSlicesG n0G thresh dA b' hb2').run O).isSome = true by
    convert hb_gen (e / dA) hb_div hbCond.2.2 using 3
  intro b' hb' hb2'; have hb'' := hb'.symm; subst hb''
  dsimp only [c2StageAfterB]
  -- Stage 1B: `c2BuildCartesianCoords`, `c2RecoverTransPerms`, `c2BuildBasisFromPerms`, `okΓInv`, `okIrredG0`, `c2CheckAGL`
  obtain ⟨basisSpacesG, coordArr, wBas, hcc, hwBas_ind, hwBas_WB, hbsG_len, hca_sz, hbsG_spec, hca_spec⟩ :=
    c2BuildCartesianCoords_complete hf0 hfdQ ha0_14 hb h6b alg pg src0G
  rw [hm_eq, show p ^ (dQ * a₀) = (p ^ dQ) ^ a₀ by rw [← pow_mul], haSpaces_eq, hcc]
  dsimp only
  have hG_trans_G : ∀ d : V, (finCongr hΓN).permCongr (τG.trans ((Equiv.addRight d).trans τG.symm)) ∈ GalLab f ℓ := by
    intro d
    have h1 := hG_trans d
    have heq : (finCongr hΓN).permCongr (τG.trans ((Equiv.addRight d).trans τG.symm)) =
        τ.symm.permCongr (Equiv.addLeft d) := by
      refine Equiv.ext fun x => τ.injective ?_; simp [τG, Equiv.permCongr_apply, add_comm]
    rwa [heq]
  have hG_has_diag : ∀ (t s : Fin b), s ≠ t →
      ∃ Γ' ∈ graphs, ∃ hN' : Γ'.N = Γ.N,
        ∃ pg' : C2PureGraph alg Γ' ((finCongr hN').trans τG) SA, wBas t + wBas s ∈ pg'.WB := by
    intro t s hst
    have hne0 : wBas t + wBas s ≠ 0 := fun h0 => by
      have hlin := (Fintype.linearIndependent_iff.1 hwBas_ind)
        (fun i => (if i = t then 1 else 0) + (if i = s then 1 else 0)) (by
          simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; exact h0) t
      simp [hst.symm] at hlin
    obtain ⟨Γ', hΓ'_mem, hN'_f, pg', hw_mem⟩ :=
      c2_pureGraph_exists (G''_A := G''_A) hO hg (by omega) hb alg hG_prim src0 τ hτ0 hG_trans hG_lin hG_lift
        hG''_add hG''_split_geom (fun g'' hg'' gA gB htm => ⟨g'', hg'', gB, htm⟩) hXt_in SA
        (wBas t + wBas s) hne0
    have hN' : Γ'.N = Γ.N := hN'_f.trans hΓN.symm
    have hτ_eq : (finCongr hN').trans τG = (finCongr hN'_f).trans τ := by ext x; rfl
    exact ⟨Γ', hΓ'_mem, hN', hτ_eq ▸ pg', hw_mem⟩
  obtain ⟨htrans_only, htrans_has⟩ := c2RecoverTransPerms_complete hf0 hfdQ ha0_14 hb h6b alg
    hg hO hΓN hG_trans_G hG_has_diag hwBas_ind hbsG_len hca_sz hbsG_spec hca_spec
  let transPerms := (c2RecoverTransPerms Γ graphs src0G basisSpacesG coordArr).map
    fun π => (finCongr hΓN).permCongr π
  have hV_dim : Module.finrank (ZMod p) V = e := by
    haveI : Fintype V := Fintype.ofEquiv (Fin n) τ
    have hcardV : Nat.card V = p ^ e := by
      rw [Nat.card_congr τ.symm, Nat.card_eq_fintype_card, Fintype.card_fin]
      exact hn
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := V)
    rw [hcardV, Nat.card_eq_fintype_card, ZMod.card] at h1
    exact (Nat.pow_right_injective hp2 h1).symm
  haveI : Fintype V := Fintype.ofEquiv (Fin n) τ
  have hAsm : ∀ (c : K_q) (u : A), algebraMap K_q K_Q c • u = c • u := fun c u => by
    funext i
    show algebraMap K_q K_Q c • u i = c • u i
    rw [Algebra.smul_def c (u i), smul_eq_mul]
  have htp_only : ∀ π ∈ transPerms, ∃ d : V, d ≠ 0 ∧ π = τ.trans ((Equiv.addRight d).trans τ.symm) := by
    rintro π hπ
    rcases List.mem_map.1 hπ with ⟨πG, hπG, rfl⟩
    obtain ⟨d, hd, rfl⟩ := htrans_only πG hπG
    refine ⟨d, hd, Equiv.ext fun x => τ.injective ?_⟩
    simp [τG, Equiv.permCongr_apply]
  have htp_span : Submodule.span (ZMod p) {d : V | τ.trans ((Equiv.addRight d).trans τ.symm) ∈ transPerms} = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    let wBasB : Module.Basis (Fin b) K_q B := Module.Basis.mk hwBas_ind
      (Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hwBas_ind, Fintype.card_fin, Module.finrank_fin_fun])).ge
    refine TensorProduct.induction_on z (Submodule.zero_mem _) (fun u w => ?_)
      (fun x y hx hy => Submodule.add_mem _ hx hy)
    have hw_exp : w = ∑ t : Fin b, wBasB.repr w t • wBas t := by
      simpa [wBasB, Module.Basis.coe_mk] using (wBasB.sum_repr w).symm
    rw [hw_exp, TensorProduct.tmul_sum]
    refine Submodule.sum_mem _ fun t _ => ?_
    have hsm : u ⊗ₜ[K_q] ((wBasB.repr w t) • wBas t) = (algebraMap K_q K_Q (wBasB.repr w t) • u) ⊗ₜ[K_q] wBas t := by
      rw [← TensorProduct.smul_tmul, hAsm]
    rw [hsm]
    by_cases h0 : algebraMap K_q K_Q (wBasB.repr w t) • u = 0
    · rw [h0, TensorProduct.zero_tmul]; exact Submodule.zero_mem _
    · refine Submodule.subset_span ?_
      refine List.mem_map.2 ⟨τG.trans ((Equiv.addRight ((algebraMap K_q K_Q (wBasB.repr w t) • u) ⊗ₜ[K_q] wBas t)).trans τG.symm),
        htrans_has t _ h0, Equiv.ext fun x => τ.injective ?_⟩
      simp [τG, Equiv.permCongr_apply]
  obtain ⟨transGens, vecIdx, idxVec, eV, hbas_eq, htg_trans, hvec_eq, hidx_eq⟩ :=
    c2BuildBasisFromPerms_complete hp2 hn hV_dim τ src0 transPerms htp_only htp_span
  rw [hbas_eq]
  dsimp only
  have hvi : ∀ x : Fin n, idxVec (vecIdx x) = x := fun x => by
    rw [hidx_eq, hvec_eq, LinearEquiv.symm_apply_apply, hτ0, sub_zero, zero_add, Equiv.symm_apply_apply]
  have hiv : ∀ v : Fin e → ZMod p, vecIdx (idxVec v) = v := fun v => by
    rw [hvec_eq, hidx_eq, Equiv.apply_symm_apply, add_sub_cancel_left, LinearEquiv.apply_symm_apply]
  have hsrc0_zero : vecIdx src0 = 0 := by rw [hvec_eq, sub_self, map_zero]
  have htg_in : ∀ t ∈ transGens, (finCongr rfl).permCongr t ∈ GalLab f ℓ := fun t ht => by
    obtain ⟨d, _, rfl⟩ := htg_trans t ht
    have h1 := hG_trans d
    have heq : (finCongr rfl).permCongr (τ.trans ((Equiv.addRight d).trans τ.symm)) =
        τ.symm.permCongr (Equiv.addLeft d) := by refine Equiv.ext fun x => τ.injective ?_; simp [Equiv.permCongr_apply, add_comm]
    rwa [heq]
  have hG_aff : ∀ g ∈ GalLab f ℓ, ∃ (L : (Fin e → ZMod p) →ₗ[ZMod p] (Fin e → ZMod p)) (c : Fin e → ZMod p),
      ∀ x : Fin n, vecIdx (Fin.cast rfl (g (Fin.cast rfl.symm x))) = L (vecIdx x) + c := fun g hgG => by
    obtain ⟨g'', hg'', hg_eq⟩ := hG_lin g hgG
    let Lg : V →ₗ[ZMod p] V := (AddMonoidHom.mk' g'' (hG''_add g'' hg'')).toZModLinearMap p
    have hLg : ∀ v, Lg v = g'' v := fun v => rfl
    refine ⟨eV.toLinearMap.comp (Lg.comp eV.symm.toLinearMap), eV (τ (g src0)), fun x => ?_⟩
    simp only [Fin.cast_refl, hvec_eq, hτ0, sub_zero, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, hLg, id_eq, ← map_add, hg_eq x]
  have hV_in : ∀ v : Fin e → ZMod p, (finCongr rfl).permCongr
      { toFun := fun x => idxVec (vecIdx x + v), invFun := fun x => idxVec (vecIdx x - v),
        left_inv := fun x => by simp [hiv, hvi], right_inv := fun x => by simp [hiv, hvi] } ∈ GalLab f ℓ := fun v => by
    have h1 := hG_trans (eV.symm v)
    have heq : (finCongr rfl).permCongr
        { toFun := fun x => idxVec (vecIdx x + v), invFun := fun x => idxVec (vecIdx x - v),
          left_inv := fun x => by simp [hiv, hvi], right_inv := fun x => by simp [hiv, hvi] } =
        τ.symm.permCongr (Equiv.addLeft (eV.symm v)) := by
      refine Equiv.ext fun x => τ.injective ?_
      simp [Equiv.permCongr_apply, hidx_eq, hvec_eq, hτ0, map_add, add_comm]
    rwa [heq]
  have hAGL_all := c2_okΓInv_okIrredG0_checkAGL_complete hO hg hprim rfl hvi hiv hsrc0_zero htg_in hG_aff hV_in
  have horb3_rfl : ((tupleOrbBoundedP f a 3 (by decide)).run O).map (·.map fun t => t.trans (finCongr rfl).toEmbedding) = orb3 := by
    simp [orb3]
  have horb4_rfl : (if p == 2 then some (((tupleOrbBoundedP f a 4 (by decide)).run O).map (·.map fun t => t.trans (finCongr rfl).toEmbedding)) else none) = orb4? := by
    dsimp only [orb4?]; split_ifs <;> simp
  rw [horb3_rfl, horb4_rfl] at hAGL_all
  rw [hAGL_all.1, hAGL_all.2.1, hAGL_all.2.2]
  simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  -- Stage 2A: Characterize `basisSpaces`, `a0`, `r0`, `n0`, `s1`, and `dQ`!
  let basisSpaces := basisSpacesG.map (·.map (Fin.cast hΓN))
  let a0 := basisSpaces.getD 0 []
  let w₀ := wBas ⟨0, by omega⟩
  have hw₀ : w₀ ≠ 0 := hwBas_ind.ne_zero ⟨0, by omega⟩
  have hbs_len : basisSpaces.length = b := by simp [basisSpaces, hbsG_len]
  have hbs_mem : ∀ (m : Fin b) (y : Fin n),
      y ∈ basisSpaces.getD m.1 [] ↔ ∃ u : A, τ y - τ src0 = u ⊗ₜ[K_q] wBas m := fun m y => by
    have hget : basisSpaces.getD m.1 [] = (basisSpacesG.getD m.1 []).map (Fin.cast hΓN) := by
      simp [basisSpaces, List.getD_eq_getElem, hbsG_len, m.2]
    rw [hget, List.mem_map]
    constructor
    · rintro ⟨yG, hyG, rfl⟩; exact (hbsG_spec m).2.2 yG |>.1 hyG
    · rintro ⟨u, hu⟩
      exact ⟨Fin.cast hΓN.symm y, (hbsG_spec m).2.2 _ |>.2 ⟨u, by simpa [τG, src0G] using hu⟩, by simp⟩
  have ha0_nd : a0.Nodup := by
    have hget : a0 = (basisSpacesG.getD 0 []).map (Fin.cast hΓN) := by
      simp [a0, basisSpaces, List.getD_eq_getElem, hbsG_len, (show 0 < b by omega)]
    rw [hget]; exact (hbsG_spec ⟨0, by omega⟩).1.map (Fin.cast_injective hΓN)
  have ha0_mem : ∀ y : Fin n, y ∈ a0 ↔ ∃ u : A, τ y - τ src0 = u ⊗ₜ[K_q] w₀ := hbs_mem ⟨0, by omega⟩
  obtain ⟨rs0, ⟨hrs0_mem, hrs0_iff⟩, hrs0_uniq⟩ := hRS2 w₀ (hwBas_WB ⟨0, by omega⟩)
  have hrs0_nd : rs0.Nodup := (hRS1 rs0 hrs0_mem).1
  have hfind_r0 : (rSlicesG.find? fun rs =>
      (c2CloseSliceBFS Γ src0G rs thresh).length == (p ^ dQ) ^ a₀ &&
        rs.all fun u => a0.any (· == Fin.cast hΓN u)) = some rs0 := by
    have hpred_iff : ∀ rs ∈ rSlicesG,
        ((c2CloseSliceBFS Γ src0G rs thresh).length == (p ^ dQ) ^ a₀ &&
          rs.all fun u => a0.any (· == Fin.cast hΓN u)) = true ↔ rs = rs0 := by
      intro rs hrs
      obtain ⟨hrnd, w, hw, hriff⟩ := hRS1 rs hrs
      obtain ⟨_, hcl_len, _⟩ := c2CloseSliceBFS_complete hf0 hfdQ ha0_14 hb h6b alg pg src0G hw hrnd hriff
      have hcl_len' : (c2CloseSliceBFS Γ src0G rs thresh).length = (p ^ dQ) ^ a₀ := hcl_len
      simp only [Bool.and_eq_true, beq_iff_eq, hcl_len', true_and, List.all_eq_true, List.any_eq_true]
      constructor
      · intro hall
        obtain ⟨v₀, hv₀⟩ := SA.nonempty
        have hv₀_nz : v₀ ≠ 0 := fun h => SA.zero_nmem (h ▸ hv₀)
        have hw_nz : w ≠ 0 := fun h => pg.wb_zero_nmem (h ▸ hw)
        let yG : Fin Γ.N := τG.symm (τG src0G + v₀ ⊗ₜ[K_q] w)
        obtain ⟨z, hz_a0, hzeq⟩ := hall yG ((hriff yG).2 ⟨v₀, hv₀, by simp [yG, τG, src0G]; rfl⟩)
        obtain ⟨u, hu⟩ := (ha0_mem (Fin.cast hΓN yG)).1 (hzeq ▸ hz_a0)
        have heq : v₀ ⊗ₜ[K_q] w = u ⊗ₜ[K_q] w₀ := by
          have : τ (Fin.cast hΓN yG) - τ src0 = v₀ ⊗ₜ[K_q] w := by simp [τG, src0G, yG, hτG_cast]
          exact this.symm.trans hu
        obtain ⟨c, hc, _, hweq⟩ := (c2_tmul_eq_tmul_iff hv₀_nz hw_nz).1 heq
        exact hrs0_uniq rs ⟨hrs, fun y => by
          rw [hriff y]; constructor
          · rintro ⟨v, hv, hy⟩
            exact ⟨algebraMap K_q K_Q c • v, SA.smul_closed _ ((map_ne_zero _).2 hc) v hv,
              by rw [hy, hweq, hAsm, TensorProduct.smul_tmul, smul_smul, mul_inv_cancel₀ hc, one_smul]⟩
          · rintro ⟨v, hv, hy⟩
            exact ⟨algebraMap K_q K_Q c⁻¹ • v, SA.smul_closed _ ((map_ne_zero _).2 (inv_ne_zero hc)) v hv,
              by rw [hy, hweq, hAsm, TensorProduct.smul_tmul]⟩⟩
      · rintro rfl u hu
        obtain ⟨v, _, hv⟩ := (hrs0_iff u).1 hu
        exact ⟨Fin.cast hΓN u, (ha0_mem _).2 ⟨v, hv⟩, rfl⟩
    cases hfnd : rSlicesG.find? _ with
    | none =>
      have := List.find?_eq_none.1 hfnd rs0 hrs0_mem
      exact (this ((hpred_iff rs0 hrs0_mem).2 rfl)).elim
    | some rs' =>
      have hrs'_mem := List.mem_of_find?_eq_some hfnd
      have hrs'_ok := List.find?_some hfnd
      rw [(hpred_iff rs' hrs'_mem).1 hrs'_ok]
  let r0 := rs0.map (Fin.cast hΓN)
  have hr0_eq_let : ((rSlicesG.find? fun rs =>
      (c2CloseSliceBFS Γ src0G rs thresh).length == (p ^ dQ) ^ a₀ &&
        rs.all fun u => a0.any (· == Fin.cast hΓN u)).getD (rSlicesG.getD 0 [])).map (Fin.cast hΓN) = r0 := by
    rw [hfind_r0]; rfl
  rw [hr0_eq_let]
  have hr0_nd : r0.Nodup := hrs0_nd.map (Fin.cast_injective hΓN)
  have hr0_mem : ∀ y : Fin n, y ∈ r0 ↔ ∃ u ∈ SA.SA, τ y - τ src0 = u ⊗ₜ[K_q] w₀ := fun y => by
    simp only [r0, List.mem_map]
    constructor
    · rintro ⟨yG, hyG, rfl⟩; exact (hrs0_iff yG).1 hyG
    · rintro ⟨u, hu, heq⟩
      exact ⟨Fin.cast hΓN.symm y, (hrs0_iff _).2 ⟨u, hu, by simpa [τG, src0G] using heq⟩, by simp⟩
  have hr0_ne : r0 ≠ [] := fun h0 => by
    obtain ⟨v₀, hv₀⟩ := SA.nonempty
    have hmem : τ.symm (τ src0 + v₀ ⊗ₜ[K_q] w₀) ∈ r0 := (hr0_mem _).2 ⟨v₀, hv₀, by simp⟩
    rw [h0] at hmem; cases hmem
  cases hr0_hd : r0.head? with
  | none => exact absurd (List.head?_eq_none_iff.1 hr0_hd) hr0_ne
  | some s1 =>
    dsimp only
    obtain ⟨v₁, hv₁_SA, hs1_eq_sub⟩ := (hr0_mem s1).1 (List.mem_of_head? hr0_hd)
    have hs1_eq : s1 = τ.symm (τ src0 + v₁ ⊗ₜ[K_q] w₀) :=
      τ.injective (by rw [Equiv.apply_symm_apply, ← hs1_eq_sub, add_sub_cancel])
    obtain ⟨hn0_lb, hn0_ub⟩ := c2_nbrs_card_bounds hf0 hfdQ ha0_14 hb alg pg src0G
    have hG_add_orb : ∀ g ∈ GalLab f ℓ, g (Fin.cast rfl.symm src0) = Fin.cast rfl.symm src0 →
        ∀ t₁ t₂ : V, τ (Fin.cast rfl (g (Fin.cast rfl.symm (τ.symm (τ src0 + (t₁ + t₂)))))) - τ src0 =
          (τ (Fin.cast rfl (g (Fin.cast rfl.symm (τ.symm (τ src0 + t₁))))) - τ src0) +
          (τ (Fin.cast rfl (g (Fin.cast rfl.symm (τ.symm (τ src0 + t₂))))) - τ src0) := by
      intro g hgG hg0 t₁ t₂
      obtain ⟨g'', hg'', hgx⟩ := hG_lin g hgG
      have h0 : τ (g src0) = 0 := by rw [show g src0 = src0 from hg0, hτ0]
      have hgx' : ∀ x, τ (g x) = g'' (τ x) := fun x => by rw [hgx x, h0, add_zero]
      simp only [Fin.cast_refl, id_eq, hgx', hτ0, zero_add, sub_zero, Equiv.apply_symm_apply,
        hG''_add g'' hg'']
    have hG_split_orb : ∀ g ∈ GalLab f ℓ, g (Fin.cast rfl.symm src0) = Fin.cast rfl.symm src0 →
        ∃ (σ : K_Q ≃+* K_Q) (σB : K_q ≃+* K_q) (gA : Perm A) (gB : Perm B),
          (∀ c, algebraMap K_q K_Q (σB c) = σ (algebraMap K_q K_Q c)) ∧
          (∀ u₁ u₂, gA (u₁ + u₂) = gA u₁ + gA u₂) ∧ (∀ (c : K_Q) u, gA (c • u) = σ c • gA u) ∧
          (∀ w₁ w₂, gB (w₁ + w₂) = gB w₁ + gB w₂) ∧ (∀ (c : K_q) w, gB (c • w) = σB c • gB w) ∧
          ∀ u w, τ (Fin.cast rfl (g (Fin.cast rfl.symm (τ.symm (τ src0 + u ⊗ₜ[K_q] w))))) - τ src0 =
            gA u ⊗ₜ[K_q] gB w := by
      intro g hgG hg0
      obtain ⟨g'', hg'', hgx⟩ := hG_lin g hgG
      obtain ⟨σ, σB, gA, gB, hσc, haA, hsA, haB, hsB, htm⟩ := hG''_split g'' hg''
      have h0 : τ (g src0) = 0 := by rw [show g src0 = src0 from hg0, hτ0]
      have hgx' : ∀ x, τ (g x) = g'' (τ x) := fun x => by rw [hgx x, h0, add_zero]
      exact ⟨σ, σB, gA, gB, hσc, haA, hsA, haB, hsB, fun u w => by
        simp only [Fin.cast_refl, id_eq, hgx', hτ0, zero_add, sub_zero, Equiv.apply_symm_apply, htm]⟩
    have hX_in_orb : ∀ x ∈ X, ∃ g ∈ GalLab f ℓ, g (Fin.cast rfl.symm src0) = Fin.cast rfl.symm src0 ∧
        ∀ u w, τ (Fin.cast rfl (g (Fin.cast rfl.symm (τ.symm (τ src0 + u ⊗ₜ[K_q] w))))) - τ src0 =
          x u ⊗ₜ[K_q] w := fun x hx => by
      obtain ⟨g'', hg'', htm⟩ := hXt_in x hx
      have hg0 : (g'' : Perm V) 0 = 0 := add_left_cancel (a := (g'' : Perm V) 0) (by
        have := hG''_add g'' hg'' 0 0; rw [add_zero] at this; rw [add_zero]; exact this.symm)
      refine ⟨τ.symm.permCongr g'', hG_lift g'' hg'', ?_, fun u w => ?_⟩
      · apply τ.injective; simp [Equiv.permCongr_apply, hτ0, hg0]
      · simp [Equiv.permCongr_apply, hτ0, htm]
    have hsmallU_gen : ∀ (u : A) (hu : u ∈ SA.SA) (w : B) (hw : w ≠ 0),
        let su := τ.symm (τ src0 + u ⊗ₜ[K_q] w)
        (c2SmallOrbitUnion n orb3 src0 su thresh).Nodup ∧
        (c2SmallOrbitUnion n orb3 src0 su thresh).head? = some su ∧
        ∀ y : Fin n, y ∈ c2SmallOrbitUnion n orb3 src0 su thresh ↔
          ∃ c : Fin b → K_Q, c ≠ 0 ∧ τ y - τ src0 = ∑ m : Fin b, (c m • u) ⊗ₜ[K_q] Pi.single m (1 : K_q) := by
      intro u hu w hw
      have h := c2SmallOrbitUnion_complete hf0 hfdQ ha0_14 hb h6b alg hO hg rfl
        hG_add_orb hG_split_orb hX_in_orb hn0_lb rfl (fun h0 => SA.zero_nmem (h0 ▸ hu)) hw
        (horb_big_all hn0_ub u hu)
      simpa [horb3_rfl] using h
    have hsmall_line_a0 : ∀ u ∈ SA.SA,
        let su := τ.symm (τ src0 + u ⊗ₜ[K_q] w₀)
        let line := (src0 :: (c2SmallOrbitUnion n orb3 src0 su thresh).filter fun z => a0.any (· == z)).eraseDups
        line.Nodup ∧ line.length = p ^ dQ ∧
        ∀ y : Fin n, y ∈ line ↔ ∃ c : K_Q, τ y - τ src0 = (c • u) ⊗ₜ[K_q] w₀ := fun u hu =>
      c2SmallLine_complete hdQ1 alg (fun h0 => SA.zero_nmem (h0 ▸ hu)) hw₀
        (hsmallU_gen u hu w₀ hw₀).2.2 ha0_mem
    have hw1Sz : ((src0 :: (c2SmallOrbitUnion n orb3 src0 s1 thresh).filter fun u =>
        a0.any (· == u)).eraseDups).length = p ^ dQ := by
      rw [hs1_eq]; exact (hsmall_line_a0 v₁ hv₁_SA).2.1
    rw [hw1Sz, c2LogExact_complete hp2]
    dsimp only
    have hdQCond : 1 ≤ dQ ∧ dA % dQ = 0 := ⟨hdQ1, Nat.mul_mod_right dQ a₀⟩
    rw [dite_eq_left_of_eq_true (eq_true hdQCond)]
    have ha0_div : dA / dQ = a₀ := Nat.mul_div_cancel_left a₀ hdQ1
    let n0 := n0G.map (Fin.cast hΓN)
    suffices ha0_gen : ∀ (a₀' : ℕ) (_ : a₀' = a₀),
        ((c2StageAfterA0 f a p e hp2 hn src0 orb2 orb3 n0 r0 a0 basisSpaces vecIdx idxVec
          dQ hdQCond.1 s1 thresh transGens b hb2' a₀').run O).isSome = true by
      convert ha0_gen (dA / dQ) ha0_div using 3
    intro a₀' ha0'; have ha0'' := ha0'.symm; subst ha0''
    dsimp only [c2StageAfterA0]
    rw [if_pos ⟨ha0_14, h6b⟩]
    -- Stage 2B: `c2RecoverSliceFQ`, `c2AlignFQSpaceA`, `c2AlignSlicesFQ`!
    have hex_u2 : ∃ u₂ ∈ SA.SA, (∀ c : K_Q, u₂ ≠ c • v₁) ∧ ∀ c : K_Q, c ≠ 0 → c • v₁ + u₂ ∈ SA.SA := by
      obtain ⟨u₂, hu₂, hnot, hsum, _⟩ := hex_orth2 v₁ hv₁_SA v₁ hv₁_SA
      exact ⟨u₂, hu₂, hnot, hsum⟩
    obtain ⟨fqData, bPts0, eF, hrecFQ, hfqChk, hb0_len, hb0_get0, he0, he1, heAdd, heSmul, heMul, hb0_spec⟩ :=
      c2RecoverSliceFQ_complete hp2 hdQ1 alg hvec_eq hidx_eq SA.zero_nmem hw₀ ha0_mem hr0_mem
        hv₁_SA hsmall_line_a0 hex_u2
    rw [← hs1_eq] at hrecFQ
    rw [hrecFQ]
    dsimp only
    have heF0_one : eF (Pi.single ⟨0, by omega⟩ 1) = 1 := by
      have h0 := hb0_spec ⟨0, by omega⟩
      rw [hb0_get0, hs1_eq, Equiv.apply_symm_apply, add_sub_cancel_left] at h0
      have hv1_nz : v₁ ≠ 0 := fun h => SA.zero_nmem (h ▸ hv₁_SA)
      have hsub : ((1 - eF (Pi.single ⟨0, by omega⟩ 1)) • v₁) ⊗ₜ[K_q] w₀ = 0 := by
        rw [sub_smul, one_smul, TensorProduct.sub_tmul, h0, sub_self]
      by_contra hne
      exact c2_tmul_ne_zero (smul_ne_zero (sub_ne_zero.2 (Ne.symm hne)) hv1_nz) hw₀ hsub
    have heInv : ∀ x, eF x ≠ 0 → eF (c2FQInv fqData x) = (eF x)⁻¹ :=
      c2_eF_inv_of_checkField hdQ1 hfqChk he0 he1 heMul
    obtain ⟨basisGroups0, coordsA, vBas, halignA, hvBas_ind, hvBas_SA, _hvBas0, hbg0_len, hbg0_sub, hbg0_spec, hcoordsA⟩ :=
      c2AlignFQSpaceA_complete hdQ1 (by omega) alg hvec_eq hidx_eq SA.zero_nmem hw₀ ha0_mem hr0_mem
        he0 heAdd heSmul hv₁_SA hb0_len heF0_one hb0_spec hsmall_line_a0 hex_next
    rw [halignA]
    dsimp only
    have hsmallU_filt : ∀ (u : A) (hu : u ∈ SA.SA) (w : B) (hw : w ≠ 0) (m : Fin b) (y : Fin n),
        y ∈ (c2SmallOrbitUnion n orb3 src0 (τ.symm (τ src0 + u ⊗ₜ[K_q] w)) thresh).filter (fun z => z != src0 && (basisSpaces.getD m.1 []).any (· == z)) ↔
          ∃ c : K_Q, c ≠ 0 ∧ τ y - τ src0 = (c • u) ⊗ₜ[K_q] wBas m := by
      intro u hu w hw m y
      have hlin := c2SmallLine_complete hdQ1 alg (fun h => SA.zero_nmem (h ▸ hu)) (hwBas_ind.ne_zero m)
        (hsmallU_gen u hu w hw).2.2 (hbs_mem m)
      have hy_src : y = src0 → ¬ (∃ c : K_Q, c ≠ 0 ∧ τ y - τ src0 = (c • u) ⊗ₜ[K_q] wBas m) := by
        rintro rfl ⟨c, hc, h0⟩
        rw [sub_self] at h0
        exact c2_tmul_ne_zero (smul_ne_zero hc (fun h => SA.zero_nmem (h ▸ hu))) (hwBas_ind.ne_zero m) h0.symm
      rw [List.mem_filter, Bool.and_eq_true, bne_iff_ne]
      constructor
      · rintro ⟨hyU, hyne, hy_m⟩
        have hmem_l : y ∈ (src0 :: (c2SmallOrbitUnion n orb3 src0 (τ.symm (τ src0 + u ⊗ₜ[K_q] w)) thresh).filter
            fun z => (basisSpaces.getD m.1 []).any (· == z)).eraseDups := by
          rw [List.mem_eraseDups]; exact List.mem_cons_of_mem _ (List.mem_filter.2 ⟨hyU, hy_m⟩)
        obtain ⟨c, hc⟩ := (hlin.2.2 y).1 hmem_l
        refine ⟨c, fun hc0 => hyne (τ.injective (sub_eq_zero.1 (by rw [hc, hc0, zero_smul, TensorProduct.zero_tmul]))), hc⟩
      · rintro ⟨c, hc, hyc⟩
        have hyne : y ≠ src0 := fun h0 => hy_src h0 ⟨c, hc, hyc⟩
        have hmem_l := (hlin.2.2 y).2 ⟨c, hyc⟩
        rw [List.mem_eraseDups, List.mem_cons, List.mem_filter] at hmem_l
        rcases hmem_l with rfl | ⟨hyU, hy_m⟩
        · exact absurd rfl hyne
        · exact ⟨hyU, hyne, hy_m⟩
    have hsmallU_A : ∀ u ∈ SA.SA,
        let su := τ.symm (τ src0 + u ⊗ₜ[K_q] w₀)
        (c2SmallOrbitUnion n orb3 src0 su thresh).Nodup ∧
        (c2SmallOrbitUnion n orb3 src0 su thresh).head? = some su ∧
        ∀ (m : Fin b) (y : Fin n),
          y ∈ (c2SmallOrbitUnion n orb3 src0 su thresh).filter (fun z => z != src0 && (basisSpaces.getD m.1 []).any (· == z)) ↔
            ∃ c : K_Q, c ≠ 0 ∧ τ y - τ src0 = (c • u) ⊗ₜ[K_q] wBas m := fun u hu =>
      ⟨(hsmallU_gen u hu w₀ hw₀).1, (hsmallU_gen u hu w₀ hw₀).2.1, fun m y => hsmallU_filt u hu w₀ hw₀ m y⟩
    have hsmallU_any : ∀ (u : A) (m : Fin b) (c : K_Q), u ∈ SA.SA → c ≠ 0 →
        let sz := τ.symm (τ src0 + (c • u) ⊗ₜ[K_q] wBas m)
        (c2SmallOrbitUnion n orb3 src0 sz thresh).Nodup ∧
        ∀ y : Fin n,
          y ∈ (c2SmallOrbitUnion n orb3 src0 sz thresh).filter (fun z => z != src0 && (basisSpaces.getD m.1 []).any (· == z)) ↔
            ∃ d : K_Q, d ≠ 0 ∧ τ y - τ src0 = (d • u) ⊗ₜ[K_q] wBas m := by
      intro u m c hu hc
      have hcu : c • u ∈ SA.SA := SA.smul_closed c hc u hu
      refine ⟨(hsmallU_gen (c • u) hcu (wBas m) (hwBas_ind.ne_zero m)).1, fun y => ?_⟩
      rw [hsmallU_filt (c • u) hcu (wBas m) (hwBas_ind.ne_zero m) m y]
      constructor
      · rintro ⟨d, hd, hy⟩; exact ⟨d * c, mul_ne_zero hd hc, by rwa [smul_smul] at hy⟩
      · rintro ⟨d, hd, hy⟩; exact ⟨d * c⁻¹, mul_ne_zero hd (inv_ne_zero hc), by
          rwa [smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]⟩
    obtain ⟨_flatBasis, rawTensor, β, halignS, hβ0, hβ_nz, hraw_eq⟩ :=
      c2AlignSlicesFQ_complete hdQ1 (by omega) hb (by rw [he_eq]; ring) alg hvec_eq hidx_eq
        SA.zero_nmem SA.smul_closed hvBas_ind hvBas_SA hwBas_ind hbs_len hbs_mem hr0_mem
        he0 heAdd heSmul heF0_one hbg0_len hbg0_sub hbg0_spec hsmallU_A hsmallU_any hex_orth2
    rw [halignS]
    dsimp only
    -- Stage 3: Pick `f₀ ∈ (c2Divisors dQ).reverse`, pick `gam ∈ gams`, re-base, and call `c2_tryGam_complete`!
    have hf0_mem : f₀ ∈ (c2Divisors dQ).reverse := by
      rw [List.mem_reverse, c2Divisors_mem_iff]
      exact ⟨hf0, hfdQ, ⟨k, by rw [mul_comm]⟩⟩
    suffices htryF : ((c2StageTryF f a p e hp2 hn src0 orb2 orb3 n0 r0 a0 vecIdx idxVec
        dQ hdQCond.1 a₀ b hb2' fqData coordsA rawTensor transGens f₀).run O).isSome = true by
      cases hrf : (c2StageTryF f a p e hp2 hn src0 orb2 orb3 n0 r0 a0 vecIdx idxVec
          dQ hdQCond.1 a₀ b hb2' fqData coordsA rawTensor transGens f₀).run O with
      | none => rw [hrf] at htryF; simp at htryF
      | some M0 =>
        obtain ⟨M, hM⟩ := firstSomeM_isSome hf0_mem hrf
        simp [hM]
    dsimp only [c2StageTryF]
    have hk_div : dQ / f₀ = k := Nat.mul_div_cancel k hf0
    have hk_cond : dQ = (dQ / f₀) * f₀ ∧ e = dQ * a₀ * b ∧ b ≤ (dQ / f₀) * a₀ ∧ 1 ≤ f₀ ∧ 1 ≤ dQ / f₀ := by
      rw [hk_div]; exact ⟨rfl, he_eq, hbka, hf0, hk1⟩
    rw [dite_eq_left_of_eq_true (eq_true hk_cond)]
    have hfqLen : (c2FQSubBasis p dQ f₀ fqData).length = f₀ :=
      c2FQSubBasis_length_eq hf0 hdQ1 alg he0 he1 heAdd heSmul heMul
    rw [show ((c2FQSubBasis p dQ f₀ fqData).length != f₀) = false by simp [hfqLen], if_neg Bool.false_ne_true]
    have hSub : ∀ v : Fin dQ → ZMod p,
        (c2CoordsInBasisZMod p dQ (c2FQSubBasis p dQ f₀ fqData) v).isSome = true ↔
          eF v ∈ Set.range (algebraMap K_q K_Q) := by
      obtain ⟨alg', hfix', hsub'⟩ := c2FQSubBasis_sound hf0 fqData eF he0 he1 heAdd heMul heSmul
        (c2FQ_pow_frob_of_equiv he1 heMul).2 hfqLen
      intro v; rw [hsub' v, hfix' (eF v), ← c2_range_algebraMap_eq_fixed hf0 alg (eF v)]
    obtain ⟨hreps_len, _, hreps_cov⟩ := c2FQCosetReps_spec hp2 alg he0 he1 heMul heInv hSub
    let reps := c2FQCosetReps p dQ f₀ hp2 fqData
    have hchoose : ∀ m : Fin b, ∃ r ∈ reps, ∃ c : K_q, c ≠ 0 ∧ eF r * (β m)⁻¹ = algebraMap K_q K_Q c :=
      fun m => hreps_cov (β m)⁻¹ (inv_ne_zero (hβ_nz m))
    let rOf : Fin b → Fin dQ → ZMod p := fun m => Classical.choose (hchoose m)
    have hrOf_mem : ∀ m : Fin b, rOf m ∈ reps := fun m => (Classical.choose_spec (hchoose m)).1
    let cOf : Fin b → K_q := fun m => Classical.choose (Classical.choose_spec (hchoose m)).2
    have hcOf_nz : ∀ m : Fin b, cOf m ≠ 0 := fun m =>
      (Classical.choose_spec (Classical.choose_spec (hchoose m)).2).1
    have hrc_eq : ∀ m : Fin b, eF (rOf m) = algebraMap K_q K_Q (cOf m) * β m := fun m => by
      have h := (Classical.choose_spec (Classical.choose_spec (hchoose m)).2).2
      have h1 := congrArg (· * β m) h
      rwa [mul_assoc, inv_mul_cancel₀ (hβ_nz m), mul_one] at h1
    let gam : List (Fin dQ → ZMod p) := (List.finRange (b - 1)).map fun j => rOf ⟨j.1 + 1, by have := j.2; omega⟩
    have hcap : reps.length ^ (b - 1) ≤ n := by
      have hn' : n = p ^ e := hn
      rw [hn', he_eq]
      calc reps.length ^ (b - 1) ≤ (p ^ dQ) ^ (b - 1) := Nat.pow_le_pow_left hreps_len _
        _ = p ^ (dQ * (b - 1)) := (pow_mul p dQ (b - 1)).symm
        _ ≤ p ^ (dQ * a₀ * b) := Nat.pow_le_pow_right hp_fact.out.pos ((Nat.mul_le_mul_left dQ (Nat.sub_le b 1)).trans (by calc dQ * b = dQ * 1 * b := by ring
          _ ≤ dQ * a₀ * b := Nat.mul_le_mul_right b (Nat.mul_le_mul_left dQ (by omega))))
    have hgam_mem : gam ∈ c2TuplesCapped reps n (b - 1) :=
      (c2TuplesCapped_spec reps n (b - 1) hcap).2 gam (by simp [gam]) (fun x hx => by
        rcases List.mem_map.1 hx with ⟨j, hj, rfl⟩; exact hrOf_mem _)
    -- Re-base `A` along `vBas` and `B` along `wBas'`!
    let bA := Module.Basis.mk hvBas_ind
      (Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hvBas_ind, Fintype.card_fin, Module.finrank_fin_fun])).ge
    let eA_b : A ≃ₗ[K_Q] A := bA.equivFun
    let cEff : Fin b → K_q := fun m => if m.1 = 0 then 1 else cOf m
    have hcEff_nz : ∀ m : Fin b, cEff m ≠ 0 := fun m => by dsimp only [cEff]; split_ifs with h; exacts [one_ne_zero, hcOf_nz m]
    let wBas' : Fin b → B := fun m => (cEff m)⁻¹ • wBas m
    have hwBas'_ind : LinearIndependent K_q wBas' := by
      rw [Fintype.linearIndependent_iff]; intro g hsum
      have h1 := (Fintype.linearIndependent_iff.1 hwBas_ind) (fun m => g m * (cEff m)⁻¹) (by
        convert hsum using 2 with m; rw [mul_smul])
      intro m; exact (mul_eq_zero.1 (h1 m)).resolve_right (inv_ne_zero (hcEff_nz m))
    let bB := Module.Basis.mk hwBas'_ind
      (Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hwBas'_ind, Fintype.card_fin, Module.finrank_fin_fun])).ge
    let eB_b : B ≃ₗ[K_q] B := bB.equivFun
    have heA_vBas : ∀ i : Fin a₀, eA_b (vBas i) = Pi.single i (1 : K_Q) := fun i => by
      have h : vBas i = bA i := (Module.Basis.mk_apply _ _ i).symm
      rw [h]; ext j; show bA.repr (bA i) j = _; rw [Module.Basis.repr_self]; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
    have heB_wBas' : ∀ m : Fin b, eB_b (wBas' m) = Pi.single m (1 : K_q) := fun m => by
      have h : wBas' m = bB m := (Module.Basis.mk_apply _ _ m).symm
      rw [h]; ext j; show bB.repr (bB m) j = _; rw [Module.Basis.repr_self]; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
    have heB_wBas : ∀ m : Fin b, eB_b (wBas m) = cEff m • Pi.single m (1 : K_q) := fun m => by
      have hw : wBas m = cEff m • wBas' m := by simp [wBas', smul_smul, mul_inv_cancel₀ (hcEff_nz m)]
      conv_lhs => rw [hw]
      rw [map_smul, heB_wBas']
    let Φ_ten : V ≃ₗ[K_q] V := TensorProduct.congr (eA_b.restrictScalars K_q) eB_b
    let ι_new : (Fin e → ZMod p) ≃+ V := eV.symm.toAddEquiv.trans Φ_ten.toAddEquiv
    have hι_vec : ∀ x : Fin n, ι_new (vecIdx x) = Φ_ten (τ x - τ src0) := fun x => by
      change Φ_ten (eV.symm (vecIdx x)) = _; rw [hvec_eq, LinearEquiv.symm_apply_apply]
    let toTensor := c2ScaleTensor fqData rawTensor gam
    have heF_toTen : ∀ (x : Fin n) (i : Fin a₀) (m : Fin b),
        eF (toTensor x i m) = algebraMap K_q K_Q (cEff m) * (eF (rawTensor x i m) * β m) := fun x i m => by
      dsimp only [toTensor, c2ScaleTensor]
      by_cases hm0 : m.1 = 0
      · have hm_eq : m = ⟨0, by omega⟩ := Fin.ext hm0
        rw [hm_eq]
        simp [cEff, heMul, he1, hβ0]
      · have hm_beq : (m.1 == 0) = false := beq_eq_false_iff_ne.2 hm0
        rw [hm_beq]; dsimp only [cEff]; rw [if_neg hm0]
        have hget : gam.getD (m.1 - 1) fqData.oneVec = rOf m := by
          have hlt : m.1 - 1 < b - 1 := by omega
          simp [gam, List.getD_eq_getElem, hlt, show m.1 - 1 + 1 = m.1 by omega]
        rw [hget]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [heMul, hrc_eq m]; ring
    have hι_mat : ∀ (v : Fin e → ZMod p) (i : Fin a₀) (m : Fin b),
        (c2MatTensorEquiv a₀ b).symm (ι_new v) i m = eF (toTensor (idxVec v) i m) := fun v i m => by
      have hx : ι_new v = ι_new (vecIdx (idxVec v)) := by rw [hiv]
      rw [hx, hι_vec (idxVec v), hraw_eq (idxVec v), map_sum]
      simp only [map_sum, Finset.sum_apply]
      have hterm : ∀ (i' : Fin a₀) (m' : Fin b),
          (c2MatTensorEquiv a₀ b).symm (Φ_ten (((eF (rawTensor (idxVec v) i' m') * β m') • vBas i') ⊗ₜ[K_q] wBas m')) i m =
            if i' = i ∧ m' = m then eF (toTensor (idxVec v) i m) else 0 := fun i' m' => by
        have hΦ : Φ_ten (((eF (rawTensor (idxVec v) i' m') * β m') • vBas i') ⊗ₜ[K_q] wBas m') =
            ((eF (rawTensor (idxVec v) i' m') * β m') • Pi.single i' (1 : K_Q)) ⊗ₜ[K_q] (cEff m' • Pi.single m' (1 : K_q)) := by
          simp only [Φ_ten]
          rw [TensorProduct.congr_tmul]
          simp only [LinearEquiv.restrictScalars_apply, map_smul, heA_vBas, heB_wBas]
        rw [hΦ, c2MatTensorEquiv_symm_tmul]
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hi : i' = i
        · subst hi; by_cases hm : m' = m
          · subst hm; simp [heF_toTen]
          · simp [hm, Ne.symm hm]
        · simp [hi, Ne.symm hi]
      refine (Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun m' _ => hterm i' m').trans ?_
      rw [Finset.sum_eq_single i (fun i' _ hi' => Finset.sum_eq_zero fun m' _ => by simp [hi'])
        (fun h => absurd (Finset.mem_univ i) h),
        Finset.sum_eq_single m (fun m' _ hm' => by simp [hm'])
        (fun h => absurd (Finset.mem_univ m) h)]
      simp
    -- Transport `SA`, `WB`, `X`, and `hX_case` along `eA_b` and `eB_b`!
    let SA_new : Set A := eA_b '' SA.SA
    let WB_new : Set B := eB_b '' pg.WB
    let X_new : Subgroup (Perm A) := X.map (permCongrHom eA_b.toEquiv).toMonoidHom
    have hSA_new_nz : (0 : A) ∉ SA_new := by
      rintro ⟨u, hu, h0⟩; exact SA.zero_nmem (eA_b.injective (h0.trans (map_zero eA_b).symm) ▸ hu)
    have hSA_new_smul : ∀ c : K_Q, c ≠ 0 → ∀ u ∈ SA_new, c • u ∈ SA_new := by
      rintro c hc _ ⟨u, hu, rfl⟩; exact ⟨c • u, SA.smul_closed c hc u hu, map_smul eA_b c u⟩
    have hWB_new_nz : (0 : B) ∉ WB_new := by
      rintro ⟨w, hw, h0⟩; exact pg.wb_zero_nmem (eB_b.injective (h0.trans (map_zero eB_b).symm) ▸ hw)
    have hWB_new_smul : ∀ c : K_q, c ≠ 0 → ∀ w ∈ WB_new, c • w ∈ WB_new := by
      rintro c hc _ ⟨w, hw, rfl⟩; exact ⟨c • w, pg.wb_smul_closed c hc w hw, map_smul eB_b c w⟩
    have hWB_new_w0 : (Pi.single ⟨0, by omega⟩ 1 : B) ∈ WB_new :=
      ⟨w₀, hwBas_WB ⟨0, by omega⟩, by simpa [cEff] using heB_wBas ⟨0, by omega⟩⟩
    have hΦ_tmul : ∀ (u : A) (w : B), Φ_ten (u ⊗ₜ[K_q] w) = eA_b u ⊗ₜ[K_q] eB_b w :=
      fun u w => TensorProduct.congr_tmul (eA_b.restrictScalars K_q) eB_b u w
    have hΦ_symm : ∀ (u : A) (w : B), Φ_ten.symm (u ⊗ₜ[K_q] w) = eA_b.symm u ⊗ₜ[K_q] eB_b.symm w :=
      fun u w => by rw [LinearEquiv.symm_apply_eq, hΦ_tmul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    have hidx_gen : ∀ x : V, idxVec (ι_new.symm x) = τ.symm (Φ_ten.symm x) := fun x => by
      simp [hidx_eq, hτ0, ι_new]
    have hw0 : eB_b w₀ = (Pi.single ⟨0, by omega⟩ 1 : B) := by
      simpa [cEff, w₀] using heB_wBas ⟨0, by omega⟩
    have hΦw0 : ∀ u : A, Φ_ten (u ⊗ₜ[K_q] w₀) = eA_b u ⊗ₜ[K_q] (Pi.single ⟨0, by omega⟩ 1 : B) :=
      fun u => by rw [hΦ_tmul, hw0]
    have hn0_nd : n0.Nodup := ((List.nodup_finRange Γ.N).filter _).map (Fin.cast_injective hΓN)
    have hn0_spec : ∀ d : Fin n, d ∈ n0 ↔ ∃ (u : A) (w : B), u ∈ SA_new ∧ w ∈ WB_new ∧ ι_new (vecIdx d) = u ⊗ₜ[K_q] w := fun d => by
      simp only [n0, n0G, c2Nbrs, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
      constructor
      · rintro ⟨dG, hadj, rfl⟩
        obtain ⟨u, hu, w, hw, heq⟩ := (pg.adj_iff src0G dG).1 hadj
        refine ⟨eA_b u, eB_b w, ⟨u, hu, rfl⟩, ⟨w, hw, rfl⟩, ?_⟩
        have h1 : τ (Fin.cast hΓN dG) - τ src0 = τG dG - τG src0G := by
          rw [hτG_cast, hτG_src0, hτ0]
        rw [hι_vec, h1, heq]
        exact TensorProduct.congr_tmul (eA_b.restrictScalars K_q) eB_b u w
      · rintro ⟨_, _, ⟨u, hu, rfl⟩, ⟨w, hw, rfl⟩, heq⟩
        refine ⟨Fin.cast hΓN.symm d, (pg.adj_iff src0G _).2 ⟨u, hu, w, hw, ?_⟩, Fin.ext rfl⟩
        rw [hι_vec] at heq
        have h1 : τG (Fin.cast hΓN.symm d) - τG src0G = τ d - τ src0 := by
          have hc : Fin.cast hΓN (Fin.cast hΓN.symm d) = d := Fin.ext rfl
          have hs : Fin.cast hΓN src0G = src0 := Fin.ext rfl
          change τ (Fin.cast hΓN (Fin.cast hΓN.symm d)) - τ (Fin.cast hΓN src0G) = τ d - τ src0
          rw [hc, hs]
        apply Φ_ten.injective
        rw [h1, heq]
        exact (TensorProduct.congr_tmul (eA_b.restrictScalars K_q) eB_b u w).symm
    have ha0_spec : ∀ x : Fin n, x ∈ a0 ↔ ∃ u : A, ι_new (vecIdx x) = u ⊗ₜ[K_q] (Pi.single ⟨0, by omega⟩ 1 : B) := fun x => by
      rw [ha0_mem x]; constructor
      · rintro ⟨u, hu⟩
        exact ⟨eA_b u, by rw [hι_vec, hu, hΦw0]⟩
      · rintro ⟨u, hu⟩
        refine ⟨eA_b.symm u, Φ_ten.injective ?_⟩
        rw [← hι_vec, hu, hΦw0, LinearEquiv.apply_symm_apply]
    have hr0_spec : ∀ x : Fin n, x ∈ r0 ↔ ∃ u ∈ SA_new, ι_new (vecIdx x) = u ⊗ₜ[K_q] (Pi.single ⟨0, by omega⟩ 1 : B) := fun x => by
      rw [hr0_mem x]; constructor
      · rintro ⟨u, hu, hx⟩
        exact ⟨eA_b u, ⟨u, hu, rfl⟩, by rw [hι_vec, hx, hΦw0]⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, hx⟩
        refine ⟨u, hu, Φ_ten.injective ?_⟩
        rw [← hι_vec, hx, hΦw0]
    have hcoordsA_new : ∀ x ∈ a0, ι_new (vecIdx x) = (fun i => eF (coordsA x i)) ⊗ₜ[K_q] (Pi.single ⟨0, by omega⟩ 1 : B) := fun x hx => by
      obtain ⟨u, hu⟩ := (ha0_mem x).1 hx
      have hu_eq := hcoordsA x u hu
      rw [hι_vec, hu, hu_eq, TensorProduct.sum_tmul, map_sum]
      have hsum : (∑ i : Fin a₀, Φ_ten ((eF (coordsA x i) • vBas i) ⊗ₜ[K_q] w₀)) =
          (∑ i : Fin a₀, eF (coordsA x i) • Pi.single i (1 : K_Q)) ⊗ₜ[K_q] (Pi.single ⟨0, by omega⟩ 1 : B) := by
        rw [TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hΦ_tmul, map_smul, heA_vBas, hw0]
      have hvec : (∑ i : Fin a₀, eF (coordsA x i) • Pi.single i (1 : K_Q)) = fun i => eF (coordsA x i) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hsum, hvec]
    have hAGL : ∀ g ∈ GalLab f ℓ, ∀ u v : Fin e → ZMod p,
        vecIdx (g (idxVec (u + v))) = vecIdx (g (idxVec u)) + vecIdx (g (idxVec v)) - vecIdx (g (idxVec 0)) := by
      intro g hgG u v
      obtain ⟨L, c, haff⟩ := hG_aff g hgG
      have h1 := haff (idxVec (u + v)); have h2 := haff (idxVec u)
      have h3 := haff (idxVec v); have h4 := haff (idxVec 0)
      simp only [Fin.cast_refl, id_eq, hiv, map_add, map_zero, zero_add] at h1 h2 h3 h4
      rw [h1, h2, h3, h4]; abel
    have hfc : ∀ p : Perm (Fin n), (finCongr rfl).permCongr p = p := fun p => Equiv.ext fun x => rfl
    have hV_in' : ∀ v : Fin e → ZMod p,
        { toFun := fun x => idxVec (vecIdx x + v), invFun := fun x => idxVec (vecIdx x - v),
          left_inv := fun x => by simp [hiv, hvi], right_inv := fun x => by simp [hiv, hvi] } ∈ GalLab f ℓ :=
      fun v => by have h := hV_in v; rwa [hfc] at h
    obtain ⟨hΓ_Nf, hΓ_symm, hΓ_irr, hΓ_inv, _⟩ := (symOrbitalGraphsP_spec hO hg).1 Γ hΓ_mem
    have hΓ_adj_inv : ∀ g ∈ GalLab f ℓ, ∀ x y : Fin Γ.N,
        c2Adj Γ (Fin.cast hΓN.symm (g (Fin.cast hΓN x))) (Fin.cast hΓN.symm (g (Fin.cast hΓN y))) =
          c2Adj Γ x y := fun g hgG x y => by
      have hc2 : ∀ a b : Fin Γ.N, c2Adj Γ a b = true ↔ Γ.toGraph.Adj a b := fun a b => by
        simp [c2Adj, GraphData.toGraph]
      have hinv := hΓ_inv g hgG (Fin.cast hΓN x) (Fin.cast hΓN y)
      have hc : ∀ z : Fin n, finCongr hΓ_Nf.symm z = Fin.cast hΓN.symm z := fun z => Fin.ext rfl
      simp only [hc, Fin.cast_cast, Fin.cast_eq_self] at hinv
      exact Bool.eq_iff_iff.2 ((hc2 _ _).trans (hinv.trans (hc2 _ _).symm))
    have hG_split_new : ∀ g : GalLab f ℓ,
        ∃ (σ : K_Q ≃+* K_Q) (σB : K_q ≃+* K_q) (gA : Perm A) (gB : Perm B),
          (∀ c, algebraMap K_q K_Q (σB c) = σ (algebraMap K_q K_Q c)) ∧
          (∀ u₁ u₂, gA (u₁ + u₂) = gA u₁ + gA u₂) ∧ (∀ (c : K_Q) u, gA (c • u) = σ c • gA u) ∧
          (∀ w₁ w₂, gB (w₁ + w₂) = gB w₁ + gB w₂) ∧ (∀ (c : K_q) w, gB (c • w) = σB c • gB w) ∧
          (∀ u, u ∈ SA_new ↔ gA u ∈ SA_new) ∧
          (∀ w, w ∈ WB_new ↔ gB w ∈ WB_new) ∧
          ∀ u w, ι_new (c2LinPartHom hvi hiv hAGL g (ι_new.symm (u ⊗ₜ[K_q] w))) = gA u ⊗ₜ[K_q] gB w := by
      intro g
      obtain ⟨g'', hg'', hgx⟩ := hG_lin g.1 g.2
      obtain ⟨σ, σB, gA0, gB0, hσc, haA, hsA, haB, hsB, htm⟩ := hG''_split g'' hg''
      have hlin_eq : ∀ v : V, ι_new (c2LinPartHom hvi hiv hAGL g (ι_new.symm v)) = Φ_ten (g'' (Φ_ten.symm v)) := fun v => by
        rw [c2LinPartHom_apply]
        have h1 : idxVec (ι_new.symm v) = τ.symm (Φ_ten.symm v) := by simp [hidx_eq, hτ0, ι_new]
        have h2 : idxVec 0 = src0 := by rw [← hsrc0_zero, hvi]
        rw [h1, h2]
        have hA : τ (g.1 (τ.symm (Φ_ten.symm v))) = g'' (Φ_ten.symm v) + τ (g.1 src0) := by
          rw [hgx (τ.symm (Φ_ten.symm v)), Equiv.apply_symm_apply]
        have hsub : vecIdx (g.1 (τ.symm (Φ_ten.symm v))) - vecIdx (g.1 src0) = eV (g'' (Φ_ten.symm v)) := by
          rw [hvec_eq, hvec_eq, hτ0, sub_zero, sub_zero, hA, ← map_sub, add_sub_cancel_right]
        change Φ_ten (eV.symm _) = _; rw [hsub, LinearEquiv.symm_apply_apply]
      have hgA0_SA : ∀ u : A, u ∈ SA.SA ↔ gA0 u ∈ SA.SA := fun u => by
        constructor
        · exact fun hu => SA.G''_pres gA0 ⟨g'', hg'', gB0, htm⟩ u hu
        · intro hgu
          obtain ⟨gA_inv, gB_inv, htm_inv⟩ : ∃ (gA' : Perm A) (gB' : Perm B), ∀ (u' : A) (w' : B), (g''⁻¹ : Perm V) (u' ⊗ₜ[K_q] w') = gA' u' ⊗ₜ[K_q] gB' w' := by
            obtain ⟨_, _, gA', gB', _, _, _, _, _, h⟩ := hG''_split g''⁻¹ (G''.inv_mem hg''); exact ⟨gA', gB', h⟩
          have hinv_SA : gA_inv (gA0 u) ∈ SA.SA := SA.G''_pres gA_inv ⟨g''⁻¹, G''.inv_mem hg'', gB_inv, htm_inv⟩ _ hgu
          have hw0_nz : (Pi.single ⟨0, by omega⟩ 1 : B) ≠ 0 := fun h => by
            have h0 : (Pi.single ⟨0, by omega⟩ 1 : B) ⟨0, by omega⟩ = 0 := congrFun h ⟨0, by omega⟩; simp at h0
          have hu0_nz : (Pi.single ⟨0, by omega⟩ 1 : A) ≠ 0 := fun h => by
            have h0 : (Pi.single ⟨0, by omega⟩ 1 : A) ⟨0, by omega⟩ = 0 := congrFun h ⟨0, by omega⟩; simp at h0
          have htm1 : gA_inv (gA0 u) ⊗ₜ[K_q] gB_inv (gB0 (Pi.single ⟨0, by omega⟩ 1)) = u ⊗ₜ[K_q] (Pi.single ⟨0, by omega⟩ 1) := by
            rw [← htm_inv, ← htm, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          have hnz_u : u ≠ 0 := fun h0 => by
            subst h0; rw [TensorProduct.zero_tmul] at htm1
            have hgB_nz : gB_inv (gB0 (Pi.single ⟨0, by omega⟩ 1)) ≠ 0 := fun hb0 => by
              have h1 := htm_inv (gA0 (Pi.single ⟨0, by omega⟩ 1)) (gB0 (Pi.single ⟨0, by omega⟩ 1))
              rw [← htm, Equiv.Perm.inv_def, Equiv.symm_apply_apply, hb0, TensorProduct.tmul_zero] at h1
              exact c2_tmul_ne_zero hu0_nz hw0_nz h1
            exact c2_tmul_ne_zero (fun h => SA.zero_nmem (h ▸ hinv_SA)) hgB_nz htm1
          obtain ⟨c, hc, hcu, _⟩ := (c2_tmul_eq_tmul_iff hnz_u hw0_nz).1 htm1.symm
          have hu_eq : u = algebraMap K_q K_Q c⁻¹ • gA_inv (gA0 u) := by
            rw [hcu, IsScalarTower.algebraMap_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
          exact hu_eq ▸ SA.smul_closed _ ((map_ne_zero _).2 (inv_ne_zero hc)) _ hinv_SA
      have hgB0_WB : ∀ w : B, w ∈ pg.WB ↔ gB0 w ∈ pg.WB := fun w => by
        obtain ⟨v0, hv0⟩ := SA.nonempty
        have hgv0_SA : gA0 v0 ∈ SA.SA := (hgA0_SA v0).1 hv0
        have hiff_adj : ∀ (v : A) (hv : v ∈ SA.SA) (w' : B),
            w' ∈ pg.WB ↔ c2Adj Γ src0G (τG.symm (v ⊗ₜ[K_q] w')) = true := fun v hv w' => by
          rw [pg.adj_iff, hτG_src0, sub_zero, τG.apply_symm_apply]
          constructor
          · exact fun hw' => ⟨v, hv, w', hw', rfl⟩
          · rintro ⟨v', hv', w'', hw'', heq⟩
            obtain ⟨c, hc, _, hweq⟩ := (c2_tmul_eq_tmul_iff (fun h => SA.zero_nmem (h ▸ hv')) (fun h => pg.wb_zero_nmem (h ▸ hw''))).1 heq.symm
            exact hweq ▸ pg.wb_smul_closed c⁻¹ (inv_ne_zero hc) w'' hw''
        have hstep := hΓ_adj_inv g.1 g.2 src0G (τG.symm (v0 ⊗ₜ[K_q] w))
        have hdiff : τG (Fin.cast hΓN.symm (g.1 (Fin.cast hΓN (τG.symm (v0 ⊗ₜ[K_q] w))))) -
            τG (Fin.cast hΓN.symm (g.1 (Fin.cast hΓN src0G))) = gA0 v0 ⊗ₜ[K_q] gB0 w := by
          have hcast' : ∀ y : Fin f.natDegree, τG (Fin.cast hΓN.symm y) = τ y := fun y => by
            rw [← hτG_cast, show Fin.cast hΓN (Fin.cast hΓN.symm y) = y from Fin.ext rfl]
          have hz : τ (Fin.cast hΓN (τG.symm (v0 ⊗ₜ[K_q] w))) = v0 ⊗ₜ[K_q] w := by
            rw [hτG_cast, τG.apply_symm_apply]
          have hs0 : τ (Fin.cast hΓN src0G) = 0 := by
            rw [show Fin.cast hΓN src0G = src0 from Fin.ext rfl, hτ0]
          have hg0 : (g'' : Perm V) 0 = 0 := add_left_cancel (a := (g'' : Perm V) 0) (by
            have := hG''_add g'' hg'' 0 0; rw [add_zero] at this; rw [add_zero]; exact this.symm)
          rw [hcast', hcast', hgx (Fin.cast hΓN (τG.symm (v0 ⊗ₜ[K_q] w))), hgx (Fin.cast hΓN src0G), hz, hs0, hg0, zero_add, add_sub_cancel_right, htm]
        rw [hiff_adj v0 hv0 w, ← hstep, pg.adj_iff, hdiff]
        constructor
        · rintro ⟨v', hv', w'', hw'', heq⟩
          obtain ⟨c, hc, _, hweq⟩ := (c2_tmul_eq_tmul_iff (fun h => SA.zero_nmem (h ▸ hv')) (fun h => pg.wb_zero_nmem (h ▸ hw''))).1 heq.symm
          exact hweq ▸ pg.wb_smul_closed c⁻¹ (inv_ne_zero hc) w'' hw''
        · exact fun hgw => ⟨gA0 v0, hgv0_SA, gB0 w, hgw, rfl⟩
      refine ⟨σ, σB, eA_b.toEquiv.permCongr gA0, eB_b.toEquiv.permCongr gB0, hσc,
        fun u₁ u₂ => by simp [Equiv.permCongr_apply, map_add, haA],
        fun c u => by simp [Equiv.permCongr_apply, map_smul, hsA],
        fun w₁ w₂ => by simp [Equiv.permCongr_apply, map_add, haB],
        fun c w => by simp [Equiv.permCongr_apply, map_smul, hsB],
        fun u => by
          simp only [SA_new, Set.mem_image, Equiv.permCongr_apply, LinearEquiv.coe_toEquiv,
            LinearEquiv.coe_toEquiv_symm]
          constructor
          · rintro ⟨u0, hu0, rfl⟩; exact ⟨gA0 u0, (hgA0_SA u0).1 hu0, by simp⟩
          · rintro ⟨u0, hu0, heq⟩
            have h1 : gA0 (eA_b.symm u) = u0 := eA_b.injective heq.symm
            exact ⟨eA_b.symm u, (hgA0_SA _).2 (h1.symm ▸ hu0), eA_b.apply_symm_apply u⟩,
        fun w => by
          simp only [WB_new, Set.mem_image, Equiv.permCongr_apply, LinearEquiv.coe_toEquiv,
            LinearEquiv.coe_toEquiv_symm]
          constructor
          · rintro ⟨w0, hw0, rfl⟩; exact ⟨gB0 w0, (hgB0_WB w0).1 hw0, by simp⟩
          · rintro ⟨w0, hw0, heq⟩
            have h1 : gB0 (eB_b.symm w) = w0 := eB_b.injective heq.symm
            exact ⟨eB_b.symm w, (hgB0_WB _).2 (h1.symm ▸ hw0), eB_b.apply_symm_apply w⟩,
        fun u w => by
          rw [hlin_eq, hΦ_symm, htm, hΦ_tmul]
          simp [Equiv.permCongr_apply]⟩
    have hX_trans_new : ∀ u ∈ SA_new, ∀ v ∈ SA_new, ∃ x ∈ X_new, x u = v := by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      obtain ⟨x, hx, hxu⟩ := SA.X_trans u hu v hv
      exact ⟨eA_b.toEquiv.permCongr x, ⟨x, hx, rfl⟩, by simp [Equiv.permCongr_apply, hxu]⟩
    have hX_in_new : ∀ x ∈ X_new, ∃ g : GalLab f ℓ, g.1 src0 = src0 ∧
        ∀ (u : A) (w : B), ι_new (vecIdx (g.1 (idxVec (ι_new.symm (u ⊗ₜ[K_q] w))))) = x u ⊗ₜ[K_q] w := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨g'', hg'', htm⟩ := hXt_in x hx
      have hg0 : (g'' : Perm V) 0 = 0 := add_left_cancel (a := (g'' : Perm V) 0) (by
        have := hG''_add g'' hg'' 0 0; rw [add_zero] at this; rw [add_zero]; exact this.symm)
      refine ⟨⟨τ.symm.permCongr g'', hG_lift g'' hg''⟩,
        τ.injective (by simp [Equiv.permCongr_apply, hτ0, hg0]), fun u w => ?_⟩
      rw [hι_vec]
      have hidx_v : idxVec (ι_new.symm (u ⊗ₜ[K_q] w)) = τ.symm (Φ_ten.symm (u ⊗ₜ[K_q] w)) := by
        simp [hidx_eq, hτ0, ι_new]
      rw [hidx_v]
      simp [Equiv.permCongr_apply, hτ0, hΦ_symm, hΦ_tmul, htm, MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe]
    have hX_type_new :
        (X_new = SLV K_Q A ∧ SA_new = {u : A | u ≠ 0}) ∨
        (∃ B₀ : LinearMap.BilinForm K_Q A, B₀.IsAlt ∧ B₀.Nondegenerate ∧ 26 ≤ a₀ ∧ 12 * b ≤ a₀ ∧
          X_new = Sp K_Q A B₀ ∧ SA_new = {u : A | u ≠ 0} ∧
          ∀ g : GalLab f ℓ, ∀ (gA : Perm A) (gB : Perm B),
            (∀ u w, ι_new (c2LinPartHom hvi hiv hAGL g (ι_new.symm (u ⊗ₜ[K_q] w))) = gA u ⊗ₜ[K_q] gB w) →
            gA ∈ GammaSp K_Q A B₀) ∨
        (∃ (d0 : ℕ) (σ₀ : K_Q ≃+* K_Q) (H₀ : A → A → K_Q),
          dQ = 2 * d0 ∧ 1 ≤ d0 ∧ 26 ≤ a₀ ∧ 12 * b ≤ a₀ ∧
          σ₀.symm = σ₀ ∧ σ₀ ≠ RingEquiv.refl _ ∧ (∀ z : K_Q, σ₀ z = z ^ (p ^ d0)) ∧
          IsHermitianForm σ₀ H₀ ∧ X_new = SUV K_Q A H₀ ∧ SA_new = {u : A | u ≠ 0 ∧ H₀ u u = 0} ∧
          ∀ g : GalLab f ℓ, ∀ (gA : Perm A) (gB : Perm B),
            (∀ u w, ι_new (c2LinPartHom hvi hiv hAGL g (ι_new.symm (u ⊗ₜ[K_q] w))) = gA u ⊗ₜ[K_q] gB w) →
            gA ∈ GammaUV K_Q A H₀) ∨
        (∃ Q₀ : QuadraticForm K_Q A, (QuadraticMap.polarBilin Q₀).Nondegenerate ∧ 26 ≤ a₀ ∧ 12 * b ≤ a₀ ∧
          X_new = OmegaV K_Q A Q₀ ∧ SA_new = {u : A | u ≠ 0 ∧ Q₀ u = 0} ∧
          ∀ g : GalLab f ℓ, ∀ (gA : Perm A) (gB : Perm B),
            (∀ u w, ι_new (c2LinPartHom hvi hiv hAGL g (ι_new.symm (u ⊗ₜ[K_q] w))) = gA u ⊗ₜ[K_q] gB w) →
            gA ∈ GammaOV K_Q A Q₀) := by
      have hpull_gA : ∀ (g : GalLab f ℓ) (gA : Perm A) (gB : Perm B),
          (∀ u w, ι_new (c2LinPartHom hvi hiv hAGL g (ι_new.symm (u ⊗ₜ[K_q] w))) = gA u ⊗ₜ[K_q] gB w) →
          eA_b.symm.toEquiv.permCongr gA ∈ G''_A := by
        intro g gA gB htm
        obtain ⟨g'', hg'', hgx⟩ := hG_lin g.1 g.2
        refine ⟨g'', hg'', eB_b.symm.toEquiv.permCongr gB, fun u w => ?_⟩
        have hlin : ι_new (c2LinPartHom hvi hiv hAGL g (ι_new.symm (eA_b u ⊗ₜ[K_q] eB_b w))) = Φ_ten (g'' (u ⊗ₜ[K_q] w)) := by
          rw [c2LinPartHom_apply]
          have h1b : Φ_ten.symm (eA_b u ⊗ₜ[K_q] eB_b w) = u ⊗ₜ[K_q] w := by
            rw [LinearEquiv.symm_apply_eq, hΦ_tmul]
          have h1 : idxVec (ι_new.symm (eA_b u ⊗ₜ[K_q] eB_b w)) = τ.symm (u ⊗ₜ[K_q] w) := by
            rw [hidx_gen, h1b]
          have h2 : idxVec 0 = src0 := by rw [← hsrc0_zero, hvi]
          rw [h1, h2]
          have hA : τ (g.1 (τ.symm (u ⊗ₜ[K_q] w))) = g'' (u ⊗ₜ[K_q] w) + τ (g.1 src0) := by
            rw [hgx (τ.symm (u ⊗ₜ[K_q] w)), Equiv.apply_symm_apply]
          have hsub : vecIdx (g.1 (τ.symm (u ⊗ₜ[K_q] w))) - vecIdx (g.1 src0) = eV (g'' (u ⊗ₜ[K_q] w)) := by
            rw [hvec_eq, hvec_eq, hτ0, sub_zero, sub_zero, hA, ← map_sub, add_sub_cancel_right]
          change Φ_ten (eV.symm _) = _; rw [hsub, LinearEquiv.symm_apply_apply]
        have h2 := htm (eA_b u) (eB_b w)
        rw [hlin] at h2
        have h3 := congrArg Φ_ten.symm h2
        rw [LinearEquiv.symm_apply_apply, hΦ_symm] at h3
        rw [h3]; simp [Equiv.permCongr_apply]
      have hSA_nz_img : eA_b '' {u : A | u ≠ 0} = {u : A | u ≠ 0} := by
        ext u; simp only [Set.mem_image, Set.mem_setOf_eq]
        exact ⟨fun ⟨v, hv, hvu⟩ h0 => hv (eA_b.injective (hvu.trans (h0.trans (map_zero eA_b).symm))),
          fun hu => ⟨eA_b.symm u, fun h0 => hu (by rw [← eA_b.apply_symm_apply u, h0, map_zero]), eA_b.apply_symm_apply u⟩⟩
      rcases hX_case with ⟨hSL, hSA_eq⟩ | ⟨B₀, hBalt, hBnd, ha26, h12b, hSp, hSA_eq, hGSp⟩ |
        ⟨d0, σ₀, H₀, hdQ2, hd0, ha26, h12b, hσ_inv, hσ_ne, hσ_pow, hH₀, hSU, hSA_eq, hGSU⟩ |
        ⟨Q₀, hQnd, ha26, h12b, hOrth, hSA_eq, hGO⟩
      · exact Or.inl ⟨by show X.map (permCongrHom eA_b.toEquiv).toMonoidHom = _; rw [hSL]; exact c2_transport_SLV eA_b, by show eA_b '' SA.SA = _; rw [hSA_eq]; exact hSA_nz_img⟩
      · obtain ⟨hAlt', hNd', hSp', hGSp'⟩ := c2_transport_Sp eA_b B₀ hBalt hBnd
        refine Or.inr (Or.inl ⟨_, hAlt', hNd', ha26, h12b, by show X.map (permCongrHom eA_b.toEquiv).toMonoidHom = _; rw [hSp]; exact hSp',
          by show eA_b '' SA.SA = _; rw [hSA_eq]; exact hSA_nz_img, fun g gA gB htm => ?_⟩)
        have h1 := hGSp' _ (hGSp _ (hpull_gA g gA gB htm))
        have h2 : eA_b.toEquiv.permCongr (eA_b.symm.toEquiv.permCongr gA) = gA := by ext v; simp [Equiv.permCongr_apply]
        rwa [h2] at h1
      · obtain ⟨hH', hSU', hGSU'⟩ := c2_transport_SUV eA_b H₀ hH₀
        refine Or.inr (Or.inr (Or.inl ⟨d0, σ₀, _, hdQ2, hd0, ha26, h12b, hσ_inv, hσ_ne, hσ_pow, hH',
          by show X.map (permCongrHom eA_b.toEquiv).toMonoidHom = _; rw [hSU]; exact hSU', ?_, fun g gA gB htm => ?_⟩))
        · ext u; simp only [SA_new, hSA_eq, Set.mem_image, Set.mem_setOf_eq]
          exact ⟨fun ⟨v, ⟨hv, hHv⟩, hvu⟩ => ⟨fun h0 => hv (eA_b.injective (hvu.trans (h0.trans (map_zero eA_b).symm))),
              by rw [← hvu, LinearEquiv.symm_apply_apply]; exact hHv⟩,
            fun ⟨hu, hHu⟩ => ⟨eA_b.symm u, ⟨fun h0 => hu (by rw [← eA_b.apply_symm_apply u, h0, map_zero]), hHu⟩,
              eA_b.apply_symm_apply u⟩⟩
        · have h1 := hGSU' _ (hGSU _ (hpull_gA g gA gB htm))
          have h2 : eA_b.toEquiv.permCongr (eA_b.symm.toEquiv.permCongr gA) = gA := by ext v; simp [Equiv.permCongr_apply]
          rwa [h2] at h1
      · obtain ⟨hQnd', hO', hGO'⟩ := c2_transport_OmegaV eA_b Q₀ hQnd
        refine Or.inr (Or.inr (Or.inr ⟨_, hQnd', ha26, h12b, by show X.map (permCongrHom eA_b.toEquiv).toMonoidHom = _; rw [hOrth]; exact hO', ?_, fun g gA gB htm => ?_⟩))
        · ext u; simp only [SA_new, hSA_eq, Set.mem_image, Set.mem_setOf_eq]
          exact ⟨fun ⟨v, ⟨hv, hQv⟩, hvu⟩ => ⟨fun h0 => hv (eA_b.injective (hvu.trans (h0.trans (map_zero eA_b).symm))),
              by change Q₀ (eA_b.symm u) = 0; rw [← hvu, LinearEquiv.symm_apply_apply]; exact hQv⟩,
            fun ⟨hu, hQu⟩ => ⟨eA_b.symm u, ⟨fun h0 => hu (by rw [← eA_b.apply_symm_apply u, h0, map_zero]), hQu⟩,
              eA_b.apply_symm_apply u⟩⟩
        · have h1 := hGO' _ (hGO _ (hpull_gA g gA gB htm))
          have h2 : eA_b.toEquiv.permCongr (eA_b.symm.toEquiv.permCongr gA) = gA := by ext v; simp [Equiv.permCongr_apply]
          rwa [h2] at h1
    -- Finally call `c2_tryGam_complete` on `gam` and wrap with `firstSomeM_isSome`!
    have htryGam_ok : ((c2StageTryGam f a p e hp2 hn src0 orb2 orb3 n0 r0 a0 vecIdx idxVec dQ hdQCond.1 a₀ b hb2' fqData coordsA rawTensor transGens f₀ (dQ / f₀) hk_cond gam).run O).isSome = true := c2_tryGam_complete hO hg hp2 hn (show dQ = (dQ / f₀) * f₀ from hk_cond.1)
      he_eq hf0 (show 1 ≤ dQ / f₀ from hk_cond.2.2.2.2) hb (show b ≤ (dQ / f₀) * a₀ from hk_cond.2.2.1)
      ha0_14 h6b hG_big fqData eF he0 he1 heAdd heSmul heMul heInv alg hSub hfqLen
      hvi hiv hsrc0_zero hAGL hV_in' ι_new hι_mat hn0_nd hr0_nd ha0_nd
      hSA_new_nz hSA_new_smul hWB_new_nz hWB_new_smul hWB_new_w0
      hn0_spec ha0_spec hr0_spec hcoordsA_new hG_split_new X_new hX_trans_new hX_in_new hX_type_new transGens
    cases hrg : (c2StageTryGam f a p e hp2 hn src0 orb2 orb3 n0 r0 a0 vecIdx idxVec dQ hdQCond.1 a₀ b hb2' fqData coordsA rawTensor transGens f₀ (dQ / f₀) hk_cond gam).run O with
    | none => rw [hrg] at htryGam_ok; simp at htryGam_ok
    | some M0 =>
      obtain ⟨M, hM⟩ := firstSomeM_isSome hgam_mem hrg
      exact congrArg Option.isSome hM

end

end GaloisGroups.E2E.Primitive.PhaseC_HA
