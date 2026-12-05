import Mathlib
import GaloisGroups.E2E.Core.LandauProg
import GaloisGroups.E2E.Core.Primitivity
import GaloisGroups.E2E.Primitive.ClassicalCert
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Prog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundLift
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundBlocks
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundHelpers
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompSetA
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompSetAOrth
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompRescale
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompPolarBase
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompPolar
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompPolarOrth
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompPolarSU
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompPolarCheck
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompPrim
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompBlocks

/-!
# Stage 3 Completeness Assembly Helper (`c2_tryGam_complete`)

Given aligned tensor coordinates (`ι`, `toTensor`, `coordsA`, `eF`, `X`, `SA`) with `n = f.natDegree`,
proves that the inner `tryGam` pipeline of `f3ClBGe2RecogP` succeeds across all four classical types
(`SL`, `Sp`, `SU`, `Ω`) and returns `some M`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Polynomial LinearAlgebra.Projectivization Pointwise
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

/-- Faithfulness of `PGammaL(A)` on projective points of `SA` (`SL`/`Sp`/`SU`/`Ω`): if `gA ∈ ΓL(A)`
preserves every `K_Q`-line in `SA`, then `projHom K_Q A gA = 1`. -/
lemma c2_projHom_eq_one_of_fixes_SA {p dQ a₀ : ℕ} [hp : Fact p.Prime] (ha0 : 2 ≤ a₀)
    {SA : Set (Fin a₀ → GaloisField p dQ)}
    (hSA_nz : (0 : Fin a₀ → GaloisField p dQ) ∉ SA)
    (hSA_smul : ∀ c : GaloisField p dQ, c ≠ 0 → ∀ u ∈ SA, c • u ∈ SA)
    (hSA_span : Submodule.span (GaloisField p dQ) SA = ⊤)
    (hSA_conn : ∀ u ∈ SA, ∀ v ∈ SA, ∃ w ∈ SA, (∀ c : GaloisField p dQ, w ≠ c • u) ∧
      (∀ c : GaloisField p dQ, w ≠ c • v) ∧ u + w ∈ SA ∧ v + w ∈ SA)
    {gA : Perm (Fin a₀ → GaloisField p dQ)} (hgA : gA ∈ GammaL (GaloisField p dQ) (Fin a₀ → GaloisField p dQ))
    (hfix : ∀ u ∈ SA, ∃ c : GaloisField p dQ, gA u = c • u) :
    @projHom (GaloisField p dQ) (Fin a₀ → GaloisField p dQ) _ _ _ (by
      haveI : Nonempty (Fin a₀) := ⟨⟨0, by omega⟩⟩
      infer_instance) ⟨gA, hgA⟩ = 1 := by
  classical
  haveI : Nonempty (Fin a₀) := ⟨⟨0, by omega⟩⟩
  let K := GaloisField p dQ; let A := Fin a₀ → K
  obtain ⟨σ, hadd, hsmul⟩ := hgA
  have huniq_c : ∀ u ∈ SA, ∀ c₁ c₂ : K, c₁ • u = c₂ • u → c₁ = c₂ := fun u hu c₁ c₂ h =>
    sub_eq_zero.1 ((smul_eq_zero.1 (by rw [sub_smul, h, sub_self])).resolve_right fun h0 => hSA_nz (h0 ▸ hu))
  have hsame : ∀ u ∈ SA, ∀ v ∈ SA, ∀ c_u c_v : K, gA u = c_u • u → gA v = c_v • v → c_u = c_v := by
    intro u hu v hv cu cv hgu hgv
    obtain ⟨w, hw, hwu, hwv, huw, hvw⟩ := hSA_conn u hu v hv
    obtain ⟨cw, hgw⟩ := hfix w hw
    have hpair : ∀ x ∈ SA, ∀ cx : K, (∀ c : K, w ≠ c • x) → x + w ∈ SA → gA x = cx • x → cx = cw := fun x hx cx hwx hxw hgx => by
      obtain ⟨c, hc⟩ := hfix (x + w) hxw
      have h0 : (cx - c) • x + (cw - c) • w = 0 := by
        have h1 : gA (x + w) = cx • x + cw • w := by rw [hadd, hgx, hgw]
        have h2 : cx • x + cw • w = c • x + c • w := h1.symm.trans (hc.trans (smul_add c x w))
        rw [sub_smul, sub_smul]; linear_combination h2
      have hcw_eq : cw - c = 0 := by
        by_contra hne
        refine hwx (-((cw - c)⁻¹ * (cx - c))) ?_
        have h1 := congrArg ((cw - c)⁻¹ • ·) (eq_neg_of_add_eq_zero_right h0)
        simpa [smul_smul, inv_mul_cancel₀ hne, neg_mul] using h1
      have hcx_eq : cx - c = 0 := by
        rw [hcw_eq, zero_smul, add_zero] at h0
        exact (smul_eq_zero.1 h0).resolve_right fun h0' => hSA_nz (h0' ▸ hx)
      exact (sub_eq_zero.1 hcx_eq).trans (sub_eq_zero.1 hcw_eq).symm
    exact (hpair u hu cu hwu huw hgu).trans (hpair v hv cv hwv hvw hgv).symm
  have hne_SA : SA.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : (⊤ : Submodule K A) = ⊥ := by rw [← hSA_span, hemp, Submodule.span_empty]
    have hne : (Pi.single ⟨0, by omega⟩ (1 : K) : A) ≠ 0 := fun h => by
      have h1 := congrFun h ⟨0, by omega⟩
      simp only [Pi.single_eq_same, Pi.zero_apply] at h1
      exact one_ne_zero h1
    exact hne ((Submodule.mem_bot K).1 (h0 ▸ trivial))
  obtain ⟨u0, hu0⟩ := hne_SA
  obtain ⟨c0, hc0⟩ := hfix u0 hu0
  have hconst : ∀ u ∈ SA, gA u = c0 • u := fun u hu => by
    obtain ⟨cu, hcu⟩ := hfix u hu; rw [hsame u hu u0 hu0 cu c0 hcu hc0] at hcu; exact hcu
  have hc0_nz : c0 ≠ 0 := fun h0 => by
    have hg0 : gA 0 = 0 := add_left_cancel (a := gA 0) (by have := hadd 0 0; rw [add_zero] at this; rw [add_zero]; exact this.symm)
    rw [h0, zero_smul] at hc0; exact hSA_nz ((gA.injective (hc0.trans hg0.symm)) ▸ hu0)
  have hσ_id : ∀ r : K, σ r = r := fun r => by
    by_cases hr : r = 0
    · rw [hr, map_zero]
    · have h1 := hconst (r • u0) (hSA_smul r hr u0 hu0)
      rw [hsmul, hc0, smul_smul, smul_smul] at h1
      exact mul_right_cancel₀ hc0_nz (huniq_c u0 hu0 (σ r * c0) (c0 * r) h1 |>.trans (mul_comm c0 r))
  have hall : ∀ v : A, gA v = c0 • v := fun v => by
    have hv : v ∈ Submodule.span K SA := hSA_span ▸ trivial
    refine Submodule.span_induction (fun x hx => hconst x hx) ?_ (fun x y _ _ ihx ihy => by rw [hadd, ihx, ihy, smul_add])
      (fun r x _ ihx => by rw [hsmul, hσ_id, ihx, smul_comm]) hv
    rw [smul_zero]
    exact add_left_cancel (a := gA 0) (by have := hadd 0 0; rw [add_zero] at this; rw [add_zero]; exact this.symm)
  ext P; induction P using Projectivization.ind with
  | h v hv =>
    change Projectivization.mk K (gA v) _ = Projectivization.mk K v hv
    have hgv : gA v ≠ 0 := by rw [hall v]; exact smul_ne_zero hc0_nz hv
    exact (Projectivization.mk_eq_mk_iff K (gA v) v hgv hv).2 ⟨Units.mk0 c0 hc0_nz, (hall v).symm⟩

set_option maxHeartbeats 1000000 in
/-- Complete Stage 3 pipeline: given aligned tensor coordinates `ι`, `toTensor`, `coordsA`, `eF`,
and classical group `X` (`SL`, `Sp`, `SU`, or `Ω`), proves that all Stage 3 checks pass and
`tryGam` returns `some M`. -/
lemma c2_tryGam_complete {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {p e f₀ k dQ a₀ b : ℕ} [hp : Fact p.Prime]
    (hp2 : 2 ≤ p) (hn : f.natDegree = p ^ e) (hdQ_eq : dQ = k * f₀) (he_eq : e = dQ * a₀ * b)
    (hf0 : 1 ≤ f₀) (hk1 : 1 ≤ k) (hb : 2 ≤ b) (hbka : b ≤ k * a₀)
    (ha0_14 : 14 ≤ a₀) (h6b : 6 * b ≤ a₀)
    (hG_big : f.natDegree ^ 8 < Nat.card (GalLab f ℓ))
    (F : C2FQFieldData p dQ) (eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ)
    (he0 : eF (fun _ => 0) = 0) (he1 : eF F.oneVec = 1)
    (heAdd : ∀ x y, eF (fun k => x k + y k) = eF x + eF y)
    (heSmul : ∀ (c : ZMod p) x, eF (fun k => c * x k) = algebraMap (ZMod p) (GaloisField p dQ) c * eF x)
    (heMul : ∀ x y, eF (c2FQMul F x y) = eF x * eF y)
    (heInv : ∀ x, eF x ≠ 0 → eF (c2FQInv F x) = (eF x)⁻¹)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    (hSub : letI := alg; ∀ v : Fin dQ → ZMod p,
      (c2CoordsInBasisZMod p dQ (c2FQSubBasis p dQ f₀ F) v).isSome = true ↔
        eF v ∈ Set.range (algebraMap (GaloisField p f₀) (GaloisField p dQ)))
    (hfqLen : (c2FQSubBasis p dQ f₀ F).length = f₀)
    {vecIdx : Fin f.natDegree → Fin e → ZMod p}
    {idxVec : (Fin e → ZMod p) → Fin f.natDegree}
    (hvi : ∀ x, idxVec (vecIdx x) = x) (hiv : ∀ v, vecIdx (idxVec v) = v)
    (hsrc0_zero : vecIdx ⟨0, by rw [hn]; exact Nat.pow_pos (by omega)⟩ = 0)
    (hAGL : ∀ g ∈ GalLab f ℓ, ∀ u v : Fin e → ZMod p,
      vecIdx (g (idxVec (u + v))) =
        vecIdx (g (idxVec u)) + vecIdx (g (idxVec v)) - vecIdx (g (idxVec 0)))
    (hV_in : ∀ v : Fin e → ZMod p,
      { toFun := fun x => idxVec (vecIdx x + v), invFun := fun x => idxVec (vecIdx x - v),
        left_inv := fun x => by simp [hiv, hvi], right_inv := fun x => by simp [hiv, hvi] } ∈ GalLab f ℓ)
    (ι : letI := alg; (Fin e → ZMod p) ≃+
      TensorProduct (GaloisField p f₀) (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀))
    {toTensor : Fin f.natDegree → Fin a₀ → Fin b → Fin dQ → ZMod p}
    (hι_mat : letI := alg; ∀ (v : Fin e → ZMod p) (i : Fin a₀) (m : Fin b),
      (c2MatTensorEquiv a₀ b).symm (ι v) i m = eF (toTensor (idxVec v) i m))
    {coordsA : Fin f.natDegree → Fin a₀ → Fin dQ → ZMod p}
    {n0 r0 a0 : List (Fin f.natDegree)}
    (hn0_nd : n0.Nodup) (hr0_nd : r0.Nodup) (ha0_nd : a0.Nodup)
    {SA : Set (Fin a₀ → GaloisField p dQ)}
    (hSA_nz : (0 : Fin a₀ → GaloisField p dQ) ∉ SA)
    (hSA_smul : ∀ c : GaloisField p dQ, c ≠ 0 → ∀ u ∈ SA, c • u ∈ SA)
    {WB : Set (Fin b → GaloisField p f₀)}
    (hWB_nz : (0 : Fin b → GaloisField p f₀) ∉ WB)
    (hWB_smul : ∀ c : GaloisField p f₀, c ≠ 0 → ∀ w ∈ WB, c • w ∈ WB)
    (hWB_w0 : (Pi.single ⟨0, by omega⟩ 1 : Fin b → GaloisField p f₀) ∈ WB)
    (hn0_spec : letI := alg; ∀ d : Fin f.natDegree, d ∈ n0 ↔
      ∃ (u : Fin a₀ → GaloisField p dQ) (w : Fin b → GaloisField p f₀),
        u ∈ SA ∧ w ∈ WB ∧ ι (vecIdx d) = u ⊗ₜ[GaloisField p f₀] w)
    (ha0_spec : letI := alg; ∀ x : Fin f.natDegree, x ∈ a0 ↔
      ∃ u : Fin a₀ → GaloisField p dQ,
        ι (vecIdx x) = u ⊗ₜ[GaloisField p f₀] (Pi.single ⟨0, by omega⟩ 1 : Fin b → GaloisField p f₀))
    (hr0_spec : letI := alg; ∀ x : Fin f.natDegree, x ∈ r0 ↔
      ∃ u ∈ SA, ι (vecIdx x) = u ⊗ₜ[GaloisField p f₀] (Pi.single ⟨0, by omega⟩ 1 : Fin b → GaloisField p f₀))
    (hcoordsA : letI := alg; ∀ x ∈ a0,
      ι (vecIdx x) = (fun i => eF (coordsA x i)) ⊗ₜ[GaloisField p f₀]
        (Pi.single ⟨0, by omega⟩ 1 : Fin b → GaloisField p f₀))
    (hG_split : letI := alg; ∀ g : GalLab f ℓ,
      ∃ (σ : GaloisField p dQ ≃+* GaloisField p dQ)
        (σB : GaloisField p f₀ ≃+* GaloisField p f₀)
        (gA : Perm (Fin a₀ → GaloisField p dQ)) (gB : Perm (Fin b → GaloisField p f₀)),
        (∀ c, algebraMap (GaloisField p f₀) (GaloisField p dQ) (σB c) =
          σ (algebraMap (GaloisField p f₀) (GaloisField p dQ) c)) ∧
        (∀ u₁ u₂, gA (u₁ + u₂) = gA u₁ + gA u₂) ∧
        (∀ (c : GaloisField p dQ) u, gA (c • u) = σ c • gA u) ∧
        (∀ w₁ w₂, gB (w₁ + w₂) = gB w₁ + gB w₂) ∧
        (∀ (c : GaloisField p f₀) w, gB (c • w) = σB c • gB w) ∧
        (∀ u, u ∈ SA ↔ gA u ∈ SA) ∧
        (∀ w, w ∈ WB ↔ gB w ∈ WB) ∧
        ∀ u w, ι (c2LinPartHom hvi hiv hAGL g (ι.symm (u ⊗ₜ[GaloisField p f₀] w))) =
          gA u ⊗ₜ[GaloisField p f₀] gB w)
    (X : Subgroup (Perm (Fin a₀ → GaloisField p dQ)))
    (hX_trans : ∀ u ∈ SA, ∀ v ∈ SA, ∃ x ∈ X, x u = v)
    (hX_in : letI := alg; ∀ x ∈ X, ∃ g : GalLab f ℓ,
      g.1 ⟨0, by rw [hn]; exact Nat.pow_pos (by omega)⟩ = ⟨0, by rw [hn]; exact Nat.pow_pos (by omega)⟩ ∧
      ∀ (u : Fin a₀ → GaloisField p dQ) (w : Fin b → GaloisField p f₀),
        ι (vecIdx (g.1 (idxVec (ι.symm (u ⊗ₜ[GaloisField p f₀] w))))) = x u ⊗ₜ[GaloisField p f₀] w)
    (hX_type :
      letI := alg
      let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
      let A := Fin a₀ → K_Q; let B := Fin b → K_q
      (X = SLV K_Q A ∧ SA = {u : A | u ≠ 0}) ∨
      (∃ B₀ : LinearMap.BilinForm K_Q A, B₀.IsAlt ∧ B₀.Nondegenerate ∧ 26 ≤ a₀ ∧ 12 * b ≤ a₀ ∧
        X = Sp K_Q A B₀ ∧ SA = {u : A | u ≠ 0} ∧
        ∀ g : GalLab f ℓ, ∀ (gA : Perm A) (gB : Perm B),
          (∀ u w, ι (c2LinPartHom hvi hiv hAGL g (ι.symm (u ⊗ₜ[K_q] w))) = gA u ⊗ₜ[K_q] gB w) →
          gA ∈ GammaSp K_Q A B₀) ∨
      (∃ (d0 : ℕ) (σ₀ : K_Q ≃+* K_Q) (H₀ : A → A → K_Q),
        dQ = 2 * d0 ∧ 1 ≤ d0 ∧ 26 ≤ a₀ ∧ 12 * b ≤ a₀ ∧
        σ₀.symm = σ₀ ∧ σ₀ ≠ RingEquiv.refl _ ∧ (∀ z : K_Q, σ₀ z = z ^ (p ^ d0)) ∧
        IsHermitianForm σ₀ H₀ ∧ X = SUV K_Q A H₀ ∧ SA = {u : A | u ≠ 0 ∧ H₀ u u = 0} ∧
        ∀ g : GalLab f ℓ, ∀ (gA : Perm A) (gB : Perm B),
          (∀ u w, ι (c2LinPartHom hvi hiv hAGL g (ι.symm (u ⊗ₜ[K_q] w))) = gA u ⊗ₜ[K_q] gB w) →
          gA ∈ GammaUV K_Q A H₀) ∨
      (∃ Q₀ : QuadraticForm K_Q A, (QuadraticMap.polarBilin Q₀).Nondegenerate ∧ 26 ≤ a₀ ∧ 12 * b ≤ a₀ ∧
        X = OmegaV K_Q A Q₀ ∧ SA = {u : A | u ≠ 0 ∧ Q₀ u = 0} ∧
        ∀ g : GalLab f ℓ, ∀ (gA : Perm A) (gB : Perm B),
          (∀ u w, ι (c2LinPartHom hvi hiv hAGL g (ι.symm (u ⊗ₜ[K_q] w))) = gA u ⊗ₜ[K_q] gB w) →
          gA ∈ GammaOV K_Q A Q₀))
    (transGens : List (Perm (Fin f.natDegree))) :
    let src0 : Fin f.natDegree := ⟨0, by rw [hn]; exact Nat.pow_pos (by omega)⟩
    let orb2 := (tupleOrbBoundedP f a 2 (by decide)).run O
    let orb3 := (tupleOrbBoundedP f a 3 (by decide)).run O
    let prog : GProg (Option (F3ClBGe2Model f.natDegree)) := do
      if !(c2CheckWInN1 (f₀ := f₀) F vecIdx idxVec orb3 toTensor) then
        pure none
      else
        match c2ProjClasses F f₀ r0 coordsA with
        | none => pure none
        | some (saQ, saBig) =>
          match c2RecoverPolarForm F vecIdx idxVec r0 a0 saBig coordsA orb3 src0 with
          | none => pure none
          | some polar =>
            if (polar.xType != .sl && (a₀ < 26 || a₀ < 12 * b)) ||
                !(c2CheckPolarInN1 (f₀ := f₀) F vecIdx idxVec orb3 toTensor polar) then
              pure none
            else
              match c2BuildProjBlocksAux F f₀ vecIdx idxVec orb3 src0 n0 coordsA toTensor true saQ,
                    c2BuildProjBlocksAux F f₀ vecIdx idxVec orb3 src0 n0 coordsA toTensor false saBig with
              | some (orbQ, partsQ, _), some (orbBig, partsBig, fibArrBig) => do
                if !(c2CheckG0PrimOnProj src0 partsBig.length fibArrBig orb2 orb3) then
                  pure none
                else
                  let resA? ← lemmaBResolventsP f a 2 orbQ partsQ
                  let resBig? ← lemmaBResolventsP f a 2 orbBig partsBig
                  match resA?, resBig? with
                  | some (_, _, hA, _), some (_, _, hBig, aBig) => do
                    let lHBig ← Core.landauLabP hBig aBig (hBig.natDegree ^ 8)
                    let okC3 ← c2CheckC3SubfieldP hA hBig k
                    if okC3 && lHBig.isNone then
                      pure (some
                        { p := p, e := e, hp := hp2, hn := hn,
                          f₀ := f₀, k := k, dQ := dQ, hdQpos := by rw [hdQ_eq]; exact Nat.mul_pos hk1 hf0,
                          a₀ := a₀, b := b, hdQ := hdQ_eq, he := he_eq, hb := hb,
                          hbka := hbka, hf0 := hf0, hk1 := hk1,
                          vecIdx := vecIdx, idxVec := idxVec,
                          fqData := F, toTensor := toTensor,
                          polar := polar,
                          saQPoints := saQ, saBigPoints := saBig,
                          hRes := hBig, aRes := aBig,
                          transGens := transGens })
                    else pure none
                  | _, _ => pure none
              | _, _ => pure none
    (prog.run O).isSome = true := by
  classical
  letI := alg
  let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
  let A := Fin a₀ → K_Q; let B := Fin b → K_q
  haveI : Nonempty (Fin a₀) := ⟨⟨0, by omega⟩⟩
  haveI : Nonempty (Fin b) := ⟨⟨0, by omega⟩⟩
  haveI : Nontrivial A := Function.nontrivial
  haveI : Nontrivial B := Function.nontrivial
  have hdQ1 : 1 ≤ dQ := by rw [hdQ_eq]; exact Nat.mul_pos hk1 hf0
  have hfdQ : f₀ ≤ dQ := by rw [hdQ_eq]; exact Nat.le_mul_of_pos_left f₀ hk1
  let src0 : Fin f.natDegree := ⟨0, by rw [hn]; exact Nat.pow_pos (by omega)⟩
  let orb2 := (tupleOrbBoundedP f a 2 (by decide)).run O
  let orb3 := (tupleOrbBoundedP f a 3 (by decide)).run O
  let w₀ : B := Pi.single ⟨0, by omega⟩ 1
  have hw₀ : w₀ ≠ 0 := fun h => hWB_nz (h ▸ hWB_w0)
  have hL_split : ∀ g ∈ GalLab f ℓ,
      ∃ (σ : K_Q ≃+* K_Q) (σB : K_q ≃+* K_q) (gA : Perm A) (gB : Perm B) (L : Perm (TensorProduct K_q A B)),
        (∀ x y : Fin f.natDegree, ι (fun k => vecIdx (g y) k - vecIdx (g x) k) = L (ι (fun k => vecIdx y k - vecIdx x k))) ∧
        (∀ t₁ t₂, L (t₁ + t₂) = L t₁ + L t₂) ∧ (∀ (c : K_q) t, L (c • t) = σB c • L t) ∧
        (∀ c, algebraMap K_q K_Q (σB c) = σ (algebraMap K_q K_Q c)) ∧
        (∀ u₁ u₂, gA (u₁ + u₂) = gA u₁ + gA u₂) ∧ (∀ (c : K_Q) u, gA (c • u) = σ c • gA u) ∧
        (∀ w₁ w₂, gB (w₁ + w₂) = gB w₁ + gB w₂) ∧ (∀ (c : K_q) w, gB (c • w) = σB c • gB w) ∧
        ∀ u w, L (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w := fun g hgG => by
    obtain ⟨σ, σB, gA, gB, hσc, haA, hsA, haB, hsB, _, _, htm⟩ := hG_split ⟨g, hgG⟩
    let L : Perm (TensorProduct K_q A B) := ι.toEquiv.permCongr (c2LinPartHom hvi hiv hAGL ⟨g, hgG⟩)
    have hL_add : ∀ t₁ t₂, L (t₁ + t₂) = L t₁ + L t₂ := fun t₁ t₂ => by
      change ι (c2LinPartHom hvi hiv hAGL ⟨g, hgG⟩ (ι.symm (t₁ + t₂))) = _
      rw [map_add, c2LinPartHom_add, map_add]; rfl
    have hL_tm : ∀ u w, L (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w := htm
    have hL_sm : ∀ (c : K_q) t, L (c • t) = σB c • L t := fun c t => by
      induction t using TensorProduct.induction_on with
      | zero =>
        have hL0 : L 0 = 0 := add_left_cancel (a := L 0) (by have := hL_add 0 0; rw [add_zero] at this; rw [add_zero]; exact this.symm)
        simp [hL0]
      | tmul u w => rw [← TensorProduct.tmul_smul, hL_tm, hsB, TensorProduct.tmul_smul, hL_tm]
      | add x y ihx ihy => rw [smul_add, hL_add, ihx, ihy, ← smul_add, hL_add]
    refine ⟨σ, σB, gA, gB, L, fun x y => ?_, hL_add, hL_sm, hσc, haA, hsA, haB, hsB, hL_tm⟩
    have h1 := c2LinPartHom_diff hvi hiv hAGL ⟨g, hgG⟩ x y
    change ι (fun k => vecIdx (g y) k - vecIdx (g x) k) = ι (c2LinPartHom hvi hiv hAGL ⟨g, hgG⟩ (ι.symm (ι (fun k => vecIdx y k - vecIdx x k))))
    rw [AddEquiv.symm_apply_apply]
    rw [show (fun k => vecIdx y k - vecIdx x k) = (vecIdx y - vecIdx x) from rfl]
    rw [h1]
    rfl
  -- 1. `c2CheckWInN1 = true`
  have hokW : c2CheckWInN1 (f₀ := f₀) F vecIdx idxVec orb3 toTensor = true := by
    have h := c2CheckWInN1_complete hO hg (f₀ := f₀) (a₀ := a₀) (b := b) rfl F eF he0 heAdd heMul heInv alg hSub hiv ι hι_mat hL_split
    have horb3_map : ((tupleOrbBoundedP f a 3 (by decide)).run O).map (·.map fun t => t.trans (finCongr rfl).toEmbedding) = orb3 := by
      simp [orb3]
    rwa [horb3_map] at h
  -- 2. `c2ProjClasses = some (saQ, saBig)`
  have hr0_nz : ∀ v ∈ r0, ∃ i : Fin a₀, eF (coordsA v i) ≠ 0 := fun v hv => by
    obtain ⟨u, huSA, hιv⟩ := (hr0_spec v).1 hv
    have hv_a0 : v ∈ a0 := (ha0_spec v).2 ⟨u, hιv⟩
    have hu_eq : (fun i => eF (coordsA v i)) = u :=
      sub_eq_zero.1 (by by_contra hne; exact c2_tmul_ne_zero hne hw₀ (by rw [TensorProduct.sub_tmul, ← hcoordsA v hv_a0, hιv, sub_self]))
    by_contra hall; push Not at hall; exact hSA_nz (by have hu0 : u = 0 := hu_eq.symm.trans (funext hall); rwa [hu0] at huSA)
  obtain ⟨saQ, saBig, hcls, hsaQ_ne, hsaQ_uniq, hsaQ_same, hsaQ_diff, hsaBig_ne, hsaBig_uniq, hsaBig_same, hsaBig_diff⟩ :=
    c2ProjClasses_complete alg F eF he0 heAdd heMul heInv hfqLen hSub hr0_nz
  have hsaBig_cov : ∀ v ∈ r0, ∃ C ∈ saBig, v ∈ C ∧ ∀ h ∈ C.head?, ∃ c : K_Q, c ≠ 0 ∧ ∀ i : Fin a₀, eF (coordsA v i) = c * eF (coordsA h i) := fun v hv => by
    obtain ⟨idx, hidx, _⟩ := hsaBig_uniq v hv
    exact ⟨saBig[idx.1]'idx.2, List.getElem_mem idx.2, hidx, hsaBig_same idx v hidx⟩
  -- 3. `c2RecoverPolarForm = some polar`, size check passes, AND `c2CheckPolarInN1 = true`!
  have hpol_all : ∃ polar : C2PolarData p dQ a₀,
      c2RecoverPolarForm F vecIdx idxVec r0 a0 saBig coordsA orb3 src0 = some polar ∧
      (polar.xType != .sl && (a₀ < 26 || a₀ < 12 * b)) = false ∧
      c2CheckPolarInN1 (f₀ := f₀) F vecIdx idxVec orb3 toTensor polar = true := by
    have horb3_map : ((tupleOrbBoundedP f a 3 (by decide)).run O).map (·.map fun t => t.trans (finCongr rfl).toEmbedding) = orb3 := by
      simp [orb3]
    have hL_split_pol : ∀ g ∈ GalLab f ℓ,
        ∃ (σ : K_Q ≃+* K_Q) (σB : K_q ≃+* K_q) (gA : Perm A) (gB : Perm B) (L : Perm (TensorProduct K_q A B)),
          (∀ x y : Fin f.natDegree, ι (fun k => vecIdx (Fin.cast rfl (g (Fin.cast rfl.symm y))) k -
              vecIdx (Fin.cast rfl (g (Fin.cast rfl.symm x))) k) = L (ι (fun k => vecIdx y k - vecIdx x k))) ∧
          (∀ u₁ u₂, gA (u₁ + u₂) = gA u₁ + gA u₂) ∧ (∀ (c : K_Q) u, gA (c • u) = σ c • gA u) ∧
          (∀ w₁ w₂, gB (w₁ + w₂) = gB w₁ + gB w₂) ∧ (∀ (c : K_q) w, gB (c • w) = σB c • gB w) ∧
          ∀ u w, L (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w := fun g hgG => by
      obtain ⟨σ, σB, gA, gB, L, h1, _, _, _, h2, h3, h4, h5, h6⟩ := hL_split g hgG
      exact ⟨σ, σB, gA, gB, L, h1, h2, h3, h4, h5, h6⟩
    have hL_lin_eq : ∀ (g : GalLab f ℓ) (L : Perm (TensorProduct K_q A B)),
        (∀ x y : Fin f.natDegree, ι (fun k => vecIdx (g.1 y) k - vecIdx (g.1 x) k) = L (ι (fun k => vecIdx y k - vecIdx x k))) →
        ∀ t, L t = ι (c2LinPartHom hvi hiv hAGL g (ι.symm t)) := fun g L hL t => by
      have h1 := hL src0 (idxVec (ι.symm t))
      have h2 := c2LinPartHom_diff hvi hiv hAGL g src0 (idxVec (ι.symm t))
      rw [hsrc0_zero, hiv] at h1 h2
      have hsub1 : (fun k => (ι.symm t) k - (0 : Fin e → ZMod p) k) = ι.symm t := funext fun k => sub_zero _
      have hsub2 : (ι.symm t - (0 : Fin e → ZMod p)) = ι.symm t := funext fun k => sub_zero _
      rw [hsub1, AddEquiv.apply_symm_apply] at h1; rw [hsub2] at h2
      rw [← h1, h2]
      rfl
    rcases hX_type with ⟨hXeq, hSAeq⟩ | ⟨B₀, hAlt, hNd, ha26, h12b, hXeq, hSAeq, hGsp⟩ |
        ⟨d0, σ₀, H₀, hdQ2, hd0, ha26, h12b, hσi, hσn, hσf, hH₀, hXeq, hSAeq, hGsu⟩ |
        ⟨Q₀, hQnd, ha26, h12b, hXeq, hSAeq, hGov⟩
    · -- `.sl`
      have hr0_full : ∀ x : Fin f.natDegree, x ∈ r0 ↔ x ∈ a0 ∧ x ≠ src0 := fun x => by
        rw [hr0_spec, ha0_spec, hSAeq]; constructor
        · rintro ⟨u, hu, hιx⟩; refine ⟨⟨u, hιx⟩, fun h0 => hu ?_⟩
          rw [h0, hsrc0_zero, map_zero] at hιx
          by_contra hne; exact c2_tmul_ne_zero hne hw₀ hιx.symm
        · rintro ⟨⟨u, hιx⟩, hne⟩; refine ⟨u, fun h0 => hne ?_, hιx⟩
          rw [h0, TensorProduct.zero_tmul] at hιx
          exact (hvi x).symm.trans (by rw [ι.injective (hιx.trans (map_zero ι).symm), ← hsrc0_zero, hvi])
      have hrec := (c2RecoverPolarForm_complete_sl_sp (r0 := r0) (a0 := a0) (saBig := saBig) (b := b) hO hg rfl hdQ1 ha0_14 hb alg F eF he0 he1 heAdd heMul heInv
        hvi hiv hsrc0_zero ι ha0_nd hr0_nd ha0_spec hr0_full hcoordsA hL_split_pol X (fun x hx => by
          obtain ⟨g, hg0, htm⟩ := hX_in x hx; exact ⟨g.1, g.2, hg0, htm⟩)).1 hXeq
      rw [horb3_map] at hrec
      refine ⟨{ xType := .sl, spB := none, suH := none, omegaQ := none }, hrec, by simp, ?_⟩
      have hchk := c2CheckPolarInN1_complete hO hg (f₀ := f₀) rfl F eF he0 he1 heAdd heMul heInv alg hSub hiv ι hι_mat hL_split_pol
        { xType := .sl, spB := none, suH := none, omegaQ := none } trivial
      rwa [horb3_map] at hchk
    · -- `.sp`
      have hr0_full : ∀ x : Fin f.natDegree, x ∈ r0 ↔ x ∈ a0 ∧ x ≠ src0 := fun x => by
        rw [hr0_spec, ha0_spec, hSAeq]; constructor
        · rintro ⟨u, hu, hιx⟩; refine ⟨⟨u, hιx⟩, fun h0 => hu ?_⟩
          rw [h0, hsrc0_zero, map_zero] at hιx
          by_contra hne; exact c2_tmul_ne_zero hne hw₀ hιx.symm
        · rintro ⟨⟨u, hιx⟩, hne⟩; refine ⟨u, fun h0 => hne ?_, hιx⟩
          rw [h0, TensorProduct.zero_tmul] at hιx
          exact (hvi x).symm.trans (by rw [ι.injective (hιx.trans (map_zero ι).symm), ← hsrc0_zero, hvi])
      obtain ⟨Bmat, c, hc_nz, hrec, hBmat⟩ :=
        (c2RecoverPolarForm_complete_sl_sp (r0 := r0) (a0 := a0) (saBig := saBig) (b := b) hO hg rfl hdQ1 ha0_14 hb alg F eF he0 he1 heAdd heMul heInv
          hvi hiv hsrc0_zero ι ha0_nd hr0_nd ha0_spec hr0_full hcoordsA hL_split_pol X (fun x hx => by
            obtain ⟨g, hg0, htm⟩ := hX_in x hx; exact ⟨g.1, g.2, hg0, htm⟩)).2 B₀ hAlt hNd ha26 hXeq (fun g hgG gA gB L hL htm => hGsp ⟨g, hgG⟩ gA gB fun u w => (hL_lin_eq ⟨g, hgG⟩ L hL (u ⊗ₜ[K_q] w)).symm.trans (htm u w))
      rw [horb3_map] at hrec
      let pol : C2PolarData p dQ a₀ := { xType := .sp, spB := some Bmat, suH := none, omegaQ := none }
      have hchk := c2CheckPolarInN1_complete hO hg (f₀ := f₀) rfl F eF he0 he1 heAdd heMul heInv alg hSub hiv ι hι_mat hL_split_pol pol
        ⟨Bmat, B₀, c, rfl, hc_nz, hBmat, fun g hgG gA gB L hL htm =>
          hGsp ⟨g, hgG⟩ gA gB fun u w => (hL_lin_eq ⟨g, hgG⟩ L hL (u ⊗ₜ[K_q] w)).symm.trans (htm u w)⟩
      rw [horb3_map] at hchk
      exact ⟨pol, hrec, by simp [pol]; omega, hchk⟩
    · -- `.su`
      have hr0_su : ∀ x : Fin f.natDegree, x ∈ r0 ↔ x ∈ a0 ∧ x ≠ src0 ∧ H₀ (fun i => eF (coordsA x i)) (fun i => eF (coordsA x i)) = 0 := fun x => by
        rw [hr0_spec, ha0_spec, hSAeq]; constructor
        · rintro ⟨u, ⟨hu, hH0⟩, hιx⟩
          have hx_a0 : x ∈ a0 := (ha0_spec x).2 ⟨u, hιx⟩
          have hu_eq : (fun i => eF (coordsA x i)) = u :=
            sub_eq_zero.1 (by by_contra hne; exact c2_tmul_ne_zero hne hw₀ (by rw [TensorProduct.sub_tmul, ← hcoordsA x hx_a0, hιx, sub_self]))
          refine ⟨⟨u, hιx⟩, fun h0 => hu ?_, by rw [← hu_eq] at hH0; exact hH0⟩
          rw [h0, hsrc0_zero, map_zero] at hιx; by_contra hne; exact c2_tmul_ne_zero hne hw₀ hιx.symm
        · rintro ⟨⟨u, hιx⟩, hne, hH0⟩
          have hx_a0 : x ∈ a0 := (ha0_spec x).2 ⟨u, hιx⟩
          have hu_eq : (fun i => eF (coordsA x i)) = u :=
            sub_eq_zero.1 (by by_contra hne'; exact c2_tmul_ne_zero hne' hw₀ (by rw [TensorProduct.sub_tmul, ← hcoordsA x hx_a0, hιx, sub_self]))
          refine ⟨u, ⟨fun h0 => hne ?_, by rw [← hu_eq]; exact hH0⟩, hιx⟩
          rw [h0, TensorProduct.zero_tmul] at hιx
          exact (hvi x).symm.trans (by rw [ι.injective (hιx.trans (map_zero ι).symm), ← hsrc0_zero, hvi])
      obtain ⟨Hmat, lam, hlam_nz, _, hrec, hHmat⟩ :=
        c2RecoverPolarForm_complete_su hdQ2 hd0 ha26 hb alg F eF he0 he1 heAdd heSmul heMul heInv
          hvi hiv hsrc0_zero ι ha0_nd hr0_nd σ₀ hσi hσn hσf H₀ hH₀ ha0_spec hr0_su hcoordsA hsaBig_ne hsaBig_cov
      let pol : C2PolarData p dQ a₀ := { xType := .su, spB := none, suH := some Hmat, omegaQ := none }
      have hchk := c2CheckPolarInN1_complete hO hg (f₀ := f₀) rfl F eF he0 he1 heAdd heMul heInv alg hSub hiv ι hι_mat hL_split_pol pol
        ⟨Hmat, σ₀, H₀, lam, rfl, hlam_nz, fun z => by rw [show dQ / 2 = d0 by rw [hdQ2]; exact Nat.mul_div_cancel_left d0 (by decide)]; exact hσf z,
          hH₀, hHmat, fun g hgG gA gB L hL htm =>
            hGsu ⟨g, hgG⟩ gA gB fun u w => (hL_lin_eq ⟨g, hgG⟩ L hL (u ⊗ₜ[K_q] w)).symm.trans (htm u w)⟩
      rw [horb3_map] at hchk
      exact ⟨pol, hrec, by simp [pol]; omega, hchk⟩
    · -- `.orth`
      have hr0_o : ∀ x : Fin f.natDegree, x ∈ r0 ↔ x ∈ a0 ∧ x ≠ src0 ∧ Q₀ (fun i => eF (coordsA x i)) = 0 := fun x => by
        rw [hr0_spec, ha0_spec, hSAeq]; constructor
        · rintro ⟨u, ⟨hu, hQ0⟩, hιx⟩
          have hx_a0 : x ∈ a0 := (ha0_spec x).2 ⟨u, hιx⟩
          have hu_eq : (fun i => eF (coordsA x i)) = u :=
            sub_eq_zero.1 (by by_contra hne; exact c2_tmul_ne_zero hne hw₀ (by rw [TensorProduct.sub_tmul, ← hcoordsA x hx_a0, hιx, sub_self]))
          refine ⟨⟨u, hιx⟩, fun h0 => hu ?_, by rw [← hu_eq] at hQ0; exact hQ0⟩
          rw [h0, hsrc0_zero, map_zero] at hιx; by_contra hne; exact c2_tmul_ne_zero hne hw₀ hιx.symm
        · rintro ⟨⟨u, hιx⟩, hne, hQ0⟩
          have hx_a0 : x ∈ a0 := (ha0_spec x).2 ⟨u, hιx⟩
          have hu_eq : (fun i => eF (coordsA x i)) = u :=
            sub_eq_zero.1 (by by_contra hne'; exact c2_tmul_ne_zero hne' hw₀ (by rw [TensorProduct.sub_tmul, ← hcoordsA x hx_a0, hιx, sub_self]))
          refine ⟨u, ⟨fun h0 => hne ?_, by rw [← hu_eq]; exact hQ0⟩, hιx⟩
          rw [h0, TensorProduct.zero_tmul] at hιx
          exact (hvi x).symm.trans (by rw [ι.injective (hιx.trans (map_zero ι).symm), ← hsrc0_zero, hvi])
      obtain ⟨Qmat, c, hc_nz, hrec, hQmat⟩ :=
        c2RecoverPolarForm_complete_orth hdQ1 ha26 hb alg F eF he0 he1 heAdd heSmul heMul heInv
          hvi hiv hsrc0_zero ι ha0_nd hr0_nd Q₀ hQnd ha0_spec hr0_o hcoordsA hsaBig_ne hsaBig_cov
      let pol : C2PolarData p dQ a₀ := { xType := .orth, spB := none, suH := none, omegaQ := some Qmat }
      have hchk := c2CheckPolarInN1_complete hO hg (f₀ := f₀) rfl F eF he0 he1 heAdd heMul heInv alg hSub hiv ι hι_mat hL_split_pol pol
        ⟨Qmat, Q₀, c, rfl, hc_nz, hQmat, fun g hgG gA gB L hL htm =>
          hGov ⟨g, hgG⟩ gA gB fun u w => (hL_lin_eq ⟨g, hgG⟩ L hL (u ⊗ₜ[K_q] w)).symm.trans (htm u w)⟩
      rw [horb3_map] at hchk
      exact ⟨pol, hrec, by simp [pol]; omega, hchk⟩
  obtain ⟨polar, hpol_eq, hpol_sz, hpol_chk⟩ := hpol_all
  -- 4. Build both projective block systems (`saQ` and `saBig`) via `c2BuildProjBlocksAux_complete`!
  have hn0_nz : src0 ∉ n0 := fun h => by
    obtain ⟨u, w, huSA, hw, hι0⟩ := (hn0_spec src0).1 h
    rw [hsrc0_zero, map_zero] at hι0
    exact c2_tmul_ne_zero (fun h0 => hSA_nz (h0 ▸ huSA)) (fun h0 => hWB_nz (h0 ▸ hw)) hι0.symm
  have hr0_cover : ∀ u ∈ SA, ∃ v ∈ r0, (fun i => eF (coordsA v i)) = u := fun u huSA => by
    let v := idxVec (ι.symm (u ⊗ₜ[K_q] w₀))
    have hιv : ι (vecIdx v) = u ⊗ₜ[K_q] w₀ := by simp [v, hiv]
    have hv_a0 : v ∈ a0 := (ha0_spec v).2 ⟨u, hιv⟩
    have hv_r0 : v ∈ r0 := (hr0_spec v).2 ⟨u, huSA, hιv⟩
    refine ⟨v, hv_r0, sub_eq_zero.1 (by by_contra hne; exact c2_tmul_ne_zero hne hw₀ (by rw [TensorProduct.sub_tmul, ← hcoordsA v hv_a0, hιv, sub_self]))⟩
  have hblkQ_ex := c2BuildProjBlocksAux_complete hO hg F eF he0 heAdd heMul heInv alg hSub hvi hiv hsrc0_zero hAGL rfl
    ι hι_mat hSA_nz hSA_smul hWB_nz hn0_nd hn0_nz hn0_spec
    (fun v hv => by
      obtain ⟨u, huSA, hιv⟩ := (hr0_spec v).1 hv
      have hv_a0 : v ∈ a0 := (ha0_spec v).2 ⟨u, hιv⟩
      have hu_eq : (fun i => eF (coordsA v i)) = u :=
        sub_eq_zero.1 (by by_contra hne; exact c2_tmul_ne_zero hne hw₀ (by rw [TensorProduct.sub_tmul, ← hcoordsA v hv_a0, hιv, sub_self]))
      exact ⟨(hn0_spec v).2 ⟨u, w₀, huSA, hWB_w0, hιv⟩, hu_eq.symm ▸ huSA, w₀, hWB_w0, hu_eq.symm ▸ hιv⟩)
    hr0_cover hG_split true saQ hsaQ_ne hsaQ_uniq
    (fun idx v hv h hh => by simpa using hsaQ_same idx v hv h hh)
    (fun i1 i2 hne h1 hh1 h2 hh2 => by simpa using hsaQ_diff i1 i2 hne h1 hh1 h2 hh2)
  obtain ⟨orbQ, partsQ, fibArrQ, hblkQ, hlenQ, hsysQ, hfibQ⟩ := hblkQ_ex
  have hblkB_ex := c2BuildProjBlocksAux_complete hO hg F eF he0 heAdd heMul heInv alg hSub hvi hiv hsrc0_zero hAGL rfl
    ι hι_mat hSA_nz hSA_smul hWB_nz hn0_nd hn0_nz hn0_spec
    (fun v hv => by
      obtain ⟨u, huSA, hιv⟩ := (hr0_spec v).1 hv
      have hv_a0 : v ∈ a0 := (ha0_spec v).2 ⟨u, hιv⟩
      have hu_eq : (fun i => eF (coordsA v i)) = u :=
        sub_eq_zero.1 (by by_contra hne; exact c2_tmul_ne_zero hne hw₀ (by rw [TensorProduct.sub_tmul, ← hcoordsA v hv_a0, hιv, sub_self]))
      exact ⟨(hn0_spec v).2 ⟨u, w₀, huSA, hWB_w0, hιv⟩, hu_eq.symm ▸ huSA, w₀, hWB_w0, hu_eq.symm ▸ hιv⟩)
    hr0_cover hG_split false saBig hsaBig_ne hsaBig_uniq
    (fun idx v hv h hh => by simpa using hsaBig_same idx v hv h hh)
    (fun i1 i2 hne h1 hh1 h2 hh2 => by simpa using hsaBig_diff i1 i2 hne h1 hh1 h2 hh2)
  obtain ⟨orbBig, partsBig, fibArrBig, hblkB, hlenB, hsysB, hfibB⟩ := hblkB_ex
  -- 5. Build `actQ`, `actB`, `actB_G0`, `proj`, and prove primitivity + `|saBig|^8 < |actB.range|`!
  have hn0_inv : ∀ g : GalLab f ℓ, ∀ d : Fin f.natDegree,
      d ∈ n0 ↔ idxVec (c2LinPartHom hvi hiv hAGL g (vecIdx d)) ∈ n0 := fun g d => by
    obtain ⟨σ, σB, gA, gB, _, _, _, _, _, hSA_g, hWB_g, htm⟩ := hG_split g
    rw [hn0_spec, hn0_spec]; constructor
    · rintro ⟨u, w, hu, hw, hιd⟩
      exact ⟨gA u, gB w, (hSA_g u).1 hu, (hWB_g w).1 hw,
        by rw [hiv, ← htm u w, ← hιd, AddEquiv.symm_apply_apply]⟩
    · rintro ⟨u', w', hu', hw', hιgd⟩
      have hι1 : ι (c2LinPartHom hvi hiv hAGL g (vecIdx d)) =
          ι (c2LinPartHom hvi hiv hAGL g (ι.symm (gA.symm u' ⊗ₜ[K_q] gB.symm w'))) := by
        rw [htm, gA.apply_symm_apply, gB.apply_symm_apply, ← hiv (c2LinPartHom hvi hiv hAGL g (vecIdx d)), hιgd]
      exact ⟨gA.symm u', gB.symm w', (hSA_g _).2 (by simpa using hu'),
        (hWB_g _).2 (by simpa using hw'),
        by exact (congrArg ι ((c2LinPartHom hvi hiv hAGL g).injective (ι.injective hι1))).trans (AddEquiv.apply_symm_apply ι _)⟩
  have hsndQ := c2BuildProjBlocksAux_sound hO hg F hvi hiv hsrc0_zero hAGL rfl hn0_nd hn0_nz hn0_inv hblkQ
  have hsndB := c2BuildProjBlocksAux_sound hO hg F hvi hiv hsrc0_zero hAGL rfl hn0_nd hn0_nz hn0_inv hblkB
  let actQ : GalLab f ℓ →* Perm (Fin partsQ.length) :=
    { toFun := fun g => permOnTupleBlocks hsysQ.1 hsysQ.2.2.2.1 g.1 (hsysQ.2.2.2.2 g.1 g.2) (hsysQ.2.2.2.2 g.1⁻¹ ((GalLab f ℓ).inv_mem g.2))
      map_one' := Equiv.ext fun i => by
        obtain ⟨ω, hω⟩ := List.exists_mem_of_ne_nil _ (hsysQ.1 _ (List.get_mem _ i))
        have h1 := (permOnTupleBlocks_spec hsysQ.1 hsysQ.2.2.2.1 1 (hsysQ.2.2.2.2 1 (GalLab f ℓ).one_mem)
          (hsysQ.2.2.2.2 1⁻¹ ((GalLab f ℓ).inv_mem (GalLab f ℓ).one_mem)) i ω).2 ⟨ω, hω, by ext; simp⟩
        by_contra hne; exact hsysQ.2.2.2.1 _ _ hne ω h1 hω
      map_mul' := fun g₁ g₂ => Equiv.ext fun i => by
        obtain ⟨ω, hω⟩ := List.exists_mem_of_ne_nil _ (hsysQ.1 _ (List.get_mem _ i))
        set τ1 := permOnTupleBlocks hsysQ.1 hsysQ.2.2.2.1 g₁.1 (hsysQ.2.2.2.2 g₁.1 g₁.2) (hsysQ.2.2.2.2 g₁.1⁻¹ ((GalLab f ℓ).inv_mem g₁.2))
        set τ2 := permOnTupleBlocks hsysQ.1 hsysQ.2.2.2.1 g₂.1 (hsysQ.2.2.2.2 g₂.1 g₂.2) (hsysQ.2.2.2.2 g₂.1⁻¹ ((GalLab f ℓ).inv_mem g₂.2))
        set τ12 := permOnTupleBlocks hsysQ.1 hsysQ.2.2.2.1 (g₁ * g₂).1 (hsysQ.2.2.2.2 _ (g₁ * g₂).2) (hsysQ.2.2.2.2 _ ((GalLab f ℓ).inv_mem (g₁ * g₂).2))
        have h2 : ω.trans g₂.1.toEmbedding ∈ partsQ.get (τ2 i) :=
          (permOnTupleBlocks_spec hsysQ.1 hsysQ.2.2.2.1 g₂.1 _ _ i _).2 ⟨ω, hω, rfl⟩
        have h1 : (ω.trans g₂.1.toEmbedding).trans g₁.1.toEmbedding ∈ partsQ.get (τ1 (τ2 i)) :=
          (permOnTupleBlocks_spec hsysQ.1 hsysQ.2.2.2.1 g₁.1 _ _ (τ2 i) _).2 ⟨_, h2, rfl⟩
        have h12 : (ω.trans g₂.1.toEmbedding).trans g₁.1.toEmbedding ∈ partsQ.get (τ12 i) :=
          (permOnTupleBlocks_spec hsysQ.1 hsysQ.2.2.2.1 (g₁ * g₂).1 _ _ i _).2 ⟨ω, hω, by ext k; rfl⟩
        by_contra hne; exact hsysQ.2.2.2.1 (τ12 i) (τ1 (τ2 i)) hne _ h12 h1 }
  let actB : GalLab f ℓ →* Perm (Fin partsBig.length) :=
    { toFun := fun g => permOnTupleBlocks hsysB.1 hsysB.2.2.2.1 g.1 (hsysB.2.2.2.2 g.1 g.2) (hsysB.2.2.2.2 g.1⁻¹ ((GalLab f ℓ).inv_mem g.2))
      map_one' := Equiv.ext fun i => by
        obtain ⟨ω, hω⟩ := List.exists_mem_of_ne_nil _ (hsysB.1 _ (List.get_mem _ i))
        have h1 := (permOnTupleBlocks_spec hsysB.1 hsysB.2.2.2.1 1 (hsysB.2.2.2.2 1 (GalLab f ℓ).one_mem)
          (hsysB.2.2.2.2 1⁻¹ ((GalLab f ℓ).inv_mem (GalLab f ℓ).one_mem)) i ω).2 ⟨ω, hω, by ext; simp⟩
        by_contra hne; exact hsysB.2.2.2.1 _ _ hne ω h1 hω
      map_mul' := fun g₁ g₂ => Equiv.ext fun i => by
        obtain ⟨ω, hω⟩ := List.exists_mem_of_ne_nil _ (hsysB.1 _ (List.get_mem _ i))
        set τ1 := permOnTupleBlocks hsysB.1 hsysB.2.2.2.1 g₁.1 (hsysB.2.2.2.2 g₁.1 g₁.2) (hsysB.2.2.2.2 g₁.1⁻¹ ((GalLab f ℓ).inv_mem g₁.2))
        set τ2 := permOnTupleBlocks hsysB.1 hsysB.2.2.2.1 g₂.1 (hsysB.2.2.2.2 g₂.1 g₂.2) (hsysB.2.2.2.2 g₂.1⁻¹ ((GalLab f ℓ).inv_mem g₂.2))
        set τ12 := permOnTupleBlocks hsysB.1 hsysB.2.2.2.1 (g₁ * g₂).1 (hsysB.2.2.2.2 _ (g₁ * g₂).2) (hsysB.2.2.2.2 _ ((GalLab f ℓ).inv_mem (g₁ * g₂).2))
        have h2 : ω.trans g₂.1.toEmbedding ∈ partsBig.get (τ2 i) :=
          (permOnTupleBlocks_spec hsysB.1 hsysB.2.2.2.1 g₂.1 _ _ i _).2 ⟨ω, hω, rfl⟩
        have h1 : (ω.trans g₂.1.toEmbedding).trans g₁.1.toEmbedding ∈ partsBig.get (τ1 (τ2 i)) :=
          (permOnTupleBlocks_spec hsysB.1 hsysB.2.2.2.1 g₁.1 _ _ (τ2 i) _).2 ⟨_, h2, rfl⟩
        have h12 : (ω.trans g₂.1.toEmbedding).trans g₁.1.toEmbedding ∈ partsBig.get (τ12 i) :=
          (permOnTupleBlocks_spec hsysB.1 hsysB.2.2.2.1 (g₁ * g₂).1 _ _ i _).2 ⟨ω, hω, by ext k; rfl⟩
        by_contra hne; exact hsysB.2.2.2.1 (τ12 i) (τ1 (τ2 i)) hne _ h12 h1 }
  have hactQ_fib : ∀ (g : GalLab f ℓ) (d : Fin f.natDegree) (i : Fin partsQ.length),
      fibArrQ.getD d.1 none = some i.1 →
      fibArrQ.getD (idxVec (c2LinPartHom hvi hiv hAGL g (vecIdx d))).1 none = some (actQ g i).1 := fun g d i hi => by
    have hd_n0 : d ∈ n0 := (hsndQ.2.2.2.1 d i.1 hi).1
    obtain ⟨j, hj⟩ := hsndQ.2.2.1 _ ((hn0_inv g d).1 hd_n0)
    have hiff := hsndQ.2.2.2.2.1 g d i j hd_n0 hi hj
    obtain ⟨ω, hω⟩ := List.exists_mem_of_ne_nil _ (hsysQ.1 _ (List.get_mem _ j))
    have hω_act : ω ∈ partsQ.get (actQ g i) :=
      (permOnTupleBlocks_spec hsysQ.1 hsysQ.2.2.2.1 g.1 (hsysQ.2.2.2.2 g.1 g.2) (hsysQ.2.2.2.2 g.1⁻¹ ((GalLab f ℓ).inv_mem g.2)) i ω).2 ((hiff ω).1 hω)
    have hjeq : j = actQ g i := by by_contra hne; exact hsysQ.2.2.2.1 j (actQ g i) hne ω hω hω_act
    exact hj.trans (congrArg (fun x => some x.1) hjeq)
  have hactB_fib : ∀ (g : GalLab f ℓ) (d : Fin f.natDegree) (i : Fin partsBig.length),
      fibArrBig.getD d.1 none = some i.1 →
      fibArrBig.getD (idxVec (c2LinPartHom hvi hiv hAGL g (vecIdx d))).1 none = some (actB g i).1 := fun g d i hi => by
    have hd_n0 : d ∈ n0 := (hsndB.2.2.2.1 d i.1 hi).1
    obtain ⟨j, hj⟩ := hsndB.2.2.1 _ ((hn0_inv g d).1 hd_n0)
    have hiff := hsndB.2.2.2.2.1 g d i j hd_n0 hi hj
    obtain ⟨ω, hω⟩ := List.exists_mem_of_ne_nil _ (hsysB.1 _ (List.get_mem _ j))
    have hω_act : ω ∈ partsBig.get (actB g i) :=
      (permOnTupleBlocks_spec hsysB.1 hsysB.2.2.2.1 g.1 (hsysB.2.2.2.2 g.1 g.2) (hsysB.2.2.2.2 g.1⁻¹ ((GalLab f ℓ).inv_mem g.2)) i ω).2 ((hiff ω).1 hω)
    have hjeq : j = actB g i := by by_contra hne; exact hsysB.2.2.2.1 j (actB g i) hne ω hω hω_act
    exact hj.trans (congrArg (fun x => some x.1) hjeq)
  let G₀ := MulAction.stabilizer (GalLab f ℓ) src0
  let actB_G0 : G₀ →* Perm (Fin partsBig.length) := actB.comp G₀.subtype
  have hactB_G0_fib : ∀ (g : G₀) (d : Fin f.natDegree) (i : Fin partsBig.length),
      fibArrBig.getD d.1 none = some i.1 → fibArrBig.getD (g.1.1 d).1 none = some (actB_G0 g i).1 := fun g d i hi => by
    have h1 := hactB_fib g.1 d i hi
    have h2 := c2LinPartHom_diff hvi hiv hAGL g.1 src0 d
    have hg_src : (↑↑g : Perm (Fin f.natDegree)) src0 = src0 := g.2
    rw [hsrc0_zero, hg_src, hsrc0_zero, sub_zero, sub_zero] at h2
    simpa [actB_G0, h2, hvi] using h1
  -- Nonempty fibers for `saQ` and `saBig`
  have hheadQ_r0 : ∀ i : Fin partsQ.length, (saQ[i.1]'(hlenQ ▸ i.2)).headD src0 ∈ r0 ∧
      fibArrQ.getD ((saQ[i.1]'(hlenQ ▸ i.2)).headD src0).1 none = some i.1 := fun i => by
    have hmem : (saQ[i.1]'(hlenQ ▸ i.2)).headD src0 ∈ r0 := by
      cases hC : saQ[i.1]'(hlenQ ▸ i.2) with
      | nil => exact absurd hC (hsaQ_ne _ (List.getElem_mem (hlenQ ▸ i.2))).1
      | cons hd _ => exact (hsaQ_ne _ (List.getElem_mem (show i.1 < saQ.length from hlenQ ▸ i.2))).2 hd (by simp [hC])
    obtain ⟨u, huSA, hιhd⟩ := (hr0_spec _).1 hmem
    have hu_eq : (fun j => eF (coordsA ((saQ[i.1]'(hlenQ ▸ i.2)).headD src0) j)) = u :=
      sub_eq_zero.1 (by by_contra hne; exact c2_tmul_ne_zero hne hw₀ (by rw [TensorProduct.sub_tmul, ← hcoordsA _ ((ha0_spec _).2 ⟨u, hιhd⟩), hιhd, sub_self]))
    refine ⟨hmem, (hfibQ _ ⟨i.1, hlenQ ▸ i.2⟩).2 ⟨u, w₀, huSA, hWB_w0, hιhd, ?_⟩⟩
    simp only [↓reduceIte]; exact ⟨1, one_ne_zero, fun j => by rw [map_one, one_mul, congrFun hu_eq j]⟩
  have hheadB_r0 : ∀ j : Fin partsBig.length, (saBig[j.1]'(hlenB ▸ j.2)).headD src0 ∈ r0 ∧
      fibArrBig.getD ((saBig[j.1]'(hlenB ▸ j.2)).headD src0).1 none = some j.1 := fun j => by
    have hmem : (saBig[j.1]'(hlenB ▸ j.2)).headD src0 ∈ r0 := by
      cases hC : saBig[j.1]'(hlenB ▸ j.2) with
      | nil => exact absurd hC (hsaBig_ne _ (List.getElem_mem (show j.1 < saBig.length from hlenB ▸ j.2))).1
      | cons hd _ => exact (hsaBig_ne _ (List.getElem_mem (show j.1 < saBig.length from hlenB ▸ j.2))).2 hd (by simp [hC])
    obtain ⟨u, huSA, hιhd⟩ := (hr0_spec _).1 hmem
    have hu_eq : (fun t => eF (coordsA ((saBig[j.1]'(hlenB ▸ j.2)).headD src0) t)) = u :=
      sub_eq_zero.1 (by by_contra hne; exact c2_tmul_ne_zero hne hw₀ (by rw [TensorProduct.sub_tmul, ← hcoordsA _ ((ha0_spec _).2 ⟨u, hιhd⟩), hιhd, sub_self]))
    refine ⟨hmem, (hfibB _ ⟨j.1, hlenB ▸ j.2⟩).2 ⟨u, w₀, huSA, hWB_w0, hιhd, ?_⟩⟩
    simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨1, one_ne_zero, fun t => by rw [one_mul, congrFun hu_eq t]⟩
  -- `actQ.range` is transitive (via `hX_trans` + `hX_in`)!
  have htransQ : MulAction.IsPretransitive actQ.range (Fin partsQ.length) := ⟨fun i₁ i₂ => by
    let d₁ := (saQ[i₁.1]'(hlenQ ▸ i₁.2)).headD src0
    let d₂ := (saQ[i₂.1]'(hlenQ ▸ i₂.2)).headD src0
    obtain ⟨u₁, hu₁SA, hι₁⟩ := (hr0_spec d₁).1 (hheadQ_r0 i₁).1
    obtain ⟨u₂, hu₂SA, hι₂⟩ := (hr0_spec d₂).1 (hheadQ_r0 i₂).1
    obtain ⟨x, hxX, hxu⟩ := hX_trans u₁ hu₁SA u₂ hu₂SA
    obtain ⟨g, hg0, hgx⟩ := hX_in x hxX
    have hgd1 : g.1 d₁ = d₂ := by
      have h1 := hgx u₁ w₀; rw [hxu] at h1
      have hd1_eq : idxVec (ι.symm (u₁ ⊗ₜ[K_q] w₀)) = d₁ := by rw [← hι₁, AddEquiv.symm_apply_apply, hvi]
      rw [hd1_eq, ← hι₂] at h1; exact (hvi _).symm.trans (by rw [ι.injective h1, hvi])
    have hfib_g := hactQ_fib g d₁ i₁ (hheadQ_r0 i₁).2
    have hlin : idxVec (c2LinPartHom hvi hiv hAGL g (vecIdx d₁)) = d₂ := by
      have h2 := c2LinPartHom_diff hvi hiv hAGL g src0 d₁
      rw [hsrc0_zero, hg0, hsrc0_zero, sub_zero, sub_zero] at h2; rw [h2, hvi, hgd1]
    rw [hlin, (hheadQ_r0 i₂).2] at hfib_g
    exact ⟨⟨actQ g, ⟨g, rfl⟩⟩, Fin.ext (Option.some.inj hfib_g.symm)⟩⟩
  -- `proj : Fin partsQ.length → Fin partsBig.length`
  have hproj_ex : ∀ i : Fin partsQ.length, ∃ j : Fin partsBig.length,
      fibArrBig.getD ((saQ[i.1]'(hlenQ ▸ i.2)).headD src0).1 none = some j.1 := fun i => by
    have hd_n0 : (saQ[i.1]'(hlenQ ▸ i.2)).headD src0 ∈ n0 := (hsndQ.2.2.2.1 _ i.1 (hheadQ_r0 i).2).1
    exact hsndB.2.2.1 _ hd_n0
  let proj : Fin partsQ.length → Fin partsBig.length := fun i => Classical.choose (hproj_ex i)
  have hproj_spec : ∀ i : Fin partsQ.length,
      fibArrBig.getD ((saQ[i.1]'(hlenQ ▸ i.2)).headD src0).1 none = some (proj i).1 :=
    fun i => Classical.choose_spec (hproj_ex i)
  have hproj_all : ∀ (d : Fin f.natDegree) (i : Fin partsQ.length),
      fibArrQ.getD d.1 none = some i.1 → fibArrBig.getD d.1 none = some (proj i).1 := fun d i hdi => by
    obtain ⟨u, w, huSA, hw, hιd, hc_q⟩ := (hfibQ d ⟨i.1, hlenQ ▸ i.2⟩).1 hdi
    simp only [↓reduceIte] at hc_q; obtain ⟨c1, hc1, h1⟩ := hc_q
    obtain ⟨uh, wh, huh, hwh, hιh, hc_B⟩ := (hfibB _ ⟨(proj i).1, hlenB ▸ (proj i).2⟩).1 (hproj_spec i)
    simp only [Bool.false_eq_true, ↓reduceIte] at hc_B; obtain ⟨c2, hc2, h2⟩ := hc_B
    have hhd_eq : ∀ t, uh t = eF (coordsA ((saQ[i.1]'(hlenQ ▸ i.2)).headD src0) t) * (algebraMap K_q K_Q (wh ⟨0, by omega⟩))⁻¹ := by
      have hha0 : (saQ[i.1]'(hlenQ ▸ i.2)).headD src0 ∈ a0 := by
        obtain ⟨u', _, hι'⟩ := (hr0_spec _).1 (hheadQ_r0 i).1; exact (ha0_spec _).2 ⟨u', hι'⟩
      have hmat := congrArg (c2MatTensorEquiv a₀ b).symm ((hcoordsA _ hha0).symm.trans hιh)
      have hwh0 : wh ⟨0, by omega⟩ ≠ 0 := fun h0 => by
        obtain ⟨m1, hm1⟩ : ∃ m, wh m ≠ 0 := by by_contra h; push Not at h; exact hWB_nz ((by rw [funext h] at hwh; exact hwh))
        have hne : m1 ≠ ⟨0, by omega⟩ := fun hm => hm1 (hm ▸ h0)
        obtain ⟨t1, ht1⟩ : ∃ t, uh t ≠ 0 := by by_contra h; push Not at h; exact hSA_nz (by convert huh; ext j; exact (h j).symm)
        have hm := congrFun (congrFun hmat t1) m1
        simp [c2MatTensorEquiv_symm_tmul, Pi.single_eq_of_ne hne, (map_ne_zero _).2 hm1, ht1] at hm
      intro t; have hm := congrFun (congrFun hmat t) ⟨0, by omega⟩
      simp only [c2MatTensorEquiv_symm_tmul, Pi.single_eq_same, map_one, one_mul] at hm
      field_simp [(map_ne_zero (algebraMap K_q K_Q)).2 hwh0]; linear_combination -hm
    refine (hfibB d ⟨(proj i).1, hlenB ▸ (proj i).2⟩).2 ⟨u, w, huSA, hw, hιd, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hwh0 : wh ⟨0, by omega⟩ ≠ 0 := fun h0 => by
      have hha0 : (saQ[i.1]'(hlenQ ▸ i.2)).headD src0 ∈ a0 := by
        obtain ⟨u', _, hι'⟩ := (hr0_spec _).1 (hheadQ_r0 i).1; exact (ha0_spec _).2 ⟨u', hι'⟩
      have hmat := congrArg (c2MatTensorEquiv a₀ b).symm ((hcoordsA _ hha0).symm.trans hιh)
      obtain ⟨t1, ht1⟩ : ∃ t, eF (coordsA ((saQ[i.1]'(hlenQ ▸ i.2)).headD src0) t) ≠ 0 := hr0_nz _ (hheadQ_r0 i).1
      have hm := congrFun (congrFun hmat t1) ⟨0, by omega⟩
      rw [c2MatTensorEquiv_symm_tmul (fun i_1 => eF (coordsA ((saQ[i.1]'(hlenQ ▸ i.2)).headD src0) i_1)) (Pi.single ⟨0, by omega⟩ (1 : GaloisField p f₀)) t1 ⟨0, by omega⟩,
          c2MatTensorEquiv_symm_tmul uh wh t1 ⟨0, by omega⟩] at hm
      simp only [Pi.single_eq_same, h0, map_zero, zero_mul, map_one, one_mul] at hm
      exact ht1 hm
    refine ⟨algebraMap K_q K_Q c1 * algebraMap K_q K_Q (wh ⟨0, by omega⟩) * c2,
      mul_ne_zero (mul_ne_zero ((map_ne_zero _).2 hc1) ((map_ne_zero _).2 hwh0)) hc2, fun t => ?_⟩
    rw [h1 t, mul_assoc, ← h2 t, hhd_eq t]; field_simp [(map_ne_zero (algebraMap K_q K_Q)).2 hwh0]; rfl
  have hproj_eq : ∀ (g : GalLab f ℓ) (i : Fin partsQ.length), proj (actQ g i) = actB g (proj i) := fun g i => by
    let d := (saQ[i.1]'(hlenQ ▸ i.2)).headD src0
    have h1 := hproj_all _ (actQ g i) (hactQ_fib g d i (hheadQ_r0 i).2)
    have h2 := hactB_fib g d (proj i) (hproj_spec i)
    exact Fin.ext (Option.some.inj (h1.symm.trans h2))
  -- Fiber size of `proj` for `k = 1` vs `k > 1`!
  have hproj_k1 : k = 1 → Function.Bijective proj := fun hk => by
    haveI : Fintype K_q := Fintype.ofFinite K_q; haveI : Fintype K_Q := Fintype.ofFinite K_Q
    have halg_surj : Function.Surjective (algebraMap K_q K_Q) := by
      refine ((Fintype.bijective_iff_injective_and_card (algebraMap K_q K_Q)).2 ⟨(algebraMap K_q K_Q).injective, ?_⟩).2
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, GaloisField.card p f₀ (by omega),
        GaloisField.card p dQ (by omega), hdQ_eq, hk, one_mul]
    have hsurj : Function.Surjective proj := fun j => by
      let d := (saBig[j.1]'(hlenB ▸ j.2)).headD src0
      obtain ⟨i, hi⟩ := hsndQ.2.2.1 d (hsndB.2.2.2.1 d j.1 (hheadB_r0 j).2).1
      exact ⟨i, Fin.ext (Option.some.inj ((hproj_all d i hi).symm.trans (hheadB_r0 j).2))⟩
    refine ⟨fun i₁ i₂ heq => ?_, hsurj⟩
    by_contra hne
    let d₁ := (saQ[i₁.1]'(hlenQ ▸ i₁.2)).headD src0
    let d₂ := (saQ[i₂.1]'(hlenQ ▸ i₂.2)).headD src0
    have h1 := hproj_spec i₁; have h2 := hproj_spec i₂; rw [heq] at h1
    obtain ⟨u1, w1, _, hw1, hι1, hc1⟩ := (hfibB d₁ ⟨(proj i₂).1, hlenB ▸ (proj i₂).2⟩).1 h1
    obtain ⟨u2, w2, _, hw2, hι2, hc2⟩ := (hfibB d₂ ⟨(proj i₂).1, hlenB ▸ (proj i₂).2⟩).1 h2
    simp only [Bool.false_eq_true, ↓reduceIte] at hc1 hc2
    obtain ⟨c1, hc1_nz, h1c⟩ := hc1; obtain ⟨c2, hc2_nz, h2c⟩ := hc2
    -- `d₁, d₂ ∈ r0` have `ι(d₁) = vecA d₁ ⊗ w₀`, `ι(d₂) = vecA d₂ ⊗ w₀`, so `vecA d₁ = a₁ • u_head` and `vecA d₂ = a₂ • u_head`!
    have hd_vec : ∀ (i : Fin partsQ.length) (u : A) (w : B), w ≠ 0 →
        ι (vecIdx ((saQ[i.1]'(hlenQ ▸ i.2)).headD src0)) = u ⊗ₜ[K_q] w →
        ∃ r : K_Q, r ≠ 0 ∧ ∀ t, eF (coordsA ((saQ[i.1]'(hlenQ ▸ i.2)).headD src0) t) = r * u t := fun i u w hw hι => by
      have ha0_m : (saQ[i.1]'(hlenQ ▸ i.2)).headD src0 ∈ a0 := by
        obtain ⟨u', _, hι'⟩ := (hr0_spec _).1 (hheadQ_r0 i).1; exact (ha0_spec _).2 ⟨u', hι'⟩
      have hm := congrArg (c2MatTensorEquiv a₀ b).symm ((hcoordsA _ ha0_m).symm.trans hι)
      have hw0' : w ⟨0, by omega⟩ ≠ 0 := fun h0 => by
        obtain ⟨t1, ht1⟩ := hr0_nz _ (hheadQ_r0 i).1
        have := congrFun (congrFun hm t1) ⟨0, by omega⟩
        rw [c2MatTensorEquiv_symm_tmul (fun i_1 => eF (coordsA ((saQ[i.1]'(hlenQ ▸ i.2)).headD src0) i_1)) (Pi.single ⟨0, by omega⟩ (1 : GaloisField p f₀)) t1 ⟨0, by omega⟩,
            c2MatTensorEquiv_symm_tmul u w t1 ⟨0, by omega⟩, h0, map_zero, zero_mul, Pi.single_eq_same, map_one, one_mul] at this
        exact ht1 this
      exact ⟨algebraMap K_q K_Q (w ⟨0, by omega⟩), (map_ne_zero _).2 hw0', fun t => by
        have := congrFun (congrFun hm t) ⟨0, by omega⟩
        rw [c2MatTensorEquiv_symm_tmul (fun i_1 => eF (coordsA ((saQ[i.1]'(hlenQ ▸ i.2)).headD src0) i_1)) (Pi.single ⟨0, by omega⟩ (1 : GaloisField p f₀)) t ⟨0, by omega⟩,
            c2MatTensorEquiv_symm_tmul u w t ⟨0, by omega⟩] at this
        simpa only [Pi.single_eq_same, map_one, one_mul] using this⟩
    obtain ⟨r1, hr1, hr1e⟩ := hd_vec i₁ u1 w1 (fun h0 => hWB_nz (h0 ▸ hw1)) hι1
    obtain ⟨r2, hr2, hr2e⟩ := hd_vec i₂ u2 w2 (fun h0 => hWB_nz (h0 ▸ hw2)) hι2
    obtain ⟨cq, hcq⟩ := halg_surj (r2 * c2 * (r1 * c1)⁻¹)
    have hcq_nz : cq ≠ 0 := fun h0 => mul_ne_zero (mul_ne_zero hr2 hc2_nz) (inv_ne_zero (mul_ne_zero hr1 hc1_nz)) (hcq.symm.trans (by rw [h0, map_zero]))
    have hhd1 : d₁ ∈ (saQ[i₁.1]'(hlenQ ▸ i₁.2)).head? := by cases hC : saQ[i₁.1]'(hlenQ ▸ i₁.2) with | nil => exact absurd hC (hsaQ_ne _ (List.getElem_mem _)).1 | cons _ _ => simp [d₁, hC]
    have hhd2 : d₂ ∈ (saQ[i₂.1]'(hlenQ ▸ i₂.2)).head? := by cases hC : saQ[i₂.1]'(hlenQ ▸ i₂.2) with | nil => exact absurd hC (hsaQ_ne _ (List.getElem_mem _)).1 | cons _ _ => simp [d₂, hC]
    exact hsaQ_diff ⟨i₁.1, hlenQ ▸ i₁.2⟩ ⟨i₂.1, hlenQ ▸ i₂.2⟩ (fun h => hne (Fin.ext (congrArg (fun x : Fin saQ.length => x.1) h))) d₁ hhd1 d₂ hhd2
      ⟨cq, hcq_nz, fun t => by rw [hr1e t, hr2e t, h1c t, h2c t, hcq]; field_simp [hr1, hc1_nz]⟩
  have hproj_kgt1 : k ≠ 1 → ∃ m : ℕ, 2 ≤ m ∧ ∀ j : Fin partsBig.length, (Finset.univ.filter fun i => proj i = j).card = m := fun hk => by
    haveI : Fintype K_q := Fintype.ofFinite K_q; haveI : Fintype K_Q := Fintype.ofFinite K_Q
    let subU : Subgroup K_Qˣ := (Units.map (algebraMap K_q K_Q).toMonoidHom).range
    let Q_cos := K_Qˣ ⧸ subU
    haveI : Fintype Q_cos := Fintype.ofFinite Q_cos
    have hsub_card : Nat.card subU = p ^ f₀ - 1 := by
      have hinj : Function.Injective (Units.map (algebraMap K_q K_Q).toMonoidHom) := fun a b h =>
        Units.ext ((algebraMap K_q K_Q).injective (congrArg Units.val h))
      rw [Nat.card_congr (Equiv.ofBijective (fun x : K_qˣ => (⟨Units.map (algebraMap K_q K_Q).toMonoidHom x, ⟨x, rfl⟩⟩ : subU))
        ⟨fun _ _ h => hinj (congrArg Subtype.val h), fun ⟨_, ⟨x, rfl⟩⟩ => ⟨x, rfl⟩⟩).symm,
        Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, GaloisField.card p f₀ (by omega)]
    have hKQ_card : Nat.card K_Qˣ = p ^ dQ - 1 := by
      have hcard : Fintype.card K_Q = p ^ dQ := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p dQ (by omega)
      rw [Nat.card_eq_fintype_card, Fintype.card_units, hcard]
    have hcard_Qcos : 2 ≤ Fintype.card Q_cos := by
      have hmul : p ^ dQ - 1 = Fintype.card Q_cos * (p ^ f₀ - 1) := by
        simpa only [hsub_card, hKQ_card, Nat.card_eq_fintype_card] using
          (Subgroup.card_eq_card_quotient_mul_card_subgroup subU)
      have hlt : p ^ f₀ < p ^ dQ := by
        rw [hdQ_eq]
        exact Nat.pow_lt_pow_right hp.out.one_lt (lt_mul_of_one_lt_left (by omega : 0 < f₀) (by omega : 1 < k))
      by_contra hle
      push Not at hle
      have hle1 : Fintype.card Q_cos ≤ 1 := by omega
      have h1 : Fintype.card Q_cos * (p ^ f₀ - 1) ≤ 1 * (p ^ f₀ - 1) := Nat.mul_le_mul_right _ hle1
      have h2 : p ^ f₀ - 1 < p ^ dQ - 1 :=
        Nat.sub_lt_sub_right (Nat.one_le_iff_ne_zero.2 (pow_ne_zero f₀ hp.out.ne_zero)) hlt
      omega
    refine ⟨Fintype.card Q_cos, hcard_Qcos, fun j => ?_⟩
    let u0 : A := fun t => eF (coordsA ((saBig[j.1]'(hlenB ▸ j.2)).headD src0) t)
    have hu0_SA : u0 ∈ SA := by
      obtain ⟨u, hu, hιh⟩ := (hr0_spec _).1 (hheadB_r0 j).1
      have ha0_m : (saBig[j.1]'(hlenB ▸ j.2)).headD src0 ∈ a0 := (ha0_spec _).2 ⟨u, hιh⟩
      have heq : u0 = u := sub_eq_zero.1 (by by_contra hne; exact c2_tmul_ne_zero hne hw₀ (by rw [TensorProduct.sub_tmul, ← hcoordsA _ ha0_m, hιh, sub_self]))
      exact heq.symm ▸ hu
    have hu0_nz : u0 ≠ 0 := fun h0 => hSA_nz (h0 ▸ hu0_SA)
    let ptOf (c : K_Qˣ) : Fin f.natDegree := idxVec (ι.symm ((c.1 • u0) ⊗ₜ[GaloisField p f₀] (Pi.single ⟨0, by omega⟩ 1)))
    have hptOf_tmul : ∀ c : K_Qˣ,
        ι (vecIdx (ptOf c)) = (c.1 • u0) ⊗ₜ[GaloisField p f₀] (Pi.single ⟨0, by omega⟩ 1 : Fin b → GaloisField p f₀) :=
      fun c => by simp only [ptOf, hiv, AddEquiv.apply_symm_apply]
    have hptOf_r0 : ∀ c : K_Qˣ, ptOf c ∈ r0 := fun c =>
      (hr0_spec _).2 ⟨c.1 • u0, hSA_smul c.1 c.ne_zero u0 hu0_SA, hptOf_tmul c⟩
    have hptOf_vec : ∀ c : K_Qˣ, (fun t => eF (coordsA (ptOf c) t)) = c.1 • u0 := fun c => by
      have ha0_m : ptOf c ∈ a0 := (ha0_spec _).2 ⟨c.1 • u0, hptOf_tmul c⟩
      exact sub_eq_zero.1 (by by_contra hne; exact c2_tmul_ne_zero hne hw₀ (by rw [TensorProduct.sub_tmul, ← hcoordsA _ ha0_m, hptOf_tmul c, sub_self]))
    have hptOf_fibQ : ∀ c : K_Qˣ, ∃ i : Fin partsQ.length, fibArrQ.getD (ptOf c).1 none = some i.1 := fun c =>
      hsndQ.2.2.1 (ptOf c) ((hn0_spec _).2 ⟨c.1 • u0, w₀, hSA_smul c.1 c.ne_zero u0 hu0_SA, hWB_w0, hptOf_tmul c⟩)
    let fQ : K_Qˣ → Fin partsQ.length := fun c => Classical.choose (hptOf_fibQ c)
    have hfQ_spec : ∀ c : K_Qˣ, fibArrQ.getD (ptOf c).1 none = some (fQ c).1 := fun c => Classical.choose_spec (hptOf_fibQ c)
    have hfQ_proj : ∀ c : K_Qˣ, proj (fQ c) = j := fun c => by
      have h1 := hproj_all (ptOf c) (fQ c) (hfQ_spec c)
      have h2 : fibArrBig.getD (ptOf c).1 none = some j.1 :=
        (hfibB (ptOf c) ⟨j.1, hlenB ▸ j.2⟩).2 ⟨c.1 • u0, w₀, hSA_smul c.1 c.ne_zero u0 hu0_SA, hWB_w0, hptOf_tmul c,
          by simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨c.1, c.ne_zero, fun _ => rfl⟩⟩
      exact Fin.ext (Option.some.inj (h1.symm.trans h2))
    have hfQ_eq_iff : ∀ c₁ c₂ : K_Qˣ, fQ c₁ = fQ c₂ ↔ c₁⁻¹ * c₂ ∈ subU := fun c₁ c₂ => by
      constructor
      · intro heq
        obtain ⟨u1, w1, hu1, hw1, hι1, hq1⟩ := (hfibQ (ptOf c₁) ⟨(fQ c₁).1, hlenQ ▸ (fQ c₁).2⟩).1 (hfQ_spec c₁)
        obtain ⟨u2, w2, hu2, hw2, hι2, hq2⟩ := (hfibQ (ptOf c₂) ⟨(fQ c₁).1, hlenQ ▸ (fQ c₁).2⟩).1 (heq ▸ hfQ_spec c₂)
        simp only [↓reduceIte] at hq1 hq2
        obtain ⟨a1, ha1, h1a⟩ := hq1
        obtain ⟨a2, ha2, h2a⟩ := hq2
        have hsc : ∀ (c : K_Qˣ) (u : A) (w : B), w ∈ WB → ι (vecIdx (ptOf c)) = u ⊗ₜ[K_q] w →
            ∃ r : K_q, r ≠ 0 ∧ ∀ t, c.1 * u0 t = algebraMap K_q K_Q r * u t := fun c u w _ hι => by
          have huw : (c.1 • u0) ⊗ₜ[GaloisField p f₀] w₀ = u ⊗ₜ[K_q] w := (hptOf_tmul c).symm.trans hι
          have hv : c.1 • u0 ≠ 0 := fun h0 =>
            (smul_eq_zero.1 h0).elim c.ne_zero (fun h => hSA_nz (h ▸ hu0_SA))
          obtain ⟨r, hr, hu_eq, hw_eq⟩ := (c2_tmul_eq_tmul_iff hv hw₀).1 huw
          have hw0 : w ⟨0, by omega⟩ = r⁻¹ := by
            have h := congrFun hw_eq ⟨0, by omega⟩
            simpa [w₀] using h
          have h1 := congrFun hu_eq
          refine ⟨w ⟨0, by omega⟩, by rw [hw0]; exact inv_ne_zero hr, fun t => ?_⟩
          have ht : u t = algebraMap K_q K_Q r * (c.1 * u0 t) := by
            have h := h1 t
            rw [Pi.smul_apply, Pi.smul_apply, Algebra.smul_def, smul_eq_mul] at h
            exact h
          rw [hw0, ht, map_inv₀, ← mul_assoc, inv_mul_cancel₀ ((map_ne_zero _).2 hr), one_mul]
        obtain ⟨r1, hr1, hr1e⟩ := hsc c₁ u1 w1 hw1 hι1
        obtain ⟨r2, hr2, hr2e⟩ := hsc c₂ u2 w2 hw2 hι2
        obtain ⟨t0, ht0⟩ := hr0_nz _ (hheadB_r0 j).1
        have hh_nz : eF (coordsA ((saQ[(fQ c₁).1]'(hlenQ ▸ (fQ c₁).2)).headD src0) t0) ≠ 0 := fun h0 => by
          have h1 := hr1e t0
          rw [h1a t0, h0, mul_zero, mul_zero] at h1
          exact mul_ne_zero c₁.ne_zero ht0 h1
        have h1 := hr1e t0; rw [h1a t0] at h1
        have h2 := hr2e t0; rw [h2a t0] at h2
        have hmul_eq : (c₁.1⁻¹ * c₂.1) * (algebraMap K_q K_Q r1 * algebraMap K_q K_Q a1) *
              eF (coordsA ((saQ[(fQ c₁).1]'(hlenQ ▸ (fQ c₁).2)).headD src0) t0) =
            (algebraMap K_q K_Q r2 * algebraMap K_q K_Q a2) *
              eF (coordsA ((saQ[(fQ c₁).1]'(hlenQ ▸ (fQ c₁).2)).headD src0) t0) := by
          calc (c₁.1⁻¹ * c₂.1) * (algebraMap K_q K_Q r1 * algebraMap K_q K_Q a1) *
                eF (coordsA ((saQ[(fQ c₁).1]'(hlenQ ▸ (fQ c₁).2)).headD src0) t0)
              = c₁.1⁻¹ * (c₂.1 * (algebraMap K_q K_Q r1 *
                  (algebraMap K_q K_Q a1 * eF (coordsA ((saQ[(fQ c₁).1]'(hlenQ ▸ (fQ c₁).2)).headD src0) t0)))) := by ring
            _ = c₁.1⁻¹ * (c₂.1 * (c₁.1 * u0 t0)) := by rw [← h1]
            _ = c₂.1 * u0 t0 := by field_simp [c₁.ne_zero]
            _ = (algebraMap K_q K_Q r2 * algebraMap K_q K_Q a2) *
                eF (coordsA ((saQ[(fQ c₁).1]'(hlenQ ▸ (fQ c₁).2)).headD src0) t0) := by rw [h2, mul_assoc]
        have hcancel := mul_right_cancel₀ hh_nz hmul_eq
        have hne1 : algebraMap K_q K_Q r1 * algebraMap K_q K_Q a1 ≠ 0 :=
          mul_ne_zero ((map_ne_zero _).2 hr1) ((map_ne_zero _).2 ha1)
        refine ⟨Units.mk0 (r2 * a2 * (r1 * a1)⁻¹) (mul_ne_zero (mul_ne_zero hr2 ha2) (inv_ne_zero (mul_ne_zero hr1 ha1))), Units.ext ?_⟩
        rw [Units.coe_map, Units.val_mk0, Units.val_mul, Units.val_inv_eq_inv_val]
        have hmap : algebraMap K_q K_Q (r2 * a2 * (r1 * a1)⁻¹) * algebraMap K_q K_Q (r1 * a1)
            = algebraMap K_q K_Q r2 * algebraMap K_q K_Q a2 := by
          have hmap1 : algebraMap K_q K_Q (r2 * a2 * (r1 * a1)⁻¹) * algebraMap K_q K_Q (r1 * a1)
              = algebraMap K_q K_Q (r2 * a2) := by
            rw [show algebraMap K_q K_Q (r2 * a2 * (r1 * a1)⁻¹) * algebraMap K_q K_Q (r1 * a1)
                = algebraMap K_q K_Q ((r2 * a2 * (r1 * a1)⁻¹) * (r1 * a1)) from (map_mul _ _ _).symm]
            rw [show (r2 * a2 * (r1 * a1)⁻¹) * (r1 * a1) = r2 * a2 from by
              rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero hr1 ha1), mul_one]]
          exact hmap1.trans (map_mul _ _ _)
        have hB : algebraMap K_q K_Q (r1 * a1) ≠ 0 := (map_ne_zero _).2 (mul_ne_zero hr1 ha1)
        have h2 : (c₁.1⁻¹ * c₂.1) * algebraMap K_q K_Q (r1 * a1)
            = algebraMap K_q K_Q r2 * algebraMap K_q K_Q a2 := by
          rw [show algebraMap K_q K_Q (r1 * a1) = algebraMap K_q K_Q r1 * algebraMap K_q K_Q a1 from map_mul _ _ _]
          exact hcancel
        exact mul_right_cancel₀ hB (hmap.trans h2.symm)
      · rintro ⟨cq, hcq⟩
        have hceq : (c₂ : K_Q) = algebraMap K_q K_Q (cq : K_q) * (c₁ : K_Q) := by
          have h : (algebraMap K_q K_Q).toMonoidHom (cq : K_q) = (c₁ : K_Q)⁻¹ * (c₂ : K_Q) := by
            have h := congrArg (fun u : K_Qˣ => (u : K_Q)) hcq
            simpa only [Units.coe_map, Units.val_mul, Units.val_inv_eq_inv_val] using h
          have h1 : (c₁ : K_Q) * (algebraMap K_q K_Q).toMonoidHom (cq : K_q) = (c₂ : K_Q) :=
            (congrArg (fun x : K_Q => (c₁ : K_Q) * x) h).trans (mul_inv_cancel_left₀ c₁.ne_zero (c₂ : K_Q))
          have h' : (c₁ : K_Q) * algebraMap K_q K_Q (cq : K_q) = (c₂ : K_Q) := h1
          calc (c₂ : K_Q) = (c₁ : K_Q) * algebraMap K_q K_Q (cq : K_q) := h'.symm
            _ = algebraMap K_q K_Q (cq : K_q) * (c₁ : K_Q) := mul_comm _ _
        obtain ⟨u1, w1, hu1, hw1, hι1, hq1⟩ := (hfibQ (ptOf c₁) ⟨(fQ c₁).1, hlenQ ▸ (fQ c₁).2⟩).1 (hfQ_spec c₁)
        simp only [↓reduceIte] at hq1
        obtain ⟨a1, ha1, h1a⟩ := hq1
        have hι1' : (c₁.1 • u0) ⊗ₜ[K_q] (Pi.single ⟨0, by omega⟩ 1 : Fin b → GaloisField p f₀) = u1 ⊗ₜ[K_q] w1 := by
          rw [← hptOf_tmul c₁, hι1]
        have hmem : fibArrQ.getD (ptOf c₂).1 none = some (fQ c₁).1 := by
          refine (hfibQ (ptOf c₂) ⟨(fQ c₁).1, hlenQ ▸ (fQ c₁).2⟩).2 ⟨algebraMap K_q K_Q cq.1 • u1, w1, ?_, hw1, ?_, ?_⟩
          · exact hSA_smul _ ((map_ne_zero _).2 cq.ne_zero) u1 hu1
          · rw [hptOf_tmul c₂, hceq, mul_smul, ← TensorProduct.smul_tmul', hι1', TensorProduct.smul_tmul']
          · simp only [↓reduceIte]
            exact ⟨cq.1 * a1, mul_ne_zero cq.ne_zero ha1, fun t => by
              rw [Pi.smul_apply, h1a t, smul_eq_mul, map_mul, mul_assoc]⟩
        exact Fin.ext (Option.some.inj (hmem.symm.trans (hfQ_spec c₂)))
    let toFib : Q_cos → {i : Fin partsQ.length // proj i = j} :=
      Quotient.lift (fun c => ⟨fQ c, hfQ_proj c⟩) fun c₁ c₂ hrel =>
        Subtype.ext ((hfQ_eq_iff c₁ c₂).2 ((QuotientGroup.leftRel_apply (s := subU)).1 hrel))
    have htoFib_bij : Function.Bijective toFib := by
      refine ⟨fun x₁ x₂ h => ?_, fun ⟨i, hi⟩ => ?_⟩
      · induction x₁ using Quotient.inductionOn with | h c₁ =>
        induction x₂ using Quotient.inductionOn with | h c₂ =>
          exact Quotient.sound ((QuotientGroup.leftRel_apply (s := subU)).2 ((hfQ_eq_iff c₁ c₂).1 (congrArg Subtype.val h)))
      · let d := (saQ[i.1]'(hlenQ ▸ i.2)).headD src0
        have hB_d : fibArrBig.getD d.1 none = some j.1 := by rw [hproj_spec i, hi]
        obtain ⟨u, w, huSA, hw, hιd, hB_c⟩ := (hfibB d ⟨j.1, hlenB ▸ j.2⟩).1 hB_d
        simp only [Bool.false_eq_true, ↓reduceIte] at hB_c
        obtain ⟨c, hc, hce⟩ := hB_c
        have hd_a0 : d ∈ a0 := by
          obtain ⟨u', _, hι'⟩ := (hr0_spec d).1 (hheadQ_r0 i).1
          exact (ha0_spec d).2 ⟨u', hι'⟩
        have huw : u ⊗ₜ[K_q] w = (fun i => eF (coordsA d i)) ⊗ₜ[K_q] w₀ := by
          rw [← hιd, hcoordsA d hd_a0]
        have hu_nz : u ≠ 0 := fun h0 => hSA_nz (h0 ▸ huSA)
        have hw_nz : w ≠ 0 := fun h0 => hWB_nz (h0 ▸ hw)
        obtain ⟨r, hr, hu_eq, hw_eq⟩ := (c2_tmul_eq_tmul_iff hu_nz hw_nz).1 huw
        have hw0 : w ⟨0, by omega⟩ = r := by
          have h := congrFun hw_eq ⟨0, by omega⟩
          simp only [Pi.smul_apply, w₀, Pi.single_eq_same, smul_eq_mul, one_mul] at h
          calc w ⟨0, by omega⟩ = r * (r⁻¹ * w ⟨0, by omega⟩) := by rw [← mul_assoc, mul_inv_cancel₀ hr, one_mul]
            _ = r * 1 := by rw [← h]
            _ = r := mul_one r
        have hw0_nz : w ⟨0, by omega⟩ ≠ 0 := fun h0 => hr (by rw [← hw0, h0])
        let cu : K_Qˣ := Units.mk0 (algebraMap K_q K_Q (w ⟨0, by omega⟩) * c) (mul_ne_zero ((map_ne_zero _).2 hw0_nz) hc)
        refine ⟨Quotient.mk'' cu, Subtype.ext ?_⟩
        have hpt_eq : ptOf cu = d := by
          have hvec : (cu.1 • u0) = (fun i => eF (coordsA d i)) := by
            funext t
            have hcu : (cu : K_Q) = algebraMap K_q K_Q r * c := by rw [Units.val_mk0, hw0]
            have h2 : eF (coordsA d t) = algebraMap K_q K_Q r * (c * u0 t) := by
              have h := congrFun hu_eq t
              rw [Pi.smul_apply, Algebra.smul_def] at h
              rw [hce t] at h
              exact h
            rw [Pi.smul_apply, hcu, smul_eq_mul, h2]
            ring
          have h1 : ι (vecIdx (ptOf cu)) = ι (vecIdx d) := by
            have h1' : (cu.1 • u0) ⊗ₜ[GaloisField p f₀] (Pi.single ⟨0, by omega⟩ 1 : Fin b → GaloisField p f₀)
                = (fun i => eF (coordsA d i)) ⊗ₜ[GaloisField p f₀] (Pi.single ⟨0, by omega⟩ 1 : Fin b → GaloisField p f₀) := by
              rw [hvec]
            rw [hptOf_tmul cu, hcoordsA d hd_a0]
            exact h1'
          exact (hvi _).symm.trans (by rw [ι.injective h1, hvi])
        have h2 := hfQ_spec cu
        rw [hpt_eq, (hheadQ_r0 i).2] at h2
        exact Fin.ext (Option.some.inj h2).symm
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr (Equiv.ofBijective toFib htoFib_bij)).symm
  -- 6. Prove `2 ≤ partsBig.length`, `IsPreprimitive actB_G0.range`, `IsPreprimitive actB.range`, AND `partsBig.length ^ 8 < Nat.card actB.range`!
  let vecA (x : Fin f.natDegree) : A := fun t => eF (coordsA x t)
  have hsaBig_head_nz : ∀ j : Fin partsBig.length, vecA ((saBig[j.1]'(hlenB ▸ j.2)).headD src0) ≠ 0 := fun j h0 => by
    obtain ⟨t, ht⟩ := hr0_nz _ (hheadB_r0 j).1; exact ht (congrFun h0 t)
  let ptOfIdx : Fin partsBig.length → ℙ K_Q A := fun j =>
    Projectivization.mk K_Q (vecA ((saBig[j.1]'(hlenB ▸ j.2)).headD src0)) (hsaBig_head_nz j)
  have hpt_inj : Function.Injective ptOfIdx := fun j₁ j₂ h => by
    by_contra hne
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).1 h
    have hh1 : (saBig[j₁.1]'(hlenB ▸ j₁.2)).headD src0 ∈ (saBig[j₁.1]'(hlenB ▸ j₁.2)).head? := by
      cases hC : saBig[j₁.1]'(hlenB ▸ j₁.2) with | nil => exact absurd hC (hsaBig_ne _ (List.getElem_mem _)).1 | cons _ _ => simp
    have hh2 : (saBig[j₂.1]'(hlenB ▸ j₂.2)).headD src0 ∈ (saBig[j₂.1]'(hlenB ▸ j₂.2)).head? := by
      cases hC : saBig[j₂.1]'(hlenB ▸ j₂.2) with | nil => exact absurd hC (hsaBig_ne _ (List.getElem_mem _)).1 | cons _ _ => simp
    exact hsaBig_diff ⟨j₂.1, hlenB ▸ j₂.2⟩ ⟨j₁.1, hlenB ▸ j₁.2⟩ (fun h' => hne (Fin.ext (congrArg Fin.val h').symm)) _ hh2 _ hh1
      ⟨c.1, c.ne_zero, fun t => (congrFun hc t).symm⟩
  -- Build `G₀' ≤ GammaL K_q (A ⊗ B)` and `ρA : G₀' →* Perm (ℙ K_Q A)` + `ρB : G₀' →* Perm (ℙ K_q B)` to invoke `c2_card_H0_gt_pow8`!
  let φ : Fin f.natDegree ≃ (Fin e → ZMod p) := { toFun := vecIdx, invFun := idxVec, left_inv := hvi, right_inv := hiv }
  let G₀' := ((G₀.map (GalLab f ℓ).subtype).map (permCongrHom φ).toMonoidHom).map (permCongrHom ι.toEquiv).toMonoidHom
  have hG₀'_elem : ∀ g : G₀, ι.toEquiv.permCongr (φ.permCongr g.1.1) = ι.toEquiv.permCongr (c2LinPartHom hvi hiv hAGL g.1) := fun g => by
    refine congrArg (fun x => ι.toEquiv.permCongr x) ?_
    apply Equiv.ext
    intro v
    rw [Equiv.permCongr_apply, c2LinPartHom_apply]
    rw [show φ.symm v = idxVec v from rfl]
    rw [show φ (g.1.1 (idxVec v)) = vecIdx (g.1.1 (idxVec v)) from rfl]
    have hg2 : g.1.1 src0 = src0 := g.2
    rw [← hsrc0_zero, hvi, hg2, hsrc0_zero, sub_zero]
  have hG₀'_iff : ∀ L : Perm (TensorProduct K_q A B), L ∈ G₀' ↔
      ∃ g : G₀, ι.toEquiv.permCongr (c2LinPartHom hvi hiv hAGL g.1) = L := fun L => by
    constructor
    · intro hL
      obtain ⟨x, hx, hLx⟩ := (Subgroup.mem_map).1 hL
      obtain ⟨y, hy, hxy⟩ := (Subgroup.mem_map).1 hx
      obtain ⟨g, hg0, hgy⟩ := (Subgroup.mem_map).1 hy
      refine ⟨⟨g, hg0⟩, ?_⟩
      rw [← hLx, ← hxy, ← hgy]
      exact (hG₀'_elem ⟨g, hg0⟩).symm
    · rintro ⟨g, rfl⟩
      refine (Subgroup.mem_map).2 ⟨(permCongrHom φ) ((GalLab f ℓ).subtype g.1), ?_, ?_⟩
      · exact (Subgroup.mem_map).2 ⟨(GalLab f ℓ).subtype g.1, (Subgroup.mem_map).2 ⟨g.1, g.2, rfl⟩, rfl⟩
      · exact hG₀'_elem g
  have hG₀'_add : ∀ L ∈ G₀', ∀ t₁ t₂, (L : Perm _) (t₁ + t₂) = L t₁ + L t₂ := fun L hL => by
    obtain ⟨g, rfl⟩ := (hG₀'_iff L).1 hL
    intro t₁ t₂
    show ι (c2LinPartHom hvi hiv hAGL g.1 (ι.symm (t₁ + t₂))) =
      ι (c2LinPartHom hvi hiv hAGL g.1 (ι.symm t₁)) + ι (c2LinPartHom hvi hiv hAGL g.1 (ι.symm t₂))
    rw [map_add, c2LinPartHom_add, map_add]
  have hG₀'_split : ∀ L ∈ G₀', ∃ (σ : K_Q ≃+* K_Q) (σB : K_q ≃+* K_q) (gA : Perm A) (gB : Perm B),
      (∀ c, algebraMap K_q K_Q (σB c) = σ (algebraMap K_q K_Q c)) ∧
      (∀ u₁ u₂, gA (u₁ + u₂) = gA u₁ + gA u₂) ∧ (∀ (c : K_Q) u, gA (c • u) = σ c • gA u) ∧
      (∀ w₁ w₂, gB (w₁ + w₂) = gB w₁ + gB w₂) ∧ (∀ (c : K_q) w, gB (c • w) = σB c • gB w) ∧
      ∀ u w, (L : Perm _) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w := fun L hL => by
    obtain ⟨g, rfl⟩ := (hG₀'_iff L).1 hL; obtain ⟨σ, σB, gA, gB, hσc, haA, hsA, haB, hsB, _, _, htm⟩ := hG_split g.1
    exact ⟨σ, σB, gA, gB, hσc, haA, hsA, haB, hsB, htm⟩
  have hG₀'_big : (p ^ dQ) ^ (7 * a₀ * b) < Nat.card G₀' := by
    have hG_trans : MulAction.IsPretransitive (GalLab f ℓ) (Fin f.natDegree) := ⟨fun x y =>
      ⟨⟨_, hV_in (fun k => vecIdx y k - vecIdx x k)⟩, by
        change idxVec (vecIdx x + fun k => vecIdx y k - vecIdx x k) = y
        have : (vecIdx x + fun k => vecIdx y k - vecIdx x k) = vecIdx y := funext fun k => add_sub_cancel _ _
        rw [this, hvi]⟩⟩
    have hG_card : Nat.card (GalLab f ℓ) = f.natDegree * Nat.card G₀ := by
      have horb : Nat.card (GalLab f ℓ) =
          Nat.card (MulAction.orbit (GalLab f ℓ) src0) * Nat.card (MulAction.stabilizer (GalLab f ℓ) src0) := by
        rw [← Nat.card_prod]
        exact (Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (GalLab f ℓ) src0)).symm
      have huniv : MulAction.orbit (GalLab f ℓ) src0 = Set.univ := Set.eq_univ_iff_forall.2 fun y =>
        let ⟨g, hg'⟩ := MulAction.exists_smul_eq (GalLab f ℓ) src0 y; ⟨g, hg'⟩
      rw [horb, huniv]
      congr 1
      rw [Nat.card_congr (Equiv.Set.univ (Fin f.natDegree)), Nat.card_eq_fintype_card, Fintype.card_fin]
    have hG₀'_card : Nat.card G₀' = Nat.card G₀ :=
      (Nat.card_congr (Equiv.ofBijective (fun g : G₀ => (⟨ι.toEquiv.permCongr (φ.permCongr g.1.1), (hG₀'_iff _).2 ⟨g, (hG₀'_elem g).symm⟩⟩ : G₀'))
        ⟨fun _ _ h => Subtype.ext (Subtype.ext (φ.permCongr.injective (ι.toEquiv.permCongr.injective (congrArg Subtype.val h)))),
         fun ⟨L, hL⟩ => let ⟨g, hg⟩ := (hG₀'_iff L).1 hL; ⟨g, Subtype.ext ((hG₀'_elem g).trans hg)⟩⟩)).symm
    rw [hG₀'_card]
    have hmul : f.natDegree * (p ^ dQ) ^ (7 * a₀ * b) < f.natDegree * Nat.card G₀ := by
      rw [← hG_card]
      have hnQ : f.natDegree = (p ^ dQ) ^ (a₀ * b) := by rw [hn, he_eq, pow_mul]; ring_nf
      have : f.natDegree * (p ^ dQ) ^ (7 * a₀ * b) = f.natDegree ^ 8 := by
        rw [hnQ]
        have h1 : a₀ * b + 7 * a₀ * b = a₀ * b * 8 := by ring
        calc (p ^ dQ) ^ (a₀ * b) * (p ^ dQ) ^ (7 * a₀ * b)
            = (p ^ dQ) ^ (a₀ * b + 7 * a₀ * b) := (pow_add _ _ _).symm
          _ = (p ^ dQ) ^ (a₀ * b * 8) := by rw [h1]
          _ = ((p ^ dQ) ^ (a₀ * b)) ^ 8 := pow_mul (p ^ dQ) (a₀ * b) 8
      rw [this]; exact hG_big
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hρAB_ex : ∀ g : G₀', ∃ (pA : Perm (ℙ K_Q A)) (pB : Perm (ℙ K_q B)),
      ∀ gA gB (hgA : gA ∈ GammaL K_Q A) (hgB : gB ∈ GammaL K_q B),
        (∀ u w, (g.1 : Perm _) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w) →
        pA = projHom K_Q A ⟨gA, hgA⟩ ∧ pB = projHom K_q B ⟨gB, hgB⟩ := fun g => by
    obtain ⟨σ, σB, gA0, gB0, _, haA, hsA, haB, hsB, htm0⟩ := hG₀'_split g.1 g.2
    refine ⟨projHom K_Q A ⟨gA0, ⟨σ, haA, hsA⟩⟩, projHom K_q B ⟨gB0, ⟨σB, haB, hsB⟩⟩, ?_⟩
    intro gA gB hgA hgB htm
    obtain ⟨c, hc, hcA, hcB⟩ := c2_tensor_factor_unique (a₀ := a₀) (b := b) (K_q := K_q) (K_Q := K_Q)
      (by omega) (by omega) haA haB (fun u w => (htm0 u w).symm.trans (htm u w))
    constructor
    · ext P
      induction P using Projectivization.ind with
      | h v hv =>
        change projPerm ⟨gA0, ⟨σ, haA, hsA⟩⟩ (Projectivization.mk K_Q v hv)
          = projPerm ⟨gA, hgA⟩ (Projectivization.mk K_Q v hv)
        change Projectivization.mk K_Q (gA0 v) _ = Projectivization.mk K_Q (gA v) _
        refine (Projectivization.mk_eq_mk_iff' K_Q (gA0 v) (gA v) _ _).2 ⟨(algebraMap K_q K_Q c)⁻¹, ?_⟩
        rw [hcA v, smul_smul, inv_mul_cancel₀ ((map_ne_zero _).2 hc), one_smul]
    · ext P
      induction P using Projectivization.ind with
      | h v hv =>
        change projPerm ⟨gB0, ⟨σB, haB, hsB⟩⟩ (Projectivization.mk K_q v hv)
          = projPerm ⟨gB, hgB⟩ (Projectivization.mk K_q v hv)
        change Projectivization.mk K_q (gB0 v) _ = Projectivization.mk K_q (gB v) _
        refine (Projectivization.mk_eq_mk_iff' K_q (gB0 v) (gB v) _ _).2 ⟨c, ?_⟩
        rw [hcB v, smul_smul, mul_inv_cancel₀ hc, one_smul]
  let ρA_f : G₀' → Perm (ℙ K_Q A) := fun g => Classical.choose (hρAB_ex g)
  let ρB_f : G₀' → Perm (ℙ K_q B) := fun g => Classical.choose (Classical.choose_spec (hρAB_ex g))
  have hcompat : ∀ (g : G₀') gA gB (hgA : gA ∈ GammaL K_Q A) (hgB : gB ∈ GammaL K_q B),
      (∀ u w, (g.1 : Perm _) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w) →
      ρA_f g = projHom K_Q A ⟨gA, hgA⟩ ∧ ρB_f g = projHom K_q B ⟨gB, hgB⟩ :=
    fun g => Classical.choose_spec (Classical.choose_spec (hρAB_ex g))
  let ρA : G₀' →* Perm (ℙ K_Q A) :=
    { toFun := ρA_f
      map_one' := (hcompat 1 1 1 (GammaL K_Q A).one_mem (GammaL K_q B).one_mem (fun _ _ => rfl)).1.trans (map_one _)
      map_mul' := fun g₁ g₂ => by
        obtain ⟨σ₁, σB₁, gA₁, gB₁, _, haA₁, hsA₁, haB₁, hsB₁, htm₁⟩ := hG₀'_split g₁.1 g₁.2
        obtain ⟨σ₂, σB₂, gA₂, gB₂, _, haA₂, hsA₂, haB₂, hsB₂, htm₂⟩ := hG₀'_split g₂.1 g₂.2
        have hgA12 : gA₁ * gA₂ ∈ GammaL K_Q A := (GammaL K_Q A).mul_mem ⟨σ₁, haA₁, hsA₁⟩ ⟨σ₂, haA₂, hsA₂⟩
        have hgB12 : gB₁ * gB₂ ∈ GammaL K_q B := (GammaL K_q B).mul_mem ⟨σB₁, haB₁, hsB₁⟩ ⟨σB₂, haB₂, hsB₂⟩
        have htm12 : ∀ u w, ((g₁ * g₂).1 : Perm _) (u ⊗ₜ[K_q] w) = (gA₁ * gA₂) u ⊗ₜ[K_q] (gB₁ * gB₂) w :=
          fun u w => by change g₁.1 (g₂.1 _) = _; rw [htm₂, htm₁]; rfl
        rw [(hcompat (g₁ * g₂) _ _ hgA12 hgB12 htm12).1]
        change projHom K_Q A (⟨gA₁, ⟨σ₁, haA₁, hsA₁⟩⟩ * ⟨gA₂, ⟨σ₂, haA₂, hsA₂⟩⟩) = _
        rw [map_mul, ← (hcompat g₁ _ _ ⟨σ₁, haA₁, hsA₁⟩ ⟨σB₁, haB₁, hsB₁⟩ htm₁).1,
          ← (hcompat g₂ _ _ ⟨σ₂, haA₂, hsA₂⟩ ⟨σB₂, haB₂, hsB₂⟩ htm₂).1] }
  let ρB : G₀' →* Perm (ℙ K_q B) :=
    { toFun := ρB_f
      map_one' := (hcompat 1 1 1 (GammaL K_Q A).one_mem (GammaL K_q B).one_mem (fun _ _ => rfl)).2.trans (map_one _)
      map_mul' := fun g₁ g₂ => by
        obtain ⟨σ₁, σB₁, gA₁, gB₁, _, haA₁, hsA₁, haB₁, hsB₁, htm₁⟩ := hG₀'_split g₁.1 g₁.2
        obtain ⟨σ₂, σB₂, gA₂, gB₂, _, haA₂, hsA₂, haB₂, hsB₂, htm₂⟩ := hG₀'_split g₂.1 g₂.2
        have hgA12 : gA₁ * gA₂ ∈ GammaL K_Q A := (GammaL K_Q A).mul_mem ⟨σ₁, haA₁, hsA₁⟩ ⟨σ₂, haA₂, hsA₂⟩
        have hgB12 : gB₁ * gB₂ ∈ GammaL K_q B := (GammaL K_q B).mul_mem ⟨σB₁, haB₁, hsB₁⟩ ⟨σB₂, haB₂, hsB₂⟩
        have htm12 : ∀ u w, ((g₁ * g₂).1 : Perm _) (u ⊗ₜ[K_q] w) = (gA₁ * gA₂) u ⊗ₜ[K_q] (gB₁ * gB₂) w :=
          fun u w => by change g₁.1 (g₂.1 _) = _; rw [htm₂, htm₁]; rfl
        rw [(hcompat (g₁ * g₂) _ _ hgA12 hgB12 htm12).2]
        change projHom K_q B (⟨gB₁, ⟨σB₁, haB₁, hsB₁⟩⟩ * ⟨gB₂, ⟨σB₂, haB₂, hsB₂⟩⟩) = _
        rw [map_mul, ← (hcompat g₁ _ _ ⟨σ₁, haA₁, hsA₁⟩ ⟨σB₁, haB₁, hsB₁⟩ htm₁).2,
          ← (hcompat g₂ _ _ ⟨σ₂, haA₂, hsA₂⟩ ⟨σB₂, haB₂, hsB₂⟩ htm₂).2] }
  have hH0_big : Nat.card (ℙ K_Q A) ^ 8 < Nat.card ρA.range :=
    c2_card_H0_gt_pow8 hf0 hdQ1 hfdQ ha0_14 hb h6b alg hG₀'_big hG₀'_add hG₀'_split ρA ρB hcompat
  let toG0' (g : G₀) : G₀' := ⟨ι.toEquiv.permCongr (c2LinPartHom hvi hiv hAGL g.1), (hG₀'_iff _).2 ⟨g, rfl⟩⟩
  have hact_pt : ∀ (g : G₀) (j : Fin partsBig.length),
      ptOfIdx (actB_G0 g j) = ρA (toG0' g) (ptOfIdx j) := fun g j => by
    let d := (saBig[j.1]'(hlenB ▸ j.2)).headD src0
    obtain ⟨σ, σB, gA, gB, _, haA, hsA, haB, hsB, htm⟩ := hG₀'_split _ (toG0' g).2
    have hd_a0 : d ∈ a0 := by obtain ⟨u, _, hι⟩ := (hr0_spec d).1 (hheadB_r0 j).1; exact (ha0_spec d).2 ⟨u, hι⟩
    have hιgd : ι (vecIdx (g.1.1 d)) = gA (vecA d) ⊗ₜ[K_q] gB w₀ := by
      have h1 := c2LinPartHom_diff hvi hiv hAGL g.1 src0 d
      have hg2 : (↑↑g : Perm (Fin f.natDegree)) src0 = src0 := by
        have h := (MulAction.mem_stabilizer_iff).1 g.2
        simpa only [Subgroup.smul_def, Equiv.Perm.smul_def] using h
      rw [hsrc0_zero, hg2, hsrc0_zero, sub_zero, sub_zero] at h1
      have h2 := htm (vecA d) w₀; rw [← hcoordsA d hd_a0] at h2
      simpa [toG0', Equiv.permCongr_apply, h1] using h2
    have hfib_gd := hactB_G0_fib g d j (hheadB_r0 j).2
    obtain ⟨u', w', _, hw', hιgd', hsc⟩ := (hfibB (g.1.1 d) ⟨(actB_G0 g j).1, hlenB ▸ (actB_G0 g j).2⟩).1 hfib_gd
    simp only [Bool.false_eq_true, ↓reduceIte] at hsc; obtain ⟨c, hc, hce⟩ := hsc
    have hgB0 : gB 0 = 0 := add_left_cancel (a := gB 0) (by have := haB 0 0; rw [add_zero] at this; rw [add_zero]; exact this.symm)
    have hgw_nz : gB w₀ ≠ 0 := fun h0 => hw₀ (gB.injective (h0.trans hgB0.symm))
    have hm := congrArg (c2MatTensorEquiv a₀ b).symm (hιgd.symm.trans hιgd')
    obtain ⟨m1, hm1⟩ : ∃ m, w' m ≠ 0 := by
      by_contra h; push Not at h
      exact hWB_nz (by rw [funext h] at hw'; exact hw')
    have hgm1 : gB w₀ m1 ≠ 0 := fun h0 => by
      obtain ⟨t1, ht1⟩ : ∃ t, u' t ≠ 0 := by by_contra h; push Not at h; exact hSA_nz (by
        have := (hfibB (g.1.1 d) ⟨(actB_G0 g j).1, hlenB ▸ (actB_G0 g j).2⟩).1 hfib_gd
        -- `c ≠ 0` and `vecA head ≠ 0`!
        obtain ⟨t2, ht2⟩ : ∃ t, vecA ((saBig[(actB_G0 g j).1]'(hlenB ▸ (actB_G0 g j).2)).headD src0) t ≠ 0 :=
          hr0_nz _ (hheadB_r0 (actB_G0 g j)).1
        exact absurd (by
          have h2 := h t2
          rw [hce t2] at h2
          exact (mul_eq_zero.1 h2).resolve_left hc) ht2)
      have h1 := congrFun (congrFun hm t1) m1
      rw [c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul, h0, map_zero, zero_mul] at h1
      exact mul_ne_zero ((map_ne_zero _).2 hm1) ht1 h1.symm
    change ptOfIdx ((actB_G0 g) j) = ρA_f (toG0' g) (ptOfIdx j)
    rw [(hcompat (toG0' g) gA gB ⟨σ, haA, hsA⟩ ⟨σB, haB, hsB⟩ htm).1]
    change Projectivization.mk K_Q (vecA _) _ = Projectivization.mk K_Q (gA (vecA d)) _
    refine (Projectivization.mk_eq_mk_iff K_Q (vecA _) (gA (vecA d)) _ _).2
      ⟨Units.mk0 (c⁻¹ * (algebraMap K_q K_Q (w' m1))⁻¹ * algebraMap K_q K_Q (gB w₀ m1))
      (mul_ne_zero (mul_ne_zero (inv_ne_zero hc) (inv_ne_zero ((map_ne_zero _).2 hm1))) ((map_ne_zero _).2 hgm1)), funext fun t => ?_⟩
    have h1 := congrFun (congrFun hm t) m1; rw [c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul, hce t] at h1
    change (c⁻¹ * (algebraMap K_q K_Q (w' m1))⁻¹ * algebraMap K_q K_Q (gB w₀ m1)) * gA (vecA d) t = vecA _ t
    calc (c⁻¹ * (algebraMap K_q K_Q (w' m1))⁻¹ * algebraMap K_q K_Q (gB w₀ m1)) * gA (vecA d) t
        = c⁻¹ * ((algebraMap K_q K_Q (w' m1))⁻¹ *
            (algebraMap K_q K_Q (gB w₀ m1) * gA (vecA d) t)) := by ring
      _ = c⁻¹ * ((algebraMap K_q K_Q (w' m1))⁻¹ *
            (algebraMap K_q K_Q (w' m1) * (c * vecA _ t))) := by conv_lhs => rw [h1]
      _ = vecA _ t := by
        field_simp [hc, (map_ne_zero _).2 hm1]; rfl
  -- Helper: transport `IsPreprimitive` along an equivariant bijection `e : Fin partsBig.length ≃ Ω` when a subgroup of `ρA(G₀')` acts preprimitively on `Ω`!
  have hprim_and_big : 2 ≤ partsBig.length ∧ IsPreprimitive actB_G0.range (Fin partsBig.length) ∧
      partsBig.length ^ 8 < Nat.card actB.range := by
    -- Helper: `ρA(toG0' g)` is faithful on `ptOfIdx` whenever `SA` satisfies `hSA_conn` and spans `A`!
    have hcard_from_faith : (∀ g : G₀, actB_G0 g = 1 → ρA (toG0' g) = 1) →
        partsBig.length ^ 8 < Nat.card actB.range := fun hfaith => by
      have hle_pt : partsBig.length ≤ Nat.card (ℙ K_Q A) := by
        simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective ptOfIdx hpt_inj
      have hle_rg : Nat.card ρA.range ≤ Nat.card actB_G0.range := by
        -- Surjection `actB_G0.range → ρA.range` via `actB_G0 g ↦ ρA (toG0' g)` (well-defined by `hfaith`!)
        have hwd : ∀ g₁ g₂ : G₀, actB_G0 g₁ = actB_G0 g₂ → ρA (toG0' g₁) = ρA (toG0' g₂) := fun g₁ g₂ h => by
          have h1 : actB_G0 (g₁⁻¹ * g₂) = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
          have h2 := hfaith (g₁⁻¹ * g₂) h1
          have h3 : toG0' (g₁⁻¹ * g₂) = (toG0' g₁)⁻¹ * toG0' g₂ := by
            apply Subtype.ext
            simp only [toG0']
            change ι.toEquiv.permCongrHom ((c2LinPartHom hvi hiv hAGL) (↑(g₁⁻¹ * g₂)))
                = (ι.toEquiv.permCongrHom ((c2LinPartHom hvi hiv hAGL) (↑g₁)))⁻¹ *
                  ι.toEquiv.permCongrHom ((c2LinPartHom hvi hiv hAGL) (↑g₂))
            rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, map_mul, map_inv]
          rw [h3, map_mul, map_inv] at h2; exact inv_mul_eq_one.1 h2
        let fMap : actB_G0.range → ρA.range := fun x => ⟨ρA (toG0' x.2.choose), ⟨toG0' x.2.choose, rfl⟩⟩
        have hsurj : Function.Surjective fMap := by
          rintro ⟨_, ⟨L, rfl⟩⟩; obtain ⟨g, hg⟩ := (hG₀'_iff L.1).1 L.2
          have hLeq : L = toG0' g := Subtype.ext hg.symm
          refine ⟨⟨actB_G0 g, ⟨g, rfl⟩⟩, Subtype.ext ?_⟩
          exact (hwd _ g (Classical.choose_spec (show actB_G0 g ∈ actB_G0.range from ⟨g, rfl⟩))).trans (congrArg ρA hLeq.symm)
        haveI : Fintype actB_G0.range := Fintype.ofFinite _; haveI : Fintype ρA.range := Fintype.ofFinite _
        exact Nat.card_le_card_of_injective (Function.surjInv hsurj) (Function.injective_surjInv hsurj)
      have hle_actB : Nat.card actB_G0.range ≤ Nat.card actB.range :=
        Nat.card_le_card_of_injective (Subgroup.inclusion (by rintro _ ⟨g, rfl⟩; exact ⟨g.1, rfl⟩))
          (Subgroup.inclusion_injective _)
      exact lt_of_le_of_lt (Nat.pow_le_pow_left hle_pt 8) (hH0_big.trans_le (hle_rg.trans hle_actB))
    -- Helper: `actB_G0` contains `PX` via `hX_in`!
    have hX_to_G0 : ∀ x ∈ X, ∃ g : G₀, ∀ u w, (toG0' g).1 (u ⊗ₜ[K_q] w) = x u ⊗ₜ[K_q] w := fun x hx => by
      obtain ⟨g, hg0, hgx⟩ := hX_in x hx
      refine ⟨⟨g, hg0⟩, fun u w => ?_⟩
      have h1 := c2LinPartHom_diff hvi hiv hAGL g src0 (idxVec (ι.symm (u ⊗ₜ[K_q] w)))
      rw [hsrc0_zero, hg0, hsrc0_zero, sub_zero, hiv, sub_zero] at h1
      change ι (c2LinPartHom hvi hiv hAGL g (ι.symm (u ⊗ₜ[K_q] w))) = x u ⊗ₜ[K_q] w
      exact (congrArg ι h1).trans (hgx u w)
    -- Helper: transport `IsPreprimitive` when `PX_S ≤ actB_G0.range` via `e : Fin partsBig.length ≃ Ω`!
    have hprim_of_le : ∀ {Ω : Type} (e : Fin partsBig.length ≃ Ω) (H_S : Subgroup (Perm Ω)),
        IsPreprimitive H_S Ω →
        (∀ πs ∈ H_S, ∃ g : G₀, ∀ j : Fin partsBig.length, e (actB_G0 g j) = πs (e j)) →
        IsPreprimitive actB_G0.range (Fin partsBig.length) := fun {Ω} e H_S hprimH hcov => by
      haveI : MulAction.IsPretransitive actB_G0.range (Fin partsBig.length) := ⟨fun j₁ j₂ => by
        obtain ⟨⟨πs, hπs⟩, h12⟩ := hprimH.toIsPretransitive.exists_smul_eq (e j₁) (e j₂)
        obtain ⟨g, hg⟩ := hcov πs hπs
        exact ⟨⟨actB_G0 g, ⟨g, rfl⟩⟩, e.injective ((hg j₁).trans h12)⟩⟩
      refine { toIsPretransitive := inferInstance, isTrivialBlock_of_isBlock := fun {S} hS => ?_ }
      have hblk : MulAction.IsBlock H_S (e '' S) := by
        rw [MulAction.isBlock_iff_smul_eq_or_disjoint]
        rintro ⟨πs, hπs⟩
        obtain ⟨g, hg⟩ := hcov πs hπs
        rcases hS.smul_eq_or_disjoint ⟨actB_G0 g, ⟨g, rfl⟩⟩ with heq | hdisj
        · left; ext y; constructor
          · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
            exact ⟨actB_G0 g j, by rw [← heq]; exact ⟨j, hj, rfl⟩, hg j⟩
          · rintro ⟨z, hz, rfl⟩
            have heq' : (actB_G0 g) • S = S := by simpa only [Subgroup.smul_def] using heq
            have hg_inv : (actB_G0 g)⁻¹ • S = S := by
              have h := congrArg (fun T : Set (Fin partsBig.length) => (actB_G0 g)⁻¹ • T) heq'
              simpa [smul_smul] using h.symm
            refine ⟨e ((actB_G0 g)⁻¹ z), ⟨(actB_G0 g)⁻¹ z, ?_, rfl⟩, ?_⟩
            · rw [← hg_inv]; exact ⟨z, hz, rfl⟩
            · have h1 : e ((actB_G0 g) ((actB_G0 g)⁻¹ z)) = e z := by simp
              rw [← h1, hg ((actB_G0 g)⁻¹ z)]
              simp
        · right; rw [Set.disjoint_left]; rintro y ⟨_, ⟨j, hj, rfl⟩, rfl⟩ ⟨z, hz, hzy⟩
          refine Set.disjoint_left.1 hdisj ⟨j, hj, ?_⟩ hz
          exact (e.injective (hzy.trans (hg j).symm)).symm
      rcases hprimH.isTrivialBlock_of_isBlock hblk with hsub | huniv
      · exact Or.inl fun j₁ hj₁ j₂ hj₂ => e.injective (hsub ⟨j₁, hj₁, rfl⟩ ⟨j₂, hj₂, rfl⟩)
      · exact Or.inr (Set.eq_univ_iff_forall.2 fun j => by
          obtain ⟨j', hj', hjj'⟩ := Set.eq_univ_iff_forall.1 huniv (e j); exact (e.injective hjj') ▸ hj')
    rcases hX_type with ⟨hXeq, hSAeq⟩ | ⟨B₀, hAlt, hNd, ha26, _, hXeq, hSAeq, _⟩ |
        ⟨d0, σ₀, H₀, hdQ2, hd0, ha26, _, hσi, hσn, _, hH₀, hXeq, hSAeq, _⟩ |
        ⟨Q₀, hQnd, ha26, _, hXeq, hSAeq, _⟩
    · -- `.sl`: `ptOfIdx` is a bijection `Fin partsBig.length ≃ ℙ K_Q A`!
      have hsurj : Function.Surjective ptOfIdx := fun P => by
        obtain ⟨v, hv_r0, hv_eq⟩ := hr0_cover P.rep (by rw [hSAeq]; exact P.rep_nonzero)
        obtain ⟨j, hj, _⟩ := hsaBig_uniq v hv_r0
        have hhd : (saBig[j.1]'j.2).headD src0 ∈ (saBig[j.1]'j.2).head? := by
          cases hC : saBig[j.1]'j.2 with | nil => exact absurd hC (hsaBig_ne _ (List.getElem_mem _)).1 | cons _ _ => simp
        obtain ⟨c, hc, hceq⟩ := hsaBig_same j v hj _ hhd
        refine ⟨⟨j.1, hlenB.symm ▸ j.2⟩, ?_⟩
        rw [← Projectivization.mk_rep P]; symm; rw [Projectivization.mk_eq_mk_iff]
        exact ⟨Units.mk0 c hc, funext fun t => by
          have h := hceq t; rw [congrFun hv_eq t] at h
          show c * vecA _ t = P.rep t
          rw [← h]⟩
      let eP : Fin partsBig.length ≃ ℙ K_Q A := Equiv.ofBijective ptOfIdx ⟨hpt_inj, hsurj⟩
      haveI : Fintype K_Q := Fintype.ofFinite K_Q
      haveI : Fintype (ℙ K_Q A) := Fintype.ofFinite _
      have hge2 : 2 ≤ partsBig.length := by
        have hv₀ : (Pi.single (⟨0, by omega⟩ : Fin a₀) (1 : K_Q) : Fin a₀ → K_Q) ≠ 0 := by
          intro h
          have h0 := congrFun h ⟨0, by omega⟩
          rw [Pi.single_eq_same] at h0
          exact one_ne_zero h0
        have hv₁ : (Pi.single (⟨1, by omega⟩ : Fin a₀) (1 : K_Q) : Fin a₀ → K_Q) ≠ 0 := by
          intro h
          have h0 := congrFun h ⟨1, by omega⟩
          rw [Pi.single_eq_same] at h0
          exact one_ne_zero h0
        have h1 : Projectivization.mk K_Q
              (Pi.single (⟨0, by omega⟩ : Fin a₀) (1 : K_Q) : Fin a₀ → K_Q) hv₀ ≠
            Projectivization.mk K_Q
              (Pi.single (⟨1, by omega⟩ : Fin a₀) (1 : K_Q) : Fin a₀ → K_Q) hv₁ := fun h => by
          obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K_Q
            (Pi.single (⟨0, by omega⟩ : Fin a₀) (1 : K_Q) : Fin a₀ → K_Q)
            (Pi.single (⟨1, by omega⟩ : Fin a₀) (1 : K_Q) : Fin a₀ → K_Q) hv₀ hv₁).1 h
          have h3 : c * (Pi.single (⟨1, by omega⟩ : Fin a₀) 1 : Fin a₀ → K_Q) ⟨0, by omega⟩
              = (Pi.single (⟨0, by omega⟩ : Fin a₀) 1 : Fin a₀ → K_Q) ⟨0, by omega⟩ :=
            congrFun hc ⟨0, by omega⟩
          rw [Pi.single_eq_of_ne (by intro h'; simp at h'), Pi.single_eq_same, mul_zero] at h3
          exact one_ne_zero h3.symm
        haveI : Fintype (ℙ K_Q A) := Fintype.ofFinite _
        have h2pt : 2 ≤ Nat.card (ℙ K_Q A) := by
          rw [Nat.card_eq_fintype_card]
          exact Fintype.one_lt_card_iff.2 ⟨_, _, h1⟩
        have hc : Nat.card (Fin partsBig.length) = Nat.card (ℙ K_Q A) := Nat.card_congr eP
        rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hc
        rw [hc]; exact h2pt
      refine ⟨hge2, hprim_of_le eP (PSL K_Q A) (c2_prim_sl (by omega)) fun π hπ => ?_, hcard_from_faith fun g hg1 => ?_⟩
      · rw [PSL, projImage_eq_map _ (fun _ h => GLV_le_GammaL K_Q A (SLV_le_GLV K_Q A h))] at hπ
        obtain ⟨⟨x, hxGam⟩, hxSL, rfl⟩ := hπ
        obtain ⟨g, hgx⟩ := hX_to_G0 x (hXeq.symm ▸ hxSL)
        refine ⟨g, fun j => (hact_pt g j).trans ?_⟩
        change ρA_f (toG0' g) (ptOfIdx j) = (projHom K_Q A ⟨x, hxGam⟩) (eP j)
        rw [(hcompat (toG0' g) x 1 hxGam (GammaL K_q B).one_mem hgx).1]; rfl
      · ext P
        obtain ⟨j, rfl⟩ := eP.surjective P
        have hpt : eP j = ptOfIdx j := rfl
        rw [hpt, ← hact_pt g j, hg1]; rfl
    · -- `.sp`: `ptOfIdx` is a bijection `Fin partsBig.length ≃ ℙ K_Q A`!
      have hsurj : Function.Surjective ptOfIdx := fun P => by
        obtain ⟨v, hv_r0, hv_eq⟩ := hr0_cover P.rep (by rw [hSAeq]; exact P.rep_nonzero)
        obtain ⟨j, hj, _⟩ := hsaBig_uniq v hv_r0
        have hhd : (saBig[j.1]'j.2).headD src0 ∈ (saBig[j.1]'j.2).head? := by
          cases hC : saBig[j.1]'j.2 with | nil => exact absurd hC (hsaBig_ne _ (List.getElem_mem _)).1 | cons _ _ => simp
        obtain ⟨c, hc, hceq⟩ := hsaBig_same j v hj _ hhd
        refine ⟨⟨j.1, hlenB.symm ▸ j.2⟩, ?_⟩
        rw [← Projectivization.mk_rep P]; symm; rw [Projectivization.mk_eq_mk_iff]
        exact ⟨Units.mk0 c hc, funext fun t => by
          have h := hceq t; rw [congrFun hv_eq t] at h
          show c * vecA _ t = P.rep t
          rw [← h]⟩
      let eP : Fin partsBig.length ≃ ℙ K_Q A := Equiv.ofBijective ptOfIdx ⟨hpt_inj, hsurj⟩
      haveI : Fintype K_Q := Fintype.ofFinite K_Q
      haveI : Fintype (ℙ K_Q A) := Fintype.ofFinite _
      have hge2 : 2 ≤ partsBig.length := by
        have hv₀ : (Pi.single (⟨0, by omega⟩ : Fin a₀) (1 : K_Q) : Fin a₀ → K_Q) ≠ 0 := by
          intro h
          have h0 := congrFun h ⟨0, by omega⟩
          rw [Pi.single_eq_same] at h0
          exact one_ne_zero h0
        have hv₁ : (Pi.single (⟨1, by omega⟩ : Fin a₀) (1 : K_Q) : Fin a₀ → K_Q) ≠ 0 := by
          intro h
          have h0 := congrFun h ⟨1, by omega⟩
          rw [Pi.single_eq_same] at h0
          exact one_ne_zero h0
        have h1 : Projectivization.mk K_Q
              (Pi.single (⟨0, by omega⟩ : Fin a₀) (1 : K_Q) : Fin a₀ → K_Q) hv₀ ≠
            Projectivization.mk K_Q
              (Pi.single (⟨1, by omega⟩ : Fin a₀) (1 : K_Q) : Fin a₀ → K_Q) hv₁ := fun h => by
          obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K_Q
            (Pi.single (⟨0, by omega⟩ : Fin a₀) (1 : K_Q) : Fin a₀ → K_Q)
            (Pi.single (⟨1, by omega⟩ : Fin a₀) (1 : K_Q) : Fin a₀ → K_Q) hv₀ hv₁).1 h
          have h3 : c * (Pi.single (⟨1, by omega⟩ : Fin a₀) 1 : Fin a₀ → K_Q) ⟨0, by omega⟩
              = (Pi.single (⟨0, by omega⟩ : Fin a₀) 1 : Fin a₀ → K_Q) ⟨0, by omega⟩ :=
            congrFun hc ⟨0, by omega⟩
          rw [Pi.single_eq_of_ne (by intro h'; simp at h'), Pi.single_eq_same, mul_zero] at h3
          exact one_ne_zero h3.symm
        haveI : Fintype (ℙ K_Q A) := Fintype.ofFinite _
        have h2pt : 2 ≤ Nat.card (ℙ K_Q A) := by
          rw [Nat.card_eq_fintype_card]
          exact Fintype.one_lt_card_iff.2 ⟨_, _, h1⟩
        have hc : Nat.card (Fin partsBig.length) = Nat.card (ℙ K_Q A) := Nat.card_congr eP
        rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hc
        rw [hc]; exact h2pt
      haveI : Fintype K_Q := Fintype.ofFinite K_Q
      refine ⟨hge2, hprim_of_le eP (PSp K_Q A B₀) (c2_prim_sp (by omega) B₀ hAlt hNd) fun π hπ => ?_, hcard_from_faith fun g hg1 => ?_⟩
      · rw [PSp, projImage_eq_map _ (fun _ h => GLV_le_GammaL K_Q A (Sp_le_GLV K_Q A B₀ h))] at hπ
        obtain ⟨⟨x, hxGam⟩, hxSp, rfl⟩ := hπ
        obtain ⟨g, hgx⟩ := hX_to_G0 x (hXeq.symm ▸ hxSp)
        refine ⟨g, fun j => (hact_pt g j).trans ?_⟩
        change ρA_f (toG0' g) (ptOfIdx j) = (projHom K_Q A ⟨x, hxGam⟩) (eP j)
        rw [(hcompat (toG0' g) x 1 hxGam (GammaL K_q B).one_mem hgx).1]; rfl
      · ext P
        obtain ⟨j, rfl⟩ := eP.surjective P
        have hpt : eP j = ptOfIdx j := rfl
        rw [hpt, ← hact_pt g j, hg1]; rfl
    · -- `.su`: `Fin partsBig.length ≃ S_iso`!
      let S_pts := {P : ℙ K_Q A // H₀ P.rep P.rep = 0}
      have hH_rep : ∀ (u : A) (hu : u ≠ 0), H₀ (Projectivization.mk K_Q u hu).rep (Projectivization.mk K_Q u hu).rep = 0 ↔ H₀ u u = 0 := fun u hu => by
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).1 (Projectivization.mk_rep (Projectivization.mk K_Q u hu))
        have hc' : (c : K_Q) • u = (Projectivization.mk K_Q u hu).rep := hc
        rw [← hc', hH₀.smul_left, hH₀.smul_right]
        exact ⟨fun h => (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left ((map_ne_zero σ₀).2 c.ne_zero))).resolve_left c.ne_zero, fun h => by rw [h]; simp⟩
      have hpt_in_S : ∀ j : Fin partsBig.length, H₀ (ptOfIdx j).rep (ptOfIdx j).rep = 0 := fun j => by
        rw [hH_rep]; obtain ⟨u, huSA, hιh⟩ := (hr0_spec _).1 (hheadB_r0 j).1
        have ha0_m := (ha0_spec _).2 ⟨u, hιh⟩
        have heq : vecA ((saBig[j.1]'(hlenB ▸ j.2)).headD src0) = u :=
          sub_eq_zero.1 (by by_contra hne; exact c2_tmul_ne_zero hne hw₀ (by rw [TensorProduct.sub_tmul, ← hcoordsA _ ha0_m, hιh, sub_self]))
        rw [heq]; rw [hSAeq] at huSA; exact huSA.2
      have hsurj : Function.Surjective (fun j : Fin partsBig.length => (⟨ptOfIdx j, hpt_in_S j⟩ : S_pts)) := fun ⟨P, hP⟩ => by
        obtain ⟨v, hv_r0, hv_eq⟩ := hr0_cover P.rep (by rw [hSAeq]; exact ⟨P.rep_nonzero, hP⟩)
        obtain ⟨j, hj, _⟩ := hsaBig_uniq v hv_r0
        have hhd : (saBig[j.1]'j.2).headD src0 ∈ (saBig[j.1]'j.2).head? := by
          cases hC : saBig[j.1]'j.2 with | nil => exact absurd hC (hsaBig_ne _ (List.getElem_mem _)).1 | cons _ _ => simp
        obtain ⟨c, hc, hceq⟩ := hsaBig_same j v hj _ hhd
        refine ⟨⟨j.1, hlenB.symm ▸ j.2⟩, ?_⟩
        apply Subtype.ext
        symm
        refine (Projectivization.mk_rep P).symm.trans ?_
        rw [Projectivization.mk_eq_mk_iff]
        exact ⟨Units.mk0 c hc, funext fun t => by
          have h := hceq t; rw [congrFun hv_eq t] at h
          show c * vecA _ t = P.rep t
          rw [← h]⟩
      let eS : Fin partsBig.length ≃ S_pts := Equiv.ofBijective (fun j => ⟨ptOfIdx j, hpt_in_S j⟩)
        ⟨fun _ _ h => hpt_inj (congrArg Subtype.val h), hsurj⟩
      obtain ⟨e0, f0, _, _, he0H, hf0H, hef0⟩ := c2_herm_hyp_in_perp hdQ2 hd0 σ₀ hσi hσn H₀ hH₀ ∅ (by simp; omega)
      have he0_nz : e0 ≠ 0 := fun h => one_ne_zero (hef0.symm.trans (by rw [h, hH₀.zero_left]))
      have hf0_nz : f0 ≠ 0 := fun h => one_ne_zero (hef0.symm.trans (by rw [h, hH₀.zero_right]))
      have hge2 : 2 ≤ partsBig.length := by
        have hne : (⟨Projectivization.mk K_Q e0 he0_nz, (hH_rep e0 he0_nz).2 he0H⟩ : S_pts) ≠
            ⟨Projectivization.mk K_Q f0 hf0_nz, (hH_rep f0 hf0_nz).2 hf0H⟩ := fun h => by
          obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).1 (congrArg Subtype.val h)
          have hc' : (c : K_Q) • f0 = e0 := hc
          have h1 := hef0; rw [← hc', hH₀.smul_left, hf0H, mul_zero] at h1; exact one_ne_zero h1.symm
        haveI : Fintype S_pts := Fintype.ofFinite _
        have hcard : 2 ≤ Fintype.card (Fin partsBig.length) := by rw [Fintype.card_congr eS]; exact Fintype.one_lt_card_iff.2 ⟨_, _, hne⟩
        simpa using hcard
      obtain ⟨H_S, _, hH_to_PSU, hprim_SU⟩ := c2_prim_su hdQ2 hd0 ha26 σ₀ hσi hσn H₀ hH₀
      have hSA_conn : ∀ u ∈ SA, ∀ v ∈ SA, ∃ w ∈ SA, (∀ c : K_Q, w ≠ c • u) ∧ (∀ c : K_Q, w ≠ c • v) ∧ u + w ∈ SA ∧ v + w ∈ SA := fun u hu v hv => by
        rw [hSAeq] at hu hv ⊢
        obtain ⟨e, f, he, hf, hee, hff, hef⟩ := c2_herm_hyp_in_perp hdQ2 hd0 σ₀ hσi hσn H₀ hH₀ {u, v} (by
          have : ({u, v} : Finset A).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp); omega)
        have he_nz : e ≠ 0 := fun h => one_ne_zero (hef.symm.trans (by rw [h, hH₀.zero_left]))
        have hnot : ∀ x : A, H₀ x f = 0 → ∀ c : K_Q, e ≠ c • x := fun x hxf c hc => one_ne_zero (by
          rw [← hef, hc, hH₀.smul_left, hxf, mul_zero])
        have hue : H₀ u e = 0 := he u (by simp); have hve : H₀ v e = 0 := he v (by simp)
        refine ⟨e, ⟨he_nz, hee⟩, hnot u (hf u (by simp)), hnot v (hf v (by simp)),
          ⟨fun h0 => hnot u (hf u (by simp)) (-1) (by rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_right h0),
            by rw [hH₀.add_left, hH₀.add_right, hH₀.add_right, hu.2, hee, hue, hH₀.herm_symm e u, hue, map_zero]; simp⟩,
          ⟨fun h0 => hnot v (hf v (by simp)) (-1) (by rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_right h0),
            by rw [hH₀.add_left, hH₀.add_right, hH₀.add_right, hv.2, hee, hve, hH₀.herm_symm e v, hve, map_zero]; simp⟩⟩
      have hSA_span : Submodule.span K_Q SA = ⊤ := eq_top_iff.2 fun x _ => by
        by_cases hx : x = 0; · exact hx ▸ Submodule.zero_mem _
        by_cases hxx : H₀ x x = 0; · exact Submodule.subset_span (by rw [hSAeq]; exact ⟨hx, hxx⟩)
        obtain ⟨e, f, he, hf, hee, hff, hef⟩ := c2_herm_hyp_in_perp hdQ2 hd0 σ₀ hσi hσn H₀ hH₀ {x} (by simp; omega)
        obtain ⟨htrace, _⟩ := c2_herm_trace_surj hdQ2 hd0 σ₀ hσi hσn
        have hfix : σ₀ (-H₀ x x) = -H₀ x x := by rw [map_neg, ← hH₀.herm_symm x x]
        obtain ⟨t, ht⟩ := htrace (-H₀ x x) hfix
        have h1_SA : x + e + t • f ∈ SA := by
          rw [hSAeq]; refine ⟨fun h0 => ?_, ?_⟩
          · have hxf : H₀ (x + e + t • f) f = 0 := by rw [h0, hH₀.zero_left]
            rw [hH₀.add_left, hH₀.add_left, hH₀.smul_left, hf x (by simp), hef, hff] at hxf
            simp at hxf
          · simp only [hH₀.add_left, hH₀.add_right, hH₀.smul_left, hH₀.smul_right,
              he x (by simp), hf x (by simp), hH₀.herm_symm e x, hH₀.herm_symm f x,
              hee, hff, hef, hH₀.herm_symm f e, map_one, map_zero, mul_zero, zero_mul, add_zero, zero_add, mul_one]
            linear_combination ht
        have he_SA : e ∈ SA := by rw [hSAeq]; exact ⟨fun h => one_ne_zero (hef.symm.trans (by rw [h, hH₀.zero_left])), hee⟩
        have hf_SA : f ∈ SA := by rw [hSAeq]; exact ⟨fun h => one_ne_zero (hef.symm.trans (by rw [h, hH₀.zero_right])), hff⟩
        have hx_eq : x = (x + e + t • f) - e - t • f := by abel
        rw [hx_eq]; exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.subset_span h1_SA) (Submodule.subset_span he_SA))
          (Submodule.smul_mem _ t (Submodule.subset_span hf_SA))
      refine ⟨hge2, hprim_of_le eS H_S hprim_SU fun πs hπs => ?_, hcard_from_faith fun g hg1 => ?_⟩
      · obtain ⟨π, hπPSU, hπeq⟩ := hH_to_PSU πs hπs
        have hSU_gam : SUV K_Q A H₀ ≤ GammaL K_Q A :=
          fun _ hx => GLV_le_GammaL K_Q A (SLV_le_GLV K_Q A hx.2)
        rw [PSU, projImage_eq_map (SUV K_Q A H₀) hSU_gam] at hπPSU
        obtain ⟨⟨x, hxGam⟩, hxSU, rfl⟩ := hπPSU
        obtain ⟨g, hgx⟩ := hX_to_G0 x (hXeq.symm ▸ hxSU)
        refine ⟨g, fun j => Subtype.ext ((hact_pt g j).trans ?_)⟩
        change ρA_f (toG0' g) (ptOfIdx j) = ↑(πs (eS j))
        rw [(hcompat (toG0' g) x 1 hxGam (GammaL K_q B).one_mem hgx).1]; exact (hπeq (eS j)).symm
      · obtain ⟨σ, σB, gA, gB, _, haA, hsA, haB, hsB, htm⟩ := hG₀'_split _ (toG0' g).2
        change ρA_f (toG0' g) = 1
        rw [(hcompat (toG0' g) gA gB ⟨σ, haA, hsA⟩ ⟨σB, haB, hsB⟩ htm).1]
        refine c2_projHom_eq_one_of_fixes_SA (by omega) hSA_nz hSA_smul hSA_span hSA_conn ⟨σ, haA, hsA⟩ fun u huSA => ?_
        have hu_nz : u ≠ 0 := fun h => hSA_nz (h ▸ huSA)
        obtain ⟨j, hj⟩ := eS.surjective ⟨Projectivization.mk K_Q u hu_nz, (hH_rep u hu_nz).2 (by rw [hSAeq] at huSA; exact huSA.2)⟩
        have hfix := hact_pt g j
        rw [hg1, Perm.one_apply] at hfix
        change ptOfIdx j = ρA_f (toG0' g) (ptOfIdx j) at hfix
        rw [(hcompat (toG0' g) gA gB ⟨σ, haA, hsA⟩ ⟨σB, haB, hsB⟩ htm).1] at hfix
        have hPeq : ptOfIdx j = Projectivization.mk K_Q u hu_nz := congrArg Subtype.val hj
        rw [hPeq] at hfix
        have hgu_nz : gA u ≠ 0 := fun h0 => hu_nz (gA.injective (h0.trans (add_left_cancel (a := gA 0) (by have := haA 0 0; rw [add_zero] at this; rw [add_zero]; exact this.symm)).symm))
        change _ = projPerm ⟨gA, ⟨σ, haA, hsA⟩⟩ (Projectivization.mk K_Q u hu_nz) at hfix
        rw [projPerm_mk _ _ _ hgu_nz] at hfix
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).1 hfix.symm
        exact ⟨c, hc.symm⟩
    · -- `.orth`: `Fin partsBig.length ≃ S_sing`!
      let S_pts := {P : ℙ K_Q A // Q₀ P.rep = 0}
      have hQ_add : ∀ x y : A, Q₀ (x + y) = Q₀ x + Q₀ y + QuadraticMap.polarBilin Q₀ x y := fun x y => by
        change Q₀ (x + y) = Q₀ x + Q₀ y + QuadraticMap.polar Q₀ x y; simp [QuadraticMap.polar]
      have hQ_rep : ∀ (u : A) (hu : u ≠ 0), Q₀ (Projectivization.mk K_Q u hu).rep = 0 ↔ Q₀ u = 0 := fun u hu => by
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).1 (Projectivization.mk_rep (Projectivization.mk K_Q u hu))
        have hc' : (c : K_Q) • u = (Projectivization.mk K_Q u hu).rep := hc
        rw [← hc', QuadraticMap.map_smul, smul_eq_mul]
        exact mul_eq_zero.trans ⟨fun h => h.resolve_left (mul_ne_zero c.ne_zero c.ne_zero), Or.inr⟩
      have hpt_in_S : ∀ j : Fin partsBig.length, Q₀ (ptOfIdx j).rep = 0 := fun j => by
        rw [hQ_rep]; obtain ⟨u, huSA, hιh⟩ := (hr0_spec _).1 (hheadB_r0 j).1
        have ha0_m := (ha0_spec _).2 ⟨u, hιh⟩
        have heq : vecA ((saBig[j.1]'(hlenB ▸ j.2)).headD src0) = u :=
          sub_eq_zero.1 (by by_contra hne; exact c2_tmul_ne_zero hne hw₀ (by rw [TensorProduct.sub_tmul, ← hcoordsA _ ha0_m, hιh, sub_self]))
        rw [heq]; rw [hSAeq] at huSA; exact huSA.2
      have hsurj : Function.Surjective (fun j : Fin partsBig.length => (⟨ptOfIdx j, hpt_in_S j⟩ : S_pts)) := fun ⟨P, hP⟩ => by
        obtain ⟨v, hv_r0, hv_eq⟩ := hr0_cover P.rep (by rw [hSAeq]; exact ⟨P.rep_nonzero, hP⟩)
        obtain ⟨j, hj, _⟩ := hsaBig_uniq v hv_r0
        have hhd : (saBig[j.1]'j.2).headD src0 ∈ (saBig[j.1]'j.2).head? := by
          cases hC : saBig[j.1]'j.2 with | nil => exact absurd hC (hsaBig_ne _ (List.getElem_mem _)).1 | cons _ _ => simp
        obtain ⟨c, hc, hceq⟩ := hsaBig_same j v hj _ hhd
        refine ⟨⟨j.1, hlenB.symm ▸ j.2⟩, ?_⟩
        apply Subtype.ext
        symm
        refine (Projectivization.mk_rep P).symm.trans ?_
        rw [Projectivization.mk_eq_mk_iff]
        exact ⟨Units.mk0 c hc, funext fun t => by
          have h := hceq t; rw [congrFun hv_eq t] at h
          show c * vecA _ t = P.rep t
          rw [← h]⟩
      let eS : Fin partsBig.length ≃ S_pts := Equiv.ofBijective (fun j => ⟨ptOfIdx j, hpt_in_S j⟩)
        ⟨fun _ _ h => hpt_inj (congrArg Subtype.val h), hsurj⟩
      obtain ⟨e0, f0, _, _, he0Q, hf0Q, hef0⟩ := c2_quad_hyp_in_perp Q₀ hQnd ∅ (by simp; omega)
      have he0_nz : e0 ≠ 0 := fun h => one_ne_zero (hef0.symm.trans (by rw [h, map_zero, LinearMap.zero_apply]))
      have hf0_nz : f0 ≠ 0 := fun h => one_ne_zero (hef0.symm.trans (by rw [h, map_zero]))
      have hge2 : 2 ≤ partsBig.length := by
        have hne : (⟨Projectivization.mk K_Q e0 he0_nz, (hQ_rep e0 he0_nz).2 he0Q⟩ : S_pts) ≠
            ⟨Projectivization.mk K_Q f0 hf0_nz, (hQ_rep f0 hf0_nz).2 hf0Q⟩ := fun h => by
          obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).1 (congrArg Subtype.val h)
          have hc' : (c : K_Q) • f0 = e0 := hc
          have h1 := hef0; rw [← hc', map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
          have hBff : QuadraticMap.polarBilin Q₀ f0 f0 = 0 := by
            change QuadraticMap.polar Q₀ f0 f0 = 0; rw [QuadraticMap.polar, show f0 + f0 = (2 : K_Q) • f0 by module, QuadraticMap.map_smul, hf0Q]; simp
          rw [hBff, mul_zero] at h1; exact one_ne_zero h1.symm
        haveI : Fintype S_pts := Fintype.ofFinite _
        have hcard : 2 ≤ Fintype.card (Fin partsBig.length) := by rw [Fintype.card_congr eS]; exact Fintype.one_lt_card_iff.2 ⟨_, _, hne⟩
        simpa using hcard
      obtain ⟨H_S, _, hH_to_POm, hprim_Om⟩ := c2_prim_orth ha26 Q₀ hQnd
      have hSA_conn : ∀ u ∈ SA, ∀ v ∈ SA, ∃ w ∈ SA, (∀ c : K_Q, w ≠ c • u) ∧ (∀ c : K_Q, w ≠ c • v) ∧ u + w ∈ SA ∧ v + w ∈ SA := fun u hu v hv => by
        rw [hSAeq] at hu hv ⊢
        obtain ⟨e, f, he, hf, hee, hff, hef⟩ := c2_quad_hyp_in_perp Q₀ hQnd {u, v} (by
          have : ({u, v} : Finset A).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp); omega)
        have he_nz : e ≠ 0 := fun h => one_ne_zero (hef.symm.trans (by rw [h, map_zero, LinearMap.zero_apply]))
        have hnot : ∀ x : A, QuadraticMap.polarBilin Q₀ x f = 0 → ∀ c : K_Q, e ≠ c • x := fun x hxf c hc => one_ne_zero (by
          rw [← hef, hc, map_smul, LinearMap.smul_apply, smul_eq_mul, hxf, mul_zero])
        refine ⟨e, ⟨he_nz, hee⟩, hnot u (hf u (by simp)), hnot v (hf v (by simp)),
          ⟨fun h0 => hnot u (hf u (by simp)) (-1) (by rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_right h0),
            by rw [hQ_add, hu.2, hee, he u (by simp)]; simp⟩,
          ⟨fun h0 => hnot v (hf v (by simp)) (-1) (by rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_right h0),
            by rw [hQ_add, hv.2, hee, he v (by simp)]; simp⟩⟩
      have hSA_span : Submodule.span K_Q SA = ⊤ := eq_top_iff.2 fun x _ => by
        by_cases hx : x = 0; · exact hx ▸ Submodule.zero_mem _
        by_cases hxx : Q₀ x = 0; · exact Submodule.subset_span (by rw [hSAeq]; exact ⟨hx, hxx⟩)
        obtain ⟨e, f, he, hf, hee, hff, hef⟩ := c2_quad_hyp_in_perp Q₀ hQnd {x} (by simp; omega)
        have h1_SA : x + e - Q₀ x • f ∈ SA := by
          rw [hSAeq]; refine ⟨fun h0 => ?_, ?_⟩
          · have hxf : QuadraticMap.polarBilin Q₀ (x + e - Q₀ x • f) f = 0 := by rw [h0, map_zero, LinearMap.zero_apply]
            have hBff : QuadraticMap.polarBilin Q₀ f f = 0 := by
              change QuadraticMap.polar Q₀ f f = 0; rw [QuadraticMap.polar, show f + f = (2 : K_Q) • f by module, QuadraticMap.map_smul, hff]; simp
            simp [map_sub, map_add, map_smul, hf x (by simp), hef, hBff] at hxf
          · rw [show x + e - Q₀ x • f = x + (e + (-(Q₀ x)) • f) by module, hQ_add, hQ_add, QuadraticMap.map_smul, smul_eq_mul, hee, hff, mul_zero, zero_add, zero_add]
            simp only [map_add, map_smul, smul_eq_mul, he x (by simp), hf x (by simp), hef]; ring
        have he_SA : e ∈ SA := by rw [hSAeq]; exact ⟨fun h => one_ne_zero (hef.symm.trans (by rw [h, map_zero, LinearMap.zero_apply])), hee⟩
        have hf_SA : f ∈ SA := by rw [hSAeq]; exact ⟨fun h => one_ne_zero (hef.symm.trans (by rw [h, map_zero])), hff⟩
        have hx_eq : x = (x + e - Q₀ x • f) - e + Q₀ x • f := by module
        rw [hx_eq]; exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.subset_span h1_SA) (Submodule.subset_span he_SA))
          (Submodule.smul_mem _ (Q₀ x) (Submodule.subset_span hf_SA))
      have hOm_le_SO : OmegaV K_Q A Q₀ ≤ SOV K_Q A Q₀ := by
        rw [OmegaV, Subgroup.commutator_le]; intro a ha b hb
        exact (SOV K_Q A Q₀).mul_mem ((SOV K_Q A Q₀).mul_mem ((SOV K_Q A Q₀).mul_mem ha hb) ((SOV K_Q A Q₀).inv_mem ha)) ((SOV K_Q A Q₀).inv_mem hb)
      refine ⟨hge2, hprim_of_le eS H_S hprim_Om fun πs hπs => ?_, hcard_from_faith fun g hg1 => ?_⟩
      · obtain ⟨π, hπPOm, hπeq⟩ := hH_to_POm πs hπs
        rw [POmega, projImage_eq_map _ (fun _ h => GLV_le_GammaL K_Q A (SLV_le_GLV K_Q A (hOm_le_SO h).2))] at hπPOm
        obtain ⟨⟨x, hxGam⟩, hxOm, rfl⟩ := hπPOm
        obtain ⟨g, hgx⟩ := hX_to_G0 x (hXeq.symm ▸ hxOm)
        refine ⟨g, fun j => Subtype.ext ((hact_pt g j).trans ?_)⟩
        change ρA_f (toG0' g) (ptOfIdx j) = ↑(πs (eS j))
        rw [(hcompat (toG0' g) x 1 hxGam (GammaL K_q B).one_mem hgx).1]; exact (hπeq (eS j)).symm
      · obtain ⟨σ, σB, gA, gB, _, haA, hsA, haB, hsB, htm⟩ := hG₀'_split _ (toG0' g).2
        change ρA_f (toG0' g) = 1
        rw [(hcompat (toG0' g) gA gB ⟨σ, haA, hsA⟩ ⟨σB, haB, hsB⟩ htm).1]
        refine c2_projHom_eq_one_of_fixes_SA (by omega) hSA_nz hSA_smul hSA_span hSA_conn ⟨σ, haA, hsA⟩ fun u huSA => ?_
        have hu_nz : u ≠ 0 := fun h => hSA_nz (h ▸ huSA)
        obtain ⟨j, hj⟩ := eS.surjective ⟨Projectivization.mk K_Q u hu_nz, (hQ_rep u hu_nz).2 (by rw [hSAeq] at huSA; exact huSA.2)⟩
        have hfix := hact_pt g j
        rw [hg1, Perm.one_apply] at hfix
        change ptOfIdx j = ρA_f (toG0' g) (ptOfIdx j) at hfix
        rw [(hcompat (toG0' g) gA gB ⟨σ, haA, hsA⟩ ⟨σB, haB, hsB⟩ htm).1] at hfix
        have hPeq : ptOfIdx j = Projectivization.mk K_Q u hu_nz := congrArg Subtype.val hj
        rw [hPeq] at hfix
        have hgu_nz : gA u ≠ 0 := fun h0 => hu_nz (gA.injective (h0.trans (add_left_cancel (a := gA 0) (by have := haA 0 0; rw [add_zero] at this; rw [add_zero]; exact this.symm)).symm))
        change _ = projPerm ⟨gA, ⟨σ, haA, hsA⟩⟩ (Projectivization.mk K_Q u hu_nz) at hfix
        rw [projPerm_mk _ _ _ hgu_nz] at hfix
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).1 hfix.symm
        exact ⟨c, hc.symm⟩
  obtain ⟨hB_ge2, hprim_G0, hbigB⟩ := hprim_and_big
  have hprimB : IsPreprimitive actB.range (Fin partsBig.length) := by
    have hle : actB_G0.range ≤ actB.range := by rintro _ ⟨g, rfl⟩; exact ⟨g.1, rfl⟩
    haveI : MulAction.IsPretransitive actB.range (Fin partsBig.length) := ⟨fun x y => by
      obtain ⟨⟨π, hπ⟩, hxy⟩ := hprim_G0.toIsPretransitive.exists_smul_eq x y; exact ⟨⟨π, hle hπ⟩, hxy⟩⟩
    exact { toIsPretransitive := inferInstance, isTrivialBlock_of_isBlock := fun {S} hS => hprim_G0.isTrivialBlock_of_isBlock (by
      rw [MulAction.isBlock_iff_smul_eq_or_disjoint] at hS ⊢
      intro g
      exact hS ⟨g.1, hle g.2⟩) }
  -- 7. `c2CheckG0PrimOnProj = true`, `lemmaBResolventsP` succeeds on both, `c2CheckC3SubfieldP = true`, `lHBig = none`!
  have hokPrim : c2CheckG0PrimOnProj src0 partsBig.length fibArrBig orb2 orb3 = true :=
    c2CheckG0PrimOnProj_complete hO hg hB_ge2 rfl rfl
      (fun d idx h => ⟨fun h0 => hn0_nz (h0 ▸ (hsndB.2.2.2.1 d idx h).1), (hsndB.2.2.2.1 d idx h).2⟩)
      (fun j => ⟨_, (hheadB_r0 j).2⟩) actB_G0 hactB_G0_fib hprim_G0
  obtain ⟨⟨c0A, c1A, hA, aA⟩, hresA⟩ := Option.isSome_iff_exists.1 (lemmaBResolventsP_complete hO hg hsysQ)
  obtain ⟨⟨c0B, c1B, hBig, aBig⟩, hresB⟩ := Option.isSome_iff_exists.1 (lemmaBResolventsP_complete hO hg hsysB)
  obtain ⟨hokC3, hlHBig⟩ := c2CheckC3SubfieldP_complete hO hg hsysQ hsysB hresA hresB k hk1 hB_ge2
    actQ (fun _ => rfl) actB (fun _ => rfl) htransQ hprimB hbigB proj hproj_eq hproj_k1 hproj_kgt1
  -- Assemble the `prog.run O` trace!
  have hokW' : c2CheckWInN1 F vecIdx idxVec (Prog.run O (tupleOrbBoundedP f a 3 (by decide))) toTensor = true := hokW
  have hpol_chk' : c2CheckPolarInN1 F vecIdx idxVec (Prog.run O (tupleOrbBoundedP f a 3 (by decide))) toTensor polar = true := hpol_chk
  have hokPrim' : c2CheckG0PrimOnProj src0 partsBig.length fibArrBig
      (Prog.run O (tupleOrbBoundedP f a 2 (by decide)))
      (Prog.run O (tupleOrbBoundedP f a 3 (by decide))) = true := hokPrim
  dsimp only
  rw [if_neg (by simpa using hokW')]
  rw [hcls]
  dsimp only
  rw [hpol_eq]
  dsimp only
  rw [if_neg (by simp [hpol_sz, hpol_chk'])]
  rw [hblkQ, hblkB]
  dsimp only
  rw [if_neg (by simpa using hokPrim')]
  simp only [Prog.run_bind, hresA, hresB, hlHBig, hokC3, Option.isNone_none, Bool.and_self, ↓reduceIte, Prog.run_pure', Option.isSome_some]

end

end GaloisGroups.E2E.Primitive.PhaseC_HA
