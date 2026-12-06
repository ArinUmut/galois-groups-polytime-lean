import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.Geom
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogDefs
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.OuterQRHFreeSLPs
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.OuterTower

/-!
# Family `G3` Cross-Ratio Invariance & Frobenius Separation (`PhaseD_AS.G3Flag.OuterCrossRatio`)

Proves:
* `isCrossRatioB_iff`: exact projective characterization of `isCrossRatioB`.
* `crossRatio4Tuples_perm_GL`: invariance of `crossRatio4Tuples m` under `GLV`.
* `crossRatio4Tuples_frob_ne`: distinct Frobenius powers `frob^j` map `crossRatio4Tuples m`
  to distinct 4-tuple sets when `2 ≤ m.e`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Core
open GaloisGroups.E2E.Geometry (tr mem_tr LR IsLineIso OnBase FrameC gFrame baseList addP mulP
  zeroP oneP cvec sv PData i0 transvList)
open scoped LinearAlgebra.Projectivization Matrix

noncomputable section OuterCrossRatio

/-! ## 3. Cross-Ratio Invariance under `PGL` and Separation under `Frobenius` -/

/-- Exact projective characterization of `isCrossRatioB m A B C D = true`:
`A, B, C, D` are pairwise distinct, collinear, and for ANY representatives `uA, uB, uC, uD` of
`ι A, ι B, ι C, ι D` with `uC = α • uA + β • uB` and `uD = γ • uA + δ • uB`, `β * γ = σ m.gPrim * (α * δ)`. -/
theorem isCrossRatioB_iff {f : ℤ[X]} {ℓ : Labelling f} {m : G3Model f.natDegree}
    [Fact m.p.Prime] {σ ι ιStar} (V : G3Model.ValidCore ℓ m σ ι ιStar)
    (A B C D : Fin m.M) :
    isCrossRatioB m A B C D = true ↔
      (A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D) ∧
      OnLine (ι A) (ι B) (ι C) ∧ OnLine (ι A) (ι B) (ι D) ∧
      ∀ (uA uB uC uD : Fin (m.kd + 3) → GaloisField m.p m.e)
        (α β γ δ : GaloisField m.p m.e)
        (huA : uA ≠ 0) (huB : uB ≠ 0) (huC : uC ≠ 0) (huD : uD ≠ 0),
        Projectivization.mk _ uA huA = ι A → Projectivization.mk _ uB huB = ι B →
        Projectivization.mk _ uC huC = ι C → Projectivization.mk _ uD huD = ι D →
        uC = α • uA + β • uB → uD = γ • uA + δ • uB →
        β * γ = σ m.gPrim * (α * δ) := by
  let _ : NeZero m.M := ⟨Nat.ne_of_gt m.hM⟩
  let K := GaloisField m.p m.e
  let d := m.kd + 3
  -- First prove `σ (det2Base r s u w) = σ (u r) * σ (w s) - σ (u s) * σ (w r)` for base-valued `u, w`!
  have hneg_spec : ∀ x : Fin m.M, OnBase (LR m.linePG) m.F.e x →
      OnBase (LR m.linePG) m.F.e (negBase m.linePG m.F x) ∧ σ (negBase m.linePG m.F x) = -σ x := by
    intro x hx
    unfold negBase
    obtain ⟨y, hyB, hyσ⟩ := V.hPData.surj (-σ x)
    have hsum : addP m.linePG m.F x y = zeroP m.F :=
      V.hPData.inj _ _ (V.hPData.closed x y hx hyB).1 V.hPData.zeroB (by
        rw [V.hPData.add x y hx hyB, hyσ, add_neg_cancel, V.hPData.zero])
    rcases hf : (baseList m.linePG m.F).find? (fun b => addP m.linePG m.F x b == zeroP m.F) with _ | b
    · exfalso
      exact List.find?_eq_none.1 hf y ((Geometry.mem_baseList m.linePG m.F).2 hyB) (beq_iff_eq.2 hsum)
    · have hbB : OnBase (LR m.linePG) m.F.e b :=
        (Geometry.mem_baseList m.linePG m.F).1 (List.mem_of_find?_eq_some hf)
      have hb0 : addP m.linePG m.F x b = zeroP m.F := by simpa using List.find?_some hf
      refine ⟨hbB, eq_neg_of_add_eq_zero_right (by rw [Option.getD_some, ← V.hPData.add x b hx hbB, hb0, V.hPData.zero])⟩
  have hdet2 : ∀ (r s : Fin d) (P Q : Fin m.M),
      OnBase (LR m.linePG) m.F.e (det2Base m.linePG m.F r s (cvec m.linePG m.F P) (cvec m.linePG m.F Q)) ∧
      σ (det2Base m.linePG m.F r s (cvec m.linePG m.F P) (cvec m.linePG m.F Q)) =
        sv σ (cvec m.linePG m.F P) r * sv σ (cvec m.linePG m.F Q) s -
        sv σ (cvec m.linePG m.F P) s * sv σ (cvec m.linePG m.F Q) r := by
    intro r s P Q
    have hPr := V.hPData.base P r; have hPs := V.hPData.base P s
    have hQr := V.hPData.base Q r; have hQs := V.hPData.base Q s
    have hm1 := (V.hPData.closed _ _ hPr hQs).2
    have hm2 := (V.hPData.closed _ _ hPs hQr).2
    obtain ⟨hn2, hσn2⟩ := hneg_spec _ hm2
    refine ⟨(V.hPData.closed _ _ hm1 hn2).1, ?_⟩
    unfold det2Base
    rw [V.hPData.add _ _ hm1 hn2, hσn2, V.hPData.mul _ _ hPr hQs, V.hPData.mul _ _ hPs hQr]
    simp [sv, sub_eq_add_neg]
  have hgPrimB : OnBase (LR m.linePG) m.F.e m.gPrim := V.hgPrimB
  -- Helper: Plücker determinant `det2` identity and non-vanishing for distinct points
  let det2K (r s : Fin d) (u w : Fin d → K) : K := u r * w s - u s * w r
  have hdet2_exists_ne : ∀ {u w : Fin d → K} (hu : u ≠ 0) (hw : w ≠ 0),
      Projectivization.mk K u hu ≠ Projectivization.mk K w hw → ∃ r s : Fin d, det2K r s u w ≠ 0 := by
    intro u w hu hw hne
    by_contra hall; push Not at hall
    have hexr : ∃ r : Fin d, u r ≠ 0 := by
      by_contra h0; push Not at h0; exact hu (funext h0)
    obtain ⟨r, hur⟩ := hexr
    have hw_eq : w = (w r * (u r)⁻¹) • u := funext fun s => by
      have h0 := sub_eq_zero.1 (hall r s)
      dsimp only [Pi.smul_apply, smul_eq_mul]
      calc w s = (u r * w s) * (u r)⁻¹ := by rw [mul_comm (u r), mul_assoc, mul_inv_cancel₀ hur, mul_one]
        _ = (u s * w r) * (u r)⁻¹ := by rw [h0]
        _ = w r * (u r)⁻¹ * u s := by ring
    have hc0 : w r * (u r)⁻¹ ≠ 0 := fun h0 => hw (by rw [hw_eq, h0, zero_smul])
    let c : Kˣ := (Units.mk0 (w r * (u r)⁻¹) hc0)⁻¹
    exact hne ((Projectivization.mk_eq_mk_iff K u w hu hw).2 ⟨c, by
      rw [Units.smul_def, hw_eq, smul_smul]
      change ((w r * (u r)⁻¹)⁻¹ * (w r * (u r)⁻¹)) • u = u
      rw [inv_mul_cancel₀ hc0, one_smul]⟩)
  have hdet2_lin : ∀ (r s : Fin d) (uA uB : Fin d → K) (α β γ δ : K),
      det2K r s uA (α • uA + β • uB) * det2K r s uB (γ • uA + δ • uB) =
        -(β * γ) * (det2K r s uA uB) ^ 2 ∧
      det2K r s uB (α • uA + β • uB) * det2K r s uA (γ • uA + δ • uB) =
        -(α * δ) * (det2K r s uA uB) ^ 2 := by
    intro r s uA uB α β γ δ
    constructor <;> simp only [det2K, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  have hdet2_scale : ∀ (r s : Fin d) (c₁ c₂ : K) (u w : Fin d → K),
      det2K r s (c₁ • u) (c₂ • w) = c₁ * c₂ * det2K r s u w := fun r s c₁ c₂ u w => by
    simp only [det2K, Pi.smul_apply, smul_eq_mul]; ring
  -- Helper: the computable `all r, all s` condition equals the Plücker equation on `sv σ (cvec ...)`
  have hall_iff :
      ((List.finRange d).all fun r => (List.finRange d).all fun s =>
        mulP m.linePG m.F (det2Base m.linePG m.F r s (cvec m.linePG m.F A) (cvec m.linePG m.F C))
          (det2Base m.linePG m.F r s (cvec m.linePG m.F B) (cvec m.linePG m.F D)) ==
        mulP m.linePG m.F m.gPrim (mulP m.linePG m.F
          (det2Base m.linePG m.F r s (cvec m.linePG m.F B) (cvec m.linePG m.F C))
          (det2Base m.linePG m.F r s (cvec m.linePG m.F A) (cvec m.linePG m.F D)))) = true ↔
      ∀ r s : Fin d,
        det2K r s (sv σ (cvec m.linePG m.F A)) (sv σ (cvec m.linePG m.F C)) *
          det2K r s (sv σ (cvec m.linePG m.F B)) (sv σ (cvec m.linePG m.F D)) =
        σ m.gPrim * (det2K r s (sv σ (cvec m.linePG m.F B)) (sv σ (cvec m.linePG m.F C)) *
          det2K r s (sv σ (cvec m.linePG m.F A)) (sv σ (cvec m.linePG m.F D))) := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
    refine forall_congr' fun r => forall_congr' fun s => ?_
    obtain ⟨hAC_B, hAC_σ⟩ := hdet2 r s A C
    obtain ⟨hBD_B, hBD_σ⟩ := hdet2 r s B D
    obtain ⟨hBC_B, hBC_σ⟩ := hdet2 r s B C
    obtain ⟨hAD_B, hAD_σ⟩ := hdet2 r s A D
    have hL_B := (V.hPData.closed _ _ hAC_B hBD_B).2
    have hR1_B := (V.hPData.closed _ _ hBC_B hAD_B).2
    have hR_B := (V.hPData.closed _ _ hgPrimB hR1_B).2
    constructor
    · intro heq
      have hσ := congrArg σ heq
      rw [V.hPData.mul _ _ hAC_B hBD_B, V.hPData.mul _ _ hgPrimB hR1_B, V.hPData.mul _ _ hBC_B hAD_B,
        hAC_σ, hBD_σ, hBC_σ, hAD_σ] at hσ
      exact hσ
    · intro hσ
      refine V.hPData.inj _ _ hL_B hR_B ?_
      rw [V.hPData.mul _ _ hAC_B hBD_B, V.hPData.mul _ _ hgPrimB hR1_B, V.hPData.mul _ _ hBC_B hAD_B,
        hAC_σ, hBD_σ, hBC_σ, hAD_σ]
      exact hσ
  -- Helper: `isCrossRatioB` splits into distinctness + collinearity + `hall_iff`
  have hcr_unfold : isCrossRatioB m A B C D = true ↔
      (A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D) ∧
      OnLine (ι A) (ι B) (ι C) ∧ OnLine (ι A) (ι B) (ι D) ∧
      ∀ r s : Fin d,
        det2K r s (sv σ (cvec m.linePG m.F A)) (sv σ (cvec m.linePG m.F C)) *
          det2K r s (sv σ (cvec m.linePG m.F B)) (sv σ (cvec m.linePG m.F D)) =
        σ m.gPrim * (det2K r s (sv σ (cvec m.linePG m.F B)) (sv σ (cvec m.linePG m.F C)) *
          det2K r s (sv σ (cvec m.linePG m.F A)) (sv σ (cvec m.linePG m.F D))) := by
    unfold isCrossRatioB; dsimp only
    by_cases hdist : A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D
    · have hif1 : (A == B || A == C || A == D || B == C || B == D || C == D) = false := by
        simp [hdist.1, hdist.2.1, hdist.2.2.1, hdist.2.2.2.1, hdist.2.2.2.2.1, hdist.2.2.2.2.2]
      simp only [hif1, Bool.false_eq_true, ↓reduceIte]
      have hlineC : m.linePG A B C = true ↔ OnLine (ι A) (ι B) (ι C) := V.hLineIso A B C hdist.1
      have hlineD : m.linePG A B D = true ↔ OnLine (ι A) (ι B) (ι D) := V.hLineIso A B D hdist.1
      by_cases hlin : m.linePG A B C = true ∧ m.linePG A B D = true
      · rw [hlin.1, hlin.2]; simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [hall_iff]
        exact ⟨fun h => ⟨hdist, hlineC.1 hlin.1, hlineD.1 hlin.2, h⟩, fun h => h.2.2.2⟩
      · have hif2 : (!(m.linePG A B C && m.linePG A B D)) = true := by
          cases h1 : m.linePG A B C <;> cases h2 : m.linePG A B D <;> simp_all
        rw [hif2]; simp only [↓reduceIte]
        exact ⟨fun h => (by cases h), fun h => absurd ⟨hlineC.2 h.2.1, hlineD.2 h.2.2.1⟩ hlin⟩
    · have hif1 : (A == B || A == C || A == D || B == C || B == D || C == D) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq]
        by_contra hnot; push Not at hnot
        exact hdist ⟨hnot.1.1.1.1.1, hnot.1.1.1.1.2, hnot.1.1.1.2, hnot.1.1.2, hnot.1.2, hnot.2⟩
      rw [hif1]; simp only [↓reduceIte]
      exact ⟨fun h => (by cases h), fun h => absurd h.1 hdist⟩
  rw [hcr_unfold]
  refine and_congr_right fun hdist => and_congr_right fun hlineC => and_congr_right fun hlineD => ?_
  have hmk : ∀ P : Fin m.M, ∃ hne : sv σ (cvec m.linePG m.F P) ≠ 0,
      Projectivization.mk K (sv σ (cvec m.linePG m.F P)) hne = ι P := fun P =>
    let ⟨hne, h⟩ := V.hPData.coord P; ⟨hne, h.symm⟩
  constructor
  · intro hall uA uB uC uD α β γ δ huA huB huC huD hA hB hC hD huC_eq huD_eq
    obtain ⟨hneA, hmkA⟩ := hmk A; obtain ⟨hneB, hmkB⟩ := hmk B
    obtain ⟨hneC, hmkC⟩ := hmk C; obtain ⟨hneD, hmkD⟩ := hmk D
    obtain ⟨cA, hcA⟩ := (Projectivization.mk_eq_mk_iff K _ _ hneA huA).1 (hmkA.trans hA.symm)
    obtain ⟨cB, hcB⟩ := (Projectivization.mk_eq_mk_iff K _ _ hneB huB).1 (hmkB.trans hB.symm)
    obtain ⟨cC, hcC⟩ := (Projectivization.mk_eq_mk_iff K _ _ hneC huC).1 (hmkC.trans hC.symm)
    obtain ⟨cD, hcD⟩ := (Projectivization.mk_eq_mk_iff K _ _ hneD huD).1 (hmkD.trans hD.symm)
    have hAB_proj : Projectivization.mk K uA huA ≠ Projectivization.mk K uB huB := by
      rw [hA, hB]; exact ι.injective.ne hdist.1
    obtain ⟨r, s, hrs⟩ := hdet2_exists_ne huA huB hAB_proj
    have hEq := hall r s
    rw [← hcA, ← hcB, ← hcC, ← hcD,
      Units.smul_def, Units.smul_def, Units.smul_def, Units.smul_def,
      hdet2_scale, hdet2_scale, hdet2_scale, hdet2_scale] at hEq
    have hprod_ne : (cA : K) * (cC : K) * ((cB : K) * (cD : K)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero cA.ne_zero cC.ne_zero) (mul_ne_zero cB.ne_zero cD.ne_zero)
    have hEq' : det2K r s uA uC * det2K r s uB uD = σ m.gPrim * (det2K r s uB uC * det2K r s uA uD) := by
      apply mul_left_cancel₀ hprod_ne
      calc ((cA : K) * (cC : K) * ((cB : K) * (cD : K))) * (det2K r s uA uC * det2K r s uB uD)
          = ((cA : K) * (cC : K) * det2K r s uA uC) * ((cB : K) * (cD : K) * det2K r s uB uD) := by ring
        _ = σ m.gPrim * (((cB : K) * (cC : K) * det2K r s uB uC) * ((cA : K) * (cD : K) * det2K r s uA uD)) := hEq
        _ = ((cA : K) * (cC : K) * ((cB : K) * (cD : K))) * (σ m.gPrim * (det2K r s uB uC * det2K r s uA uD)) := by ring
    rw [huC_eq, huD_eq] at hEq'
    obtain ⟨hl1, hl2⟩ := hdet2_lin r s uA uB α β γ δ
    rw [hl1, hl2] at hEq'
    have hneg : (-(β * γ) - σ m.gPrim * -(α * δ)) * (det2K r s uA uB) ^ 2 = 0 := by
      linear_combination hEq'
    have h0 := (mul_eq_zero.1 hneg).resolve_right (pow_ne_zero 2 hrs)
    linear_combination -h0
  · intro hcr r s
    obtain ⟨hneA, hmkA⟩ := hmk A; obtain ⟨hneB, hmkB⟩ := hmk B
    obtain ⟨hneC, hmkC⟩ := hmk C; obtain ⟨hneD, hmkD⟩ := hmk D
    -- Express `sv σ (cvec C)` and `sv σ (cvec D)` as linear combinations of `sv σ (cvec A), sv σ (cvec B)`!
    have hcomb : ∀ {P : Fin m.M} (hneP : sv σ (cvec m.linePG m.F P) ≠ 0),
        Projectivization.mk K (sv σ (cvec m.linePG m.F P)) hneP = ι P →
        OnLine (ι A) (ι B) (ι P) →
        ∃ α β : K, sv σ (cvec m.linePG m.F P) = α • sv σ (cvec m.linePG m.F A) + β • sv σ (cvec m.linePG m.F B) := by
      intro P hneP hmkP hOn
      rw [← hmkA, ← hmkB, ← hmkP, onLine_mk_iff] at hOn
      obtain ⟨α, β, hab⟩ := hOn
      exact ⟨α, β, hab.symm⟩
    obtain ⟨α, β, hC_eq⟩ := hcomb hneC hmkC hlineC
    obtain ⟨γ, δ, hD_eq⟩ := hcomb hneD hmkD hlineD
    have hbg := hcr _ _ _ _ α β γ δ hneA hneB hneC hneD hmkA hmkB hmkC hmkD hC_eq hD_eq
    rw [hC_eq, hD_eq]
    obtain ⟨hl1, hl2⟩ := hdet2_lin r s (sv σ (cvec m.linePG m.F A)) (sv σ (cvec m.linePG m.F B)) α β γ δ
    rw [hl1, hl2, hbg]; ring

/-- Every `h ∈ GLV` preserves the cross-ratio 4-tuple set `crossRatio4Tuples m`. -/
theorem crossRatio4Tuples_perm_GL {f : ℤ[X]} {ℓ : Labelling f} {m : G3Model f.natDegree}
    [Fact m.p.Prime] {σ ι ιStar} (V : G3Model.ValidCore ℓ m σ ι ιStar)
    (h : GammaL (GaloisField m.p m.e) (Fin (m.kd + 3) → GaloisField m.p m.e))
    (hhGL : (h : Perm (Fin (m.kd + 3) → GaloisField m.p m.e)) ∈
      GLV (GaloisField m.p m.e) (Fin (m.kd + 3) → GaloisField m.p m.e)) :
    let π : Perm (Fin m.M) := ι.symm.permCongr (projHom _ _ h)
    (crossRatio4Tuples m).toFinset.image (fun u => π ∘ u) = (crossRatio4Tuples m).toFinset := by
  let K := GaloisField m.p m.e
  let d := m.kd + 3
  obtain ⟨L, hL⟩ := hhGL
  have hpres : ∀ (g : GammaL K (Fin d → K)) (Lg : (Fin d → K) ≃ₗ[K] (Fin d → K)),
      (g : Perm _) = linearToPerm K _ Lg →
      ∀ u : Fin 4 → Fin m.M, isCrossRatioB m (u 0) (u 1) (u 2) (u 3) = true →
        let πg : Perm (Fin m.M) := ι.symm.permCongr (projHom K _ g)
        isCrossRatioB m (πg (u 0)) (πg (u 1)) (πg (u 2)) (πg (u 3)) = true := by
    intro g Lg hgL u hu πg
    obtain ⟨hdist, hC, hD, hcr⟩ := (isCrossRatioB_iff V (u 0) (u 1) (u 2) (u 3)).1 hu
    have hπ_mk : ∀ (P : Fin m.M) (v : Fin d → K) (hv : v ≠ 0),
        Projectivization.mk K v hv = ι P →
        Projectivization.mk K (Lg v) (by intro h0; exact hv (Lg.injective (h0.trans (map_zero Lg).symm))) =
          ι (πg P) := fun P v hv hmk => by
      simp only [πg, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
      rw [← hmk]
      change _ = projPerm g (Projectivization.mk K v hv)
      rw [projPerm_mk g v hv (GammaL_apply_ne_zero g hv)]
      congr 1; exact (congrFun (congrArg DFunLike.coe hgL) v).symm
    have hLine_g : ∀ P Q R : Fin m.M, OnLine (ι P) (ι Q) (ι R) → OnLine (ι (πg P)) (ι (πg Q)) (ι (πg R)) := by
      intro P Q R hOn
      rw [← Projectivization.mk_rep (ι P), ← Projectivization.mk_rep (ι Q),
        ← Projectivization.mk_rep (ι R), onLine_mk_iff] at hOn
      obtain ⟨a, b, hab⟩ := hOn
      rw [← hπ_mk P _ (ι P).rep_ne_zero (Projectivization.mk_rep _),
          ← hπ_mk Q _ (ι Q).rep_ne_zero (Projectivization.mk_rep _),
          ← hπ_mk R _ (ι R).rep_ne_zero (Projectivization.mk_rep _), onLine_mk_iff]
      exact ⟨a, b, by rw [← map_smul, ← map_smul, ← map_add, hab]⟩
    refine (isCrossRatioB_iff V (πg (u 0)) (πg (u 1)) (πg (u 2)) (πg (u 3))).2
      ⟨⟨πg.injective.ne hdist.1, πg.injective.ne hdist.2.1, πg.injective.ne hdist.2.2.1,
        πg.injective.ne hdist.2.2.2.1, πg.injective.ne hdist.2.2.2.2.1, πg.injective.ne hdist.2.2.2.2.2⟩,
       hLine_g _ _ _ hC, hLine_g _ _ _ hD, ?_⟩
    intro uA uB uC uD α β γ δ huA huB huC huD hA hB hC hD hC_eq hD_eq
    have hinv_ne : ∀ {v : Fin d → K}, v ≠ 0 → Lg.symm v ≠ 0 := fun hv h0 =>
      hv (Lg.symm.injective (h0.trans (map_zero Lg.symm).symm))
    have hinv_mk : ∀ (P : Fin m.M) (v : Fin d → K) (hv : v ≠ 0),
        Projectivization.mk K v hv = ι (πg P) →
        Projectivization.mk K (Lg.symm v) (hinv_ne hv) = ι P := fun P v hv hmk => by
      apply (projHom K _ g).injective
      change projPerm g (Projectivization.mk K (Lg.symm v) (hinv_ne hv)) = projHom K _ g (ι P)
      rw [projPerm_mk g (Lg.symm v) (hinv_ne hv) (GammaL_apply_ne_zero g (hinv_ne hv))]
      have hgv : (g : Perm _) (Lg.symm v) = v := by
        rw [hgL]; exact Lg.apply_symm_apply v
      have h1 : Projectivization.mk K ((g : Perm _) (Lg.symm v)) (GammaL_apply_ne_zero g (hinv_ne hv)) =
          Projectivization.mk K v hv := by congr 1
      rw [h1, hmk]
      dsimp only [πg, Equiv.permCongr_apply]
      rw [Equiv.symm_symm, Equiv.apply_symm_apply]
    refine hcr (Lg.symm uA) (Lg.symm uB) (Lg.symm uC) (Lg.symm uD) α β γ δ
      (hinv_ne huA) (hinv_ne huB) (hinv_ne huC) (hinv_ne huD)
      (hinv_mk (u 0) uA huA hA) (hinv_mk (u 1) uB huB hB)
      (hinv_mk (u 2) uC huC hC) (hinv_mk (u 3) uD huD hD)
      (by rw [hC_eq, map_add, map_smul, map_smul])
      (by rw [hD_eq, map_add, map_smul, map_smul])
  intro π
  ext v
  simp only [Finset.mem_image, List.mem_toFinset, mem_crossRatio4Tuples]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact hpres h L hL.symm u hu
  · intro hv
    refine ⟨(π⁻¹ : Perm (Fin m.M)) ∘ v, ?_, funext fun t => by simp [Function.comp]⟩
    have hπinv : π⁻¹ = ι.symm.permCongr (projHom K _ h⁻¹) := by
      apply Equiv.ext; intro P; apply π.injective
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
      dsimp only [π, Equiv.permCongr_apply]
      rw [Equiv.symm_symm, Equiv.apply_symm_apply, map_inv, ← Perm.mul_apply, mul_inv_cancel,
        Perm.one_apply, Equiv.symm_apply_apply]
    have hLinv : ((h⁻¹ : GammaL K (Fin d → K)) : Perm _) = linearToPerm K _ L.symm := by
      apply Equiv.ext; intro x
      change (h : Perm _)⁻¹ x = L.symm x
      apply (h : Perm _).injective
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, ← hL]
      exact (L.apply_symm_apply x).symm
    simpa [hπinv] using hpres h⁻¹ L.symm hLinv v hv

/-- When `2 ≤ m.e`, distinct Frobenius powers `frob^j₁`, `frob^j₂` (`j₁ ≠ j₂ : Fin m.e`)
map `crossRatio4Tuples m` to DISTINCT 4-tuple sets! -/
theorem crossRatio4Tuples_frob_ne {f : ℤ[X]} {ℓ : Labelling f} {m : G3Model f.natDegree}
    [Fact m.p.Prime] {σ ι ιStar} (V : G3Model.ValidCore ℓ m σ ι ιStar)
    (he2 : 2 ≤ m.e) {j₁ j₂ : Fin m.e} (hjne : j₁ ≠ j₂) :
    let K := GaloisField m.p m.e
    let d := m.kd + 3
    let hF : GammaL K (Fin d → K) := ⟨coordAut d (Geometry.frobAut K m.p), coordAut_mem _ _⟩
    let π₁ : Perm (Fin m.M) := ι.symm.permCongr (projHom K _ (hF ^ j₁.1))
    let π₂ : Perm (Fin m.M) := ι.symm.permCongr (projHom K _ (hF ^ j₂.1))
    (crossRatio4Tuples m).toFinset.image (fun u => π₁ ∘ u) ≠
      (crossRatio4Tuples m).toFinset.image (fun u => π₂ ∘ u) := by
  dsimp only
  let K := GaloisField m.p m.e
  let d := m.kd + 3
  let hF : GammaL K (Fin d → K) := ⟨coordAut d (Geometry.frobAut K m.p), coordAut_mem _ _⟩
  let π₁ : Perm (Fin m.M) := ι.symm.permCongr (projHom K _ (hF ^ j₁.1))
  let π₂ : Perm (Fin m.M) := ι.symm.permCongr (projHom K _ (hF ^ j₂.1))
  obtain ⟨u, hu, huGen⟩ := V.hPrim
  have hord_u : orderOf u = m.q - 1 := by
    have := orderOf_eq_card_of_forall_mem_zpowers huGen
    rw [Nat.card_units, GaloisField.card m.p m.e (Nat.ne_of_gt V.he), V.hq] at this; exact this
  have hq4 : 4 ≤ m.q := by
    have hp2 : 2 ≤ m.p := (Fact.out : m.p.Prime).two_le
    rw [← V.hq]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ m.p ^ 2 := Nat.pow_le_pow_left hp2 2
      _ ≤ m.p ^ m.e := Nat.pow_le_pow_right (by omega) he2
  have hu_ne1 : (u : K) ≠ 1 := by
    intro h1
    have hu1 : u = 1 := Units.ext h1
    rw [hu1, orderOf_one] at hord_u; omega
  have hF_pow_apply : ∀ (k : ℕ) (v : Fin d → K) (l : Fin d),
      ((hF ^ k : GammaL K (Fin d → K)) : Perm _) v l = (v l) ^ (m.p ^ k) := fun k => by
    induction k with
    | zero => intro v l; simp
    | succ k ih =>
      intro v l
      rw [pow_succ']
      change ((hF : Perm _) (((hF ^ k : GammaL K (Fin d → K)) : Perm _) v)) l = _
      change Geometry.frobAut K m.p ((((hF ^ k : GammaL K (Fin d → K)) : Perm _) v) l) = _
      rw [Geometry.frobAut_apply, ih, ← pow_mul, ← pow_succ]
  -- Construct witness `w = ![A, B, C, D] ∈ crossRatio4Tuples m` on `e0, e1, e0+e1, u•e0+e1`!
  let i0d : Fin d := ⟨0, by omega⟩
  let i1d : Fin d := ⟨1, by omega⟩
  have h01 : i0d ≠ i1d := by intro h; have := congrArg Fin.val h; simp [i0d, i1d] at this
  let e0 : Fin d → K := Pi.single i0d 1
  let e1 : Fin d → K := Pi.single i1d 1
  let eC : Fin d → K := e0 + e1
  let eD : Fin d → K := (u : K) • e0 + e1
  have he0 : e0 ≠ 0 := fun h => one_ne_zero (α := K) (by simpa [e0] using congrFun h i0d)
  have he1 : e1 ≠ 0 := fun h => one_ne_zero (α := K) (by simpa [e1] using congrFun h i1d)
  have heC : eC ≠ 0 := fun h => one_ne_zero (α := K) (by simpa [eC, e0, e1, h01] using congrFun h i0d)
  have heD : eD ≠ 0 := fun h => one_ne_zero (α := K) (by simpa [eD, e0, e1, h01.symm] using congrFun h i1d)
  let A : Fin m.M := ι.symm (Projectivization.mk K e0 he0)
  let B : Fin m.M := ι.symm (Projectivization.mk K e1 he1)
  let C : Fin m.M := ι.symm (Projectivization.mk K eC heC)
  let D : Fin m.M := ι.symm (Projectivization.mk K eD heD)
  have hw_mem : (![A, B, C, D] : Fin 4 → Fin m.M) ∈ (crossRatio4Tuples m).toFinset := by
    rw [List.mem_toFinset, mem_crossRatio4Tuples]
    have hAB : A ≠ B := fun h => by
      have h' := congrArg ι h; simp only [A, B, Equiv.apply_symm_apply, Projectivization.mk_eq_mk_iff] at h'
      obtain ⟨c, hc⟩ := h'; have := congrFun hc i1d; simp [e0, e1, h01, Units.smul_def] at this
    have hAC : A ≠ C := fun h => by
      have h' := congrArg ι h; simp only [A, C, Equiv.apply_symm_apply, Projectivization.mk_eq_mk_iff] at h'
      obtain ⟨c, hc⟩ := h'; have := congrFun hc i1d; simp [eC, e0, e1, h01, Units.smul_def] at this
    have hAD : A ≠ D := fun h => by
      have h' := congrArg ι h; simp only [A, D, Equiv.apply_symm_apply, Projectivization.mk_eq_mk_iff] at h'
      obtain ⟨c, hc⟩ := h'; have := congrFun hc i1d; simp [eD, e0, e1, h01, Units.smul_def] at this
    have hBC : B ≠ C := fun h => by
      have h' := congrArg ι h; simp only [B, C, Equiv.apply_symm_apply, Projectivization.mk_eq_mk_iff] at h'
      obtain ⟨c, hc⟩ := h'; have := congrFun hc i0d; simp [eC, e0, e1, h01.symm, Units.smul_def] at this
    have hBD : B ≠ D := fun h => by
      have h' := congrArg ι h; simp only [B, D, Equiv.apply_symm_apply, Projectivization.mk_eq_mk_iff] at h'
      obtain ⟨c, hc⟩ := h'; have := congrFun hc i0d; simp [eD, e0, e1, h01.symm, Units.smul_def] at this
    have hCD : C ≠ D := fun h => by
      have h' := congrArg ι h; simp only [C, D, Equiv.apply_symm_apply, Projectivization.mk_eq_mk_iff] at h'
      obtain ⟨c, hc⟩ := h'
      have h0 := congrFun hc i0d; have h1 := congrFun hc i1d
      simp only [eC, eD, e0, e1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Units.smul_def,
        Pi.single_eq_same, Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h01.symm,
        add_zero, zero_add, mul_one, mul_zero] at h0 h1
      exact hu_ne1 (by rw [← h0, h1, one_mul])
    have hOn_of : ∀ (P : Fin m.M) (v : Fin d → K) (hv : v ≠ 0) (α β : K),
        Projectivization.mk K v hv = ι P → v = α • e0 + β • e1 → OnLine (ι A) (ι B) (ι P) := by
      intro P v hv α β hmk hv_eq
      have hA' : ι A = Projectivization.mk K e0 he0 := Equiv.apply_symm_apply ι _
      have hB' : ι B = Projectivization.mk K e1 he1 := Equiv.apply_symm_apply ι _
      rw [hA', hB', ← hmk, onLine_mk_iff]
      exact ⟨α, β, hv_eq.symm⟩
    refine (isCrossRatioB_iff V A B C D).2 ⟨⟨hAB, hAC, hAD, hBC, hBD, hCD⟩,
      hOn_of C eC heC 1 1 (Equiv.apply_symm_apply ι _).symm (by simp [eC]),
      hOn_of D eD heD (u : K) 1 (Equiv.apply_symm_apply ι _).symm (by simp [eD]), ?_⟩
    intro uA uB uC uD α β γ δ huA huB huC huD hA hB hC hD hC_eq hD_eq
    obtain ⟨cA, hcA⟩ := (Projectivization.mk_eq_mk_iff K _ _ huA he0).1 (hA.trans (Equiv.apply_symm_apply ι _))
    obtain ⟨cB, hcB⟩ := (Projectivization.mk_eq_mk_iff K _ _ huB he1).1 (hB.trans (Equiv.apply_symm_apply ι _))
    obtain ⟨cC, hcC⟩ := (Projectivization.mk_eq_mk_iff K _ _ huC heC).1 (hC.trans (Equiv.apply_symm_apply ι _))
    obtain ⟨cD, hcD⟩ := (Projectivization.mk_eq_mk_iff K _ _ huD heD).1 (hD.trans (Equiv.apply_symm_apply ι _))
    have huA_val : uA = (cA : K) • e0 := by rw [← hcA, Units.smul_def]
    have huB_val : uB = (cB : K) • e1 := by rw [← hcB, Units.smul_def]
    have huC_val : uC = (cC : K) • eC := by rw [← hcC, Units.smul_def]
    have huD_val : uD = (cD : K) • eD := by rw [← hcD, Units.smul_def]
    rw [huA_val, huB_val, huC_val] at hC_eq
    rw [huA_val, huB_val, huD_val] at hD_eq
    have hC0 := congrFun hC_eq i0d; have hC1 := congrFun hC_eq i1d
    have hD0 := congrFun hD_eq i0d; have hD1 := congrFun hD_eq i1d
    simp only [eC, eD, e0, e1, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_same, Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h01.symm,
      add_zero, zero_add, mul_one, mul_zero] at hC0 hC1 hD0 hD1
    rw [← hu]
    have hα : α = (cC : K) * (cA : K)⁻¹ := by rw [hC0, mul_assoc, mul_inv_cancel₀ cA.ne_zero, mul_one]
    have hβ : β = (cC : K) * (cB : K)⁻¹ := by rw [hC1, mul_assoc, mul_inv_cancel₀ cB.ne_zero, mul_one]
    have hγ : γ = (cD : K) * (u : K) * (cA : K)⁻¹ := by rw [hD0, mul_assoc, mul_inv_cancel₀ cA.ne_zero, mul_one]
    have hδ : δ = (cD : K) * (cB : K)⁻¹ := by rw [hD1, mul_assoc, mul_inv_cancel₀ cB.ne_zero, mul_one]
    rw [hα, hβ, hγ, hδ]; ring
  -- Now assume for contradiction the two images are equal, so `π₁ ∘ ![A,B,C,D] = π₂ ∘ w'`!
  intro himg_eq
  have hmem1 : (fun t => π₁ (![A, B, C, D] t)) ∈ (crossRatio4Tuples m).toFinset.image (fun u => π₁ ∘ u) :=
    Finset.mem_image.2 ⟨![A, B, C, D], hw_mem, rfl⟩
  rw [himg_eq, Finset.mem_image] at hmem1
  obtain ⟨w', hw', hww⟩ := hmem1
  rw [List.mem_toFinset, mem_crossRatio4Tuples] at hw'
  -- Compute the cross-ratio of `π₁ ∘ ![A,B,C,D]` directly (`u^{p^{j₁}}`) vs via `π₂ ∘ w'` (`u^{p^{j₂}}`)!
  let eD1 : Fin d → K := (u : K) ^ (m.p ^ j₁.1) • e0 + e1
  have heD1 : eD1 ≠ 0 := fun h => one_ne_zero (α := K) (by simpa [eD1, e0, e1, h01.symm] using congrFun h i1d)
  have hπ1_A : Projectivization.mk K e0 he0 = ι (π₁ A) := by
    simp only [π₁, A, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    change _ = projPerm (hF ^ j₁.1) _
    rw [projPerm_mk (hF ^ j₁.1) e0 he0 (GammaL_apply_ne_zero _ he0)]
    congr 1; funext l; rw [hF_pow_apply]
    by_cases hl : l = i0d
    · subst hl; simp [e0]
    · simp [e0, hl, zero_pow (Nat.ne_of_gt (pow_pos (Fact.out : m.p.Prime).pos _))]
  have hπ1_B : Projectivization.mk K e1 he1 = ι (π₁ B) := by
    simp only [π₁, B, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    change _ = projPerm (hF ^ j₁.1) _
    rw [projPerm_mk (hF ^ j₁.1) e1 he1 (GammaL_apply_ne_zero _ he1)]
    congr 1; funext l; rw [hF_pow_apply]
    by_cases hl : l = i1d
    · subst hl; simp [e1]
    · simp [e1, hl, zero_pow (Nat.ne_of_gt (pow_pos (Fact.out : m.p.Prime).pos _))]
  have hπ1_C : Projectivization.mk K eC heC = ι (π₁ C) := by
    simp only [π₁, C, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    change _ = projPerm (hF ^ j₁.1) _
    rw [projPerm_mk (hF ^ j₁.1) eC heC (GammaL_apply_ne_zero _ heC)]
    congr 1; funext l; rw [hF_pow_apply]
    by_cases h0 : l = i0d
    · subst h0; simp [eC, e0, e1, h01]
    · by_cases h1 : l = i1d
      · subst h1; simp [eC, e0, e1, h01.symm]
      · simp [eC, e0, e1, h0, h1, zero_pow (Nat.ne_of_gt (pow_pos (Fact.out : m.p.Prime).pos _))]
  have hπ1_D : Projectivization.mk K eD1 heD1 = ι (π₁ D) := by
    simp only [π₁, D, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    change _ = projPerm (hF ^ j₁.1) _
    rw [projPerm_mk (hF ^ j₁.1) eD heD (GammaL_apply_ne_zero _ heD)]
    congr 1; funext l; rw [hF_pow_apply]
    by_cases h0 : l = i0d
    · subst h0; simp [eD, eD1, e0, e1, h01]
    · by_cases h1 : l = i1d
      · subst h1; simp [eD, eD1, e0, e1, h01.symm]
      · simp [eD, eD1, e0, e1, h0, h1, zero_pow (Nat.ne_of_gt (pow_pos (Fact.out : m.p.Prime).pos _))]
  -- Pull back `e0, e1, eC, eD1` by `(hF ^ j₂.1)⁻¹` (`e_l ↦ e_l^{p^{e - j₂}}` since `hF^e = 1`)!
  let _ : Fintype K := Fintype.ofFinite K
  have hq_pow : ∀ x : K, x ^ m.q = x := fun x => by
    have hcard : Fintype.card K = m.q := by
      rw [Fintype.card_eq_nat_card, GaloisField.card m.p m.e (Nat.ne_of_gt V.he), V.hq]
    simpa [hcard] using FiniteField.pow_card x
  let k2 : ℕ := m.e - j₂.1
  have hF_inv : (hF ^ j₂.1)⁻¹ = hF ^ k2 := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add, show j₂.1 + k2 = m.e by omega]
    apply Subtype.ext; apply Equiv.ext; intro v; funext l
    rw [hF_pow_apply, V.hq]
    exact hq_pow (v l)
  let eD2 : Fin d → K := ((u : K) ^ (m.p ^ j₁.1)) ^ (m.p ^ k2) • e0 + e1
  have heD2 : eD2 ≠ 0 := fun h => one_ne_zero (α := K) (by simpa [eD2, e0, e1, h01.symm] using congrFun h i1d)
  have hinv_act : ∀ (P : Fin m.M) (v : Fin d → K) (hv : v ≠ 0),
      Projectivization.mk K v hv = ι (π₂ P) →
      Projectivization.mk K (((hF ^ k2 : GammaL K (Fin d → K)) : Perm _) v) (GammaL_apply_ne_zero _ hv) = ι P := by
    intro P v hv hmk
    have h1 : projHom K _ (hF ^ k2) (ι (π₂ P)) = ι P := by
      dsimp only [π₂, Equiv.permCongr_apply]
      rw [Equiv.symm_symm, Equiv.apply_symm_apply, ← hF_inv, ← Perm.mul_apply, ← map_mul,
        inv_mul_cancel, map_one, Perm.one_apply]
    rw [← h1, ← hmk]
    change _ = projPerm (hF ^ k2) _
    rw [projPerm_mk (hF ^ k2) v hv (GammaL_apply_ne_zero _ hv)]
  have hEq0 : π₂ (w' 0) = π₁ A := congrFun hww 0
  have hEq1 : π₂ (w' 1) = π₁ B := congrFun hww 1
  have hEq2 : π₂ (w' 2) = π₁ C := congrFun hww 2
  have hEq3 : π₂ (w' 3) = π₁ D := congrFun hww 3
  have hw0 : Projectivization.mk K e0 he0 = ι (w' 0) := by
    have h := hinv_act (w' 0) e0 he0 (hπ1_A.trans (congrArg ι hEq0.symm))
    rw [← h]; congr 1; funext l; rw [hF_pow_apply]
    by_cases hl : l = i0d
    · subst hl; simp [e0]
    · simp [e0, hl, zero_pow (Nat.ne_of_gt (pow_pos (Fact.out : m.p.Prime).pos _))]
  have hw1 : Projectivization.mk K e1 he1 = ι (w' 1) := by
    have h := hinv_act (w' 1) e1 he1 (hπ1_B.trans (congrArg ι hEq1.symm))
    rw [← h]; congr 1; funext l; rw [hF_pow_apply]
    by_cases hl : l = i1d
    · subst hl; simp [e1]
    · simp [e1, hl, zero_pow (Nat.ne_of_gt (pow_pos (Fact.out : m.p.Prime).pos _))]
  have hw2 : Projectivization.mk K eC heC = ι (w' 2) := by
    have h := hinv_act (w' 2) eC heC (hπ1_C.trans (congrArg ι hEq2.symm))
    rw [← h]; congr 1; funext l; rw [hF_pow_apply]
    by_cases h0 : l = i0d
    · subst h0; simp [eC, e0, e1, h01]
    · by_cases h1 : l = i1d
      · subst h1; simp [eC, e0, e1, h01.symm]
      · simp [eC, e0, e1, h0, h1, zero_pow (Nat.ne_of_gt (pow_pos (Fact.out : m.p.Prime).pos _))]
  have hw3 : Projectivization.mk K eD2 heD2 = ι (w' 3) := by
    have h := hinv_act (w' 3) eD1 heD1 (hπ1_D.trans (congrArg ι hEq3.symm))
    rw [← h]; congr 1; funext l; rw [hF_pow_apply]
    by_cases h0 : l = i0d
    · subst h0; simp [eD1, eD2, e0, e1, h01]
    · by_cases h1 : l = i1d
      · subst h1; simp [eD1, eD2, e0, e1, h01.symm]
      · simp [eD1, eD2, e0, e1, h0, h1, zero_pow (Nat.ne_of_gt (pow_pos (Fact.out : m.p.Prime).pos _))]
  have hcr' := ((isCrossRatioB_iff V (w' 0) (w' 1) (w' 2) (w' 3)).1 hw').2.2.2
    e0 e1 eC eD2 1 1 (((u : K) ^ (m.p ^ j₁.1)) ^ (m.p ^ k2)) 1
    he0 he1 heC heD2 hw0 hw1 hw2 hw3 (by simp [eC]) (by simp [eD2])
  simp only [one_mul, mul_one, ← hu] at hcr'
  -- Raise both sides of `u^{p^{j₁+k2}} = u` to the `p^{j₂}` power → `u^{p^{j₁}} = u^{p^{j₂}}`!
  have hu_eq : (u : K) ^ (m.p ^ j₁.1) = (u : K) ^ (m.p ^ j₂.1) := by
    have hpow := congrArg (fun x : K => x ^ (m.p ^ j₂.1)) hcr'
    rw [← pow_mul, ← pow_mul, ← pow_add, show k2 + j₂.1 = m.e by omega, pow_mul, V.hq] at hpow
    rwa [hq_pow] at hpow
  -- Contradict `j₁ ≠ j₂` using `orderOf u = p^e - 1`!
  have hj_eq : j₁.1 = j₂.1 := by
    clear hcr' hw3 hw2 hw1 hw0 hEq3 hEq2 hEq1 hEq0 hinv_act heD2 eD2 hF_inv k2
      hπ1_D hπ1_C hπ1_B hπ1_A heD1 eD1 hww hw' w' himg_eq π₁ π₂ hjne
    wlog hle : j₁.1 ≤ j₂.1 generalizing j₁ j₂
    · exact (this (j₁ := j₂) (j₂ := j₁) hu_eq.symm (by omega)).symm
    by_contra hne
    have hlt : j₁.1 < j₂.1 := by omega
    have hpow_diff : u ^ (m.p ^ j₂.1 - m.p ^ j₁.1) = 1 := by
      apply Units.ext
      have h1 : (u : K) ^ (m.p ^ j₂.1 - m.p ^ j₁.1) * (u : K) ^ (m.p ^ j₁.1) = 1 * (u : K) ^ (m.p ^ j₁.1) := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.pow_le_pow_right (Fact.out : m.p.Prime).pos hle), hu_eq, one_mul]
      exact mul_right_cancel₀ (pow_ne_zero (m.p ^ j₁.1) u.ne_zero) (by simpa using h1)
    have hdvd : m.p ^ m.e - 1 ∣ m.p ^ j₂.1 - m.p ^ j₁.1 := by
      rw [V.hq, ← hord_u]; exact orderOf_dvd_of_pow_eq_one hpow_diff
    have hpos : 0 < m.p ^ j₂.1 - m.p ^ j₁.1 := by
      have := Nat.pow_lt_pow_right (Fact.out : m.p.Prime).one_lt hlt; omega
    have hlt2 : m.p ^ j₂.1 < m.p ^ m.e := Nat.pow_lt_pow_right (Fact.out : m.p.Prime).one_lt j₂.2
    have hge1 : 1 ≤ m.p ^ j₁.1 := Nat.one_le_pow j₁.1 m.p (Fact.out : m.p.Prime).pos
    have hle2 := Nat.le_of_dvd hpos hdvd; omega
  exact hjne (Fin.ext hj_eq)

end OuterCrossRatio

end GaloisGroups.E2E.Primitive
