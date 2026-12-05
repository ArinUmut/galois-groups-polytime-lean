import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogDefs
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogSound

/-!
# Family `G3` Lifted Generator Specifications (`PhaseD_AS.G3Flag.RecogSoundLift`)

Proves lifting lemmas (`liftPermViaInc?_sound_B`, `dotInc_ext_right`, `liftPGTo2M?_of_gammaL`,
`dualSwap2M_spec`, `liftPGList?_mem`) and packages the complete algebraic properties of the lifted
generator tower `tGens ⊆ zGens ⊆ aPlusGens ⊆ aGens` (`g3LiftedGens_spec`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Core
open GaloisGroups.E2E.Geometry (tr mem_tr LR IsLineIso FrameC gFrame baseList addP mulP
  zeroP oneP cvec projEqV sv PData permV opDiag opPow charT i0 transvList diagList frobList gensA
  labelOf permOfFun permOfFun_apply)
open scoped LinearAlgebra.Projectivization Matrix

noncomputable section RecogSoundLift

/-! ## 1. Lifting Lemmas (`liftPermViaInc?`, `liftPGTo2M?`, `dualSwap2M`, `liftPGList?`) -/

/-- If `liftPermViaInc? inc σ = some π` on an injective-incidence subset family `B`, then `π`
permutes the subsets of `B` via `σ` (`(B j).toFinset.map π = (B (σ j)).toFinset`). -/
theorem liftPermViaInc?_sound_B {n M : ℕ} {B : Fin M → List (Fin n)}
    (_hinc_nd : ((List.finRange n).map fun r =>
      canonFinList ((List.finRange M).filter fun j => decide (r ∈ B j))).Nodup)
    {σ : Perm (Fin M)} {π : Perm (Fin n)}
    (hlift : liftPermViaInc? (fun r => (List.finRange M).filter fun j => decide (r ∈ B j)) σ = some π) :
    ∀ j : Fin M, (B j).toFinset.map π.toEmbedding = (B (σ j)).toFinset := by
  set inc : Fin n → List (Fin M) := fun r => (List.finRange M).filter fun j => decide (r ∈ B j)
  unfold liftPermViaInc? at hlift
  dsimp only at hlift
  have hany : ¬((List.finRange n).map fun r => (List.finRange n).find? fun r' =>
      canonFinList (inc r') == canonFinList ((inc r).map σ)).any Option.isNone = true := by
    intro h; rw [ite_eq_left h] at hlift; cases hlift
  rw [ite_eq_right hany] at hlift
  have hnd : ((List.finRange n).map fun r =>
      ((List.finRange n).find? fun r' => canonFinList (inc r') == canonFinList ((inc r).map σ)).getD r).Nodup := by
    by_contra h; rw [ite_eq_right h] at hlift; cases hlift
  rw [ite_eq_left hnd] at hlift
  obtain ⟨rfl⟩ := Option.some.inj hlift
  have hpush_some : ∀ r : Fin n, ∃ r' : Fin n,
      ((List.finRange n).find? fun r' => canonFinList (inc r') == canonFinList ((inc r).map σ)) = some r' := fun r => by
    cases hf : (List.finRange n).find? fun r' => canonFinList (inc r') == canonFinList ((inc r).map σ) with
    | none =>
      exfalso; apply hany; rw [List.any_eq_true]
      exact ⟨none, List.mem_map.2 ⟨r, List.mem_finRange r, hf⟩, rfl⟩
    | some r' => exact ⟨r', rfl⟩
  let fFun : Fin n → Fin n := fun r =>
    (((List.finRange n).find? fun r' => canonFinList (inc r') == canonFinList ((inc r).map σ)).getD r)
  have hf_inj : Function.Injective fFun := fun a b hab => by
    have h1 : fFun a = ((List.finRange n).map fFun)[a.1]'(by rw [List.length_map, List.length_finRange]; exact a.2) := by
      simp [List.getElem_map]
    have h2 : fFun b = ((List.finRange n).map fFun)[b.1]'(by rw [List.length_map, List.length_finRange]; exact b.2) := by
      simp [List.getElem_map]
    rw [h1, h2] at hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hab)
  have hf_inc : ∀ r : Fin n, canonFinList (inc (permOfFun fFun r)) = canonFinList ((inc r).map σ) := fun r => by
    rw [permOfFun_apply hf_inj]
    obtain ⟨r', hr'⟩ := hpush_some r
    have heq : fFun r = r' := by simp [fFun, hr']
    rw [heq]
    exact beq_iff_eq.1 (List.find?_some (p := fun r' => canonFinList (inc r') == canonFinList ((inc r).map σ)) hr')
  intro j; ext y; obtain ⟨r, rfl⟩ := (permOfFun fFun).surjective y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, List.mem_toFinset]
  change (∃ a ∈ B j, (permOfFun fFun) a = (permOfFun fFun) r) ↔ (permOfFun fFun) r ∈ B (σ j)
  simp only [Equiv.apply_eq_iff_eq, exists_eq_right]
  have hmem := congrArg (σ j ∈ ·) ((canonFinList_eq_iff _ _).1 (hf_inc r))
  simp only [inc, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    List.mem_map, Equiv.apply_eq_iff_eq, exists_eq_right] at hmem
  exact Iff.of_eq hmem.symm

/-- Uniqueness of hyperplane determined by its incident points in `ℙ(V)`. -/
theorem dotInc_ext_right {K : Type*} [Field K] {d : ℕ} {Q₁ Q₂ : ℙ K (Fin d → K)}
    (h : ∀ P : ℙ K (Fin d → K), dotInc P Q₁ ↔ dotInc P Q₂) : Q₁ = Q₂ := by
  have hperp : dotPerp Q₁.submodule = dotPerp Q₂.submodule := by
    ext v; by_cases hv : v = 0
    · simp [hv]
    · have h1 := h (Projectivization.mk K v hv)
      have hiff : ∀ Q : ℙ K (Fin d → K), v ∈ dotPerp Q.submodule ↔ dotInc (Projectivization.mk K v hv) Q := fun Q => by
        rw [← Projectivization.mk_rep Q, dotInc_mk_iff]
        constructor
        · intro hvQ; exact hvQ Q.rep (by rw [Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self _)
        · intro h0 w hw
          rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hw
          obtain ⟨c, rfl⟩ := hw; rw [LinearMap.BilinForm.smul_right, h0, mul_zero]
      rw [hiff, hiff]; exact h1
  have hsub : Q₁.submodule = Q₂.submodule := by
    rw [← dotPerp_dotPerp Q₁.submodule, hperp, dotPerp_dotPerp]
  have hmem : Q₁.rep ∈ Q₂.submodule := hsub ▸ (by rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _)
  rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hc0 : c ≠ 0 := fun h0 => Q₁.rep_ne_zero (by rw [← hc, h0, zero_smul])
  rw [← Projectivization.mk_rep Q₁, ← Projectivization.mk_rep Q₂, Projectivization.mk_eq_mk_iff]
  exact ⟨Units.mk0 c hc0, hc⟩

/-- `dualGammaL` preserves projective orthogonality `dotInc`. -/
private theorem dotInc_dualGammaL {K : Type*} [Field K] {d : ℕ} [NeZero d]
    (h : GammaL K (Fin d → K)) (P Q : ℙ K (Fin d → K)) :
    dotInc (projHom K (Fin d → K) h P) (projHom K (Fin d → K) (dualGammaL h) Q) ↔ dotInc P Q := by
  refine Projectivization.ind (fun u hu => Projectivization.ind (fun v hv => ?_) Q) P
  change dotInc (Projectivization.mk K ((h : Perm _) u) (GammaL_apply_ne_zero h hu))
    (Projectivization.mk K ((dualGammaL h : Perm _) v) (GammaL_apply_ne_zero (dualGammaL h) hv)) ↔
    dotInc (Projectivization.mk K u hu) (Projectivization.mk K v hv)
  rw [dotInc_mk_iff, dotInc_mk_iff, dotBilin_dualGammaL]
  exact map_eq_zero_iff (gammaSigma K (Fin d → K) h) (RingEquiv.injective _)

/-- Exact specification of `liftPGTo2M?` on a semilinear projective map `h ∈ GammaL`. -/
theorem liftPGTo2M?_of_gammaL {K : Type*} [Field K] {d M : ℕ} [NeZero d]
    {incPG : Fin M → Fin M → Bool}
    {ι ιStar : Fin M ≃ ℙ K (Fin d → K)}
    (hInc : ∀ P Q : Fin M, incPG P Q = true ↔ dotInc (ι P) (ιStar Q))
    (h : GammaL K (Fin d → K)) :
    let πPG : Perm (Fin M) := ι.symm.permCongr (projHom K (Fin d → K) h)
    let πStar : Perm (Fin M) := ιStar.symm.permCongr (projHom K (Fin d → K) (dualGammaL h))
    ∃ π2 : Perm (Fin (2 * M)),
      liftPGTo2M? incPG πPG = some π2 ∧
      (∀ P : Fin M, π2 (inl2M M P) = inl2M M (πPG P)) ∧
      (∀ Q : Fin M, π2 (inr2M M Q) = inr2M M (πStar Q)) := by
  intro πPG πStar
  have hpres : ∀ P Q : Fin M, incPG (πPG P) (πStar Q) = incPG P Q := fun P Q => by
    rw [Bool.eq_iff_iff]
    simp only [hInc, πPG, πStar, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    refine Projectivization.ind (fun u hu => Projectivization.ind (fun v hv => ?_) (ιStar Q)) (ι P)
    change dotInc (Projectivization.mk K ((h : Perm _) u) (GammaL_apply_ne_zero h hu))
      (Projectivization.mk K ((dualGammaL h : Perm _) v) (GammaL_apply_ne_zero (dualGammaL h) hv)) ↔
      dotInc (Projectivization.mk K u hu) (Projectivization.mk K v hv)
    rw [dotInc_mk_iff, dotInc_mk_iff, dotBilin_dualGammaL]
    exact map_eq_zero_iff (gammaSigma K (Fin d → K) h) (RingEquiv.injective _)
  have hpush_eq : ∀ Q : Fin M,
      ((List.finRange M).find? fun Q' => (List.finRange M).all fun P => incPG (πPG P) Q' == incPG P Q) =
      some (πStar Q) := fun Q => by
    rcases hf : (List.finRange M).find? fun Q' =>
        (List.finRange M).all fun P => incPG (πPG P) Q' == incPG P Q with _ | Q'
    · exfalso
      have hn := List.find?_eq_none.1 hf (πStar Q) (List.mem_finRange _)
      apply hn; rw [List.all_eq_true]; intro P _; exact beq_iff_eq.2 (hpres P Q)
    · have hs := List.all_eq_true.1 (List.find?_some (p := fun Q' =>
        (List.finRange M).all fun P => incPG (πPG P) Q' == incPG P Q) hf)
      congr 1; apply ιStar.injective; apply dotInc_ext_right; intro X
      obtain ⟨P, rfl⟩ := (ι.trans (projHom K (Fin d → K) h)).surjective X
      have hP : projHom K (Fin d → K) h (ι P) = ι (πPG P) := by
        simp [πPG, Equiv.permCongr_apply]
      change dotInc (projHom K (Fin d → K) h (ι P)) (ιStar Q') ↔ dotInc (projHom K (Fin d → K) h (ι P)) (ιStar (πStar Q))
      rw [hP, ← hInc, ← hInc, beq_iff_eq.1 (hs P (List.mem_finRange P)), hpres P Q]
  have hnot_none : ((List.finRange M).map fun Q =>
      (List.finRange M).find? fun Q' => (List.finRange M).all fun P => incPG (πPG P) Q' == incPG P Q).any Option.isNone = false := by
    rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]; rintro ⟨o, ho, hoN⟩
    obtain ⟨Q, -, rfl⟩ := List.mem_map.1 ho; rw [hpush_eq Q] at hoN; simp at hoN
  have hqFn : (fun Q : Fin M => (((List.finRange M).find? fun Q' =>
      (List.finRange M).all fun P => incPG (πPG P) Q' == incPG P Q).getD Q)) = πStar := by
    funext Q; simp [hpush_eq Q]
  have hnd : ((List.finRange M).map πStar).Nodup := (List.nodup_finRange M).map πStar.injective
  let f2M : Fin (2 * M) → Fin (2 * M) := fun j =>
    if hj : j.1 < M then inl2M M (πPG ⟨j.1, hj⟩) else inr2M M (πStar ⟨j.1 - M, by omega⟩)
  have hf2M_inj : Function.Injective f2M := fun a b hab => by
    dsimp only [f2M] at hab; split_ifs at hab with ha hb
    · have := congrArg Fin.val hab; dsimp [inl2M] at this
      have h1 : (⟨a.1, ha⟩ : Fin M) = ⟨b.1, hb⟩ := πPG.injective (Fin.ext this)
      exact Fin.ext (show a.1 = b.1 from congrArg (fun x : Fin M => x.1) h1)
    · have := congrArg Fin.val hab; dsimp [inl2M, inr2M] at this; omega
    · have := congrArg Fin.val hab; dsimp [inl2M, inr2M] at this; omega
    · have := congrArg Fin.val hab; dsimp [inr2M] at this
      have h1 : (πStar ⟨a.1 - M, by omega⟩).1 = (πStar ⟨b.1 - M, by omega⟩).1 := by omega
      have h2 : a.1 - M = b.1 - M := congrArg Fin.val (πStar.injective (Fin.ext h1))
      exact Fin.ext (by omega)
  refine ⟨permOfFun f2M, ?_, fun P => ?_, fun Q => ?_⟩
  · unfold liftPGTo2M?; simp only [hnot_none, Bool.false_eq_true, ↓reduceIte, hqFn, hnd, ↓reduceIte]
    congr 1; apply congrArg permOfFun; funext j; split_ifs with hj
    · simp [f2M, hj]
    · simp [f2M, hj, hpush_eq]
  · rw [permOfFun_apply hf2M_inj]; simp [f2M, inl2M]
  · rw [permOfFun_apply hf2M_inj]; simp [f2M, inr2M]

/-- Exact specification of `dualSwap2M` when `dualBij` is bijective (`ιStar (dualBij P) = ι P`). -/
theorem dualSwap2M_spec {M : ℕ} {dualBij : Fin M → Fin M} (hbij : Function.Bijective dualBij) :
    let invB (Q : Fin M) : Fin M := ((List.finRange M).find? fun P => dualBij P == Q).getD Q
    (∀ P : Fin M, dualSwap2M dualBij (inl2M M P) = inr2M M (dualBij P)) ∧
    (∀ Q : Fin M, dualSwap2M dualBij (inr2M M Q) = inl2M M (invB Q)) ∧
    (∀ Q : Fin M, dualBij (invB Q) = Q) ∧
    (∀ P : Fin M, invB (dualBij P) = P) := by
  intro invB
  have hinv_r : ∀ Q : Fin M, dualBij (invB Q) = Q := fun Q => by
    dsimp only [invB]
    rcases hf : (List.finRange M).find? (fun P => dualBij P == Q) with _ | P
    · exfalso; obtain ⟨P₀, hP₀⟩ := hbij.2 Q
      exact List.find?_eq_none.1 hf P₀ (List.mem_finRange P₀) (beq_iff_eq.2 hP₀)
    · exact beq_iff_eq.1 (List.find?_some (p := fun P => dualBij P == Q) hf)
  have hinv_l : ∀ P : Fin M, invB (dualBij P) = P := fun P => hbij.1 (hinv_r (dualBij P))
  have hf_inj : Function.Injective (fun j : Fin (2 * M) =>
      if h : j.1 < M then inr2M M (dualBij ⟨j.1, h⟩) else inl2M M (invB ⟨j.1 - M, by omega⟩)) := by
    intro a b hab; dsimp only at hab; split_ifs at hab with ha hb
    · have := congrArg Fin.val hab; dsimp [inr2M] at this
      have h1 : dualBij ⟨a.1, ha⟩ = dualBij ⟨b.1, hb⟩ := Fin.ext (by omega)
      exact Fin.ext (show a.1 = b.1 from congrArg (fun x : Fin M => x.1) (hbij.1 h1))
    · have := congrArg Fin.val hab; dsimp [inl2M, inr2M] at this; omega
    · have := congrArg Fin.val hab; dsimp [inl2M, inr2M] at this; omega
    · have := congrArg Fin.val hab; dsimp [inl2M] at this
      have h1 : a.1 - M = b.1 - M := congrArg Fin.val ((hinv_r ⟨a.1 - M, by omega⟩).symm.trans
        ((congrArg dualBij (Fin.ext this)).trans (hinv_r ⟨b.1 - M, by omega⟩)))
      exact Fin.ext (by omega)
  refine ⟨fun P => ?_, fun Q => ?_, hinv_r, hinv_l⟩
  · unfold dualSwap2M; rw [permOfFun_apply hf_inj]; simp [inl2M]
  · unfold dualSwap2M; rw [permOfFun_apply hf_inj]; simp [inr2M, invB]

/-- Helper: lifting a list of `PG` permutations via `liftPGList?`. -/
theorem liftPGList?_mem {n M : ℕ} {incPG : Fin M → Fin M → Bool}
    {inc : Fin n → List (Fin (2 * M))} {L : List (Perm (Fin M))} {out : List (Perm (Fin n))}
    (h : liftPGList? incPG inc L = some out) :
    (∀ g ∈ out, ∃ π ∈ L, ∃ π2, liftPGTo2M? incPG π = some π2 ∧ liftPermViaInc? inc π2 = some g) ∧
    (∀ π ∈ L, ∃ π2, liftPGTo2M? incPG π = some π2 ∧ ∃ g ∈ out, liftPermViaInc? inc π2 = some g) := by
  induction L generalizing out with
  | nil =>
    simp only [liftPGList?, List.mapM_nil, pure, Option.some.injEq] at h
    subst h; exact ⟨by simp, by simp⟩
  | cons π rest ih =>
    simp only [liftPGList?, List.mapM_cons, bind] at h
    rcases h1 : liftPGTo2M? incPG π with _ | π2
    · simp [h1] at h
    · rcases h2 : liftPermViaInc? inc π2 with _ | g
      · simp [h1, h2] at h
      · simp only [h1, h2, Option.bind_some] at h
        rcases h3 : liftPGList? incPG inc rest with _ | restOut
        · change Option.bind (liftPGList? incPG inc rest) _ = _ at h; rw [h3] at h; simp at h
        · change Option.bind (liftPGList? incPG inc rest) _ = _ at h
          rw [h3, Option.bind_some] at h; obtain ⟨rfl⟩ := Option.some.inj h
          obtain ⟨ih1, ih2⟩ := ih h3
          constructor
          · intro x hx; rcases List.mem_cons.1 hx with rfl | hx'
            · exact ⟨π, List.mem_cons_self, π2, h1, h2⟩
            · obtain ⟨π', hπ', π2', h1', h2'⟩ := ih1 x hx'
              exact ⟨π', List.mem_cons_of_mem _ hπ', π2', h1', h2'⟩
          · intro x hx; rcases List.mem_cons.1 hx with rfl | hx'
            · exact ⟨π2, h1, g, List.mem_cons_self, h2⟩
            · obtain ⟨π2', h1', g', hg', h2'⟩ := ih2 x hx'
              exact ⟨π2', h1', g', List.mem_cons_of_mem _ hg', h2'⟩

/-! ## 2. Complete Specification of Lifted Generator Tower `T ≤ Z ≤ A⁺ ≤ A` -/

/-- Packaged specification of the lifted generator lists `tGens ⊆ zGens ⊆ aPlusGens ⊆ aGens`. -/
structure G3LiftedGensSpec {n : ℕ} (D : FlagKData n) (p e kd : ℕ) [Fact p.Prime] [NeZero D.M]
    [NeZero (kd + 3)] (dualBij : Fin D.M → Fin D.M) (gPrim : Fin D.M)
    (σ : Fin D.M → GaloisField p e)
    (ι ιStar : Fin D.M ≃ ℙ (GaloisField p e) (Fin (kd + 3) → GaloisField p e))
    (tGens dGens : List (Perm (Fin n))) (frobGen diagGen γPerm : Perm (Fin n)) : Prop where
  hA_sub : IsSubsetFamily (genGroup (tGens ++ dGens ++ [frobGen] ++ [γPerm])) D.B_all
  hAct_inj : ∀ g₁ ∈ genGroup (tGens ++ dGens ++ [frobGen] ++ [γPerm]),
    ∀ g₂ ∈ genGroup (tGens ++ dGens ++ [frobGen] ++ [γPerm]),
    permOnSubsetFamily D.B_all g₁ = permOnSubsetFamily D.B_all g₂ → g₁ = g₂
  hT_le_Z : genGroup tGens ≤ genGroup (tGens ++ dGens)
  hZ_le_Ap : genGroup (tGens ++ dGens) ≤ genGroup (tGens ++ dGens ++ [frobGen])
  hAp_le_A : genGroup (tGens ++ dGens ++ [frobGen]) ≤ genGroup (tGens ++ dGens ++ [frobGen] ++ [γPerm])
  hT_SL : ∀ t ∈ genGroup tGens,
    ∃ h : GammaL (GaloisField p e) (Fin (kd + 3) → GaloisField p e),
      (h : Perm _) ∈ SLV (GaloisField p e) (Fin (kd + 3) → GaloisField p e) ∧
      (∀ P, permOnSubsetFamily D.B_all t (inl2M D.M P) = inl2M D.M (ι.symm (projHom _ _ h (ι P)))) ∧
      (∀ Q, permOnSubsetFamily D.B_all t (inr2M D.M Q) = inr2M D.M (ιStar.symm (projHom _ _ (dualGammaL h) (ιStar Q))))
  hZ_GL : ∀ z ∈ genGroup (tGens ++ dGens),
    ∃ h : GammaL (GaloisField p e) (Fin (kd + 3) → GaloisField p e),
      (h : Perm _) ∈ GLV (GaloisField p e) (Fin (kd + 3) → GaloisField p e) ∧
      (∀ P, permOnSubsetFamily D.B_all z (inl2M D.M P) = inl2M D.M (ι.symm (projHom _ _ h (ι P)))) ∧
      (∀ Q, permOnSubsetFamily D.B_all z (inr2M D.M Q) = inr2M D.M (ιStar.symm (projHom _ _ (dualGammaL h) (ιStar Q))))
  hAp_GammaL : ∀ g ∈ genGroup (tGens ++ dGens ++ [frobGen]),
    ∃ h : GammaL (GaloisField p e) (Fin (kd + 3) → GaloisField p e),
      (∀ P, permOnSubsetFamily D.B_all g (inl2M D.M P) = inl2M D.M (ι.symm (projHom _ _ h (ι P)))) ∧
      (∀ Q, permOnSubsetFamily D.B_all g (inr2M D.M Q) = inr2M D.M (ιStar.symm (projHom _ _ (dualGammaL h) (ιStar Q))))
  hPSL_surj : ∀ h : GammaL (GaloisField p e) (Fin (kd + 3) → GaloisField p e),
    (h : Perm _) ∈ SLV (GaloisField p e) (Fin (kd + 3) → GaloisField p e) →
    ∃ t ∈ genGroup tGens,
      (∀ P, permOnSubsetFamily D.B_all t (inl2M D.M P) = inl2M D.M (ι.symm (projHom _ _ h (ι P)))) ∧
      (∀ Q, permOnSubsetFamily D.B_all t (inr2M D.M Q) = inr2M D.M (ιStar.symm (projHom _ _ (dualGammaL h) (ιStar Q))))
  hPGammaL_surj : ∀ h : GammaL (GaloisField p e) (Fin (kd + 3) → GaloisField p e),
    ∃ g ∈ genGroup (tGens ++ dGens ++ [frobGen]),
      (∀ P, permOnSubsetFamily D.B_all g (inl2M D.M P) = inl2M D.M (ι.symm (projHom _ _ h (ι P)))) ∧
      (∀ Q, permOnSubsetFamily D.B_all g (inr2M D.M Q) = inr2M D.M (ιStar.symm (projHom _ _ (dualGammaL h) (ιStar Q))))
  hdiag_mem : diagGen ∈ genGroup (tGens ++ dGens)
  hfrob_mem : frobGen ∈ genGroup (tGens ++ dGens ++ [frobGen])
  hγ_mem : γPerm ∈ genGroup (tGens ++ dGens ++ [frobGen] ++ [γPerm])
  hγ_perm : permOnSubsetFamily D.B_all γPerm = dualSwap2M dualBij
  hγ_act : (∀ P : Fin D.M, permOnSubsetFamily D.B_all γPerm (inl2M D.M P) = inr2M D.M (dualBij P)) ∧
    (∀ Q : Fin D.M, permOnSubsetFamily D.B_all γPerm (inr2M D.M Q) =
      inl2M D.M (((List.finRange D.M).find? fun P => dualBij P == Q).getD Q))
  hdiag_act : ∀ (u : (GaloisField p e)ˣ), (u : GaloisField p e) = σ gPrim →
    let hD : GammaL (GaloisField p e) (Fin (kd + 3) → GaloisField p e) :=
      ⟨Geometry.dgPerm (i0 kd) u, Geometry.dgPerm_mem_Gamma (i0 kd) u⟩
    (∀ P : Fin D.M, permOnSubsetFamily D.B_all diagGen (inl2M D.M P) =
      inl2M D.M (ι.symm (projHom _ _ hD (ι P)))) ∧
    (∀ Q : Fin D.M, permOnSubsetFamily D.B_all diagGen (inr2M D.M Q) =
      inr2M D.M (ιStar.symm (projHom _ _ (dualGammaL hD) (ιStar Q))))
  hfrob_act :
    let hF : GammaL (GaloisField p e) (Fin (kd + 3) → GaloisField p e) :=
      ⟨coordAut (kd + 3) (Geometry.frobAut (GaloisField p e) p), coordAut_mem _ _⟩
    (∀ P : Fin D.M, permOnSubsetFamily D.B_all frobGen (inl2M D.M P) =
      inl2M D.M (ι.symm (projHom _ _ hF (ι P)))) ∧
    (∀ Q : Fin D.M, permOnSubsetFamily D.B_all frobGen (inr2M D.M Q) =
      inr2M D.M (ιStar.symm (projHom _ _ (dualGammaL hF) (ιStar Q))))
  hA_eq_join : genGroup (tGens ++ dGens ++ [frobGen] ++ [γPerm]) =
    genGroup (tGens ++ dGens ++ [frobGen]) ⊔ Subgroup.zpowers γPerm

/-- Proves `G3LiftedGensSpec` for the generators lifted inside `tryG3GraphP`. -/
theorem g3LiftedGens_spec {n : ℕ} {D : FlagKData n} {p e q kd : ℕ}
    [Fact p.Prime] [NeZero D.M] [NeZero (kd + 3)]
    {cvecStar : Fin D.M → Fin (kd + 3) → Fin D.M}
    {dualBij : Fin D.M → Fin D.M} {gPrim : Fin D.M}
    {σ : Fin D.M → GaloisField p e}
    {ι ιStar : Fin D.M ≃ ℙ (GaloisField p e) (Fin (kd + 3) → GaloisField p e)}
    (hB_inj : Function.Injective fun j : Fin (2 * D.M) => (D.B_all j).toFinset)
    (hInc_nd : ((List.finRange n).map fun r => canonFinList (D.inc r)).Nodup)
    (hv : verifyProjDualB D.M kd p e q D.linePG D.incPG (gFrame D.linePG kd) cvecStar dualBij gPrim = true)
    (hPData : PData D.linePG (gFrame D.linePG kd) σ ι)
    (hIncPG : ∀ P Q : Fin D.M, D.incPG P Q = true ↔ dotInc (ι P) (ιStar Q))
    (hDualBij : ∀ P : Fin D.M, ιStar (dualBij P) = ι P)
    {tGens dGens : List (Perm (Fin n))} {frobGen diagGen γPerm : Perm (Fin n)}
    (htL : liftPGList? D.incPG D.inc (transvList D.linePG (gFrame D.linePG kd)) = some tGens)
    (hdL : liftPGList? D.incPG D.inc (diagList D.linePG (gFrame D.linePG kd)) = some dGens)
    (hfL : (liftPGTo2M? D.incPG (permV D.linePG (gFrame D.linePG kd)
      (opPow D.linePG (gFrame D.linePG kd) (charT D.linePG (gFrame D.linePG kd))))).bind
      (liftPermViaInc? D.inc) = some frobGen)
    (hgL : (liftPGTo2M? D.incPG (permV D.linePG (gFrame D.linePG kd)
      (opDiag D.linePG (gFrame D.linePG kd) (i0 kd) gPrim))).bind
      (liftPermViaInc? D.inc) = some diagGen)
    (hγL : liftPermViaInc? D.inc (dualSwap2M dualBij) = some γPerm) :
    G3LiftedGensSpec D p e kd dualBij gPrim σ ι ιStar tGens dGens frobGen diagGen γPerm := by
  classical
  let K := GaloisField p e
  set F := gFrame D.linePG kd
  set tPG := transvList D.linePG F
  set dPG := diagList D.linePG F
  set fPG := permV D.linePG F (opPow D.linePG F (charT D.linePG F))
  set gDiagPG := permV D.linePG F (opDiag D.linePG F (i0 kd) gPrim)
  set zGens := tGens ++ dGens
  set aPlusGens := zGens ++ [frobGen]
  set aGens := aPlusGens ++ [γPerm]
  have hdual_bij : Function.Bijective dualBij :=
    ⟨fun P₁ P₂ h => ι.injective (by rw [← hDualBij P₁, ← hDualBij P₂, h]),
     fun Q => ⟨ι.symm (ιStar Q), ιStar.injective (by rw [hDualBij, Equiv.apply_symm_apply])⟩⟩
  obtain ⟨hγ_l, hγ_r, -, -⟩ := dualSwap2M_spec hdual_bij
  have hlift_act : ∀ (π2 : Perm (Fin (2 * D.M))) (g : Perm (Fin n)),
      liftPermViaInc? D.inc π2 = some g →
      (∀ j, (D.B_all j).toFinset.map g.toEmbedding = (D.B_all (π2 j)).toFinset) :=
    fun π2 g hg => liftPermViaInc?_sound_B hInc_nd hg
  have hlift_uniq : ∀ (π : Perm (Fin D.M)) (h : GammaL K (Fin (kd + 3) → K))
      (π2 : Perm (Fin (2 * D.M))),
      π = ι.symm.permCongr (projHom K _ h) → liftPGTo2M? D.incPG π = some π2 →
      (∀ P, π2 (inl2M D.M P) = inl2M D.M (ι.symm (projHom K _ h (ι P)))) ∧
      (∀ Q, π2 (inr2M D.M Q) = inr2M D.M (ιStar.symm (projHom K _ (dualGammaL h) (ιStar Q)))) := by
    intro π h π2 hπ hl
    obtain ⟨π2', hl', hP', hQ'⟩ := liftPGTo2M?_of_gammaL hIncPG h
    rw [hπ, hl'] at hl; obtain ⟨rfl⟩ := Option.some.inj hl
    exact ⟨fun P => by simpa [Equiv.permCongr_apply] using hP' P,
      fun Q => by simpa [Equiv.permCongr_apply] using hQ' Q⟩
  have hpg_of_t : ∀ π ∈ tPG, ∃ h : GammaL K (Fin (kd + 3) → K), (h : Perm (Fin (kd + 3) → K)) ∈ SLV K (Fin (kd + 3) → K) ∧
      π = ι.symm.permCongr (projHom K _ h) := fun π hπ => by
    obtain ⟨i, j, hij, a, haB, rfl⟩ := Geometry.mem_transvList.1 hπ
    have ha := (Geometry.mem_baseList D.linePG F).1 haB
    refine ⟨⟨elemTransv K (kd + 3) hij (σ a), Geometry.elemTransv_mem_Gamma hij _⟩,
      transvections_subset_SLV K (Fin (kd + 3) → K) (elemTransvections_subset K (kd + 3) ⟨i, j, hij, σ a, rfl⟩),
      Geometry.permV_elem hPData hij ha⟩
  have hpg_of_d : ∀ π ∈ dPG, ∃ h : GammaL K (Fin (kd + 3) → K), (h : Perm (Fin (kd + 3) → K)) ∈ GLV K (Fin (kd + 3) → K) ∧
      π = ι.symm.permCongr (projHom K _ h) := fun π hπ => by
    obtain ⟨a, haB, ha0, rfl⟩ := Geometry.mem_diagList.1 hπ
    have ha := (Geometry.mem_baseList D.linePG F).1 haB
    have hσa0 : σ a ≠ 0 := fun h0 => ha0 (hPData.inj a (zeroP F) ha hPData.zeroB (h0.trans hPData.zero.symm))
    refine ⟨⟨Geometry.dgPerm (i0 kd) (Units.mk0 (σ a) hσa0), Geometry.dgPerm_mem_Gamma _ _⟩,
      ⟨Geometry.dgLin (i0 kd) (Units.mk0 (σ a) hσa0), rfl⟩, Geometry.permV_diag hPData ha hσa0⟩
  let hF : GammaL K (Fin (kd + 3) → K) := ⟨coordAut (kd + 3) (Geometry.frobAut K p), coordAut_mem _ _⟩
  have hpg_frob : fPG = ι.symm.permCongr (projHom K _ hF) := Geometry.permV_frob hPData p
  have hgen_act : ∀ g ∈ aGens,
      ∃ π2 : Perm (Fin (2 * D.M)),
        (∀ j, (D.B_all j).toFinset.map g.toEmbedding = (D.B_all (π2 j)).toFinset) ∧
        ((g ∈ tGens → ∃ h : GammaL K (Fin (kd + 3) → K), (h : Perm (Fin (kd + 3) → K)) ∈ SLV K (Fin (kd + 3) → K) ∧
            (∀ P, π2 (inl2M D.M P) = inl2M D.M (ι.symm (projHom K _ h (ι P)))) ∧
            (∀ Q, π2 (inr2M D.M Q) = inr2M D.M (ιStar.symm (projHom K _ (dualGammaL h) (ιStar Q))))) ∧
         (g ∈ dGens → ∃ h : GammaL K (Fin (kd + 3) → K), (h : Perm (Fin (kd + 3) → K)) ∈ GLV K (Fin (kd + 3) → K) ∧
            (∀ P, π2 (inl2M D.M P) = inl2M D.M (ι.symm (projHom K _ h (ι P)))) ∧
            (∀ Q, π2 (inr2M D.M Q) = inr2M D.M (ιStar.symm (projHom K _ (dualGammaL h) (ιStar Q))))) ∧
         (g = frobGen →
            (∀ P, π2 (inl2M D.M P) = inl2M D.M (ι.symm (projHom K _ hF (ι P)))) ∧
            (∀ Q, π2 (inr2M D.M Q) = inr2M D.M (ιStar.symm (projHom K _ (dualGammaL hF) (ιStar Q))))) ∧
         (g = γPerm → π2 = dualSwap2M dualBij)) := by
    intro g hg
    have ht_case : g ∈ tGens → ∃ π2 : Perm (Fin (2 * D.M)), (∀ j, (D.B_all j).toFinset.map g.toEmbedding = (D.B_all (π2 j)).toFinset) ∧
        ∃ h : GammaL K (Fin (kd + 3) → K), (h : Perm (Fin (kd + 3) → K)) ∈ SLV K (Fin (kd + 3) → K) ∧
          (∀ P, π2 (inl2M D.M P) = inl2M D.M (ι.symm (projHom K _ h (ι P)))) ∧
          (∀ Q, π2 (inr2M D.M Q) = inr2M D.M (ιStar.symm (projHom K _ (dualGammaL h) (ιStar Q)))) := fun hgt => by
      obtain ⟨π, hπ, π2, hl2, hlg⟩ := (liftPGList?_mem htL).1 g hgt
      obtain ⟨h, hhSL, hπeq⟩ := hpg_of_t π hπ
      exact ⟨π2, hlift_act π2 g hlg, h, hhSL, hlift_uniq π h π2 hπeq hl2⟩
    have hd_case : g ∈ dGens → ∃ π2 : Perm (Fin (2 * D.M)), (∀ j, (D.B_all j).toFinset.map g.toEmbedding = (D.B_all (π2 j)).toFinset) ∧
        ∃ h : GammaL K (Fin (kd + 3) → K), (h : Perm (Fin (kd + 3) → K)) ∈ GLV K (Fin (kd + 3) → K) ∧
          (∀ P, π2 (inl2M D.M P) = inl2M D.M (ι.symm (projHom K _ h (ι P)))) ∧
          (∀ Q, π2 (inr2M D.M Q) = inr2M D.M (ιStar.symm (projHom K _ (dualGammaL h) (ιStar Q)))) := fun hgd => by
      obtain ⟨π, hπ, π2, hl2, hlg⟩ := (liftPGList?_mem hdL).1 g hgd
      obtain ⟨h, hhGL, hπeq⟩ := hpg_of_d π hπ
      exact ⟨π2, hlift_act π2 g hlg, h, hhGL, hlift_uniq π h π2 hπeq hl2⟩
    have hf_case : g = frobGen → ∃ π2 : Perm (Fin (2 * D.M)), (∀ j, (D.B_all j).toFinset.map g.toEmbedding = (D.B_all (π2 j)).toFinset) ∧
        (∀ P, π2 (inl2M D.M P) = inl2M D.M (ι.symm (projHom K _ hF (ι P)))) ∧
        (∀ Q, π2 (inr2M D.M Q) = inr2M D.M (ιStar.symm (projHom K _ (dualGammaL hF) (ιStar Q)))) := fun hgf => by
      subst hgf
      rcases hl2 : liftPGTo2M? D.incPG fPG with _ | π2
      · rw [hl2] at hfL; simp at hfL
      · rw [hl2, Option.bind_some] at hfL
        exact ⟨π2, hlift_act π2 _ hfL, hlift_uniq fPG hF π2 hpg_frob hl2⟩
    have hπ2_unique : ∀ π2 π2' : Perm (Fin (2 * D.M)),
        (∀ j, (D.B_all j).toFinset.map g.toEmbedding = (D.B_all (π2 j)).toFinset) →
        (∀ j, (D.B_all j).toFinset.map g.toEmbedding = (D.B_all (π2' j)).toFinset) → π2 = π2' :=
      fun π2 π2' h1 h2 => Equiv.ext fun j => hB_inj ((h1 j).symm.trans (h2 j))
    simp only [aGens, aPlusGens, zGens, List.mem_append, List.mem_singleton] at hg
    have hex_π2 : ∃ π2 : Perm (Fin (2 * D.M)), ∀ j, (D.B_all j).toFinset.map g.toEmbedding = (D.B_all (π2 j)).toFinset := by
      rcases hg with ((h | h) | rfl) | rfl
      · obtain ⟨π2, hact, -⟩ := ht_case h; exact ⟨π2, hact⟩
      · obtain ⟨π2, hact, -⟩ := hd_case h; exact ⟨π2, hact⟩
      · obtain ⟨π2, hact, -⟩ := hf_case rfl; exact ⟨π2, hact⟩
      · exact ⟨dualSwap2M dualBij, hlift_act _ _ hγL⟩
    obtain ⟨π2, hπ2⟩ := hex_π2
    refine ⟨π2, hπ2, fun hgt => ?_, fun hgd => ?_, fun hgf => ?_, fun hgγ => ?_⟩
    · obtain ⟨π2', hact', h, hhSL, hP, hQ⟩ := ht_case hgt
      rw [hπ2_unique π2 π2' hπ2 hact']; exact ⟨h, hhSL, hP, hQ⟩
    · obtain ⟨π2', hact', h, hhGL, hP, hQ⟩ := hd_case hgd
      rw [hπ2_unique π2 π2' hπ2 hact']; exact ⟨h, hhGL, hP, hQ⟩
    · obtain ⟨π2', hact', hP, hQ⟩ := hf_case hgf
      rw [hπ2_unique π2 π2' hπ2 hact']; exact ⟨hP, hQ⟩
    · subst hgγ; exact hπ2_unique π2 _ hπ2 (hlift_act _ _ hγL)
  have hA_sub : IsSubsetFamily (genGroup aGens) D.B_all := by
    refine ⟨hB_inj, fun g hg => ?_⟩
    refine Subgroup.closure_induction
      (p := fun g _ => ∀ j, ∃ k, (D.B_all j).toFinset.map g.toEmbedding = (D.B_all k).toFinset)
      (fun x hx j => by obtain ⟨π2, hπ2, -⟩ := hgen_act x hx; exact ⟨π2 j, hπ2 j⟩)
      (fun j => ⟨j, by ext y; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Perm.one_apply, exists_eq_right]⟩)
      (fun x y _ _ ihx ihy j => by
        obtain ⟨k1, hk1⟩ := ihy j; obtain ⟨k2, hk2⟩ := ihx k1
        refine ⟨k2, ?_⟩
        have : (D.B_all j).toFinset.map (x * y).toEmbedding =
            ((D.B_all j).toFinset.map y.toEmbedding).map x.toEmbedding := by rw [Finset.map_map]; rfl
        rw [this, hk1, hk2])
      (fun x _ ihx j => by
        have hbij : Function.Bijective (fun k : Fin (2 * D.M) => Classical.choose (ihx k)) :=
          (Fintype.bijective_iff_injective_and_card _).2
            ⟨fun k1 k2 heq => hB_inj (Finset.map_injective x.toEmbedding
              ((Classical.choose_spec (ihx k1)).trans ((congrArg (fun idx => (D.B_all idx).toFinset) heq).trans
                (Classical.choose_spec (ihx k2)).symm))), rfl⟩
        obtain ⟨k, hk⟩ := hbij.2 j
        dsimp only at hk
        refine ⟨k, ?_⟩
        have hspec := Classical.choose_spec (ihx k); rw [hk] at hspec
        have : (D.B_all j).toFinset.map x⁻¹.toEmbedding =
            ((D.B_all k).toFinset.map x.toEmbedding).map x⁻¹.toEmbedding := by rw [hspec]
        rw [this, Finset.map_map]; ext z; simp) hg
  have hAct_inj := (liftPermViaInc?_spec hA_sub hInc_nd).1
  have hperm_of_lift : ∀ {g : Perm (Fin n)} {π2 : Perm (Fin (2 * D.M))},
      g ∈ genGroup aGens →
      (∀ j, (D.B_all j).toFinset.map g.toEmbedding = (D.B_all (π2 j)).toFinset) →
      permOnSubsetFamily D.B_all g = π2 := fun hg hπ2 =>
    Equiv.ext fun j => hB_inj ((permOnSubsetFamily_apply hA_sub hg j).symm.trans (hπ2 j))
  have hT_le_Z : genGroup tGens ≤ genGroup zGens := Subgroup.closure_mono (List.subset_append_left _ _)
  have hZ_le_Ap : genGroup zGens ≤ genGroup aPlusGens := Subgroup.closure_mono (List.subset_append_left _ _)
  have hAp_le_A : genGroup aPlusGens ≤ genGroup aGens := Subgroup.closure_mono (List.subset_append_left _ _)
  have hmul_perm : ∀ x ∈ genGroup aGens, ∀ y ∈ genGroup aGens,
      permOnSubsetFamily D.B_all (x * y) = permOnSubsetFamily D.B_all x * permOnSubsetFamily D.B_all y := by
    intro x hx y hy; apply Equiv.ext; intro j; apply hB_inj
    have h1 := permOnSubsetFamily_apply hA_sub ((genGroup aGens).mul_mem hx hy) j
    have h2 := permOnSubsetFamily_apply hA_sub hy j
    have h3 := permOnSubsetFamily_apply hA_sub hx (permOnSubsetFamily D.B_all y j)
    have hcomp : (D.B_all j).toFinset.map (x * y).toEmbedding =
        ((D.B_all j).toFinset.map y.toEmbedding).map x.toEmbedding := by rw [Finset.map_map]; rfl
    exact h1.symm.trans (hcomp.trans ((congrArg (Finset.map x.toEmbedding) h2).trans h3))
  have hone_perm : permOnSubsetFamily D.B_all 1 = 1 := Equiv.ext fun j => hB_inj (by
    have h1 := permOnSubsetFamily_apply hA_sub (genGroup aGens).one_mem j
    exact h1.symm.trans (by ext y; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Perm.one_apply, exists_eq_right]))
  have hinv_perm : ∀ x ∈ genGroup aGens,
      permOnSubsetFamily D.B_all x⁻¹ = (permOnSubsetFamily D.B_all x)⁻¹ := fun x hx => by
    apply eq_inv_of_mul_eq_one_left
    rw [← hmul_perm _ ((genGroup aGens).inv_mem hx) _ hx, inv_mul_cancel, hone_perm]
  have hcl_action : ∀ (gens : List (Perm (Fin n))) (Hsub : Subgroup (Perm (Fin (kd + 3) → K)))
      (hleA : genGroup gens ≤ genGroup aGens),
      (∀ g ∈ gens, ∃ h : GammaL K (Fin (kd + 3) → K), (h : Perm (Fin (kd + 3) → K)) ∈ Hsub ∧
        (∀ P, permOnSubsetFamily D.B_all g (inl2M D.M P) = inl2M D.M (ι.symm (projHom K _ h (ι P)))) ∧
        (∀ Q, permOnSubsetFamily D.B_all g (inr2M D.M Q) = inr2M D.M (ιStar.symm (projHom K _ (dualGammaL h) (ιStar Q))))) →
      ∀ g ∈ genGroup gens, ∃ h : GammaL K (Fin (kd + 3) → K), (h : Perm (Fin (kd + 3) → K)) ∈ Hsub ∧
        (∀ P, permOnSubsetFamily D.B_all g (inl2M D.M P) = inl2M D.M (ι.symm (projHom K _ h (ι P)))) ∧
        (∀ Q, permOnSubsetFamily D.B_all g (inr2M D.M Q) = inr2M D.M (ιStar.symm (projHom K _ (dualGammaL h) (ιStar Q)))) := by
    intro gens Hsub hleA hbase g hg
    refine Subgroup.closure_induction
      (p := fun g _ => ∃ h : GammaL K (Fin (kd + 3) → K), (h : Perm (Fin (kd + 3) → K)) ∈ Hsub ∧
        (∀ P, permOnSubsetFamily D.B_all g (inl2M D.M P) = inl2M D.M (ι.symm (projHom K _ h (ι P)))) ∧
        (∀ Q, permOnSubsetFamily D.B_all g (inr2M D.M Q) = inr2M D.M (ιStar.symm (projHom K _ (dualGammaL h) (ιStar Q)))))
      hbase
      ⟨1, Hsub.one_mem, fun P => by simp [hone_perm], fun Q => by
        rw [hone_perm, Perm.one_apply]
        apply congrArg (inr2M D.M)
        have h1 : projHom K (Fin (kd + 3) → K) (dualGammaL (1 : GammaL K (Fin (kd + 3) → K))) (ιStar Q) = ιStar Q := by
          apply dotInc_ext_right; intro X
          have hd := dotInc_dualGammaL (1 : GammaL K (Fin (kd + 3) → K)) X (ιStar Q)
          simpa using hd
        rw [h1, Equiv.symm_apply_apply]⟩
      (fun x y hx hy ⟨hx', hxH, hxP, hxQ⟩ ⟨hy', hyH, hyP, hyQ⟩ =>
        ⟨hx' * hy', Hsub.mul_mem hxH hyH,
         fun P => by rw [hmul_perm x (hleA hx) y (hleA hy), Perm.mul_apply, hyP, hxP, map_mul, Perm.mul_apply, Equiv.apply_symm_apply],
         fun Q => by
           rw [hmul_perm x (hleA hx) y (hleA hy), Perm.mul_apply, hyQ, hxQ]
           apply congrArg (inr2M D.M); apply ιStar.injective; apply dotInc_ext_right; intro X
           rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
           have h1 : dotInc X (projHom K _ (dualGammaL hx') (projHom K _ (dualGammaL hy') (ιStar Q))) ↔
               dotInc ((projHom K _ hx')⁻¹ X) (projHom K _ (dualGammaL hy') (ιStar Q)) := by
             conv_lhs => rw [← (projHom K _ hx').apply_symm_apply X]
             exact dotInc_dualGammaL hx' _ _
           have h2 : dotInc ((projHom K _ hx')⁻¹ X) (projHom K _ (dualGammaL hy') (ιStar Q)) ↔
               dotInc ((projHom K _ hy')⁻¹ ((projHom K _ hx')⁻¹ X)) (ιStar Q) := by
             conv_lhs => rw [← (projHom K _ hy').apply_symm_apply ((projHom K _ hx')⁻¹ X)]
             exact dotInc_dualGammaL hy' _ _
           have h3 : dotInc X (projHom K _ (dualGammaL (hx' * hy')) (ιStar Q)) ↔
               dotInc ((projHom K _ (hx' * hy'))⁻¹ X) (ιStar Q) := by
             conv_lhs => rw [← (projHom K _ (hx' * hy')).apply_symm_apply X]
             exact dotInc_dualGammaL (hx' * hy') _ _
           rw [h1, h2, h3, map_mul, mul_inv_rev]; rfl⟩)
      (fun x hx ⟨hx', hxH, hxP, hxQ⟩ =>
        ⟨hx'⁻¹, Hsub.inv_mem hxH,
         fun P => by
           rw [hinv_perm x (hleA hx)]
           apply (permOnSubsetFamily D.B_all x).injective
           rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hxP, Equiv.apply_symm_apply, map_inv,
             ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, Equiv.symm_apply_apply],
         fun Q => by
           rw [hinv_perm x (hleA hx)]
           apply (permOnSubsetFamily D.B_all x).injective
           rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hxQ]
           apply congrArg (inr2M D.M); apply ιStar.injective; apply dotInc_ext_right; intro X
           rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
           have h1 : dotInc X (projHom K _ (dualGammaL hx') (projHom K _ (dualGammaL hx'⁻¹) (ιStar Q))) ↔
               dotInc ((projHom K _ hx')⁻¹ X) (projHom K _ (dualGammaL hx'⁻¹) (ιStar Q)) := by
             conv_lhs => rw [← (projHom K _ hx').apply_symm_apply X]
             exact dotInc_dualGammaL hx' _ _
           have h2 : dotInc ((projHom K _ hx')⁻¹ X) (projHom K _ (dualGammaL hx'⁻¹) (ιStar Q)) ↔
               dotInc ((projHom K _ hx'⁻¹)⁻¹ ((projHom K _ hx')⁻¹ X)) (ιStar Q) := by
             conv_lhs => rw [← (projHom K _ hx'⁻¹).apply_symm_apply ((projHom K _ hx')⁻¹ X)]
             exact dotInc_dualGammaL hx'⁻¹ _ _
           rw [h1, h2, map_inv, inv_inv, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]⟩) hg
  have hT_SL : ∀ t ∈ genGroup tGens, ∃ h : GammaL K (Fin (kd + 3) → K), (h : Perm (Fin (kd + 3) → K)) ∈ SLV K (Fin (kd + 3) → K) ∧
      (∀ P, permOnSubsetFamily D.B_all t (inl2M D.M P) = inl2M D.M (ι.symm (projHom K _ h (ι P)))) ∧
      (∀ Q, permOnSubsetFamily D.B_all t (inr2M D.M Q) = inr2M D.M (ιStar.symm (projHom K _ (dualGammaL h) (ιStar Q)))) :=
    hcl_action tGens (SLV K (Fin (kd + 3) → K)) (hT_le_Z.trans (hZ_le_Ap.trans hAp_le_A)) fun g hg => by
      obtain ⟨π2, hact, h1, -⟩ := hgen_act g (by simp [aGens, aPlusGens, zGens, hg])
      obtain ⟨h, hhSL, hP, hQ⟩ := h1 hg
      rw [hperm_of_lift (Subgroup.subset_closure (by simp [aGens, aPlusGens, zGens, hg])) hact]
      exact ⟨h, hhSL, hP, hQ⟩
  have hZ_GL : ∀ z ∈ genGroup zGens, ∃ h : GammaL K (Fin (kd + 3) → K), (h : Perm (Fin (kd + 3) → K)) ∈ GLV K (Fin (kd + 3) → K) ∧
      (∀ P, permOnSubsetFamily D.B_all z (inl2M D.M P) = inl2M D.M (ι.symm (projHom K _ h (ι P)))) ∧
      (∀ Q, permOnSubsetFamily D.B_all z (inr2M D.M Q) = inr2M D.M (ιStar.symm (projHom K _ (dualGammaL h) (ιStar Q)))) :=
    hcl_action zGens (GLV K (Fin (kd + 3) → K)) (hZ_le_Ap.trans hAp_le_A) fun g hg => by
      obtain ⟨π2, hact, h1, h2, -⟩ := hgen_act g (by simp only [aGens, aPlusGens, zGens, List.mem_append] at hg ⊢; tauto)
      rw [hperm_of_lift (Subgroup.subset_closure (by simp only [aGens, aPlusGens, zGens, List.mem_append] at hg ⊢; tauto)) hact]
      rcases List.mem_append.1 hg with hgt | hgd
      · obtain ⟨h, hhSL, hP, hQ⟩ := h1 hgt; exact ⟨h, SLV_le_GLV K _ hhSL, hP, hQ⟩
      · exact h2 hgd
  have hAp_GammaL : ∀ g ∈ genGroup aPlusGens, ∃ h : GammaL K (Fin (kd + 3) → K),
      (∀ P, permOnSubsetFamily D.B_all g (inl2M D.M P) = inl2M D.M (ι.symm (projHom K _ h (ι P)))) ∧
      (∀ Q, permOnSubsetFamily D.B_all g (inr2M D.M Q) = inr2M D.M (ιStar.symm (projHom K _ (dualGammaL h) (ιStar Q)))) := by
    have h := hcl_action aPlusGens (GammaL K _) hAp_le_A fun g hg => by
      obtain ⟨π2, hact, h1, h2, h3, -⟩ := hgen_act g (by simp only [aGens, aPlusGens, zGens, List.mem_append, List.mem_singleton] at hg ⊢; tauto)
      rw [hperm_of_lift (Subgroup.subset_closure (by simp only [aGens, aPlusGens, zGens, List.mem_append, List.mem_singleton] at hg ⊢; tauto)) hact]
      simp only [aPlusGens, zGens, List.mem_append, List.mem_singleton] at hg
      rcases hg with (hgt | hgd) | rfl
      · obtain ⟨h, -, hP, hQ⟩ := h1 hgt; exact ⟨h, h.2, hP, hQ⟩
      · obtain ⟨h, -, hP, hQ⟩ := h2 hgd; exact ⟨h, h.2, hP, hQ⟩
      · obtain ⟨hP, hQ⟩ := h3 rfl; exact ⟨hF, hF.2, hP, hQ⟩
    exact fun g hg => by obtain ⟨h, -, hP, hQ⟩ := h g hg; exact ⟨h, hP, hQ⟩
  have hPSL_surj : ∀ h : GammaL K (Fin (kd + 3) → K), (h : Perm (Fin (kd + 3) → K)) ∈ SLV K (Fin (kd + 3) → K) →
      ∃ t ∈ genGroup tGens,
        (∀ P, permOnSubsetFamily D.B_all t (inl2M D.M P) = inl2M D.M (ι.symm (projHom K _ h (ι P)))) ∧
        (∀ Q, permOnSubsetFamily D.B_all t (inr2M D.M Q) = inr2M D.M (ιStar.symm (projHom K _ (dualGammaL h) (ιStar Q)))) := by
    intro h hhSL
    have hmem : ι.symm.permCongr (projHom K _ h) ∈ genGroup tPG := by
      rw [Geometry.genGroup_transvList hPData, mem_tr, Equiv.symm_symm]
      rw [show Equiv.permCongr ι (ι.symm.permCongr (projHom K _ h)) = projHom K _ h by
        ext x; simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]; rfl]
      rw [PSL_eq_map]; exact ⟨h, hhSL, rfl⟩
    have hlift_cl : ∀ π ∈ genGroup tPG, ∃ t ∈ genGroup tGens,
        ∀ P, permOnSubsetFamily D.B_all t (inl2M D.M P) = inl2M D.M (π P) := fun π hπ => by
      refine Subgroup.closure_induction
        (p := fun π _ => ∃ t ∈ genGroup tGens, ∀ P, permOnSubsetFamily D.B_all t (inl2M D.M P) = inl2M D.M (π P))
        (fun x hx => by
          obtain ⟨π2, hl2, g, hg, hlg⟩ := (liftPGList?_mem htL).2 x hx
          obtain ⟨h', -, hx_eq⟩ := hpg_of_t x hx
          obtain ⟨π2', hl2', hP', -⟩ := liftPGTo2M?_of_gammaL hIncPG h'
          rw [hx_eq, hl2'] at hl2; obtain ⟨rfl⟩ := Option.some.inj hl2
          refine ⟨g, Subgroup.subset_closure hg, fun P => ?_⟩
          rw [hperm_of_lift (hT_le_Z.trans (hZ_le_Ap.trans hAp_le_A) (Subgroup.subset_closure hg)) (hlift_act _ _ hlg)]
          rw [hP' P, ← hx_eq])
        ⟨1, (genGroup tGens).one_mem, fun P => by rw [hone_perm]; rfl⟩
        (fun x y _ _ ⟨tx, htx, hxP⟩ ⟨ty, hty, hyP⟩ =>
          ⟨tx * ty, (genGroup tGens).mul_mem htx hty, fun P => by
            rw [hmul_perm _ (hT_le_Z.trans (hZ_le_Ap.trans hAp_le_A) htx)
              _ (hT_le_Z.trans (hZ_le_Ap.trans hAp_le_A) hty), Perm.mul_apply, hyP, hxP]; rfl⟩)
        (fun x _ ⟨tx, htx, hxP⟩ =>
          ⟨tx⁻¹, (genGroup tGens).inv_mem htx, fun P => by
            rw [hinv_perm _ (hT_le_Z.trans (hZ_le_Ap.trans hAp_le_A) htx)]
            apply (permOnSubsetFamily D.B_all tx).injective
            rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hxP, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]⟩) hπ
    obtain ⟨t, ht, htP⟩ := hlift_cl _ hmem
    obtain ⟨h', -, h'P, h'Q⟩ := hT_SL t ht
    have hproj_eq : projHom K _ h' = projHom K _ h := Equiv.ext fun X => by
      obtain ⟨P, rfl⟩ := ι.surjective X
      have h1 := congrArg Fin.val ((htP P).symm.trans (h'P P))
      dsimp [inl2M] at h1
      simpa [Equiv.permCongr_apply] using (ι.symm.injective (Fin.ext h1)).symm
    refine ⟨t, ht, fun P => by rw [h'P, hproj_eq], fun Q => by
      rw [h'Q]; apply congrArg (inr2M D.M); apply congrArg ιStar.symm; apply dotInc_ext_right; intro X
      conv_lhs => rw [← (projHom K _ h').apply_symm_apply X]
      rw [dotInc_dualGammaL, hproj_eq]
      conv_rhs => rw [← (projHom K _ h).apply_symm_apply X]
      rw [dotInc_dualGammaL]⟩
  have hPGammaL_surj : ∀ h : GammaL K (Fin (kd + 3) → K),
      ∃ g ∈ genGroup aPlusGens,
        (∀ P, permOnSubsetFamily D.B_all g (inl2M D.M P) = inl2M D.M (ι.symm (projHom K _ h (ι P)))) ∧
        (∀ Q, permOnSubsetFamily D.B_all g (inr2M D.M Q) = inr2M D.M (ιStar.symm (projHom K _ (dualGammaL h) (ιStar Q)))) := by
    intro h
    have hmem : ι.symm.permCongr (projHom K _ h) ∈ genGroup (gensA D.linePG F) := by
      rw [Geometry.genGroup_gensA hPData p, mem_tr, Equiv.symm_symm]
      rw [show Equiv.permCongr ι (ι.symm.permCongr (projHom K _ h)) = projHom K _ h by
        ext x; simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]; rfl]
      rw [PGammaL_eq_range]; exact ⟨h, rfl⟩
    have hlift_cl : ∀ π ∈ genGroup (gensA D.linePG F), ∃ g ∈ genGroup aPlusGens,
        ∀ P, permOnSubsetFamily D.B_all g (inl2M D.M P) = inl2M D.M (π P) := fun π hπ => by
      refine Subgroup.closure_induction
        (p := fun π _ => ∃ g ∈ genGroup aPlusGens, ∀ P, permOnSubsetFamily D.B_all g (inl2M D.M P) = inl2M D.M (π P))
        (fun x hx => by
          simp only [gensA, frobList, List.mem_append, List.mem_singleton] at hx
          rcases hx with (hxt | hxd) | rfl
          · obtain ⟨π2, hl2, g, hg, hlg⟩ := (liftPGList?_mem htL).2 x hxt
            obtain ⟨h', -, hxe⟩ := hpg_of_t x hxt
            obtain ⟨π2', hl2', hP', -⟩ := liftPGTo2M?_of_gammaL hIncPG h'
            rw [hxe, hl2'] at hl2; obtain ⟨rfl⟩ := Option.some.inj hl2
            have hgAp : g ∈ genGroup aPlusGens := hZ_le_Ap (hT_le_Z (Subgroup.subset_closure hg))
            exact ⟨g, hgAp, fun P => by rw [hperm_of_lift (hAp_le_A hgAp) (hlift_act _ _ hlg), hP' P, ← hxe]⟩
          · obtain ⟨π2, hl2, g, hg, hlg⟩ := (liftPGList?_mem hdL).2 x hxd
            obtain ⟨h', -, hxe⟩ := hpg_of_d x hxd
            obtain ⟨π2', hl2', hP', -⟩ := liftPGTo2M?_of_gammaL hIncPG h'
            rw [hxe, hl2'] at hl2; obtain ⟨rfl⟩ := Option.some.inj hl2
            have hgAp : g ∈ genGroup aPlusGens := hZ_le_Ap (Subgroup.subset_closure (List.mem_append_right _ hg))
            exact ⟨g, hgAp, fun P => by rw [hperm_of_lift (hAp_le_A hgAp) (hlift_act _ _ hlg), hP' P, ← hxe]⟩
          · rcases hl2 : liftPGTo2M? D.incPG fPG with _ | π2
            · rw [hl2] at hfL; simp at hfL
            · rw [hl2, Option.bind_some] at hfL
              obtain ⟨π2', hl2', hP', -⟩ := liftPGTo2M?_of_gammaL hIncPG hF
              rw [hpg_frob, hl2'] at hl2
              obtain ⟨rfl⟩ := Option.some.inj hl2
              have hgAp : frobGen ∈ genGroup aPlusGens := Subgroup.subset_closure (by simp [aPlusGens])
              exact ⟨frobGen, hgAp, fun P => by
                rw [hperm_of_lift (hAp_le_A hgAp) (hlift_act _ _ hfL), hP' P, ← hpg_frob]⟩)
        ⟨1, (genGroup aPlusGens).one_mem, fun P => by rw [hone_perm]; rfl⟩
        (fun x y _ _ ⟨gx, hgx, hxP⟩ ⟨gy, hgy, hyP⟩ =>
          ⟨gx * gy, (genGroup aPlusGens).mul_mem hgx hgy, fun P => by
            rw [hmul_perm _ (hAp_le_A hgx) _ (hAp_le_A hgy), Perm.mul_apply, hyP, hxP]; rfl⟩)
        (fun x _ ⟨gx, hgx, hxP⟩ =>
          ⟨gx⁻¹, (genGroup aPlusGens).inv_mem hgx, fun P => by
            rw [hinv_perm _ (hAp_le_A hgx)]
            apply (permOnSubsetFamily D.B_all gx).injective
            rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hxP, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]⟩) hπ
    obtain ⟨g, hgAp, hgP⟩ := hlift_cl _ hmem
    obtain ⟨h', h'P, h'Q⟩ := hAp_GammaL g hgAp
    have hproj_eq : projHom K _ h' = projHom K _ h := Equiv.ext fun X => by
      obtain ⟨P, rfl⟩ := ι.surjective X
      have h1 := congrArg Fin.val ((hgP P).symm.trans (h'P P))
      dsimp [inl2M] at h1
      simpa [Equiv.permCongr_apply] using (ι.symm.injective (Fin.ext h1)).symm
    refine ⟨g, hgAp, fun P => by rw [h'P, hproj_eq], fun Q => by
      rw [h'Q]; apply congrArg (inr2M D.M); apply congrArg ιStar.symm; apply dotInc_ext_right; intro X
      conv_lhs => rw [← (projHom K _ h').apply_symm_apply X]
      rw [dotInc_dualGammaL, hproj_eq]
      conv_rhs => rw [← (projHom K _ h).apply_symm_apply X]
      rw [dotInc_dualGammaL]⟩
  have hdiag_mem : diagGen ∈ genGroup zGens := by
    have hgDiag_in : gDiagPG ∈ dPG := by
      rw [Geometry.mem_diagList]
      simp only [verifyProjDualB, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hv
      exact ⟨gPrim, hv.2.1.1, hv.2.1.2, rfl⟩
    obtain ⟨π2, hl2, g, hg, hlg⟩ := (liftPGList?_mem hdL).2 gDiagPG hgDiag_in
    rw [hl2, Option.bind_some, hlg] at hgL
    obtain ⟨rfl⟩ := Option.some.inj hgL
    exact Subgroup.subset_closure (List.mem_append_right _ hg)
  have hfrob_mem : frobGen ∈ genGroup aPlusGens := Subgroup.subset_closure (by simp [aPlusGens])
  have hγ_mem : γPerm ∈ genGroup aGens := Subgroup.subset_closure (by simp [aGens])
  have hγ_perm : permOnSubsetFamily D.B_all γPerm = dualSwap2M dualBij :=
    hperm_of_lift hγ_mem (hlift_act _ _ hγL)
  have hdiag_act : ∀ (u : Kˣ), (u : K) = σ gPrim →
      let hD : GammaL K (Fin (kd + 3) → K) := ⟨Geometry.dgPerm (i0 kd) u, Geometry.dgPerm_mem_Gamma (i0 kd) u⟩
      (∀ P : Fin D.M, permOnSubsetFamily D.B_all diagGen (inl2M D.M P) = inl2M D.M (ι.symm (projHom K _ hD (ι P)))) ∧
      (∀ Q : Fin D.M, permOnSubsetFamily D.B_all diagGen (inr2M D.M Q) = inr2M D.M (ιStar.symm (projHom K _ (dualGammaL hD) (ιStar Q)))) := by
    intro u hu hD
    have haB : gPrim ∈ baseList D.linePG F := by
      simp only [verifyProjDualB, Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.2.1.1
    have hσ0 : σ gPrim ≠ 0 := hu ▸ u.ne_zero
    have hu_eq : Units.mk0 (σ gPrim) hσ0 = u := Units.ext hu.symm
    have hgD_eq : gDiagPG = ι.symm.permCongr (projHom K _ hD) := by
      simpa [hD, hu_eq] using Geometry.permV_diag hPData ((Geometry.mem_baseList D.linePG F).1 haB) hσ0
    rcases hl2 : liftPGTo2M? D.incPG gDiagPG with _ | π2
    · rw [hl2] at hgL; simp at hgL
    · rw [hl2, Option.bind_some] at hgL
      rw [hperm_of_lift (hAp_le_A (hZ_le_Ap hdiag_mem)) (hlift_act π2 diagGen hgL)]
      exact hlift_uniq gDiagPG hD π2 hgD_eq hl2
  have hfrob_act :
      (∀ P : Fin D.M, permOnSubsetFamily D.B_all frobGen (inl2M D.M P) = inl2M D.M (ι.symm (projHom K _ hF (ι P)))) ∧
      (∀ Q : Fin D.M, permOnSubsetFamily D.B_all frobGen (inr2M D.M Q) = inr2M D.M (ιStar.symm (projHom K _ (dualGammaL hF) (ιStar Q)))) := by
    obtain ⟨π2, hact, -, -, h3, -⟩ := hgen_act frobGen (by simp [aGens, aPlusGens])
    rw [hperm_of_lift (hAp_le_A hfrob_mem) hact]
    exact h3 rfl
  have hA_eq_join : genGroup aGens = genGroup aPlusGens ⊔ Subgroup.zpowers γPerm := by
    rw [genGroup_append]
    congr 1
    rw [Subgroup.zpowers_eq_closure]; unfold genGroup; congr 1; ext g; simp
  exact {
    hA_sub := hA_sub, hAct_inj := hAct_inj,
    hT_le_Z := hT_le_Z, hZ_le_Ap := hZ_le_Ap, hAp_le_A := hAp_le_A,
    hT_SL := hT_SL, hZ_GL := hZ_GL, hAp_GammaL := hAp_GammaL,
    hPSL_surj := hPSL_surj, hPGammaL_surj := hPGammaL_surj,
    hdiag_mem := hdiag_mem, hfrob_mem := hfrob_mem, hγ_mem := hγ_mem,
    hγ_perm := hγ_perm, hγ_act := ⟨fun P => by rw [hγ_perm, hγ_l], fun Q => by rw [hγ_perm, hγ_r]⟩,
    hdiag_act := hdiag_act, hfrob_act := hfrob_act, hA_eq_join := hA_eq_join
  }

end RecogSoundLift

end GaloisGroups.E2E.Primitive
