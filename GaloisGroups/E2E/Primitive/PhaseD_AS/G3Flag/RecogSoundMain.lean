import Mathlib
import GaloisGroups.E2E.Primitive.ClassicalCertPart4
import GaloisGroups.E2E.OuterSubs.LineIsoA
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.GeomSp
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogDefs
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogSound
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogSoundLift

/-!
# Family `G3` Main Recognition Soundness (`PhaseD_AS.G3Flag.RecogSoundMain`)

Proves `tryG3GraphP_sound` and `g3RecogP_sound`: unconditional QRH-free soundness of `g3RecogP`,
returning either exact generators (`Sum.inl`) or a verified `G3Model.Valid` (`Sum.inr`),
discharging `C₃` via `not_isPreprimitive_of_preservesC3FieldExt` and `Sp` via
`not_trans_dotInc_of_le_PGammaSp` (ZERO `SymplecticTransvectionsGenerate`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Core
open GaloisGroups.E2E.Geometry (tr mem_tr LR IsLineIso FrameC gFrame baseList addP mulP
  zeroP oneP cvec projEqV sv PData permV opDiag opPow charT i0 transvList diagList frobList gensA
  labelOf permOfFun permOfFun_apply)
open scoped LinearAlgebra.Projectivization Matrix Pointwise

noncomputable section RecogSoundMain

private theorem dotInc_symm_local {K : Type*} [Field K] {d : ℕ} (P Q : ℙ K (Fin d → K)) :
    dotInc P Q ↔ dotInc Q P := by
  unfold dotInc; rw [dotBilin_symm]

private theorem dotInc_dualGammaL_local {K : Type*} [Field K] {d : ℕ} [NeZero d]
    (h : GammaL K (Fin d → K)) (P Q : ℙ K (Fin d → K)) :
    dotInc (projHom K (Fin d → K) h P) (projHom K (Fin d → K) (dualGammaL h) Q) ↔ dotInc P Q := by
  refine Projectivization.ind (fun u hu => Projectivization.ind (fun v hv => ?_) Q) P
  change dotInc (Projectivization.mk K ((h : Perm _) u) (GammaL_apply_ne_zero h hu))
    (Projectivization.mk K ((dualGammaL h : Perm _) v) (GammaL_apply_ne_zero (dualGammaL h) hv)) ↔
    dotInc (Projectivization.mk K u hu) (Projectivization.mk K v hv)
  rw [dotInc_mk_iff, dotInc_mk_iff, dotBilin_dualGammaL]
  exact map_eq_zero_iff (gammaSigma K (Fin d → K) h) (RingEquiv.injective _)

/-- Unfold `flagKExtractPure` into its verified structural fields. -/
private theorem flagKExtractPure_unfold {n : ℕ} {Γ : GraphData} {D : FlagKData n}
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

/-- Helper: `D.linePG` extracted by `flagKExtractPure` equals the incidence-defined collinearity. -/
private theorem flagKExtractPure_linePG_eq {n : ℕ} {Γ : GraphData} {D : FlagKData n}
    (hD : flagKExtractPure n Γ = some D) (x y z : Fin D.M) :
    D.linePG x y z = ((x != y) && (List.finRange D.M).all fun Q =>
      !D.incPG x Q || !D.incPG y Q || D.incPG z Q) :=
  (flagKExtractPure_unfold hD).1 x y z

/-- Helper: `flagKExtractPure` guarantees `3 * D.M ≤ n` and nodup incidence lists. -/
private theorem flagKExtractPure_props {n : ℕ} {Γ : GraphData} {D : FlagKData n}
    (hD : flagKExtractPure n Γ = some D) :
    3 * D.M ≤ n ∧ ((List.finRange n).map fun r => canonFinList (D.inc r)).Nodup :=
  (flagKExtractPure_unfold hD).2

set_option maxHeartbeats 800000 in
/-- **Unconditional QRH-free soundness of `tryG3GraphP`** (when `frontEndP` returned `none`, so
`f.natDegree ^ 8 < Nat.card (GalLab f ℓ)`): if `tryG3GraphP f a Γ` returns `some m`, then
`G3Model.Valid ℓ m` holds (NO `SymplecticTransvectionsGenerate` parameter!). -/
theorem tryG3GraphP_sound {O : GOracle} (hO : Level0Spec O)
    (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hcard_gt : f.natDegree ^ 8 < Nat.card (GalLab f ℓ))
    {Γ : GraphData} (hN : Γ.N = f.natDegree)
    (hΓ_sym : ∀ u v : Fin f.natDegree,
      Γ.adj (Fin.cast hN.symm u) (Fin.cast hN.symm v) =
      Γ.adj (Fin.cast hN.symm v) (Fin.cast hN.symm u))
    (hΓ_irr : ∀ u : Fin f.natDegree,
      Γ.adj (Fin.cast hN.symm u) (Fin.cast hN.symm u) = false)
    (hΓ_inv : ∀ g ∈ GalLab f ℓ, ∀ u v : Fin f.natDegree,
      Γ.adj (Fin.cast hN.symm (g u)) (Fin.cast hN.symm (g v)) =
      Γ.adj (Fin.cast hN.symm u) (Fin.cast hN.symm v))
    {m : G3Model f.natDegree} (hrun : (tryG3GraphP f a Γ).run O = some m) :
    G3Model.Valid ℓ m := by
  classical
  have hfk_run : (flagKReduceP f.natDegree Γ).run O = flagKExtractPure f.natDegree Γ := by
    unfold flagKReduceP
    simp only [Prog.run_bind]
    cases hef : extractFibersPure f.natDegree Γ with
    | none => simp [flagKExtractPure, hef]
    | some v =>
      dsimp only
      cases hfe : flagKExtractPure f.natDegree Γ with
      | none => split_ifs <;> simp only [Prog.run_bind, Prog.run_pure']
      | some D => split_ifs <;> simp only [Prog.run_bind, Prog.run_pure']
  simp only [tryG3GraphP, Prog.run_bind, hfk_run] at hrun
  rcases hD : flagKExtractPure f.natDegree Γ with _ | D
  · rw [hD] at hrun; simp at hrun
  · rw [hD] at hrun; dsimp only at hrun
    have : NeZero D.M := ⟨Nat.ne_of_gt D.hM⟩
    rcases hpar : findProjParams D.M D.linePG with _ | ⟨p, e, q, kd⟩
    · rw [hpar] at hrun; simp at hrun
    · rw [hpar] at hrun; dsimp only at hrun
      set F := gFrame D.linePG kd
      set cvecStar := findDualCoords D.linePG D.incPG F
      set dualBij := findDualBij D.linePG F cvecStar
      set gPrim := findPrimBase D.linePG F
      cases hv : verifyProjDualB D.M kd p e q D.linePG D.incPG F cvecStar dualBij gPrim
      · rw [hv] at hrun; simp at hrun
      · rw [hv] at hrun; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
        set tPG := transvList D.linePG F
        set dPG := diagList D.linePG F
        set fPG := permV D.linePG F (opPow D.linePG F (charT D.linePG F))
        set gDiagPG := permV D.linePG F (opDiag D.linePG F (i0 kd) gPrim)
        rcases htL : liftPGList? D.incPG D.inc tPG with _ | tGens
        · rw [htL] at hrun; simp at hrun
        · rcases hdL : liftPGList? D.incPG D.inc dPG with _ | dGens
          · rw [htL, hdL] at hrun; simp at hrun
          · rcases hfL : (liftPGTo2M? D.incPG fPG).bind (liftPermViaInc? D.inc) with _ | frobGen
            · rw [htL, hdL, hfL] at hrun; simp at hrun
            · rcases hgL : (liftPGTo2M? D.incPG gDiagPG).bind (liftPermViaInc? D.inc) with _ | diagGen
              · rw [htL, hdL, hfL, hgL] at hrun; simp at hrun
              · rcases hγL : liftPermViaInc? D.inc (dualSwap2M dualBij) with _ | γPerm
                · rw [htL, hdL, hfL, hgL, hγL] at hrun; simp at hrun
                · rw [htL, hdL, hfL, hgL, hγL] at hrun; dsimp only at hrun
                  split_ifs at hrun with hγsq
                  · simp at hrun
                  · have hγ_sq : γPerm * γPerm = 1 := by simpa using hγsq
                    rw [Prog.run_bind] at hrun
                    rcases hres : (subsetFamilyResolventP f a (2 * D.M) D.B_all).run O with _ | ⟨H2M, b2M⟩
                    · rw [hres] at hrun; simp at hrun
                    · rw [hres] at hrun; dsimp only at hrun
                      split_ifs at hrun with hdeg
                      · cases hfac : ((Core.factorQP H2M).run O).length != 1
                        · simp only [hfac, Bool.false_eq_true, ↓reduceIte, Prog.run_bind] at hrun
                          have hfac1 : ((Core.factorQP H2M).run O).length = 1 := by simpa using hfac
                          set orbs2 := (tupleOrbFastP H2M b2M 2).run O
                          set sideOf : Fin H2M.natDegree → Bool := fun x => decide (x.1 < D.M)
                          set blockOK := orbs2.all fun B =>
                            let hasSame := B.any fun t => sideOf (t 0) == sideOf (t 1)
                            let hasCross := B.any fun t => sideOf (t 0) != sideOf (t 1)
                            !(hasSame && hasCross)
                          set isIncPair : (Fin 2 ↪ Fin H2M.natDegree) → Bool := fun t =>
                            let x := Fin.cast hdeg (t 0); let y := Fin.cast hdeg (t 1)
                            if hx : x.1 < D.M then
                              if hy : y.1 < D.M then false else D.incPG ⟨x.1, hx⟩ ⟨y.1 - D.M, by omega⟩
                            else
                              if hy : y.1 < D.M then D.incPG ⟨y.1, hy⟩ ⟨x.1 - D.M, by omega⟩ else false
                          set incOrbOK := orbs2.any fun B =>
                            !B.isEmpty && B.all isIncPair &&
                            (List.finRange D.M).all fun P => (List.finRange D.M).all fun Q =>
                              !D.incPG P Q || B.any fun t => (t 0).1 == P.1 && (t 1).1 == D.M + Q.1
                          set pgOrbs := orbs2.filter fun B => B.any fun t => (t 0).1 < D.M && (t 1).1 < D.M
                          set connList := (pgOrbs.mapM fun (B : List (Fin 2 ↪ Fin H2M.natDegree)) => do
                            let G_O : GraphData := ⟨D.M, fun u v =>
                              B.any fun t => ((t 0).1 == u.1 && (t 1).1 == v.1) || ((t 0).1 == v.1 && (t 1).1 == u.1)⟩
                            let cs ← graphComponentsP G_O
                            pure (cs.length == 1)).run O
                          set primOK := !pgOrbs.isEmpty && connList.all id
                          split_ifs at hrun with hchecks
                          · obtain ⟨rfl⟩ := Option.some.inj hrun
                            -- Extract all verified properties & lifted generator tower!
                            have hB_sub : IsSubsetFamily (GalLab f ℓ) D.B_all :=
                              flagKExtractPure_invariant hN hΓ_inv hD
                            obtain ⟨h3M, hInc_nd⟩ := flagKExtractPure_props hD
                            obtain ⟨hp, he, hq, hkd, hM_eq, hFactp, σ, ι, ιStar, hPData, hLineIso, hIncPG, hDualBij, hgPrimB, hPrim⟩ :=
                              verifyProjDualB_spec hv
                            have : Fact p.Prime := hFactp
                            have : NeZero (kd + 3) := ⟨by omega⟩
                            let K := GaloisField p e
                            let _ : Fintype K := Fintype.ofFinite K
                            have hdual_bij : Function.Bijective dualBij :=
                              ⟨fun P₁ P₂ h => ι.injective (by rw [← hDualBij P₁, ← hDualBij P₂, h]),
                               fun Q => ⟨ι.symm (ιStar Q), ιStar.injective (by rw [hDualBij, Equiv.apply_symm_apply])⟩⟩
                            obtain ⟨hγ_l, hγ_r, -, hγ_inv_l⟩ := dualSwap2M_spec hdual_bij
                            set zGens := tGens ++ dGens
                            set aPlusGens := zGens ++ [frobGen]
                            set aGens := aPlusGens ++ [γPerm]
                            have hL := g3LiftedGens_spec hB_sub.1 hInc_nd hv hPData hIncPG hDualBij
                              htL hdL hfL hgL hγL
                            -- Use `subsetFamilyResolventP_galois_hom` + `orbs2` checks (`blockOK`, `incOrbOK`, `primOK`)!
                            obtain ⟨cR, hvR, hHR, hHm, hHs, hHdeg, hLab, hGalH⟩ :=
                              subsetFamilyResolventP_galois_hom hO hg (2 * D.M) D.B_all hB_sub hres
                            have hH_irr : Irreducible H2M := by
                              obtain ⟨hF1, hF2⟩ := hO.lll H2M hHm
                              obtain ⟨q1, hq1⟩ := List.length_eq_one_iff.1 hfac1
                              change ansFactorQ O H2M = [q1] at hq1
                              rw [hq1, List.prod_singleton] at hF2
                              exact hF2 ▸ (hF1 q1 (hq1 ▸ List.mem_cons_self)).2
                            have hgH : GoodInput H2M b2M (labelOfProd hvR hHR) := ⟨hHm, hH_irr, hLab⟩
                            have horb2_spec := tupleOrbFastP_spec hO hgH 2
                            have horb2_cl := tupleOrbFastP_block_closed hO hgH 2
                            have htrans2M : ∀ x y : Fin (2 * D.M), ∃ g ∈ GalLab f ℓ, permOnSubsetFamily D.B_all g x = y := by
                              have htr := galLab_isPretransitive hHm hH_irr (ℓ := labelOfProd hvR hHR)
                              intro x y
                              obtain ⟨⟨σH, hσH⟩, hσxy⟩ := htr.exists_smul_eq ((finCongr hHdeg).symm x) ((finCongr hHdeg).symm y)
                              obtain ⟨g, hgG, rfl⟩ := (hGalH σH).1 hσH
                              refine ⟨g, hgG, ?_⟩
                              have h1 : Equiv.permCongr (finCongr hHdeg).symm (permOnSubsetFamily D.B_all g) ((finCongr hHdeg).symm x) =
                                  (finCongr hHdeg).symm y := hσxy
                              simpa [Equiv.permCongr_apply] using congrArg (finCongr hHdeg) h1
                            simp only [Bool.and_eq_true] at hchecks
                            obtain ⟨⟨hblockOK, hincOrbOK⟩, hprimOK⟩ := hchecks
                            -- 1. `blockOK` → `{PG, PG^*}` is a block system of `GalLab f ℓ`!
                            have hblock : ∀ g ∈ GalLab f ℓ,
                                (∀ P : Fin D.M, (permOnSubsetFamily D.B_all g (inl2M D.M P)).1 < D.M) ∨
                                (∀ P : Fin D.M, D.M ≤ (permOnSubsetFamily D.B_all g (inl2M D.M P)).1) := by
                              intro g hgG
                              by_contra hmix; push Not at hmix
                              obtain ⟨⟨P₁, hP1⟩, ⟨P₂, hP2⟩⟩ := hmix
                              have hne12 : P₁ ≠ P₂ := fun h => by subst h; omega
                              let t₀ : Fin 2 ↪ Fin H2M.natDegree :=
                                ⟨fun i => (finCongr hdeg).symm (if i = 0 then inl2M D.M P₁ else inl2M D.M P₂),
                                 fun a b h => by
                                   have h' := (finCongr hdeg).symm.injective h
                                   fin_cases a <;> fin_cases b <;> simp_all [inl2M, Fin.ext_iff]⟩
                              obtain ⟨B, hB, ht0⟩ := horb2_spec.1 t₀
                              let σH : Perm (Fin H2M.natDegree) := Equiv.permCongr (finCongr hHdeg).symm (permOnSubsetFamily D.B_all g)
                              have hσH : σH ∈ GalLab H2M (labelOfProd hvR hHR) := (hGalH σH).2 ⟨g, hgG, rfl⟩
                              have ht1 : t₀.trans σH.toEmbedding ∈ B := (horb2_cl B hB t₀ ht0 _).2 ⟨σH, hσH, rfl⟩
                              have hbB := List.all_eq_true.1 hblockOK B hB
                              simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at hbB
                              have hsame : ∃ t ∈ B, (sideOf (t 0) == sideOf (t 1)) = true :=
                                ⟨t₀, ht0, by simp [t₀, sideOf, inl2M, P₁.2, P₂.2]⟩
                              have hcross : ∃ t ∈ B, (sideOf (t 0) != sideOf (t 1)) = true :=
                                ⟨t₀.trans σH.toEmbedding, ht1, by
                                  simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, σH, t₀,
                                    sideOf, Equiv.permCongr_apply, bne_iff_ne, ne_eq]
                                  simp [show ¬ (permOnSubsetFamily D.B_all g (inl2M D.M P₁)).1 < D.M by omega, hP2]⟩
                              rcases hbB with h | h
                              · exact Bool.eq_false_iff.1 h (List.any_eq_true.2 hsame)
                              · exact Bool.eq_false_iff.1 h (List.any_eq_true.2 hcross)
                            -- Define `H⁺ = { g ∈ GalLab f ℓ | g(PG) = PG }`!
                            let Hplus : Subgroup (Perm (Fin f.natDegree)) :=
                              { carrier := { g | g ∈ GalLab f ℓ ∧ ∀ P : Fin D.M, (permOnSubsetFamily D.B_all g (inl2M D.M P)).1 < D.M }
                                one_mem' := ⟨(GalLab f ℓ).one_mem, fun P => by
                                  have := (subsetFamilyHom ℓ hB_sub).map_one
                                  change (subsetFamilyHom ℓ hB_sub 1 (inl2M D.M P)).1 < D.M; rw [this]; exact P.2⟩
                                mul_mem' := fun {a b} ha hb => ⟨(GalLab f ℓ).mul_mem ha.1 hb.1, fun P => by
                                  have hmul : permOnSubsetFamily D.B_all (a * b) = permOnSubsetFamily D.B_all a * permOnSubsetFamily D.B_all b :=
                                    (subsetFamilyHom ℓ hB_sub).map_mul ⟨a, ha.1⟩ ⟨b, hb.1⟩
                                  rw [hmul, Perm.mul_apply]
                                  have hlt := hb.2 P
                                  have heq : permOnSubsetFamily D.B_all b (inl2M D.M P) = inl2M D.M ⟨_, hlt⟩ := Fin.ext rfl
                                  rw [heq]; exact ha.2 _⟩
                                inv_mem' := fun {a} ha => ⟨(GalLab f ℓ).inv_mem ha.1, fun P => by
                                  have hinv : permOnSubsetFamily D.B_all a⁻¹ = (permOnSubsetFamily D.B_all a)⁻¹ :=
                                    (subsetFamilyHom ℓ hB_sub).map_inv ⟨a, ha.1⟩
                                  have hbijPG : Function.Bijective (fun Q : Fin D.M => (⟨(permOnSubsetFamily D.B_all a (inl2M D.M Q)).1, ha.2 Q⟩ : Fin D.M)) :=
                                    (Fintype.bijective_iff_injective_and_card _).2
                                      ⟨fun Q₁ Q₂ h => Fin.ext (by
                                        have h1 : permOnSubsetFamily D.B_all a (inl2M D.M Q₁) = permOnSubsetFamily D.B_all a (inl2M D.M Q₂) :=
                                          Fin.ext (congrArg (fun x : Fin D.M => x.1) h)
                                        exact congrArg (fun x : Fin (2 * D.M) => x.1) ((permOnSubsetFamily D.B_all a).injective h1)), rfl⟩
                                  obtain ⟨Q, hQ⟩ := hbijPG.2 P
                                  have hQa : permOnSubsetFamily D.B_all a (inl2M D.M Q) = inl2M D.M P :=
                                    Fin.ext (congrArg (fun x : Fin D.M => x.1) hQ)
                                  rw [hinv, ← hQa, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]; exact Q.2⟩ }
                            have hHplus_star : ∀ g ∈ Hplus, ∀ Q : Fin D.M, D.M ≤ (permOnSubsetFamily D.B_all g (inr2M D.M Q)).1 := by
                              intro g hg Q; by_contra hlt; push Not at hlt
                              have hlt' : (permOnSubsetFamily D.B_all g (inr2M D.M Q)).1 < D.M := by omega
                              have hinv := (Hplus.inv_mem hg).2 ⟨(permOnSubsetFamily D.B_all g (inr2M D.M Q)).1, hlt'⟩
                              have h1 : permOnSubsetFamily D.B_all g⁻¹ = (permOnSubsetFamily D.B_all g)⁻¹ :=
                                (subsetFamilyHom ℓ hB_sub).map_inv ⟨g, hg.1⟩
                              have h2 : inl2M D.M ⟨(permOnSubsetFamily D.B_all g (inr2M D.M Q)).1, hlt'⟩ =
                                  permOnSubsetFamily D.B_all g (inr2M D.M Q) := Fin.ext rfl
                              rw [h1, h2, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply] at hinv; dsimp [inr2M] at hinv; omega
                            -- 2. `incOrbOK` → `H⁺` preserves `incPG` and acts transitively on `{(P, Q) | incPG P Q}`!
                            obtain ⟨Binc, hBinc_mem, hBinc_prop⟩ := List.any_eq_true.1 hincOrbOK
                            simp only [Bool.and_eq_true, Bool.not_eq_true',
                              List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
                              Bool.eq_false_iff, List.any_eq_true, beq_iff_eq] at hBinc_prop
                            obtain ⟨⟨-, hBinc_all⟩, hBinc_cov⟩ := hBinc_prop
                            have hinc_pair_in : ∀ P Q : Fin D.M, D.incPG P Q = true →
                                (⟨fun i => (finCongr hdeg).symm (if i = 0 then inl2M D.M P else inr2M D.M Q),
                                 fun a b h => by
                                   have h' := congrArg Fin.val ((finCongr hdeg).symm.injective h)
                                   fin_cases a <;> fin_cases b <;> simp_all [inl2M, inr2M] <;> omega⟩ : Fin 2 ↪ Fin H2M.natDegree) ∈ Binc := by
                              intro P Q hPQ
                              obtain ⟨t, htB, ht0, ht1⟩ := (hBinc_cov P Q).resolve_left (by simp [hPQ])
                              convert htB using 1; ext i; fin_cases i
                              · simpa [inl2M] using ht0.symm
                              · simpa [inr2M] using ht1.symm
                            have hHplus_inc : ∀ (g : Perm (Fin f.natDegree)) (hg : g ∈ Hplus) (P Q : Fin D.M),
                                D.incPG ⟨(permOnSubsetFamily D.B_all g (inl2M D.M P)).1, hg.2 P⟩
                                  ⟨(permOnSubsetFamily D.B_all g (inr2M D.M Q)).1 - D.M, by have := hHplus_star g hg Q; omega⟩ = D.incPG P Q := by
                              intro g hgP P Q
                              have hfwd : ∀ (g' : Perm (Fin f.natDegree)) (hg' : g' ∈ Hplus) (P' Q' : Fin D.M),
                                  D.incPG P' Q' = true →
                                  D.incPG ⟨(permOnSubsetFamily D.B_all g' (inl2M D.M P')).1, hg'.2 P'⟩
                                    ⟨(permOnSubsetFamily D.B_all g' (inr2M D.M Q')).1 - D.M, by have := hHplus_star g' hg' Q'; omega⟩ = true := by
                                intro g' hg' P' Q' hPQ'
                                let t := (⟨fun i => (finCongr hdeg).symm (if i = 0 then inl2M D.M P' else inr2M D.M Q'),
                                  fun a b h => by
                                    have h' := congrArg Fin.val ((finCongr hdeg).symm.injective h)
                                    fin_cases a <;> fin_cases b <;> simp_all [inl2M, inr2M] <;> omega⟩ : Fin 2 ↪ Fin H2M.natDegree)
                                let σH : Perm (Fin H2M.natDegree) := Equiv.permCongr (finCongr hHdeg).symm (permOnSubsetFamily D.B_all g')
                                have ht' := (horb2_cl Binc hBinc_mem t (hinc_pair_in P' Q' hPQ') (t.trans σH.toEmbedding)).2 ⟨σH, (hGalH σH).2 ⟨g', hg'.1, rfl⟩, rfl⟩
                                have his := hBinc_all _ ht'
                                simp only [isIncPair, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, σH, t,
                                  Equiv.permCongr_apply] at his
                                have hxlt : (permOnSubsetFamily D.B_all g' (inl2M D.M P')).1 < D.M := hg'.2 P'
                                have hynlt : ¬ (permOnSubsetFamily D.B_all g' (inr2M D.M Q')).1 < D.M := by have := hHplus_star g' hg' Q'; omega
                                simpa [hxlt, hynlt] using his
                              rw [Bool.eq_iff_iff]; refine ⟨fun h => ?_, hfwd g hgP P Q⟩
                              have h1 := hfwd g⁻¹ (Hplus.inv_mem hgP) _ _ h
                              have hinv : permOnSubsetFamily D.B_all g⁻¹ = (permOnSubsetFamily D.B_all g)⁻¹ :=
                                (subsetFamilyHom ℓ hB_sub).map_inv ⟨g, hgP.1⟩
                              have hPeq : (⟨(permOnSubsetFamily D.B_all g⁻¹ (inl2M D.M ⟨(permOnSubsetFamily D.B_all g (inl2M D.M P)).1, hgP.2 P⟩)).1,
                                  (Hplus.inv_mem hgP).2 _⟩ : Fin D.M) = P := by
                                apply Fin.ext; dsimp only; rw [hinv]
                                have he : inl2M D.M ⟨(permOnSubsetFamily D.B_all g (inl2M D.M P)).1, hgP.2 P⟩ = permOnSubsetFamily D.B_all g (inl2M D.M P) := Fin.ext rfl
                                rw [he, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]; rfl
                              have hQeq : (⟨(permOnSubsetFamily D.B_all g⁻¹ (inr2M D.M ⟨(permOnSubsetFamily D.B_all g (inr2M D.M Q)).1 - D.M,
                                  by have := hHplus_star g hgP Q; omega⟩)).1 - D.M,
                                  by have := hHplus_star g⁻¹ (Hplus.inv_mem hgP) ⟨(permOnSubsetFamily D.B_all g (inr2M D.M Q)).1 - D.M,
                                    by have := hHplus_star g hgP Q; omega⟩; omega⟩ : Fin D.M) = Q := by
                                apply Fin.ext; dsimp only; rw [hinv]
                                have he : inr2M D.M ⟨(permOnSubsetFamily D.B_all g (inr2M D.M Q)).1 - D.M, by have := hHplus_star g hgP Q; omega⟩ =
                                    permOnSubsetFamily D.B_all g (inr2M D.M Q) := Fin.ext (by
                                  have hst := hHplus_star g hgP Q
                                  change D.M + ((permOnSubsetFamily D.B_all g (inr2M D.M Q)).1 - D.M) = _; omega)
                                rw [he, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]; dsimp [inr2M]; omega
                              simpa [hPeq, hQeq] using h1
                            let actPG (g : Hplus) : Perm (Fin D.M) :=
                              Equiv.ofBijective (fun P => ⟨(permOnSubsetFamily D.B_all g.1 (inl2M D.M P)).1, g.2.2 P⟩)
                                ((Fintype.bijective_iff_injective_and_card _).2
                                  ⟨fun P₁ P₂ h => Fin.ext (congrArg (fun x : Fin (2 * D.M) => x.1) ((permOnSubsetFamily D.B_all g.1).injective
                                    (Fin.ext (congrArg (fun x : Fin D.M => x.1) h)))), rfl⟩)
                            let actPGHom : Hplus →* Perm (Fin D.M) :=
                              { toFun := actPG
                                map_one' := Equiv.ext fun P => Fin.ext (by
                                  change (subsetFamilyHom ℓ hB_sub 1 (inl2M D.M P)).1 = P.1; rw [map_one]; rfl)
                                map_mul' := fun a b => Equiv.ext fun P => Fin.ext (by
                                  have hmul : permOnSubsetFamily D.B_all (a.1 * b.1) = permOnSubsetFamily D.B_all a.1 * permOnSubsetFamily D.B_all b.1 :=
                                    (subsetFamilyHom ℓ hB_sub).map_mul ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩
                                  change (permOnSubsetFamily D.B_all (a.1 * b.1) (inl2M D.M P)).1 = _
                                  rw [hmul, Perm.mul_apply]; rfl) }
                            have hHplus_PGammaL : ∀ g : Hplus, Equiv.permCongr ι (actPGHom g) ∈ PGammaL K (Fin (kd + 3) → K) := by
                              intro g
                              have hline_pres : ∀ x y z : Fin D.M, x ≠ y →
                                  (LR D.linePG x y z ↔ LR D.linePG (actPGHom g x) (actPGHom g y) (actPGHom g z)) := by
                                intro x y z hxy
                                simp only [LR, flagKExtractPure_linePG_eq hD, Bool.and_eq_true, bne_iff_ne, ne_eq,
                                  List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
                                  Bool.not_eq_true', Bool.eq_false_iff, (actPGHom g).injective.ne_iff]
                                refine and_congr_right fun _ => ?_
                                let actStar : Perm (Fin D.M) :=
                                  Equiv.ofBijective (fun Q => ⟨(permOnSubsetFamily D.B_all g.1 (inr2M D.M Q)).1 - D.M,
                                      by have := hHplus_star g.1 g.2 Q; omega⟩)
                                    ((Fintype.bijective_iff_injective_and_card _).2
                                      ⟨fun Q₁ Q₂ h => Fin.ext (by
                                        have h1 := congrArg Fin.val h; dsimp at h1
                                        have h2 := hHplus_star g.1 g.2 Q₁; have h3 := hHplus_star g.1 g.2 Q₂
                                        have hEq : permOnSubsetFamily D.B_all g.1 (inr2M D.M Q₁) = permOnSubsetFamily D.B_all g.1 (inr2M D.M Q₂) :=
                                          Fin.ext (by omega)
                                        have h4 := congrArg Fin.val ((permOnSubsetFamily D.B_all g.1).injective hEq)
                                        dsimp [inr2M] at h4; omega), rfl⟩)
                                have hinc_act : ∀ P Q, D.incPG (actPGHom g P) (actStar Q) = D.incPG P Q :=
                                  fun P Q => hHplus_inc g.1 g.2 P Q
                                constructor
                                · intro hall Q'; obtain ⟨Q, rfl⟩ := actStar.surjective Q'
                                  simpa [hinc_act] using hall Q
                                · intro hall Q; simpa [hinc_act] using hall (actStar Q)
                              exact OuterSubs.permCongr_mem_pgammaL (by omega : 3 ≤ kd + 3) hLit hLineIso hline_pres
                            have hHplus_le_Ap : Hplus ≤ genGroup aPlusGens := by
                              intro g hgP
                              obtain ⟨h, hh⟩ : Equiv.permCongr ι (actPGHom ⟨g, hgP⟩) ∈ (projHom K (Fin (kd + 3) → K)).range :=
                                PGammaL_eq_range (K := K) (V := Fin (kd + 3) → K) ▸ hHplus_PGammaL ⟨g, hgP⟩
                              obtain ⟨a, haAp, haP, haQ⟩ := hL.hPGammaL_surj h
                              have h2M_eq : permOnSubsetFamily D.B_all a = permOnSubsetFamily D.B_all g := by
                                ext j; by_cases hj : j.1 < D.M
                                · have hje : j = inl2M D.M ⟨j.1, hj⟩ := Fin.ext rfl
                                  rw [hje, haP]
                                  have h1 := congrArg (fun π => π (ι ⟨j.1, hj⟩)) hh
                                  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply] at h1
                                  have h2 := congrArg ι.symm h1; rw [Equiv.symm_apply_apply] at h2
                                  rw [h2]; rfl
                                · have hje : j = inr2M D.M ⟨j.1 - D.M, by omega⟩ := Fin.ext (by dsimp [inr2M]; omega)
                                  rw [hje, haQ]
                                  have hst := hHplus_star g hgP ⟨j.1 - D.M, by omega⟩
                                  have hEqStar : ιStar.symm (projHom K _ (dualGammaL h) (ιStar ⟨j.1 - D.M, by omega⟩)) =
                                      ⟨(permOnSubsetFamily D.B_all g (inr2M D.M ⟨j.1 - D.M, by omega⟩)).1 - D.M, by omega⟩ := by
                                    apply ιStar.injective; apply dotInc_ext_right; intro X
                                    rw [Equiv.apply_symm_apply]
                                    obtain ⟨P, rfl⟩ := (ι.trans (projHom K _ h)).surjective X
                                    have hP_eq : projHom K _ h (ι P) = ι (actPGHom ⟨g, hgP⟩ P) := by
                                      have := congrArg (fun π => π (ι P)) hh
                                      simpa [Equiv.permCongr_apply] using this
                                    change dotInc (projHom K _ h (ι P)) (projHom K _ (dualGammaL h) (ιStar _)) ↔
                                      dotInc (projHom K _ h (ι P)) (ιStar _)
                                    rw [dotInc_dualGammaL_local, hP_eq, ← hIncPG, ← hIncPG]
                                    exact (hHplus_inc g hgP P ⟨j.1 - D.M, by omega⟩).symm |> fun he => by simp [he, actPGHom, actPG]
                                  rw [hEqStar]
                                  change D.M + ((permOnSubsetFamily D.B_all g (inr2M D.M ⟨j.1 - D.M, by omega⟩)).1 - D.M) = _; omega
                              have hinc_inj : Function.Injective (fun r : Fin f.natDegree => canonFinList (D.inc r)) :=
                                fun r₁ r₂ hr => (List.nodup_map_iff_inj_on (List.nodup_finRange _)).1 hInc_nd r₁ (List.mem_finRange _) r₂ (List.mem_finRange _) hr
                              have hag : a = g := Equiv.ext fun r => hinc_inj (by
                                dsimp only [FlagKData.inc]
                                rw [inc_perm_equivariant hL.hA_sub (hL.hAp_le_A haAp) r, inc_perm_equivariant hB_sub hgP.1 r, h2M_eq])
                              exact hag ▸ haAp
                            have hG_not_Ap : ¬ GalLab f ℓ ≤ genGroup aPlusGens := by
                              intro hle
                              obtain ⟨g, hgG, hg0⟩ := htrans2M (inl2M D.M ⟨0, D.hM⟩) (inr2M D.M ⟨0, D.hM⟩)
                              obtain ⟨h, hP, -⟩ := hL.hAp_GammaL g (hle hgG)
                              have h1 := congrArg Fin.val (hg0.symm.trans (hP ⟨0, D.hM⟩))
                              dsimp [inl2M, inr2M] at h1; omega
                            have hG_le_A : GalLab f ℓ ≤ genGroup aGens := by
                              intro g hgG
                              rcases hblock g hgG with hplus | hswap
                              · exact hL.hAp_le_A (hHplus_le_Ap ⟨hgG, hplus⟩)
                              · have hg_star : ∀ Q : Fin D.M, (permOnSubsetFamily D.B_all g (inr2M D.M Q)).1 < D.M := by
                                  intro Q; by_contra hge; push Not at hge
                                  have hbij : Function.Bijective (fun P : Fin D.M => (⟨(permOnSubsetFamily D.B_all g (inl2M D.M P)).1 - D.M, by have := hswap P; omega⟩ : Fin D.M)) :=
                                    (Fintype.bijective_iff_injective_and_card _).2
                                      ⟨fun P₁ P₂ h => Fin.ext (by
                                        have h1 := congrArg Fin.val h; dsimp at h1
                                        have hs1 := hswap P₁; have hs2 := hswap P₂
                                        have hEq : permOnSubsetFamily D.B_all g (inl2M D.M P₁) = permOnSubsetFamily D.B_all g (inl2M D.M P₂) :=
                                          Fin.ext (by omega)
                                        have h4 := congrArg Fin.val ((permOnSubsetFamily D.B_all g).injective hEq)
                                        dsimp [inl2M] at h4; exact h4), rfl⟩
                                  obtain ⟨P, hP⟩ := hbij.2 ⟨(permOnSubsetFamily D.B_all g (inr2M D.M Q)).1 - D.M, by omega⟩
                                  have h1 : permOnSubsetFamily D.B_all g (inl2M D.M P) = permOnSubsetFamily D.B_all g (inr2M D.M Q) :=
                                    Fin.ext (by have hP' := congrArg Fin.val hP; have hsP := hswap P; dsimp at hP'; omega)
                                  have h2 := congrArg Fin.val ((permOnSubsetFamily D.B_all g).injective h1)
                                  dsimp [inl2M, inr2M] at h2; omega
                                let g_toStar : Fin D.M ≃ Fin D.M :=
                                  Equiv.ofBijective (fun P => ⟨(permOnSubsetFamily D.B_all g (inl2M D.M P)).1 - D.M, by have := hswap P; omega⟩)
                                    ((Fintype.bijective_iff_injective_and_card _).2
                                      ⟨fun P₁ P₂ h => Fin.ext (by
                                        have h1 := congrArg Fin.val h; dsimp at h1
                                        have hs1 := hswap P₁; have hs2 := hswap P₂
                                        have hEq : permOnSubsetFamily D.B_all g (inl2M D.M P₁) = permOnSubsetFamily D.B_all g (inl2M D.M P₂) :=
                                          Fin.ext (by omega)
                                        have h4 := congrArg Fin.val ((permOnSubsetFamily D.B_all g).injective hEq)
                                        dsimp [inl2M] at h4; exact h4), rfl⟩)
                                let g_toPG : Fin D.M ≃ Fin D.M :=
                                  Equiv.ofBijective (fun Q => ⟨(permOnSubsetFamily D.B_all g (inr2M D.M Q)).1, hg_star Q⟩)
                                    ((Fintype.bijective_iff_injective_and_card _).2
                                      ⟨fun Q₁ Q₂ h => Fin.ext (by
                                        have h1 := congrArg Fin.val h; dsimp at h1
                                        have hEq : permOnSubsetFamily D.B_all g (inr2M D.M Q₁) = permOnSubsetFamily D.B_all g (inr2M D.M Q₂) :=
                                          Fin.ext h1
                                        have h4 := congrArg Fin.val ((permOnSubsetFamily D.B_all g).injective hEq)
                                        dsimp [inr2M] at h4; omega), rfl⟩)
                                have hg_inc : ∀ P Q : Fin D.M, D.incPG (g_toPG Q) (g_toStar P) = D.incPG P Q := by
                                  have hfwd : ∀ (g' : Perm (Fin f.natDegree)) (hg' : g' ∈ GalLab f ℓ)
                                      (hsw' : ∀ P, D.M ≤ (permOnSubsetFamily D.B_all g' (inl2M D.M P)).1)
                                      (hst' : ∀ Q, (permOnSubsetFamily D.B_all g' (inr2M D.M Q)).1 < D.M)
                                      (P Q : Fin D.M), D.incPG P Q = true →
                                      D.incPG ⟨(permOnSubsetFamily D.B_all g' (inr2M D.M Q)).1, hst' Q⟩
                                        ⟨(permOnSubsetFamily D.B_all g' (inl2M D.M P)).1 - D.M, by have := hsw' P; omega⟩ = true := by
                                    intro g' hg' hsw' hst' P Q hPQ
                                    let t : Fin 2 ↪ Fin H2M.natDegree :=
                                      ⟨fun i => (finCongr hdeg).symm (if i = 0 then inl2M D.M P else inr2M D.M Q),
                                       fun a b h => by
                                         have h' := congrArg Fin.val ((finCongr hdeg).symm.injective h)
                                         fin_cases a <;> fin_cases b <;> simp_all [inl2M, inr2M] <;> omega⟩
                                    let σH : Perm (Fin H2M.natDegree) := Equiv.permCongr (finCongr hHdeg).symm (permOnSubsetFamily D.B_all g')
                                    have ht' := (horb2_cl Binc hBinc_mem t (hinc_pair_in P Q hPQ) (t.trans σH.toEmbedding)).2 ⟨σH, (hGalH σH).2 ⟨g', hg', rfl⟩, rfl⟩
                                    have his := hBinc_all _ ht'
                                    simp only [isIncPair, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, σH, t,
                                      Equiv.permCongr_apply] at his
                                    have hxnlt : ¬ (permOnSubsetFamily D.B_all g' (inl2M D.M P)).1 < D.M := by have := hsw' P; omega
                                    have hylt : (permOnSubsetFamily D.B_all g' (inr2M D.M Q)).1 < D.M := hst' Q
                                    simpa [hxnlt, hylt] using his
                                  intro P Q; rw [Bool.eq_iff_iff]; refine ⟨fun h => ?_, hfwd g hgG hswap hg_star P Q⟩
                                  have hinv : permOnSubsetFamily D.B_all g⁻¹ = (permOnSubsetFamily D.B_all g)⁻¹ :=
                                    (subsetFamilyHom ℓ hB_sub).map_inv ⟨g, hgG⟩
                                  have hg_inv_sw : ∀ P', D.M ≤ (permOnSubsetFamily D.B_all g⁻¹ (inl2M D.M P')).1 := fun P' => by
                                    obtain ⟨Q', hQ'⟩ := g_toPG.surjective P'
                                    have h1 : permOnSubsetFamily D.B_all g (inr2M D.M Q') = inl2M D.M P' :=
                                      Fin.ext (by simpa [g_toPG, inl2M] using congrArg Fin.val hQ')
                                    rw [hinv, ← h1, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]; dsimp [inr2M]; omega
                                  have hg_inv_st : ∀ Q', (permOnSubsetFamily D.B_all g⁻¹ (inr2M D.M Q')).1 < D.M := fun Q' => by
                                    obtain ⟨P', hP'⟩ := g_toStar.surjective Q'
                                    have h1 : permOnSubsetFamily D.B_all g (inl2M D.M P') = inr2M D.M Q' :=
                                      Fin.ext (by have hP'' := congrArg Fin.val hP'; have hsP := hswap P'; dsimp [g_toStar, inr2M] at hP'' ⊢; omega)
                                    rw [hinv, ← h1, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]; exact P'.2
                                  have h1 := hfwd g⁻¹ ((GalLab f ℓ).inv_mem hgG) hg_inv_sw hg_inv_st (g_toPG Q) (g_toStar P) h
                                  have hPeq : (⟨(permOnSubsetFamily D.B_all g⁻¹ (inr2M D.M (g_toStar P))).1,
                                      hg_inv_st (g_toStar P)⟩ : Fin D.M) = P := by
                                    apply Fin.ext; dsimp only; rw [hinv]
                                    have he : inr2M D.M (g_toStar P) = permOnSubsetFamily D.B_all g (inl2M D.M P) :=
                                      Fin.ext (by dsimp [inr2M, g_toStar]; have := hswap P; omega)
                                    rw [he, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]; rfl
                                  have hQeq : (⟨(permOnSubsetFamily D.B_all g⁻¹ (inl2M D.M (g_toPG Q))).1 - D.M,
                                      by have := hg_inv_sw (g_toPG Q); omega⟩ : Fin D.M) = Q := by
                                    apply Fin.ext; dsimp only; rw [hinv]
                                    have he : inl2M D.M (g_toPG Q) = permOnSubsetFamily D.B_all g (inr2M D.M Q) := Fin.ext rfl
                                    rw [he, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]; dsimp [inr2M]; omega
                                  simpa [hPeq, hQeq] using h1
                                let eDual : Perm (Fin D.M) := Equiv.ofBijective dualBij hdual_bij
                                let πPG : Perm (Fin D.M) := g_toStar.trans eDual.symm
                                let πStar : Perm (Fin D.M) := g_toPG.trans eDual
                                have hπ_inc : ∀ P Q : Fin D.M, D.incPG (πPG P) (πStar Q) = D.incPG P Q := fun P Q => by
                                  rw [Bool.eq_iff_iff]
                                  simp only [hIncPG, πPG, πStar, Equiv.trans_apply]
                                  have h1 : ι (eDual.symm (g_toStar P)) = ιStar (g_toStar P) := by
                                    rw [← hDualBij]; exact congrArg ιStar (eDual.apply_symm_apply _)
                                  have h2 : ιStar (eDual (g_toPG Q)) = ι (g_toPG Q) := hDualBij _
                                  rw [h1, h2, dotInc_symm_local, ← hIncPG, hg_inc P Q]; exact hIncPG P Q
                                have hπ_line : ∀ x y z : Fin D.M, x ≠ y →
                                    (LR D.linePG x y z ↔ LR D.linePG (πPG x) (πPG y) (πPG z)) := by
                                  intro x y z hxy
                                  simp only [LR, flagKExtractPure_linePG_eq hD, Bool.and_eq_true, bne_iff_ne, ne_eq,
                                    List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
                                    Bool.not_eq_true', Bool.eq_false_iff, πPG.injective.ne_iff]
                                  refine and_congr_right fun _ =>
                                    ⟨fun hall Q' => by obtain ⟨Q, rfl⟩ := πStar.surjective Q'; simpa [hπ_inc] using hall Q,
                                     fun hall Q => by simpa [hπ_inc] using hall (πStar Q)⟩
                                obtain ⟨h, hh⟩ : Equiv.permCongr ι πPG ∈ (projHom K (Fin (kd + 3) → K)).range :=
                                  PGammaL_eq_range (K := K) (V := Fin (kd + 3) → K) ▸
                                    OuterSubs.permCongr_mem_pgammaL (by omega : 3 ≤ kd + 3) hLit hLineIso hπ_line
                                obtain ⟨a, haAp, haP, haQ⟩ := hL.hPGammaL_surj h
                                have h2M_eq : permOnSubsetFamily D.B_all (γPerm * a) = permOnSubsetFamily D.B_all g := by
                                  have hmul : permOnSubsetFamily D.B_all (γPerm * a) = dualSwap2M dualBij * permOnSubsetFamily D.B_all a := by
                                    rw [← hL.hγ_perm]; ext j; refine congrArg Fin.val (hB_sub.1 ?_)
                                    dsimp only
                                    have h1 := permOnSubsetFamily_apply hL.hA_sub ((genGroup aGens).mul_mem hL.hγ_mem (hL.hAp_le_A haAp)) j
                                    have h2 := permOnSubsetFamily_apply hL.hA_sub (hL.hAp_le_A haAp) j
                                    have h3 := permOnSubsetFamily_apply hL.hA_sub hL.hγ_mem (permOnSubsetFamily D.B_all a j)
                                    rw [← h1, show (D.B_all j).toFinset.map (γPerm * a).toEmbedding = ((D.B_all j).toFinset.map a.toEmbedding).map γPerm.toEmbedding by rw [Finset.map_map]; rfl, h2, h3]; rfl
                                  rw [hmul]; ext j; by_cases hj : j.1 < D.M
                                  · have hje : j = inl2M D.M ⟨j.1, hj⟩ := Fin.ext rfl
                                    rw [hje, Perm.mul_apply, haP, hγ_l]
                                    have h1 := congrArg (fun π => π (ι ⟨j.1, hj⟩)) hh
                                    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply] at h1
                                    have h2 : ι.symm (projHom K _ h (ι ⟨j.1, hj⟩)) = πPG ⟨j.1, hj⟩ := by rw [h1, Equiv.symm_apply_apply]
                                    rw [h2]; change (inr2M D.M (eDual (eDual.symm (g_toStar ⟨j.1, hj⟩)))).1 = _
                                    rw [eDual.apply_symm_apply]; dsimp [inr2M, g_toStar]; have := hswap ⟨j.1, hj⟩; omega
                                  · have hje : j = inr2M D.M ⟨j.1 - D.M, by omega⟩ := Fin.ext (by dsimp [inr2M]; omega)
                                    rw [hje, Perm.mul_apply, haQ, hγ_r]
                                    have hEqStar : ιStar.symm (projHom K _ (dualGammaL h) (ιStar ⟨j.1 - D.M, by omega⟩)) = πStar ⟨j.1 - D.M, by omega⟩ := by
                                      apply ιStar.injective; apply dotInc_ext_right; intro X
                                      rw [Equiv.apply_symm_apply]
                                      obtain ⟨P, rfl⟩ := (ι.trans (projHom K _ h)).surjective X
                                      have hP_eq : projHom K _ h (ι P) = ι (πPG P) := by
                                        have := congrArg (fun π => π (ι P)) hh; simpa [Equiv.permCongr_apply] using this
                                      change dotInc (projHom K _ h (ι P)) (projHom K _ (dualGammaL h) (ιStar _)) ↔ dotInc (projHom K _ h (ι P)) (ιStar _)
                                      rw [dotInc_dualGammaL_local, hP_eq, ← hIncPG, ← hIncPG, hπ_inc]
                                    rw [hEqStar]
                                    have hinv_eq : (((List.finRange D.M).find? fun P => dualBij P == πStar ⟨j.1 - D.M, by omega⟩).getD (πStar ⟨j.1 - D.M, by omega⟩)) = g_toPG ⟨j.1 - D.M, by omega⟩ :=
                                      hγ_inv_l (g_toPG ⟨j.1 - D.M, by omega⟩)
                                    dsimp only; rw [hinv_eq]; rfl
                                have hinc_inj : Function.Injective (fun r : Fin f.natDegree => canonFinList (D.inc r)) :=
                                  fun r₁ r₂ hr => (List.nodup_map_iff_inj_on (List.nodup_finRange _)).1 hInc_nd r₁ (List.mem_finRange _) r₂ (List.mem_finRange _) hr
                                have hγag : γPerm * a = g := Equiv.ext fun r => hinc_inj (by
                                  dsimp only [FlagKData.inc]
                                  rw [inc_perm_equivariant hL.hA_sub ((genGroup aGens).mul_mem hL.hγ_mem (hL.hAp_le_A haAp)) r,
                                    inc_perm_equivariant hB_sub hgG r, h2M_eq])
                                exact hγag ▸ (genGroup aGens).mul_mem hL.hγ_mem (hL.hAp_le_A haAp)
                            -- 3. `primOK` + `psl_cert_of_aschbacher` → `genGroup tGens ≤ GalLab f ℓ`!
                            let H_PG : Subgroup (Perm (ℙ K (Fin (kd + 3) → K))) :=
                              ((Hplus.map (MonoidHom.id _)).comap (Subgroup.subtype Hplus)).map ((permCongrHom ι).toMonoidHom.comp actPGHom)
                            have hHPG_mem : ∀ π, π ∈ H_PG ↔ ∃ g : Hplus, Equiv.permCongr ι (actPGHom g) = π := fun π => by
                              simp only [H_PG, Subgroup.mem_map, Subgroup.mem_comap, Subgroup.coe_subtype,
                                MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
                              exact ⟨fun ⟨g, _, hg⟩ => ⟨g, hg⟩, fun ⟨g, hg⟩ => ⟨g, ⟨g.1, g.2, rfl⟩, hg⟩⟩
                            have hHPG_le : H_PG ≤ PGammaL K (Fin (kd + 3) → K) := fun π hπ => by
                              obtain ⟨g, rfl⟩ := (hHPG_mem π).1 hπ; exact hHplus_PGammaL g
                            have hact_inj : Function.Injective actPGHom := fun g₁ g₂ h => by
                              apply Subtype.ext; apply hL.hAct_inj g₁.1 (hL.hAp_le_A (hHplus_le_Ap g₁.2)) g₂.1 (hL.hAp_le_A (hHplus_le_Ap g₂.2))
                              ext j; by_cases hj : j.1 < D.M
                              · have hje : j = inl2M D.M ⟨j.1, hj⟩ := Fin.ext rfl
                                rw [hje]
                                exact congrArg (fun π : Perm (Fin D.M) => (π ⟨j.1, hj⟩).1) h
                              · have hje : j = inr2M D.M ⟨j.1 - D.M, by omega⟩ := Fin.ext (by dsimp [inr2M]; omega)
                                rw [hje]
                                have hst1 := hHplus_star g₁.1 g₁.2 ⟨j.1 - D.M, by omega⟩
                                have hst2 := hHplus_star g₂.1 g₂.2 ⟨j.1 - D.M, by omega⟩
                                have hQeq : (⟨(permOnSubsetFamily D.B_all g₁.1 (inr2M D.M ⟨j.1 - D.M, by omega⟩)).1 - D.M, by omega⟩ : Fin D.M) =
                                    ⟨(permOnSubsetFamily D.B_all g₂.1 (inr2M D.M ⟨j.1 - D.M, by omega⟩)).1 - D.M, by omega⟩ := by
                                  apply ιStar.injective; apply dotInc_ext_right; intro X
                                  obtain ⟨P, rfl⟩ := (ι.trans (Equiv.permCongr ι (actPGHom g₁))).surjective X
                                  have hP1 : Equiv.permCongr ι (actPGHom g₁) (ι P) = ι (actPGHom g₁ P) := by simp
                                  have hP2 : ι (actPGHom g₁ P) = ι (actPGHom g₂ P) := congrArg (fun π => ι (π P)) h
                                  have hact_inc : ∀ (g : Hplus) (P Q : Fin D.M),
                                      D.incPG (actPGHom g P) ⟨(permOnSubsetFamily D.B_all g.1 (inr2M D.M Q)).1 - D.M,
                                        by have := hHplus_star g.1 g.2 Q; omega⟩ = D.incPG P Q :=
                                    fun g P Q => hHplus_inc g.1 g.2 P Q
                                  change dotInc (Equiv.permCongr ι (actPGHom g₁) (ι P)) _ ↔
                                    dotInc (Equiv.permCongr ι (actPGHom g₁) (ι P)) _
                                  rw [hP1]
                                  conv_rhs => rw [hP2]
                                  rw [← hIncPG, ← hIncPG, hact_inc g₁, hact_inc g₂]
                                have hQv := congrArg Fin.val hQeq; dsimp at hQv; omega
                            have hHPG_card : Nat.card H_PG = Nat.card Hplus :=
                              (Nat.card_congr (Equiv.ofBijective
                                (fun g : Hplus => (⟨Equiv.permCongr ι (actPGHom g), (hHPG_mem _).2 ⟨g, rfl⟩⟩ : H_PG))
                                ⟨fun g₁ g₂ h => hact_inj ((Equiv.permCongr ι).injective (congrArg Subtype.val h)),
                                 fun ⟨π, hπ⟩ => let ⟨g, hg⟩ := (hHPG_mem π).1 hπ; ⟨g, Subtype.ext hg⟩⟩)).symm
                            have hG_card_le : Nat.card (GalLab f ℓ) ≤ 2 * Nat.card Hplus := by
                              obtain ⟨g₀, hg₀G, hg₀0⟩ := htrans2M (inl2M D.M ⟨0, D.hM⟩) (inr2M D.M ⟨0, D.hM⟩)
                              have hg₀_sw : ∀ P, D.M ≤ (permOnSubsetFamily D.B_all g₀ (inl2M D.M P)).1 := by
                                rcases hblock g₀ hg₀G with h | h
                                · have := h ⟨0, D.hM⟩; rw [hg₀0] at this; dsimp [inr2M] at this; omega
                                · exact h
                              let f2 : Bool × Hplus → GalLab f ℓ := fun ⟨b, h⟩ =>
                                ⟨if b then g₀ * h.1 else h.1, by cases b; exact h.2.1; exact (GalLab f ℓ).mul_mem hg₀G h.2.1⟩
                              have hf2_surj : Function.Surjective f2 := fun ⟨g, hgG⟩ => by
                                rcases hblock g hgG with hplus | hsw
                                · exact ⟨(false, ⟨g, hgG, hplus⟩), rfl⟩
                                · have hmul : g₀⁻¹ * g ∈ Hplus := by
                                    refine ⟨(GalLab f ℓ).mul_mem ((GalLab f ℓ).inv_mem hg₀G) hgG, fun P => ?_⟩
                                    have hm : permOnSubsetFamily D.B_all (g₀⁻¹ * g) = (permOnSubsetFamily D.B_all g₀)⁻¹ * permOnSubsetFamily D.B_all g := by
                                      change subsetFamilyHom ℓ hB_sub (⟨g₀, hg₀G⟩⁻¹ * ⟨g, hgG⟩) = _
                                      rw [map_mul, map_inv]; rfl
                                    rw [hm, Perm.mul_apply]
                                    have hbij : Function.Bijective (fun Q : Fin D.M => (⟨(permOnSubsetFamily D.B_all g₀ (inl2M D.M Q)).1 - D.M, by have := hg₀_sw Q; omega⟩ : Fin D.M)) :=
                                      (Fintype.bijective_iff_injective_and_card _).2
                                        ⟨fun Q₁ Q₂ h => Fin.ext (by
                                          have hv := congrArg Fin.val h; dsimp at hv
                                          have hs1 := hg₀_sw Q₁; have hs2 := hg₀_sw Q₂
                                          have hEq : permOnSubsetFamily D.B_all g₀ (inl2M D.M Q₁) = permOnSubsetFamily D.B_all g₀ (inl2M D.M Q₂) :=
                                            Fin.ext (by omega)
                                          have h4 := congrArg Fin.val ((permOnSubsetFamily D.B_all g₀).injective hEq)
                                          dsimp [inl2M] at h4; exact h4), rfl⟩
                                    obtain ⟨Q, hQ⟩ := hbij.2 ⟨(permOnSubsetFamily D.B_all g (inl2M D.M P)).1 - D.M, by have := hsw P; omega⟩
                                    have h1 : permOnSubsetFamily D.B_all g₀ (inl2M D.M Q) = permOnSubsetFamily D.B_all g (inl2M D.M P) :=
                                      Fin.ext (by have hQv := congrArg Fin.val hQ; have hsQ := hg₀_sw Q; have hsP := hsw P; dsimp at hQv; omega)
                                    rw [← h1, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]; exact Q.2
                                  exact ⟨(true, ⟨g₀⁻¹ * g, hmul⟩), Subtype.ext (by simp [f2])⟩
                              exact (Nat.card_le_card_of_surjective f2 hf2_surj).trans
                                (by rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool])
                            have hHPG_gt : Nat.card (ℙ K (Fin (kd + 3) → K)) ^ 8 < Nat.card H_PG := by
                              have hPGc : Nat.card (ℙ K (Fin (kd + 3) → K)) = D.M := by
                                rw [card_PG_eq_qBinom, Fintype.card_eq_nat_card, GaloisField.card p e (by omega), hq, hM_eq]
                              rw [hPGc, hHPG_card]
                              have h1 : 2 * D.M ^ 8 < (3 * D.M) ^ 8 := by
                                rw [mul_pow]; exact Nat.mul_lt_mul_of_pos_right (by norm_num : 2 < 3 ^ 8) (pow_pos D.hM 8)
                              have h2 : (3 * D.M) ^ 8 ≤ f.natDegree ^ 8 := Nat.pow_le_pow_left h3M 8
                              omega
                            have hHPG_prim : IsPreprimitive H_PG (ℙ K (Fin (kd + 3) → K)) := by
                              simp only [primOK, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
                                List.all_eq_true, id_eq] at hprimOK
                              have hconn_of_B : ∀ B ∈ pgOrbs,
                                  (⟨D.M, fun u v => B.any fun t => ((t 0).1 == u.1 && (t 1).1 == v.1) ||
                                    ((t 0).1 == v.1 && (t 1).1 == u.1)⟩ : GraphData).toGraph.Connected := by
                                intro B hB
                                have hmap_eq : connList = pgOrbs.map fun B =>
                                    (graphComponents ⟨D.M, fun u v => B.any fun t =>
                                      ((t 0).1 == u.1 && (t 1).1 == v.1) || ((t 0).1 == v.1 && (t 1).1 == u.1)⟩).length == 1 := by
                                  simp [connList, graphComponentsP]
                                exact (graphComp_len_eq_one_iff _).1 (beq_iff_eq.1 (hprimOK.2 _ (hmap_eq ▸ List.mem_map_of_mem hB)))
                              have : MulAction.IsPretransitive H_PG (ℙ K (Fin (kd + 3) → K)) := ⟨fun X Y => by
                                obtain ⟨u, rfl⟩ := ι.surjective X; obtain ⟨v, rfl⟩ := ι.surjective Y
                                obtain ⟨g, hgG, hguv⟩ := htrans2M (inl2M D.M u) (inl2M D.M v)
                                have hgP : g ∈ Hplus := ⟨hgG, by
                                  rcases hblock g hgG with h | h
                                  · exact h
                                  · have := h u; rw [hguv] at this; dsimp [inl2M] at this; omega⟩
                                refine ⟨⟨Equiv.permCongr ι (actPGHom ⟨g, hgP⟩), (hHPG_mem _).2 ⟨⟨g, hgP⟩, rfl⟩⟩, ?_⟩
                                change Equiv.permCongr ι (actPGHom ⟨g, hgP⟩) (ι u) = ι v
                                simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
                                exact congrArg ι (Fin.ext (by simpa [actPGHom, actPG, inl2M] using congrArg Fin.val hguv))⟩
                              refine ⟨fun {S} hS => ?_⟩
                              by_contra hnt; unfold IsTrivialBlock at hnt; rw [not_or] at hnt
                              obtain ⟨hSnot, hSnotTop⟩ := hnt
                              have hex2 : ∃ X ∈ S, ∃ Y ∈ S, X ≠ Y := by
                                by_contra h; push Not at h; exact hSnot (fun x hx y hy => h x hx y hy)
                              obtain ⟨X, hXS, Y, hYS, hXY⟩ := hex2
                              obtain ⟨u, rfl⟩ := ι.surjective X; obtain ⟨v, rfl⟩ := ι.surjective Y
                              have huv : u ≠ v := fun h => hXY (congrArg ι h)
                              let t₀ : Fin 2 ↪ Fin H2M.natDegree :=
                                ⟨fun i => (finCongr hdeg).symm (if i = 0 then inl2M D.M u else inl2M D.M v),
                                 fun a b h => by
                                   have h' := congrArg Fin.val ((finCongr hdeg).symm.injective h)
                                   fin_cases a <;> fin_cases b
                                   · rfl
                                   · simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte,
                                       Fin.one_eq_zero_iff, Nat.reduceEqDiff, inl2M] at h'
                                     exact absurd (Fin.ext h') huv
                                   · simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte,
                                       Fin.one_eq_zero_iff, Nat.reduceEqDiff, inl2M] at h'
                                     exact absurd (Fin.ext h'.symm) huv
                                   · rfl⟩
                              obtain ⟨B, hB, ht0⟩ := horb2_spec.1 t₀
                              have hB_pg : B ∈ pgOrbs := List.mem_filter.2 ⟨hB, List.any_eq_true.2
                                ⟨t₀, ht0, by simp [t₀, inl2M, u.2, v.2]⟩⟩
                              have hconn := hconn_of_B B hB_pg
                              have hedge_S : ∀ p q : Fin D.M,
                                  (⟨D.M, fun a b => B.any fun t => ((t 0).1 == a.1 && (t 1).1 == b.1) ||
                                    ((t 0).1 == b.1 && (t 1).1 == a.1)⟩ : GraphData).toGraph.Adj p q →
                                  (ι p ∈ S ↔ ι q ∈ S) := by
                                intro p q hpq
                                simp only [GraphData.toGraph, List.any_eq_true,
                                  Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpq
                                obtain ⟨t, htB, htpq⟩ : ∃ t ∈ B, ((t 0).1 = p.1 ∧ (t 1).1 = q.1) ∨ ((t 0).1 = q.1 ∧ (t 1).1 = p.1) := by
                                  rcases hpq.2 with ⟨t, htB, h⟩ | ⟨t, htB, h⟩
                                  · exact ⟨t, htB, h⟩
                                  · exact ⟨t, htB, h.symm⟩
                                obtain ⟨σH, hσH, hσt⟩ := (horb2_cl B hB t₀ ht0 t).1 htB
                                obtain ⟨g, hgG, rfl⟩ := (hGalH σH).1 hσH
                                have h0eq : ((permOnSubsetFamily D.B_all g) (inl2M D.M u)).1 = (t 0).1 := by
                                  simpa [t₀] using congrArg (fun e : Fin 2 ↪ Fin H2M.natDegree => (e 0).1) hσt
                                have h1eq : ((permOnSubsetFamily D.B_all g) (inl2M D.M v)).1 = (t 1).1 := by
                                  simpa [t₀] using congrArg (fun e : Fin 2 ↪ Fin H2M.natDegree => (e 1).1) hσt
                                have hgP : g ∈ Hplus := ⟨hgG, by
                                  rcases hblock g hgG with h | h
                                  · exact h
                                  · have := h u; rw [h0eq] at this; rcases htpq with ⟨h0, _⟩ | ⟨h0, _⟩ <;> omega⟩
                                let gH : H_PG := ⟨Equiv.permCongr ι (actPGHom ⟨g, hgP⟩), (hHPG_mem _).2 ⟨⟨g, hgP⟩, rfl⟩⟩
                                have hact_eq : ∀ (x y : Fin D.M),
                                    ((permOnSubsetFamily D.B_all g) (inl2M D.M x)).1 = y.1 →
                                    gH • (ι x) = ι y := fun x y hxy => by
                                  change (Equiv.permCongr ι (actPGHom ⟨g, hgP⟩)) (ι x) = ι y
                                  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
                                  exact congrArg ι (Fin.ext hxy)
                                have hsame : ∀ a b : Fin D.M, gH • (ι u) = ι a → gH • (ι v) = ι b → (ι a ∈ S ↔ ι b ∈ S) := by
                                  intro a b ha hb
                                  by_cases heq : gH • S = S
                                  · exact ⟨fun _ => heq ▸ hb ▸ Set.smul_mem_smul_set hYS,
                                      fun _ => heq ▸ ha ▸ Set.smul_mem_smul_set hXS⟩
                                  · have hdisj : Disjoint (gH • S) S := by
                                      simpa [one_smul] using hS (show gH • S ≠ (1 : H_PG) • S by simpa [one_smul] using heq)
                                    exact ⟨fun haS => False.elim ((Set.disjoint_left.1 hdisj) (ha ▸ Set.smul_mem_smul_set hXS) haS),
                                      fun hbS => False.elim ((Set.disjoint_left.1 hdisj) (hb ▸ Set.smul_mem_smul_set hYS) hbS)⟩
                                rcases htpq with ⟨h0, h1⟩ | ⟨h0, h1⟩
                                · exact hsame p q (hact_eq u p (h0eq.trans h0)) (hact_eq v q (h1eq.trans h1))
                                · exact (hsame q p (hact_eq u q (h0eq.trans h0)) (hact_eq v p (h1eq.trans h1))).symm
                              apply hSnotTop; ext Z; obtain ⟨w, rfl⟩ := ι.surjective Z
                              simp only [Set.mem_univ, iff_true]
                              obtain ⟨walk⟩ := hconn.preconnected u w
                              have hwalk : ∀ {a b : Fin D.M},
                                  (⟨D.M, fun p q => B.any fun t => ((t 0).1 == p.1 && (t 1).1 == q.1) ||
                                    ((t 0).1 == q.1 && (t 1).1 == p.1)⟩ : GraphData).toGraph.Walk a b →
                                  ι a ∈ S → ι b ∈ S := by
                                intro a b p; induction p with
                                | nil => exact id
                                | cons h _ ih => exact fun ha => ih ((hedge_S _ _ h).1 ha)
                              exact hwalk walk hXS
                            have hAsch := psl_cert_of_aschbacher hPrimLit p e (kd + 3) he (by omega) H_PG hHPG_le hHPG_prim hHPG_gt
                            have hPSL_le : PSL K (Fin (kd + 3) → K) ≤ H_PG := by
                              rcases hAsch with hPSL | hC3 | ⟨_, B, hAlt, hNd, -, hSp⟩
                              · exact hPSL
                              · exact absurd hHPG_prim (not_isPreprimitive_of_preservesC3FieldExt (by omega) hC3)
                              · exfalso
                                refine not_trans_dotInc_of_le_PGammaSp (by omega) B hAlt hNd H_PG hSp ?_
                                intro P₁ Q₁ P₂ Q₂ h1 h2
                                obtain ⟨p₁, rfl⟩ := ι.surjective P₁; obtain ⟨q₁, rfl⟩ := ιStar.surjective Q₁
                                obtain ⟨p₂, rfl⟩ := ι.surjective P₂; obtain ⟨q₂, rfl⟩ := ιStar.surjective Q₂
                                let t1 : Fin 2 ↪ Fin H2M.natDegree :=
                                  ⟨fun i => (finCongr hdeg).symm (if i = 0 then inl2M D.M p₁ else inr2M D.M q₁),
                                   fun a b h => by
                                     have h' := congrArg Fin.val ((finCongr hdeg).symm.injective h)
                                     fin_cases a <;> fin_cases b <;> simp_all [inl2M, inr2M] <;> omega⟩
                                let t2 : Fin 2 ↪ Fin H2M.natDegree :=
                                  ⟨fun i => (finCongr hdeg).symm (if i = 0 then inl2M D.M p₂ else inr2M D.M q₂),
                                   fun a b h => by
                                     have h' := congrArg Fin.val ((finCongr hdeg).symm.injective h)
                                     fin_cases a <;> fin_cases b <;> simp_all [inl2M, inr2M] <;> omega⟩
                                obtain ⟨σH, hσH, hσt⟩ := (horb2_cl Binc hBinc_mem t1
                                  (hinc_pair_in p₁ q₁ ((hIncPG p₁ q₁).2 h1)) t2).1 (hinc_pair_in p₂ q₂ ((hIncPG p₂ q₂).2 h2))
                                obtain ⟨g, hgG, rfl⟩ := (hGalH σH).1 hσH
                                have h0eq := congrArg (fun e : Fin 2 ↪ Fin H2M.natDegree => (e 0).1) hσt
                                have h1eq := congrArg (fun e : Fin 2 ↪ Fin H2M.natDegree => (e 1).1) hσt
                                have h0eq' : (permOnSubsetFamily D.B_all g (inl2M D.M p₁)).1 = p₂.1 := by
                                  simpa [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, t1, t2,
                                    Equiv.permCongr_apply, inl2M] using h0eq
                                have h1eq' : (permOnSubsetFamily D.B_all g (inr2M D.M q₁)).1 = D.M + q₂.1 := by
                                  simpa [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, t1, t2,
                                    Equiv.permCongr_apply, inr2M] using h1eq
                                have hgP : g ∈ Hplus := ⟨hgG, by
                                  rcases hblock g hgG with h | h
                                  · exact h
                                  · have := h p₁; rw [h0eq'] at this; omega⟩
                                obtain ⟨h, hh⟩ : Equiv.permCongr ι (actPGHom ⟨g, hgP⟩) ∈ (projHom K (Fin (kd + 3) → K)).range :=
                                  PGammaL_eq_range (K := K) (V := Fin (kd + 3) → K) ▸ hHplus_PGammaL ⟨g, hgP⟩
                                refine ⟨h, hh.symm ▸ (hHPG_mem _).2 ⟨⟨g, hgP⟩, rfl⟩, ?_, ?_⟩
                                · have hP := congrArg (fun π => π (ι p₁)) hh
                                  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply] at hP
                                  rw [hP]; exact congrArg ι (Fin.ext h0eq')
                                · apply dotInc_ext_right; intro X
                                  obtain ⟨p, rfl⟩ := (ι.trans (projHom K _ h)).surjective X
                                  have hP := congrArg (fun π => π (ι p)) hh
                                  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply] at hP
                                  change dotInc (projHom K _ h (ι p)) (projHom K _ (dualGammaL h) (ιStar q₁)) ↔
                                    dotInc (projHom K _ h (ι p)) (ιStar q₂)
                                  rw [dotInc_dualGammaL_local, hP, ← hIncPG, ← hIncPG]
                                  have hq_eq : (⟨(permOnSubsetFamily D.B_all g (inr2M D.M q₁)).1 - D.M, by have := hHplus_star g hgP q₁; omega⟩ : Fin D.M) = q₂ := by
                                    apply Fin.ext; dsimp only; omega
                                  have hact_inc : D.incPG (actPGHom ⟨g, hgP⟩ p)
                                      ⟨(permOnSubsetFamily D.B_all g (inr2M D.M q₁)).1 - D.M, by have := hHplus_star g hgP q₁; omega⟩ = D.incPG p q₁ :=
                                    hHplus_inc g hgP p q₁
                                  rw [← hq_eq, hact_inc]
                            have hT_le_G : genGroup tGens ≤ GalLab f ℓ := by
                              intro t ht
                              obtain ⟨h, hhSL, htP, htQ⟩ := hL.hT_SL t ht
                              have hhH : projHom K _ h ∈ H_PG := hPSL_le (PSL_eq_map (K := K) (V := Fin (kd + 3) → K) ▸ ⟨h, hhSL, rfl⟩)
                              obtain ⟨⟨g, hgP⟩, hg_eq⟩ := (hHPG_mem _).1 hhH
                              have h2M_eq : permOnSubsetFamily D.B_all t = permOnSubsetFamily D.B_all g := by
                                ext j; by_cases hj : j.1 < D.M
                                · have hje : j = inl2M D.M ⟨j.1, hj⟩ := Fin.ext rfl
                                  rw [hje, htP]
                                  have h1 := congrArg (fun π => π (ι ⟨j.1, hj⟩)) hg_eq
                                  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply] at h1
                                  rw [← h1, Equiv.symm_apply_apply]; rfl
                                · have hje : j = inr2M D.M ⟨j.1 - D.M, by omega⟩ := Fin.ext (by dsimp [inr2M]; omega)
                                  rw [hje, htQ]
                                  have hst := hHplus_star g hgP ⟨j.1 - D.M, by omega⟩
                                  have hQeq : ιStar.symm (projHom K _ (dualGammaL h) (ιStar ⟨j.1 - D.M, by omega⟩)) =
                                      ⟨(permOnSubsetFamily D.B_all g (inr2M D.M ⟨j.1 - D.M, by omega⟩)).1 - D.M, by omega⟩ := by
                                    apply ιStar.injective; apply dotInc_ext_right; intro X
                                    rw [Equiv.apply_symm_apply]
                                    obtain ⟨p, rfl⟩ := (ι.trans (projHom K _ h)).surjective X
                                    have hP := congrArg (fun π => π (ι p)) hg_eq
                                    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply] at hP
                                    change dotInc (projHom K _ h (ι p)) (projHom K _ (dualGammaL h) (ιStar _)) ↔
                                      dotInc (projHom K _ h (ι p)) (ιStar _)
                                    have hact_inc : D.incPG (actPGHom ⟨g, hgP⟩ p)
                                        ⟨(permOnSubsetFamily D.B_all g (inr2M D.M ⟨j.1 - D.M, by omega⟩)).1 - D.M, by omega⟩ =
                                        D.incPG p ⟨j.1 - D.M, by omega⟩ :=
                                      hHplus_inc g hgP p ⟨j.1 - D.M, by omega⟩
                                    rw [dotInc_dualGammaL_local, ← hP, ← hIncPG, ← hIncPG, hact_inc]
                                  rw [hQeq]
                                  change D.M + ((permOnSubsetFamily D.B_all g (inr2M D.M ⟨j.1 - D.M, by omega⟩)).1 - D.M) = _; omega
                              have htg : t = g := hL.hAct_inj t (hL.hT_le_Z.trans (hL.hZ_le_Ap.trans hL.hAp_le_A) ht)
                                g (hL.hAp_le_A (hHplus_le_Ap hgP)) h2M_eq
                              exact htg ▸ hgP.1
                            exact ⟨⟨hp⟩, σ, ι, ιStar,
                              { he := he, hq := hq, hd9 := by show 9 ≤ kd + 3; omega, h3M := h3M,
                                hB_sub := hB_sub, hInc_nd := hInc_nd,
                                hPData := hPData, hLineIso := hLineIso, hIncPG := hIncPG,
                                hDualBij := hDualBij, hgPrimB := hgPrimB, hPrim := hPrim,
                                hT_le_Z := hL.hT_le_Z, hZ_le_Ap := hL.hZ_le_Ap, hAp_le_A := hL.hAp_le_A,
                                hT_le_G := hT_le_G, hG_le_A := hG_le_A, hG_not_Ap := hG_not_Ap,
                                hA_sub := hL.hA_sub, hAct_inj := hL.hAct_inj,
                                hT_SL := hL.hT_SL, hZ_GL := hL.hZ_GL, hAp_GammaL := hL.hAp_GammaL,
                                hγ_mem := hL.hγ_mem, hγ_sq := hγ_sq, hγ_act := hL.hγ_act,
                                hdiag_mem := hL.hdiag_mem, hfrob_mem := hL.hfrob_mem,
                                hPSL_surj := hL.hPSL_surj, hPGammaL_surj := hL.hPGammaL_surj,
                                hdiag_act := hL.hdiag_act, hfrob_act := hL.hfrob_act,
                                hA_eq_join := hL.hA_eq_join,
                                hΓ_N := hN, hΓ_sym := hΓ_sym, hΓ_irr := hΓ_irr, hΓ_inv := hΓ_inv,
                                hΓ_extract := ⟨D.cMin, hD⟩ }⟩
                          · simp at hrun
                        · simp only [Prog.run_bind, hfac, ↓reduceIte, Prog.run_pure'] at hrun; cases hrun
                      · simp at hrun

/-- **Unconditional QRH-free soundness of `g3RecogP`**:
* `Sum.inl gens` ⇒ `genGroup gens = GalLab f ℓ` (from `frontEndP`);
* `Sum.inr m` ⇒ `G3Model.Valid ℓ m` (from `tryG3GraphP_sound`). -/
theorem g3RecogP_sound {O : GOracle} (hO : Level0Spec O)
    (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {out : List (Perm (Fin f.natDegree)) ⊕ G3Model f.natDegree}
    (hrun : (g3RecogP f a).run O = some out) :
    match out with
    | Sum.inl gens => genGroup gens = GalLab f ℓ
    | Sum.inr m => G3Model.Valid ℓ m := by
  simp only [g3RecogP, Prog.run_bind] at hrun
  rcases hfe : (frontEndP f a).run O with _ | gens
  · rw [hfe] at hrun; dsimp only at hrun
    have hcard_gt : f.natDegree ^ 8 < Nat.card (GalLab f ℓ) := by
      by_contra hle; push Not at hle
      obtain ⟨g, hfg⟩ := frontEndP_complete_of_card_le hO hg hle
      rw [hfe] at hfg; cases hfg
    obtain ⟨hspec, -⟩ := symOrbitalGraphsP_spec hO hg
    have hloop : ∀ (gs : List GraphData) (m : G3Model f.natDegree),
        (∀ Γ ∈ gs, Γ ∈ (symOrbitalGraphsP f a).run O) →
        (g3RecogP.loop f a gs).run O = some m → G3Model.Valid ℓ m := by
      intro gs; induction gs with
      | nil => intro m _ h; simp [g3RecogP.loop] at h
      | cons Γ rest ih =>
        intro m hgs h
        simp only [g3RecogP.loop, Prog.run_bind] at h
        rcases ht : (tryG3GraphP f a Γ).run O with _ | m'
        · rw [ht] at h; exact ih m (fun G hG => hgs G (List.mem_cons_of_mem _ hG)) h
        · rw [ht] at h; simp only [Prog.run_pure', Option.some.injEq] at h; subst h
          obtain ⟨hN, hsym, hirr, hinv, -⟩ := hspec Γ (hgs Γ List.mem_cons_self)
          refine tryG3GraphP_sound hO hLit hPrimLit hg hcard_gt hN
            (fun u v => hsym _ _) (fun u => hirr _) (fun g hgG u v => ?_) ht
          have hto := hinv g hgG u v
          simp only [GraphData.toGraph, hsym, or_self, ne_eq,
            finCongr_apply, Fin.cast_inj, Equiv.apply_eq_iff_eq] at hto
          by_cases huv : u = v
          · subst huv; simp [hirr]
          · rw [Bool.eq_iff_iff]; exact (and_iff_right huv).symm.trans
              (hto.trans (and_iff_right huv))
    simp only [Prog.run_bind, Prog.run_pure'] at hrun
    rcases Option.map_eq_some_iff.1 hrun with ⟨m, hm, rfl⟩
    exact hloop _ m (fun _ h => h) hm
  · rw [hfe] at hrun; simp only [Prog.run_pure', Option.some.injEq] at hrun
    subst hrun; exact frontEndP_sound hO hLit hg hfe

end RecogSoundMain

end GaloisGroups.E2E.Primitive
