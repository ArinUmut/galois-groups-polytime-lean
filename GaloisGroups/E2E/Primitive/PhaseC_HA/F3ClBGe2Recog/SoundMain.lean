import Mathlib
import GaloisGroups.E2E.Core.LandauProg
import GaloisGroups.E2E.Core.Primitivity
import GaloisGroups.E2E.Core.TransTest
import GaloisGroups.E2E.Primitive.ClassicalCert
import GaloisGroups.E2E.Primitive.ClassicalCertPart4
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Prog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldLinAlg
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldSound
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundAffine
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundTensor
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundSlice
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundPolar
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundBlocks
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundLift
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundHelpers
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundCert

/-!
# Soundness of `f3ClBGe2RecogP`

Assembles the full soundness theorem `f3ClBGe2RecogP_sound` from `SoundHelpers`, `SoundCert`,
and `SoundLift`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Polynomial LinearAlgebra.Projectivization
open IntermediateField Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

/-! ### Resolving an `if`-branch of `Prog.run` without unfolding the program

`Prog.run O (if c then P else pure none)` is stuck on the `if`. The two lemmas below extract the
branch taken from a hypothesis of this shape, so the caller need not spell out the (very large)
program. -/

private lemma run_dite_pos_of_pure_none {α : Type} {O : GOracle} {c : Prop} [Decidable c]
    {P : c → GProg (Option α)} {a : α}
    (h : Prog.run O (if h : c then P h else pure none) = some a) : c := by
  by_contra hc
  rw [dif_neg hc] at h
  simp only [Prog.run_pure'] at h
  simp at h

private lemma run_ite_pos_of_pure_none_right {α : Type} {O : GOracle} {c : Prop} [Decidable c]
    {P : GProg (Option α)} {a : α} (h : Prog.run O (if c then P else pure none) = some a) : c := by
  by_contra hc
  rw [if_neg hc] at h
  simp only [Prog.run_pure'] at h
  simp at h

private lemma not_of_run_ite_pure_none_left {α : Type} {O : GOracle} {c : Prop} [Decidable c]
    {P : GProg (Option α)} {a : α} (h : Prog.run O (if c then pure none else P) = some a) : ¬c := by
  intro hc
  rw [if_pos hc] at h
  simp only [Prog.run_pure'] at h
  simp at h

/-! ### Section 3: Main soundness theorem `f3ClBGe2RecogP_sound` -/

set_option maxHeartbeats 800000 in
theorem f3ClBGe2RecogP_sound {O : GOracle} (hO : Level0Spec O)
    (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f)
    {M : F3ClBGe2Model f.natDegree}
    (hrun : (f3ClBGe2RecogP f a).run O = some M) :
    M.Valid f a ℓ := by
  classical
  let G := GalLab f ℓ
  -- Unpack `f3ClBGe2RecogP` top-level checks
  unfold f3ClBGe2RecogP at hrun; dsimp only at hrun
  cases hfac : c2FactorPrimePower f.natDegree with
  | none => rw [hfac] at hrun; simp at hrun
  | some pe =>
    obtain ⟨p, e⟩ := pe
    rw [hfac] at hrun; dsimp only at hrun
    by_cases hpe : 2 ≤ p ∧ f.natDegree = p ^ e ∧ 0 < e
    swap
    · rw [dif_neg hpe] at hrun; simp at hrun
    rw [dif_pos hpe] at hrun
    have hp_prime : Nat.Prime p := (c2FactorPrimePower_sound hfac).1
    haveI : Fact p.Prime := ⟨hp_prime⟩
    have hp2 : 2 ≤ p := hpe.1
    have hn : f.natDegree = p ^ e := hpe.2.1
    have he_pos : 0 < e := hpe.2.2
    let src0 : Fin f.natDegree := ⟨0, by rw [hn]; exact Nat.pow_pos (by omega)⟩
    simp only [Prog.run_bind] at hrun
    cases hlBig : (Core.landauLabP f a (f.natDegree ^ 8)).run O with
    | some _ => rw [hlBig] at hrun; simp at hrun
    | none =>
      rw [hlBig] at hrun; dsimp only at hrun
      have hG_big : f.natDegree ^ 8 < Nat.card G := by
        by_contra hle; push Not at hle
        have hpos8 : 1 ≤ f.natDegree ^ 8 := Nat.pow_pos (by rw [hn]; exact Nat.pow_pos (by omega))
        obtain ⟨_, hsome, _⟩ := (Core.landauLab_spec hO (GoodInput.sepInput hg) hpos8).1 hle
        rw [hlBig] at hsome; cases hsome
      set graphs := (symOrbitalGraphsP f a).run O
      set orb2 := (tupleOrbBoundedP f a 2 (by decide)).run O
      set orb3 := (tupleOrbBoundedP f a 3 (by decide)).run O
      set orb4? := (if p == 2 then do let o4 ← tupleOrbBoundedP f a 4 (by decide); pure (some o4) else pure none).run O with horb4_def
      have horb4_eq : p = 2 → orb4? = some ((tupleOrbBoundedP f a 4 (by decide)).run O) := fun hp2' => by
        simp [orb4?, hp2']
      -- Resolve the `if (p == 2)` branch of the `orb4?` step: `Prog.run` is stuck on the `if`,
      -- and both branches continue with the same program, so the proof below is shared.
      by_cases hp2b : (p == 2) = true
      all_goals
        simp only [hp2b, Bool.false_eq_true, ↓reduceIte] at hrun
        simp only [Prog.run_bind, Prog.run_pure', run_stepsLinP] at hrun
        obtain ⟨Γ, hΓ_mem, hΓ_run⟩ := firstSomeM_eq_some hrun
        unfold c2TryGraph at hΓ_run
        have hΓN : Γ.N = f.natDegree := by
          by_contra h
          rw [dif_neg h] at hΓ_run
          simp only [Prog.run_pure'] at hΓ_run
          exact absurd hΓ_run (by simp)
        rw [dif_pos hΓN] at hΓ_run
        let castΓ : Fin Γ.N → Fin f.natDegree := Fin.cast hΓN
        let castΓ' : Fin f.natDegree → Fin Γ.N := Fin.cast hΓN.symm
        let src0G : Fin Γ.N := castΓ' src0
        let n0G := c2Nbrs Γ src0G
        let thresh := Nat.sqrt n0G.length
        let rSlicesG := c2RootSlicesAt Γ src0G
        have hrlen := not_of_run_ite_pure_none_left hΓ_run
        rw [if_neg hrlen] at hΓ_run
        try dsimp only at hΓ_run
        let aSpacesG := rSlicesG.map fun rs => c2CloseSliceBFS Γ src0G rs thresh
        let m := (aSpacesG.headD []).length
        cases hlogM : c2LogExact p _ with
        | none => rw [hlogM] at hΓ_run; simp at hΓ_run
        | some dA =>
          rw [hlogM] at hΓ_run; dsimp only at hΓ_run
          have hm_pow : m = p ^ dA := (c2LogExact_sound hlogM).2
          have hbCond := run_dite_pos_of_pure_none hΓ_run
          rw [dif_pos hbCond] at hΓ_run
          unfold c2StageAfterB at hΓ_run
          try dsimp only at hΓ_run
          let b := e / dA
          have hb : 2 ≤ b := hbCond.2.2
          have hdA_mul_b : dA * b = e := by
            have h1 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hbCond.2.1)
            rw [mul_comm]
            exact h1
          let rsArr : Array (List (List (Fin Γ.N))) := Array.ofFn fun x => c2RowSpacesAt Γ x
          cases hcc : c2BuildCartesianCoords Γ _ _ _ _ _ with
          | none => rw [hcc] at hΓ_run; simp at hΓ_run
          | some ccRes =>
            obtain ⟨basisSpacesG, coordArr⟩ := ccRes
            rw [hcc] at hΓ_run; dsimp only at hΓ_run
            have hcc_spec := c2BuildCartesianCoords_mem_aSpaces Γ rsArr src0G b m aSpacesG hcc
            cases hbas : c2BuildBasisFromPerms f.natDegree p e hp2 hn src0
                _ with
            | none => rw [hbas] at hΓ_run; simp at hΓ_run
            | some basRes =>
              obtain ⟨transGens, vecIdx, idxVec⟩ := basRes
              rw [hbas] at hΓ_run; dsimp only at hΓ_run
              obtain ⟨_, hvi, hiv, _, hsrc0_zero, _, htg_trans, hV_iff, hV_card⟩ :=
                c2BuildBasisFromPerms_sound hp2 hn src0 hbas
              have hbadAGL := not_of_run_ite_pure_none_left hΓ_run
              simp only [hbadAGL, Bool.false_eq_true, ↓reduceIte] at hΓ_run
              simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hbadAGL
              rcases hbadAGL with ⟨⟨hokΓInv, hokIrredG0⟩, hokAGL⟩
              have hokAGL' : c2CheckAGL f.natDegree p e vecIdx orb3 orb4? = true := by
                simpa only [horb4_def, hp2b, Bool.false_eq_true, ↓reduceIte, Prog.run_pure', Prog.run_bind]
                  using hokAGL
              have hAGL := c2CheckAGL_sound hO hg hn vecIdx idxVec hvi hiv rfl horb4_eq hokAGL'
              let basisSpaces := basisSpacesG.map (·.map castΓ)
              let a0 := basisSpaces.getD 0 []
              let r0 := (rSlicesG.find? fun rs =>
                (c2CloseSliceBFS Γ src0G rs thresh).length == m &&
                  rs.all fun u => a0.any (· == castΓ u)).getD (rSlicesG.getD 0 []) |>.map castΓ
              let n0 := n0G.map castΓ
              -- Properties of `a0`, `r0`, `n0`
              have h0_lt_bas : 0 < basisSpacesG.length := by rw [hcc_spec.1]; omega
              have ha0G_mem : basisSpacesG[0]'h0_lt_bas ∈ aSpacesG ∧ (basisSpacesG[0]'h0_lt_bas).length = m :=
                hcc_spec.2 _ (List.getElem_mem h0_lt_bas)
              obtain ⟨rs0, hrs0_mem, hrs0_eq⟩ := List.mem_map.1 ha0G_mem.1
              have ha0_eq : a0 = (basisSpacesG[0]'h0_lt_bas).map castΓ := by
                have hlen : 0 < basisSpaces.length := by
                  simp only [basisSpaces, List.length_map]; exact h0_lt_bas
                show basisSpaces.getD 0 [] = _
                rw [List.getD_eq_getElem basisSpaces [] (n := 0) hlen]
                simp only [basisSpaces, List.getElem_map]
              have ha0_nd : a0.Nodup := by
                rw [ha0_eq, ← hrs0_eq]
                have hnd_rs := (c2RootSlicesAt_nodup_not_mem Γ src0G hrs0_mem).1
                have hnz_rs := (c2RootSlicesAt_nodup_not_mem Γ src0G hrs0_mem).2
                exact (c2CloseSliceBFS_nodup_and_subset Γ src0G rs0 thresh hnd_rs hnz_rs).1.map
                  (Fin.cast_injective hΓN)
              have ha0_len : a0.length = m := by rw [ha0_eq, List.length_map, ha0G_mem.2]
              have hfind_r0 : ∃ rsF ∈ rSlicesG,
                  (rSlicesG.find? fun rs =>
                    (c2CloseSliceBFS Γ src0G rs thresh).length == m &&
                      rs.all fun u => a0.any (· == castΓ u)) = some rsF ∧
                  (∀ u ∈ rsF, castΓ u ∈ a0) := by
                have hex_pred : ∃ rs ∈ rSlicesG,
                    ((c2CloseSliceBFS Γ src0G rs thresh).length == m &&
                      rs.all fun u => a0.any (· == castΓ u)) = true := by
                  refine ⟨rs0, hrs0_mem, Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 (hrs0_eq.symm ▸ ha0G_mem.2),
                    List.all_eq_true.2 fun u hu => List.any_eq_true.2 ⟨castΓ u, ?_, beq_self_eq_true _⟩⟩⟩
                  rw [ha0_eq, ← hrs0_eq]
                  have hsub := (c2CloseSliceBFS_nodup_and_subset Γ src0G rs0 thresh
                    (c2RootSlicesAt_nodup_not_mem Γ src0G hrs0_mem).1
                    (c2RootSlicesAt_nodup_not_mem Γ src0G hrs0_mem).2).2
                  exact List.mem_map_of_mem (hsub u (List.mem_cons_of_mem src0G hu))
                cases hf : rSlicesG.find? _ with
                | none =>
                  obtain ⟨rs, hrs, hp⟩ := hex_pred
                  exact absurd hp (by simp [List.find?_eq_none.1 hf rs hrs])
                | some rsF =>
                  have hmem := List.mem_of_find?_eq_some hf
                  have hpred := List.find?_some hf
                  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hpred
                  refine ⟨rsF, hmem, rfl, fun u hu => ?_⟩
                  obtain ⟨z, hz, hzeq⟩ := hpred.2 u hu; exact hzeq ▸ hz
              obtain ⟨rsF, hrsF_mem, hrsF_eq, hrsF_sub⟩ := hfind_r0
              have hr0_eq : r0 = rsF.map castΓ := by simp [r0, hrsF_eq]
              have hr0_nd : r0.Nodup := by
                rw [hr0_eq]
                exact (c2RootSlicesAt_nodup_not_mem Γ src0G hrsF_mem).1.map (Fin.cast_injective hΓN)
              have hr0_sub : ∀ x ∈ r0, x ∈ a0 ∧ x ≠ src0 := fun x hx => by
                rw [hr0_eq] at hx; obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
                refine ⟨hrsF_sub u hu, fun heq => (c2RootSlicesAt_nodup_not_mem Γ src0G hrsF_mem).2 ?_⟩
                have : u = src0G := by
                  refine Fin.cast_injective hΓN ?_
                  show castΓ u = src0
                  exact heq
                exact this ▸ hu
              have hr0_in_n0 : ∀ x ∈ r0, x ∈ n0 := fun x hx => by
                rw [hr0_eq] at hx; obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
                exact List.mem_map_of_mem (c2RootSlicesAt_subset_nbrs Γ src0G hrsF_mem u hu)
              have hn0_nd : n0.Nodup := ((List.nodup_finRange Γ.N).filter _).map (Fin.cast_injective hΓN)
              have hn0_nz : src0 ∉ n0 := by
                intro h; obtain ⟨u, hu, hueq⟩ := List.mem_map.1 h
                have h1 := (List.mem_filter.1 hu).2
                have : u = src0G := by
                  refine Fin.cast_injective hΓN ?_
                  show castΓ u = src0
                  exact hueq
                simp [c2Adj, this] at h1
              -- Continue unpacking `f3ClBGe2RecogP`: `r0.head? = some s1`, `dQ`, `a₀`, `fqData`, `alignA`, `alignS`
              cases hs1 : r0.head? with
              | none => rw [hs1] at hΓ_run; simp at hΓ_run
              | some s1 =>
                rw [hs1] at hΓ_run; dsimp only at hΓ_run
                have hs1_r0 : s1 ∈ r0 := List.mem_of_head? hs1
                have hs1_n0 : s1 ∈ n0 := hr0_in_n0 s1 hs1_r0
                cases hlogQ : c2LogExact p _ with
                | none => rw [hlogQ] at hΓ_run; simp at hΓ_run
                | some dQ =>
                  rw [hlogQ] at hΓ_run; dsimp only at hΓ_run
                  have hdQCond := run_dite_pos_of_pure_none hΓ_run
                  rw [dif_pos hdQCond] at hΓ_run
                  unfold c2StageAfterA0 at hΓ_run
                  try dsimp only at hΓ_run
                  have hdQ1 : 1 ≤ dQ := hdQCond.1
                  let a₀ := dA / dQ
                  have hdQ_mul_a0 : dQ * a₀ = dA := by
                    have h1 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdQCond.2)
                    rw [mul_comm]
                    exact h1
                  have ha0Cond := run_ite_pos_of_pure_none_right hΓ_run
                  rw [if_pos ha0Cond] at hΓ_run
                  try dsimp only at hΓ_run
                  have ha0_14 : 14 ≤ a₀ := ha0Cond.1
                  have h6b : 6 * b ≤ a₀ := ha0Cond.2
                  cases hrecFQ : c2RecoverSliceFQ f.natDegree p e dQ hp2 hdQ1 vecIdx idxVec orb3 src0 s1 r0 a0 thresh with
                  | none => rw [hrecFQ] at hΓ_run; simp at hΓ_run
                  | some fqRes =>
                    obtain ⟨fqData, bPts0⟩ := fqRes
                    rw [hrecFQ] at hΓ_run
                    try dsimp only at hΓ_run
                    have hchkF : c2FQCheckField p dQ hdQ1 fqData = true := c2RecoverSliceFQ_checkField hrecFQ
                    obtain ⟨eF, he0, he1, heAdd, heMul, heSmul, hePow, heFrob, heInv⟩ := c2FQCheckField_sound p dQ hdQ1 fqData hchkF
                    cases halignA : c2AlignFQSpaceA f.natDegree p e dQ a₀ fqData vecIdx idxVec orb3 src0 r0 a0 bPts0 thresh with
                    | none => rw [halignA] at hΓ_run; simp at hΓ_run
                    | some alignARes =>
                      obtain ⟨basisGroups0, coordsA⟩ := alignARes
                      rw [halignA] at hΓ_run
                      try dsimp only at hΓ_run
                      cases halignS : c2AlignSlicesFQ f.natDegree p e dQ a₀ b vecIdx idxVec orb3 src0 r0 basisSpaces basisGroups0 thresh with
                      | none => rw [halignS] at hΓ_run; simp at hΓ_run
                      | some alignSRes =>
                        obtain ⟨flatBasis, rawTensor⟩ := alignSRes
                        rw [halignS] at hΓ_run
                        try dsimp only at hΓ_run
                        -- Extract the winning `f₀` and `gam` via `firstSomeM_eq_some`
                        have hwin : ∃ (f₀ : ℕ) (hk : dQ = (dQ / f₀) * f₀ ∧ e = dQ * a₀ * b ∧ b ≤ (dQ / f₀) * a₀ ∧ 1 ≤ f₀ ∧ 1 ≤ dQ / f₀),
                            (c2FQSubBasis p dQ f₀ fqData).length = f₀ ∧
                            ∃ gam ∈ c2TuplesCapped (c2FQCosetReps p dQ f₀ hp2 fqData) f.natDegree (b - 1),
                              let toTensor := c2ScaleTensor fqData rawTensor gam
                              c2CheckWInN1 (f₀ := f₀) fqData vecIdx idxVec orb3 toTensor = true ∧
                              ∃ saQ saBig polar orbQ partsQ fibArrQ orbBig partsBig fibArrBig hA hBig aBig c0A c1A aA c0B c1B,
                                c2ProjClasses fqData f₀ r0 coordsA = some (saQ, saBig) ∧
                                c2RecoverPolarForm fqData vecIdx idxVec r0 a0 saBig coordsA orb3 src0 = some polar ∧
                                !(polar.xType != .sl && (a₀ < 26 || a₀ < 12 * b)) = true ∧
                                c2CheckPolarInN1 (f₀ := f₀) fqData vecIdx idxVec orb3 toTensor polar = true ∧
                                c2BuildProjBlocksAux fqData f₀ vecIdx idxVec orb3 src0 n0 coordsA toTensor true saQ = some (orbQ, partsQ, fibArrQ) ∧
                                c2BuildProjBlocksAux fqData f₀ vecIdx idxVec orb3 src0 n0 coordsA toTensor false saBig = some (orbBig, partsBig, fibArrBig) ∧
                                c2CheckG0PrimOnProj src0 partsBig.length fibArrBig orb2 orb3 = true ∧
                                (lemmaBResolventsP f a 2 orbQ partsQ).run O = some (c0A, c1A, hA, aA) ∧
                                (lemmaBResolventsP f a 2 orbBig partsBig).run O = some (c0B, c1B, hBig, aBig) ∧
                                (c2CheckC3SubfieldP hA hBig (dQ / f₀)).run O = true ∧
                                (Core.landauLabP hBig aBig (hBig.natDegree ^ 8)).run O = none ∧
                                M = { p := p, e := e, hp := hp2, hn := hn,
                                      f₀ := f₀, k := dQ / f₀, dQ := dQ, hdQpos := hdQ1, a₀ := a₀, b := b,
                                      hdQ := hk.1, he := hk.2.1, hb := hb,
                                      hbka := hk.2.2.1, hf0 := hk.2.2.2.1, hk1 := hk.2.2.2.2,
                                      vecIdx := vecIdx, idxVec := idxVec,
                                      fqData := fqData, toTensor := toTensor,
                                      polar := polar,
                                      saQPoints := saQ, saBigPoints := saBig,
                                      hRes := hBig, aRes := aBig,
                                      transGens := transGens } := by
                          obtain ⟨f₀, _, hf₀_run⟩ := firstSomeM_eq_some hΓ_run
                          unfold c2StageTryF at hf₀_run
                          dsimp only at hf₀_run
                          split_ifs at hf₀_run with hk hsublen
                          all_goals try (simp only [Prog.run_pure'] at hf₀_run; exact absurd hf₀_run (fun h => nomatch h))
                          have hsub_eq : (c2FQSubBasis p dQ f₀ fqData).length = f₀ := by
                            have h : ¬((c2FQSubBasis p dQ f₀ fqData).length ≠ f₀) := by
                              simpa [bne_iff_ne] using hsublen
                            exact of_not_not h
                          obtain ⟨gam, hgam_mem, hgam_run⟩ := firstSomeM_eq_some hf₀_run
                          unfold c2StageTryGam at hgam_run
                          dsimp only at hgam_run
                          split_ifs at hgam_run with hWbad
                          all_goals first | (simp only [Prog.run_pure'] at hgam_run; exact absurd hgam_run (fun h => nomatch h)) | skip
                          have hWok : c2CheckWInN1 (f₀ := f₀) fqData vecIdx idxVec orb3 (c2ScaleTensor fqData rawTensor gam) = true := by
                            simpa using hWbad
                          cases hcls : c2ProjClasses fqData f₀ r0 coordsA with
                          | none => rw [hcls] at hgam_run; simp at hgam_run
                          | some clsRes =>
                            obtain ⟨saQ, saBig⟩ := clsRes; rw [hcls] at hgam_run; dsimp only at hgam_run
                            cases hpol : c2RecoverPolarForm fqData vecIdx idxVec r0 a0 saBig coordsA orb3 src0 with
                            | none => rw [hpol] at hgam_run; simp at hgam_run
                            | some polar =>
                              rw [hpol] at hgam_run; dsimp only at hgam_run
                              split_ifs at hgam_run with hPbad
                              all_goals first | (simp only [Prog.run_pure'] at hgam_run; exact absurd hgam_run (fun h => nomatch h)) | skip
                              simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hPbad
                              cases hblkQ : c2BuildProjBlocksAux fqData f₀ vecIdx idxVec orb3 src0 n0 coordsA (c2ScaleTensor fqData rawTensor gam) true saQ with
                              | none => rw [hblkQ] at hgam_run; simp at hgam_run
                              | some blkQRes =>
                                obtain ⟨orbQ, partsQ, fibArrQ⟩ := blkQRes
                                cases hblkB : c2BuildProjBlocksAux fqData f₀ vecIdx idxVec orb3 src0 n0 coordsA (c2ScaleTensor fqData rawTensor gam) false saBig with
                                | none => rw [hblkQ, hblkB] at hgam_run; simp at hgam_run
                                | some blkBRes =>
                                  obtain ⟨orbBig, partsBig, fibArrBig⟩ := blkBRes
                                  rw [hblkQ, hblkB] at hgam_run; dsimp only at hgam_run
                                  split_ifs at hgam_run with hPrimBad
                                  all_goals first | (simp only [Prog.run_pure'] at hgam_run; exact absurd hgam_run (fun h => nomatch h)) | skip
                                  have hPrimOk : c2CheckG0PrimOnProj src0 partsBig.length fibArrBig orb2 orb3 = true := by
                                    simpa using hPrimBad
                                  simp only [Prog.run_bind] at hgam_run
                                  cases hresA : (lemmaBResolventsP f a 2 orbQ partsQ).run O with
                                  | none => rw [hresA] at hgam_run; simp at hgam_run
                                  | some rARes =>
                                    obtain ⟨c0A, c1A, hA, aA⟩ := rARes
                                    cases hresB : (lemmaBResolventsP f a 2 orbBig partsBig).run O with
                                    | none => rw [hresA, hresB] at hgam_run; dsimp only at hgam_run; simp only [Prog.run_pure'] at hgam_run; exact absurd hgam_run (fun h => by cases h)
                                    | some rBRes =>
                                      obtain ⟨c0B, c1B, hBig, aBig⟩ := rBRes
                                      rw [hresA, hresB] at hgam_run; dsimp only at hgam_run
                                      simp only [Prog.run_bind] at hgam_run
                                      split_ifs at hgam_run with hFinal
                                      all_goals try (simp at hgam_run)
                                      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hFinal
                                      exact ⟨f₀, hk, hsub_eq, gam, hgam_mem, hWok,
                                        saQ, saBig, polar, orbQ, partsQ, fibArrQ, orbBig, partsBig, fibArrBig,
                                        hA, hBig, aBig, c0A, c1A, aA, c0B, c1B,
                                        hcls, hpol, by simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hPbad.1, hPbad.2, hblkQ, hblkB,
                                        hPrimOk, hresA, hresB, hFinal.1, hFinal.2, hgam_run.symm⟩
                        obtain ⟨f₀, hk, hsub_eq, gam, hgam_mem, hWok, saQ, saBig, polar, orbQ, partsQ, fibArrQ,
                          orbBig, partsBig, fibArrBig, hA, hBig, aBig, c0A, c1A, aA, c0B, c1B,
                          hcls, hpol, hpol_dim, hpol_chk, hblkQ, hblkB, hPrimOk, hresA, hresB,
                          hokC3, hlHBig, hMeq⟩ := hwin
                        subst hMeq
                        set k := dQ / f₀
                        set toTensor := c2ScaleTensor fqData rawTensor gam
                        have hdQ_eq : dQ = k * f₀ := hk.1
                        have he_eq : e = dQ * a₀ * b := hk.2.1
                        have hbka : b ≤ k * a₀ := hk.2.2.1
                        have hf0 : 1 ≤ f₀ := hk.2.2.2.1
                        have hk1 : 1 ≤ k := hk.2.2.2.2
                        have hfdQ : f₀ ≤ dQ := by rw [hdQ_eq]; exact Nat.le_mul_of_pos_left f₀ (by omega)
                        -- Subfield `alg : Algebra (GaloisField p f₀) (GaloisField p dQ)`
                        obtain ⟨alg, halg_frob, hSub⟩ :=
                          c2FQSubBasis_sound hf0 fqData eF he0 he1 heAdd heMul heSmul heFrob hsub_eq
                        letI := alg
                        let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
                        let A := Fin a₀ → K_Q; let B := Fin b → K_q
                        haveI : Fintype K_q := Fintype.ofFinite K_q; haveI : Fintype K_Q := Fintype.ofFinite K_Q
                        haveI : Nontrivial A := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
                        haveI : Nontrivial B := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
                        -- Tensor `AddEquiv` `ι`
                        obtain ⟨ι, hι_sum, hι_mat_x, hι_mat⟩ := c2AlignSlicesFQ_scaleTensor_sound hp2 he_eq fqData eF
                          he0 he1 heAdd heMul alg hvi hiv halignS hgam_mem
                        have ha0_len_Q : a0.length = (p ^ dQ) ^ a₀ := by
                          rw [ha0_len, hm_pow, ← hdQ_mul_a0, pow_mul]
                        obtain ⟨ha0_coords, ha0_full⟩ := c2Slice_a0_full hp2 he_eq hb fqData eF
                          he0 he1 heAdd heMul alg hvi hiv rfl ha0_nd ha0_len_Q halignA halignS hgam_mem
                        -- `W = π_GL(G)` factors semilinearly on `A ⊗_{K_q} B`
                        have hW_sem := c2CheckWInN1_sound hO hg (by omega) hb fqData eF he0 he1 heAdd heMul heInv
                          alg hSub hvi hiv hAGL rfl ι hι_mat hWok
                        -- `n0` is `W`-invariant (from `okΓInv` + `symOrbitalGraphsP_spec`)
                        have hΓ_spec := (symOrbitalGraphsP_spec hO hg).1 Γ hΓ_mem
                        obtain ⟨hΓ_N', hΓ_symm, hΓ_irrefl, hΓ_Ginv, hΓ_orb⟩ := hΓ_spec
                        have hΓ_Ginv' : ∀ (g : G) (i j : Fin f.natDegree),
                            Γ.toGraph.Adj (castΓ' (g.1 i)) (castΓ' (g.1 j)) ↔
                              Γ.toGraph.Adj (castΓ' i) (castΓ' j) := fun g i j => hΓ_Ginv g.1 g.2 i j
                        have hokΓInv' : ∀ t ∈ transGens, ∀ x y : Fin f.natDegree,
                            Γ.adj (castΓ' x) (castΓ' y) = Γ.adj (castΓ' (t x)) (castΓ' (t y)) := by
                          intro t ht x y
                          have h1 := List.all_eq_true.1 hokΓInv Γ hΓ_mem
                          rw [dite_eq_left hΓN] at h1
                          exact beq_iff_eq.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h1 t ht) x (List.mem_finRange x)) y (List.mem_finRange y))
                        have hV_pres_Γ : ∀ v : Fin e → ZMod p, ∀ x y : Fin f.natDegree,
                            Γ.adj (castΓ' (idxVec (vecIdx x + v))) (castΓ' (idxVec (vecIdx y + v))) =
                              Γ.adj (castΓ' x) (castΓ' y) := by
                          intro v
                          let π : Perm (Fin f.natDegree) :=
                            { toFun := fun x => idxVec (vecIdx x + v)
                              invFun := fun x => idxVec (vecIdx x - v)
                              left_inv := fun x => by simp [hiv, hvi]
                              right_inv := fun x => by simp [hiv, hvi] }
                          have hπ_in : π ∈ Subgroup.closure (transGens.toFinset : Set (Perm (Fin f.natDegree))) :=
                            (hV_iff π).2 ⟨v, fun x => hiv _⟩
                          have hpres : ∀ g ∈ Subgroup.closure (transGens.toFinset : Set (Perm (Fin f.natDegree))),
                              ∀ x y : Fin f.natDegree, Γ.adj (castΓ' (g x)) (castΓ' (g y)) = Γ.adj (castΓ' x) (castΓ' y) := by
                            intro g hg'; induction hg' using Subgroup.closure_induction with
                            | mem t ht => intro x y; exact (hokΓInv' t (List.mem_toFinset.1 ht) x y).symm
                            | one => intro _ _; rfl
                            | mul a b _ _ iha ihb => intro x y; exact (iha (b x) (b y)).trans (ihb x y)
                            | inv a _ iha =>
                              intro x y
                              have h1 := iha (a⁻¹ x) (a⁻¹ y); simpa using h1.symm
                          exact hpres π hπ_in
                        have hn0_inv : ∀ g : G, ∀ d : Fin f.natDegree,
                            d ∈ n0 ↔ idxVec (c2LinPartHom hvi hiv hAGL g (vecIdx d)) ∈ n0 := by
                          intro g d
                          have hmem_iff : ∀ z : Fin f.natDegree, z ∈ n0 ↔ Γ.toGraph.Adj (castΓ' src0) (castΓ' z) := by
                            intro z; simp only [n0, n0G, c2Nbrs, List.mem_map, List.mem_filter, List.mem_finRange, true_and, c2Adj,
                              Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne]
                            constructor
                            · rintro ⟨u, hu, rfl⟩; exact hu
                            · intro hu; exact ⟨castΓ' z, hu, Fin.ext rfl⟩
                          rw [hmem_iff d, hmem_iff _]
                          rw [← hΓ_Ginv' g src0 d]
                          have hshift : ∀ z, idxVec (vecIdx (g.1 z) + (-vecIdx (g.1 src0))) =
                              idxVec (vecIdx (g.1 z) - vecIdx (g.1 src0)) := fun z => by
                            simp only [sub_eq_add_neg]
                          have h0_s : idxVec (vecIdx (g.1 src0) + (-vecIdx (g.1 src0))) = src0 := by
                            rw [add_neg_cancel, ← hsrc0_zero, hvi]
                          have hd_s : idxVec (vecIdx (g.1 d) + (-vecIdx (g.1 src0))) =
                              idxVec (c2LinPartHom hvi hiv hAGL g (vecIdx d)) := by
                            have h1 := c2LinPartHom_diff hvi hiv hAGL g src0 d
                            rw [hsrc0_zero, sub_zero] at h1; rw [hshift, h1]
                          have hne_iff : (castΓ' (g.1 src0) ≠ castΓ' (g.1 d)) ↔
                              (castΓ' src0 ≠ castΓ' (idxVec (c2LinPartHom hvi hiv hAGL g (vecIdx d)))) := by
                            constructor
                            · intro hne heq
                              apply hne
                              have h1 : src0 = idxVec (c2LinPartHom hvi hiv hAGL g (vecIdx d)) :=
                                (Fin.cast_injective hΓN.symm heq)
                              have h2 := congrArg vecIdx h1; rw [hsrc0_zero, hiv] at h2
                              have h3 := c2LinPartHom_diff hvi hiv hAGL g src0 d
                              rw [hsrc0_zero, sub_zero] at h3
                              have h4 : vecIdx (g.1 d) - vecIdx (g.1 src0) = 0 := h3.symm.trans h2.symm
                              have h5 : g.1 d = g.1 src0 := by
                                have h6 := sub_eq_zero.1 h4
                                rw [← hvi (g.1 d), ← hvi (g.1 src0), h6]
                              rw [h5]
                            · intro hne heq
                              apply hne
                              have h1 : g.1 src0 = g.1 d := (Fin.cast_injective hΓN.symm heq)
                              have h2 := c2LinPartHom_diff hvi hiv hAGL g src0 d
                              rw [hsrc0_zero, sub_zero, h1, sub_self] at h2
                              rw [h2, show idxVec 0 = src0 from by rw [← hsrc0_zero]; exact hvi src0]
                          change (_ ≠ _ ∧ _) ↔ (_ ≠ _ ∧ _)
                          refine and_congr hne_iff ?_
                          have ha1 := hV_pres_Γ (-vecIdx (g.1 src0)) (g.1 src0) (g.1 d)
                          have ha2 := hV_pres_Γ (-vecIdx (g.1 src0)) (g.1 d) (g.1 src0)
                          rw [h0_s, hd_s] at ha1 ha2
                          exact or_congr (by rw [← ha1]) (by rw [← ha2])
                        -- Every `d ∈ n0` is a pure tensor `u ⊗ₜ w` (since `s1 ∈ r0 ⊆ n0` is a pure tensor and `Γ` is a single `G`-orbital)!
                        have hn0_pure : ∀ d ∈ n0, ∃ (u : A) (w : B), u ≠ 0 ∧ w ≠ 0 ∧ ι (vecIdx d) = u ⊗ₜ[K_q] w := by
                          have hs1_pure : ∃ u1 : A, u1 ≠ 0 ∧ ι (vecIdx s1) = u1 ⊗ₜ[K_q] Pi.single ⟨0, by omega⟩ 1 := by
                            let u1 : A := fun i => eF (coordsA s1 i)
                            have hu1_eq : ι (vecIdx s1) = u1 ⊗ₜ[K_q] Pi.single ⟨0, by omega⟩ 1 := by
                              apply (c2MatTensorEquiv a₀ b).symm.injective; ext i m
                              rw [hι_mat_x s1 i m, c2MatTensorEquiv_symm_tmul]
                              by_cases hm : m.1 = 0
                              · have hb0 : 0 < b := by omega
                                have hmeq : m = ⟨0, hb0⟩ := Fin.ext hm; subst hmeq
                                simpa [u1] using (ha0_coords s1 (hr0_sub s1 hs1_r0).1 i).symm
                              · have hmz : (Pi.single ⟨0, by omega⟩ (1 : K_q) : B) m = 0 :=
                                  Pi.single_eq_of_ne (fun h => hm (congrArg Fin.val h)) _
                                simp [hmz, (ha0_full s1).1 (hr0_sub s1 hs1_r0).1 m hm i]
                            have hu1_nz : u1 ≠ 0 := fun h0 => (hr0_sub s1 hs1_r0).2 (by
                              rw [h0, TensorProduct.zero_tmul] at hu1_eq
                              have hv0 : vecIdx s1 = 0 := ι.injective (hu1_eq.trans (map_zero ι).symm)
                              rw [← hvi s1, hv0, ← hsrc0_zero, hvi])
                            exact ⟨u1, hu1_nz, hu1_eq⟩
                          obtain ⟨u1, hu1_nz, hs1_t⟩ := hs1_pure
                          obtain ⟨x₀, hx₀_iff⟩ := hΓ_orb
                          have hs1_adj : Γ.toGraph.Adj (castΓ' src0) (castΓ' s1) := by
                            obtain ⟨u, hu, hueq⟩ := List.mem_map.1 hs1_n0
                            have h1 := (List.mem_filter.1 hu).2
                            simp only [c2Adj, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at h1
                            have : u = castΓ' s1 := by
                              refine Fin.cast_injective hΓN ?_
                              show castΓ u = s1
                              exact hueq
                            rw [← this]; exact h1
                          have hs1_orb := (hx₀_iff src0 s1).1 hs1_adj
                          intro d hd
                          have hd_adj : Γ.toGraph.Adj (castΓ' src0) (castΓ' d) := by
                            obtain ⟨u, hu, hueq⟩ := List.mem_map.1 hd
                            have h1 := (List.mem_filter.1 hu).2
                            simp only [c2Adj, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at h1
                            have : u = castΓ' d := by
                              refine Fin.cast_injective hΓN ?_
                              show castΓ u = d
                              exact hueq
                            rw [← this]; exact h1
                          have hd_orb := (hx₀_iff src0 d).1 hd_adj
                          -- Combine `hs1_orb` and `hd_orb`: there exists `g ∈ G` sending `vecIdx s1 ↦ ± vecIdx d` via `c2LinPartHom`
                          have hex_pm : ∃ (g : G) (sgn : ZMod p), sgn ∈ ({1, -1} : Set (ZMod p)) ∧
                              vecIdx d = sgn • c2LinPartHom hvi hiv hAGL g (vecIdx s1) := by
                            rcases hs1_orb with ⟨π1, hπ1, h10, h11⟩ | ⟨π1, hπ1, h10, h11⟩ <;>
                            rcases hd_orb with ⟨π2, hπ2, h20, h21⟩ | ⟨π2, hπ2, h20, h21⟩
                            · refine ⟨⟨π2 * π1⁻¹, G.mul_mem hπ2 (G.inv_mem hπ1)⟩, 1, Or.inl rfl, ?_⟩
                              have h1 := c2LinPartHom_diff hvi hiv hAGL ⟨π2 * π1⁻¹, G.mul_mem hπ2 (G.inv_mem hπ1)⟩ src0 s1
                              rw [hsrc0_zero, sub_zero] at h1
                              have hs : (π2 * π1⁻¹) src0 = src0 := by simp [← h10, h20]
                              have ht : (π2 * π1⁻¹) s1 = d := by simp [← h11, h21]
                              rw [hs, ht, hsrc0_zero, sub_zero] at h1; simpa using h1.symm
                            · refine ⟨⟨π2 * π1⁻¹, G.mul_mem hπ2 (G.inv_mem hπ1)⟩, -1, Or.inr rfl, ?_⟩
                              have h1 := c2LinPartHom_diff hvi hiv hAGL ⟨π2 * π1⁻¹, G.mul_mem hπ2 (G.inv_mem hπ1)⟩ src0 s1
                              rw [hsrc0_zero, sub_zero] at h1
                              have hs : (π2 * π1⁻¹) src0 = d := by simp [← h10, h20]
                              have ht : (π2 * π1⁻¹) s1 = src0 := by simp [← h11, h21]
                              rw [hs, ht, hsrc0_zero, zero_sub] at h1; rw [h1, neg_one_smul, neg_neg]
                            · refine ⟨⟨π2 * π1⁻¹, G.mul_mem hπ2 (G.inv_mem hπ1)⟩, -1, Or.inr rfl, ?_⟩
                              have h1 := c2LinPartHom_diff hvi hiv hAGL ⟨π2 * π1⁻¹, G.mul_mem hπ2 (G.inv_mem hπ1)⟩ src0 s1
                              rw [hsrc0_zero, sub_zero] at h1
                              have hs : (π2 * π1⁻¹) src0 = d := by simp [← h11, h21]
                              have ht : (π2 * π1⁻¹) s1 = src0 := by simp [← h10, h20]
                              rw [hs, ht, hsrc0_zero, zero_sub] at h1; rw [h1, neg_one_smul, neg_neg]
                            · refine ⟨⟨π2 * π1⁻¹, G.mul_mem hπ2 (G.inv_mem hπ1)⟩, 1, Or.inl rfl, ?_⟩
                              have h1 := c2LinPartHom_diff hvi hiv hAGL ⟨π2 * π1⁻¹, G.mul_mem hπ2 (G.inv_mem hπ1)⟩ src0 s1
                              rw [hsrc0_zero, sub_zero] at h1
                              have hs : (π2 * π1⁻¹) src0 = src0 := by simp [← h11, h21]
                              have ht : (π2 * π1⁻¹) s1 = d := by simp [← h10, h20]
                              rw [hs, ht, hsrc0_zero, sub_zero] at h1; simpa using h1.symm
                          obtain ⟨g, sgn, hsgn, hvd⟩ := hex_pm
                          obtain ⟨_, σ, σB, gA, gB, _, haA, _, haB, _, htm⟩ := hW_sem g
                          have hgA0 : gA 0 = 0 := by
                            have h := haA 0 0; rw [add_zero] at h
                            exact add_left_cancel (by rw [add_zero]; exact h.symm)
                          have hgB0 : gB 0 = 0 := by
                            have h := haB 0 0; rw [add_zero] at h
                            exact add_left_cancel (by rw [add_zero]; exact h.symm)
                          have hgA_nz : gA u1 ≠ 0 := fun h0 => hu1_nz (gA.injective (h0.trans hgA0.symm))
                          have he0B_nz : (Pi.single ⟨0, by omega⟩ 1 : B) ≠ 0 := by
                            intro h0
                            have h1 : (1 : K_q) = 0 := by simpa using congrFun h0 ⟨0, by omega⟩
                            exact one_ne_zero h1
                          have hgB_nz : gB (Pi.single ⟨0, by omega⟩ 1) ≠ 0 := fun h0 => he0B_nz (gB.injective (h0.trans hgB0.symm))
                          have hL1 : ι (c2LinPartHom hvi hiv hAGL g (vecIdx s1)) = gA u1 ⊗ₜ[K_q] gB (Pi.single ⟨0, by omega⟩ 1) := by
                            have h1 := htm u1 (Pi.single ⟨0, by omega⟩ 1)
                            rw [← hs1_t] at h1; simpa [Equiv.permCongr_apply] using h1
                          rcases hsgn with rfl | rfl
                          · exact ⟨gA u1, gB (Pi.single ⟨0, by omega⟩ 1), hgA_nz, hgB_nz, by rw [hvd, one_smul, hL1]⟩
                          · exact ⟨-gA u1, gB (Pi.single ⟨0, by omega⟩ 1), neg_ne_zero.2 hgA_nz, hgB_nz, by
                              rw [hvd, neg_one_smul, map_neg, hL1, TensorProduct.neg_tmul]⟩
                        -- Polar form soundness across all 4 types
                        have hproj_cls : ∀ v ∈ r0, ∃ i : Fin a₀, eF (coordsA v i) ≠ 0 := fun v hv => by
                          by_contra hall; push Not at hall
                          have hv_a0 := (hr0_sub v hv).1
                          have hzero : ∀ (m : Fin b) (i : Fin a₀), eF (toTensor v i m) = 0 := fun m i => by
                            by_cases hm : m.1 = 0
                            · have hb0 : 0 < b := by omega
                              have hmeq : m = ⟨0, hb0⟩ := Fin.ext hm; subst hmeq
                              rw [← ha0_coords v hv_a0 i]; exact hall i
                            · exact (ha0_full v).1 hv_a0 m hm i
                          have hι0 : ι (vecIdx v) = 0 := (c2MatTensorEquiv a₀ b).symm.injective (by
                            ext i m; rw [hι_mat_x v i m, hzero m i, map_zero]; rfl)
                          have hv0 : vecIdx v = 0 := ι.injective (hι0.trans (map_zero ι).symm)
                          exact (hr0_sub v hv).2 (by rw [← hvi v, hv0, ← hsrc0_zero, hvi])
                        obtain ⟨hsaBig_ne_sub, hsaBig_uniq, hsaBig_same, hsaBig_diff⟩ :=
                          c2ProjClasses_sound fqData eF he0 heAdd heMul heInv hproj_cls hcls
                        have hpol_res := c2RecoverPolar_and_check_sound hO hg hdQ1 (by omega) hb fqData eF
                          he0 he1 heAdd heMul heSmul heFrob heInv alg hSub hvi hiv hAGL rfl hsrc0_zero
                          ha0_nd hr0_nd hr0_sub (fun C hC => (hsaBig_ne_sub C hC).2) ι hι_mat
                          ha0_coords ha0_full (fun g => (hW_sem g).2) hpol hpol_chk
                        -- Block system soundness (`saQ` and `saBig`) + `lemmaBResolventsP_sound` + `c2CheckC3SubfieldP_sound`
                        have hblkQ_res := c2BuildProjBlocksAux_sound hO hg fqData hvi hiv hsrc0_zero hAGL rfl
                          hn0_nd hn0_nz hn0_inv hblkQ
                        have hblkB_res := c2BuildProjBlocksAux_sound hO hg fqData hvi hiv hsrc0_zero hAGL rfl
                          hn0_nd hn0_nz hn0_inv hblkB
                        obtain ⟨_, _, hmonBig, hsepBig, hdegBig, _, _⟩ := lemmaBResolventsP_sound hO hg hblkB_res.2.1 hresB
                        have hdegBig_eq : hBig.natDegree = saBig.length := hdegBig.trans hblkB_res.1
                        obtain ⟨hirrBig, hprimBig⟩ := c2CheckC3SubfieldP_sound hO hmonBig hokC3
                        -- Build `φ : Fin f.natDegree ≃ (Fin e → ZMod p)` and `G₀'`
                        let φ : Fin f.natDegree ≃ (Fin e → ZMod p) :=
                          { toFun := vecIdx, invFun := idxVec, left_inv := hvi, right_inv := hiv }
                        let G₀ := MulAction.stabilizer G src0
                        set G₀' : Subgroup (Perm (TensorProduct K_q A B)) :=
                          ((G₀.map G.subtype).map (permCongrHom φ).toMonoidHom).map (permCongrHom ι.toEquiv).toMonoidHom with hG₀'
                        -- Show `G₀'` equals the image of `G₀` under `g ↦ ι.toEquiv.permCongr (c2LinPartHom g.1)`
                        have hG₀'_elem : ∀ g : G₀,
                            ι.toEquiv.permCongr (φ.permCongr g.1.1) = ι.toEquiv.permCongr (c2LinPartHom hvi hiv hAGL g.1) := fun g => by
                          refine congrArg (fun σ : Perm (Fin e → ZMod p) => ι.toEquiv.permCongr σ) ?_
                          apply Equiv.ext
                          intro v
                          have hg2 : (⇑g.1.1 : Fin f.natDegree → Fin f.natDegree) src0 = src0 := g.2
                          have h1 := c2LinPartHom_diff (n := f.natDegree) (p := p) (e := e) hvi hiv hAGL g.1 src0 (idxVec v)
                          rw [hsrc0_zero, hg2, hsrc0_zero, sub_zero, hiv, sub_zero] at h1
                          exact h1.symm
                        have hG₀'_iff : ∀ L : Perm (TensorProduct K_q A B), L ∈ G₀' ↔
                            ∃ g : G₀, ι.toEquiv.permCongr (c2LinPartHom hvi hiv hAGL g.1) = L := fun L => by
                          simp only [hG₀', Subgroup.mem_map, MonoidHom.coe_comp, Function.comp_apply,
                            Subgroup.coe_subtype]
                          constructor
                          · rintro ⟨_, ⟨_, ⟨g, hg0, rfl⟩, rfl⟩, rfl⟩
                            exact ⟨⟨g, hg0⟩, (hG₀'_elem ⟨g, hg0⟩).symm⟩
                          · rintro ⟨g, rfl⟩
                            exact ⟨φ.permCongr g.1.1, ⟨g.1.1, ⟨g.1, g.2, rfl⟩, rfl⟩, hG₀'_elem g⟩
                        have hG₀'_le_Gam : G₀' ≤ GammaL K_q (TensorProduct K_q A B) := by
                          intro L hL; obtain ⟨g, rfl⟩ := (hG₀'_iff L).1 hL; exact (hW_sem g.1).1
                        have hG₀'_add : ∀ L ∈ G₀', ∀ t₁ t₂, (L : Perm _) (t₁ + t₂) = L t₁ + L t₂ := fun L hL =>
                          (hG₀'_le_Gam hL).choose_spec.1
                        have hG₀'_split : ∀ L ∈ G₀',
                            ∃ (σ : K_Q ≃+* K_Q) (σB : K_q ≃+* K_q) (gA : Perm A) (gB : Perm B),
                              (∀ c, algebraMap K_q K_Q (σB c) = σ (algebraMap K_q K_Q c)) ∧
                              (∀ u₁ u₂, gA (u₁ + u₂) = gA u₁ + gA u₂) ∧ (∀ (c : K_Q) u, gA (c • u) = σ c • gA u) ∧
                              (∀ w₁ w₂, gB (w₁ + w₂) = gB w₁ + gB w₂) ∧ (∀ (c : K_q) w, gB (c • w) = σB c • gB w) ∧
                              ∀ u w, (L : Perm _) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w := fun L hL => by
                          obtain ⟨g, rfl⟩ := (hG₀'_iff L).1 hL; exact (hW_sem g.1).2
                        -- `Nat.card G₀' = Nat.card G₀ > Q^{7 a₀ b}`
                        have hG_trans : MulAction.IsPretransitive G (Fin f.natDegree) :=
                          ((isPrimitiveGal_iff ℓ).1 hprim).toIsPretransitive
                        have hG_card : Nat.card G = f.natDegree * Nat.card G₀ := by
                          have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G src0
                          have huniv : MulAction.orbit G src0 = Set.univ := Set.eq_univ_iff_forall.2 fun y =>
                            let ⟨g, hg'⟩ := MulAction.exists_smul_eq G src0 y; ⟨g, hg'⟩
                          rw [huniv] at horb
                          simpa [G₀] using horb.symm
                        have hG₀'_card : Nat.card G₀' = Nat.card G₀ := by
                          have h1 : Function.Bijective (fun g : G₀ => (⟨ι.toEquiv.permCongr (φ.permCongr g.1.1),
                              (hG₀'_iff _).2 ⟨g, (hG₀'_elem g).symm⟩⟩ : G₀')) := by
                            refine ⟨fun g₁ g₂ h => ?_, fun ⟨L, hL⟩ => ?_⟩
                            · have heq := congrArg Subtype.val h
                              exact Subtype.ext (Subtype.ext (φ.permCongr.injective (ι.toEquiv.permCongr.injective heq)))
                            · obtain ⟨g, rfl⟩ := (hG₀'_iff L).1 hL
                              exact ⟨g, Subtype.ext (hG₀'_elem g)⟩
                          exact (Nat.card_congr (Equiv.ofBijective _ h1)).symm
                        have hnQ : f.natDegree = (p ^ dQ) ^ (a₀ * b) := by
                          rw [hn, he_eq, pow_mul]; ring_nf
                        have hG₀'_big : (p ^ dQ) ^ (7 * a₀ * b) < Nat.card G₀' := by
                          rw [hG₀'_card]
                          have hmul : f.natDegree * (p ^ dQ) ^ (7 * a₀ * b) < f.natDegree * Nat.card G₀ := by
                            rw [← hG_card]
                            have hpow : (p ^ dQ) ^ (7 * a₀ * b) = ((p ^ dQ) ^ (a₀ * b)) ^ 7 := by
                              rw [show 7 * a₀ * b = (a₀ * b) * 7 from by ring, pow_mul]
                            have : f.natDegree * (p ^ dQ) ^ (7 * a₀ * b) = f.natDegree ^ 8 := by
                              rw [hnQ, hpow, ← pow_succ']
                            rw [this]; exact hG_big
                          exact Nat.lt_of_mul_lt_mul_left hmul
                        -- Build projective homomorphisms `ρA : G₀' →* Perm (ℙ K_Q A)` and `ρB : G₀' →* Perm (ℙ K_q B)`
                        have hρAB_ex : ∀ g : G₀', ∃ (pA : Perm (ℙ K_Q A)) (pB : Perm (ℙ K_q B)),
                            ∀ gA gB (hgA : gA ∈ GammaL K_Q A) (hgB : gB ∈ GammaL K_q B),
                              (∀ u w, (g.1 : Perm _) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w) →
                              pA = projHom K_Q A ⟨gA, hgA⟩ ∧ pB = projHom K_q B ⟨gB, hgB⟩ := by
                          intro g
                          obtain ⟨σ, σB, gA0, gB0, _, haA, hsA, haB, hsB, htm0⟩ := hG₀'_split g.1 g.2
                          refine ⟨projHom K_Q A ⟨gA0, ⟨σ, haA, hsA⟩⟩, projHom K_q B ⟨gB0, ⟨σB, haB, hsB⟩⟩,
                            fun gA gB hgA hgB htm => ?_⟩
                          obtain ⟨c, hcA, hcB⟩ := c2_tensor_factor_unique (K_q := K_q) (K_Q := K_Q) (a₀ := a₀) (b := b) (by omega) (by omega) haA haB
                            (fun u w => (htm0 u w).symm.trans (htm u w))
                          constructor <;> (ext P; induction P using Projectivization.ind with | h v hv => ?_)
                          · change Projectivization.mk K_Q (gA0 v) _ = Projectivization.mk K_Q (gA v) _
                            symm
                            exact (Projectivization.mk_eq_mk_iff K_Q _ _ _ _).2
                              ⟨Units.mk0 (algebraMap K_q K_Q c) ((map_ne_zero _).2 hcA), by
                                have := hcB.1 v; simpa [Algebra.smul_def] using this.symm⟩
                          · change Projectivization.mk K_q (gB0 v) _ = Projectivization.mk K_q (gB v) _
                            exact (Projectivization.mk_eq_mk_iff K_q _ _ _ _).2
                              ⟨Units.mk0 c hcA, by
                                rw [Units.smul_def, Units.val_mk0]
                                have h := hcB.2 v
                                rw [h, smul_smul, mul_inv_cancel₀ hcA, one_smul]⟩
                        have hρAB_ex' : ∀ g : G₀', ∃ (pA : Perm (ℙ K_Q A)) (pB : Perm (ℙ K_q B)),
                            ∀ gA gB (hgA : gA ∈ GammaL K_Q A) (hgB : gB ∈ GammaL K_q B),
                              (∀ u w, (g.1 : Perm _) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w) →
                              pA = projHom K_Q A ⟨gA, hgA⟩ ∧ pB = projHom K_q B ⟨gB, hgB⟩ := hρAB_ex
                        let ρA_f : G₀' → Perm (ℙ K_Q A) := fun g => Classical.choose (hρAB_ex' g)
                        let ρB_f : G₀' → Perm (ℙ K_q B) := fun g => Classical.choose (Classical.choose_spec (hρAB_ex' g))
                        have hcompat : ∀ (g : G₀') gA gB (hgA : gA ∈ GammaL K_Q A) (hgB : gB ∈ GammaL K_q B),
                            (∀ u w, (g.1 : Perm _) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w) →
                            ρA_f g = projHom K_Q A ⟨gA, hgA⟩ ∧ ρB_f g = projHom K_q B ⟨gB, hgB⟩ :=
                          fun g => Classical.choose_spec (Classical.choose_spec (hρAB_ex' g))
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
                        have hH0_le_PGL : ρA.range ≤ PGammaL K_Q A := by
                          rintro _ ⟨g, rfl⟩
                          obtain ⟨σ, σB, gA, gB, _, haA, hsA, haB, hsB, htm⟩ := hG₀'_split g.1 g.2
                          change ρA_f g ∈ PGammaL K_Q A
                          rw [(hcompat g gA gB ⟨σ, haA, hsA⟩ ⟨σB, haB, hsB⟩ htm).1, PGammaL_eq_range]
                          exact ⟨⟨gA, ⟨σ, haA, hsA⟩⟩, rfl⟩
                        -- Helper: connect `Fin partsBig.length` to projective points via `saBig` and `fibArrBig`
                        let vecA : Fin f.natDegree → A := fun x i => eF (coordsA x i)
                        have hsaBig_head_nz : ∀ i : Fin saBig.length, vecA ((saBig[i.1]'i.2).headD src0) ≠ 0 := fun i => by
                          have hne := (hsaBig_ne_sub _ (List.getElem_mem i.2)).1
                          cases hC : saBig[i.1]'i.2 with
                          | nil => exact absurd hC hne
                          | cons hd tl =>
                            have hmem : hd ∈ r0 := (hsaBig_ne_sub _ (List.getElem_mem i.2)).2 hd (by simp [hC])
                            obtain ⟨j, hj⟩ := hproj_cls hd hmem
                            intro h0; exact hj (by simpa [vecA, A, Pi.zero_apply] using congrFun h0 j)
                        let ptOfIdx : Fin saBig.length → ℙ K_Q A := fun i =>
                          Projectivization.mk K_Q (vecA ((saBig[i.1]'i.2).headD src0)) (hsaBig_head_nz i)
                        have hptOfIdx_inj : Function.Injective ptOfIdx := fun i j hij => by
                          by_contra hne
                          have hmk := (Projectivization.mk_eq_mk_iff _ _ _ _ _).1 hij
                          obtain ⟨c, hc⟩ := hmk
                          have hhi : (saBig[i.1]'i.2).headD src0 ∈ (saBig[i.1]'i.2).head? := by
                            cases hC : saBig[i.1]'i.2 with | nil => exact absurd hC (hsaBig_ne_sub _ (List.getElem_mem i.2)).1 | cons _ _ => simp
                          have hhj : (saBig[j.1]'j.2).headD src0 ∈ (saBig[j.1]'j.2).head? := by
                            cases hC : saBig[j.1]'j.2 with | nil => exact absurd hC (hsaBig_ne_sub _ (List.getElem_mem j.2)).1 | cons _ _ => simp
                          exact hsaBig_diff j i (Ne.symm hne) _ hhj _ hhi
                            ⟨c.1, c.ne_zero, fun t => by simpa [vecA, A, B, K_Q, Pi.smul_apply, Units.smul_def, smul_eq_mul] using (congrFun hc t).symm⟩
                        -- For every `d ∈ n0` with `ι (vecIdx d) = u ⊗ w`, `fibArrBig.getD d.1 none = some i.1 ↔ ptOfIdx i = mk u`!
                        have hfib_pt : ∀ (d : Fin f.natDegree) (u : A) (w : B) (hu : u ≠ 0) (hw : w ≠ 0),
                            d ∈ n0 → ι (vecIdx d) = u ⊗ₜ[K_q] w →
                            ∀ i : Fin saBig.length, fibArrBig.getD d.1 none = some i.1 ↔
                              ptOfIdx i = Projectivization.mk K_Q u hu := by
                          intro d u w hu hw hd_n0 hιd i
                          rw [hblkB_res.2.2.2.2.2 rfl d i]
                          have hm0_ex : ∃ m0 : Fin b, ((List.finRange b).find? fun m =>
                              (List.finRange a₀).any fun j => !(c2IsZeroQ (toTensor d j m))) = some m0 ∧ w m0 ≠ 0 := by
                            have hex_m : ∃ m : Fin b, ((List.finRange a₀).any fun j => !(c2IsZeroQ (toTensor d j m))) = true := by
                              obtain ⟨m1, hm1⟩ : ∃ m1 : Fin b, w m1 ≠ 0 := by by_contra h; push Not at h; exact hw (funext h)
                              obtain ⟨j1, hj1⟩ : ∃ j1 : Fin a₀, u j1 ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
                              refine ⟨m1, List.any_eq_true.2 ⟨j1, List.mem_finRange j1, ?_⟩⟩
                              have h1 := hι_mat_x d j1 m1; rw [hιd, c2MatTensorEquiv_symm_tmul] at h1
                              have hnz : eF (toTensor d j1 m1) ≠ 0 := by rw [← h1]; exact mul_ne_zero ((map_ne_zero _).2 hm1) hj1
                              have hcz : c2IsZeroQ (toTensor d j1 m1) = false :=
                                Bool.eq_false_iff.2 fun h => hnz ((c2IsZeroQ_iff (eF := eF) he0 _).1 h)
                              simp [hcz]
                            cases hf : (List.finRange b).find? fun m => (List.finRange a₀).any fun j => !(c2IsZeroQ (toTensor d j m)) with
                            | none =>
                              obtain ⟨m1, hm1⟩ := hex_m; exact absurd hm1 (by simp [List.find?_eq_none.1 hf m1 (List.mem_finRange m1)])
                            | some m0 =>
                              have hs := List.find?_some hf
                              obtain ⟨j0, _, hj0⟩ := List.any_eq_true.1 hs
                              have hnz : eF (toTensor d j0 m0) ≠ 0 := by
                                intro h0
                                have h1 : c2IsZeroQ (toTensor d j0 m0) = true :=
                                  (c2IsZeroQ_iff (eF := eF) he0 _).2 h0
                                rw [h1] at hj0
                                simp at hj0
                              have h1 := hι_mat_x d j0 m0; rw [hιd, c2MatTensorEquiv_symm_tmul] at h1
                              exact ⟨m0, rfl, fun hw0 => hnz (by rw [← h1, hw0, map_zero, zero_mul])⟩
                          obtain ⟨m0, hm0_find, hwm0⟩ := hm0_ex
                          have hcol_eq : ∀ j : Fin a₀, eF (toTensor d j m0) = algebraMap K_q K_Q (w m0) * u j := fun j => by
                            have h1 := hι_mat_x d j m0; rw [hιd, c2MatTensorEquiv_symm_tmul] at h1; rw [← h1, mul_comm]
                          have hrk_iff : ((c2FQRref fqData 2 ((List.finRange a₀).map fun j k =>
                              if k.1 == 0 then coordsA ((saBig[i.1]'i.2).headD src0) j else toTensor d j m0)).1 == 1) = true ↔
                              ptOfIdx i = Projectivization.mk K_Q u hu := by
                            rw [beq_iff_eq]
                            have h2 := c2FQRref_two_rank_one_iff (F := fqData) (eF := eF) he0 heAdd heMul heInv
                              (fun j => coordsA ((saBig[i.1]'i.2).headD src0) j) (fun j => toTensor d j m0)
                              (by obtain ⟨j, hj⟩ : ∃ j, vecA ((saBig[i.1]'i.2).headD src0) j ≠ 0 := by
                                    by_contra h; push Not at h; exact hsaBig_head_nz i (funext h)
                                  exact ⟨j, hj⟩)
                              (by obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
                                  exact ⟨j, by rw [hcol_eq j]; exact mul_ne_zero ((map_ne_zero _).2 hwm0) hj⟩)
                            rw [h2, Projectivization.mk_eq_mk_iff]
                            constructor
                            · rintro ⟨c, hc_nz, hceq⟩
                              refine ⟨Units.mk0 (c⁻¹ * algebraMap K_q K_Q (w m0))
                                (mul_ne_zero (inv_ne_zero hc_nz) ((map_ne_zero _).2 hwm0)), funext fun j => ?_⟩
                              have hj := hceq j; rw [hcol_eq j] at hj
                              change (c⁻¹ * algebraMap K_q K_Q (w m0)) * u j = vecA _ j
                              rw [mul_assoc, hj, ← mul_assoc, inv_mul_cancel₀ hc_nz, one_mul]
                            · rintro ⟨c, hceq⟩
                              refine ⟨algebraMap K_q K_Q (w m0) * c.1⁻¹, mul_ne_zero ((map_ne_zero _).2 hwm0) (inv_ne_zero c.ne_zero), fun j => ?_⟩
                              have hj := congrFun hceq j; rw [hcol_eq j]
                              change algebraMap K_q K_Q (w m0) * u j = (algebraMap K_q K_Q (w m0) * c.1⁻¹) * vecA _ j
                              rw [← hj]; change _ = (algebraMap K_q K_Q (w m0) * c.1⁻¹) * (c.1 * u j)
                              field_simp [c.ne_zero]
                          exact ⟨fun ⟨_, m1, hm1, hrk⟩ => by
                            rw [hm0_find] at hm1; obtain rfl := Option.some.inj hm1; exact hrk_iff.1 hrk,
                            fun hpt => ⟨hd_n0, m0, hm0_find, hrk_iff.2 hpt⟩⟩
                        -- Build the `G₀`-action on `Fin partsBig.length` matching `ρA` via `ptOfIdx`
                        have hpart_len_eq : partsBig.length = saBig.length := hblkB_res.1
                        let hG0_to_G0' : ∀ g : G₀, G₀' := fun g =>
                          ⟨ι.toEquiv.permCongr (c2LinPartHom hvi hiv hAGL g.1), (hG₀'_iff _).2 ⟨g, rfl⟩⟩
                        have hpt_stab : ∀ (g : G₀) (i : Fin saBig.length),
                            ∃ j : Fin saBig.length, ρA (hG0_to_G0' g) (ptOfIdx i) = ptOfIdx j := fun g i => by
                          -- Pick `d ∈ n0` with `fibArrBig.getD d.1 none = some i.1` (exists since `fibers[i]` is nonempty!)
                          have hhi : (saBig[i.1]'i.2).headD src0 ∈ r0 := by
                            cases hC : saBig[i.1]'i.2 with
                            | nil => exact absurd hC (hsaBig_ne_sub _ (List.getElem_mem i.2)).1
                            | cons hd tl => exact (hsaBig_ne_sub _ (List.getElem_mem i.2)).2 hd (by simp [hC])
                          let d := (saBig[i.1]'i.2).headD src0
                          have hd_n0 : d ∈ n0 := hr0_in_n0 d hhi
                          have hgd_n0 : g.1.1 d ∈ n0 := by
                            have h1 := (hn0_inv g.1 d).1 hd_n0
                            have h2 := c2LinPartHom_diff hvi hiv hAGL g.1 src0 d
                            have hg2 : (⇑g.1.1 : Fin f.natDegree → Fin f.natDegree) src0 = src0 := g.2
                            rw [hsrc0_zero, hg2, hsrc0_zero, sub_zero, sub_zero] at h2
                            simpa [h2, hvi] using h1
                          obtain ⟨j_p, hj_p⟩ := hblkB_res.2.2.1 (g.1.1 d) hgd_n0
                          let j : Fin saBig.length := ⟨j_p.1, hpart_len_eq ▸ j_p.2⟩
                          refine ⟨j, ?_⟩
                          obtain ⟨σ, σB, gA, gB, _, haA, hsA, haB, hsB, htm⟩ := hG₀'_split _ (hG0_to_G0' g).2
                          obtain ⟨u, w, hu, hw, hιd⟩ := hn0_pure d hd_n0
                          have hdi_pt : ptOfIdx i = Projectivization.mk K_Q u hu := by
                            have hd_i : fibArrBig.getD d.1 none = some i.1 := by
                              refine (hfib_pt d u w hu hw hd_n0 hιd i).2 ?_
                              have hιd_a0 : ι (vecIdx d) = vecA d ⊗ₜ[K_q] Pi.single ⟨0, by omega⟩ 1 := by
                                apply (c2MatTensorEquiv a₀ b).symm.injective; ext t m
                                rw [hι_mat_x d t m, c2MatTensorEquiv_symm_tmul]
                                by_cases hm : m.1 = 0
                                · have hb0 : 0 < b := by omega
                                  have hmeq : m = ⟨0, hb0⟩ := Fin.ext hm; subst hmeq
                                  simpa [vecA] using (ha0_coords d (hr0_sub d hhi).1 t).symm
                                · have hmz : (Pi.single ⟨0, by omega⟩ (1 : K_q) : B) m = 0 :=
                                    Pi.single_eq_of_ne (fun h => hm (congrArg Fin.val h)) _
                                  simp [hmz, (ha0_full d).1 (hr0_sub d hhi).1 m hm t]
                              have hmat := congrArg (c2MatTensorEquiv a₀ b).symm (hιd_a0.symm.trans hιd)
                              obtain ⟨m1, hm1⟩ : ∃ m1 : Fin b, w m1 ≠ 0 := by by_contra h; push Not at h; exact hw (funext h)
                              have hm10 : m1 = ⟨0, by omega⟩ := by
                                by_contra hne
                                obtain ⟨t1, ht1⟩ : ∃ t1 : Fin a₀, u t1 ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
                                have h0 := congrFun (congrFun hmat t1) m1
                                rw [c2MatTensorEquiv_symm_tmul (vecA d) (Pi.single ⟨0, by omega⟩ (1 : K_q)) t1 m1,
                                  c2MatTensorEquiv_symm_tmul u w t1 m1] at h0
                                simp [Pi.single_eq_of_ne hne, ht1, (map_ne_zero _).2 hm1] at h0
                              subst hm10
                              rw [Projectivization.mk_eq_mk_iff]
                              refine ⟨Units.mk0 (algebraMap K_q K_Q (w ⟨0, by omega⟩)) ((map_ne_zero _).2 hm1), funext fun t => ?_⟩
                              have h0 := congrFun (congrFun hmat t) ⟨0, by omega⟩
                              rw [c2MatTensorEquiv_symm_tmul (vecA d) (Pi.single ⟨0, by omega⟩ (1 : K_q)) t ⟨0, by omega⟩,
                                c2MatTensorEquiv_symm_tmul u w t ⟨0, by omega⟩] at h0
                              simp only [Pi.single_eq_same, map_one, one_mul] at h0
                              simpa [d, A, Pi.smul_apply, Algebra.smul_def, Pi.mul_apply, Pi.algebraMap_apply] using h0.symm
                            exact (hfib_pt d u w hu hw hd_n0 hιd i).1 hd_i
                          have hιgd : ι (vecIdx (g.1.1 d)) = gA u ⊗ₜ[K_q] gB w := by
                            have h1 := c2LinPartHom_diff hvi hiv hAGL g.1 src0 d
                            have hg2 : (⇑g.1.1 : Fin f.natDegree → Fin f.natDegree) src0 = src0 := g.2
                            rw [hsrc0_zero, hg2, hsrc0_zero, sub_zero, sub_zero] at h1
                            have h2 := htm u w; rw [← hιd] at h2
                            simpa [hG0_to_G0', Equiv.permCongr_apply, h1] using h2
                          have hgA0 : gA 0 = 0 := by
                            have h := haA 0 0; rw [add_zero] at h
                            exact add_left_cancel (by rw [add_zero]; exact h.symm)
                          have hgB0 : gB 0 = 0 := by
                            have h := haB 0 0; rw [add_zero] at h
                            exact add_left_cancel (by rw [add_zero]; exact h.symm)
                          have hgu_nz : gA u ≠ 0 := fun h0 => hu (gA.injective (h0.trans hgA0.symm))
                          have hgw_nz : gB w ≠ 0 := fun h0 => hw (gB.injective (h0.trans hgB0.symm))
                          have hgd_pt := (hfib_pt (g.1.1 d) (gA u) (gB w) hgu_nz hgw_nz hgd_n0 hιgd j).1 hj_p
                          rw [hdi_pt]
                          change ρA_f (hG0_to_G0' g) (Projectivization.mk K_Q u hu) = ptOfIdx j
                          rw [(hcompat (hG0_to_G0' g) gA gB ⟨σ, haA, hsA⟩ ⟨σB, haB, hsB⟩ htm).1]
                          exact hgd_pt.symm
                        -- Build `act : G₀ →* Perm (Fin partsBig.length)` matching `ρA` and `fibArrBig`
                        have hact_ex : ∀ g : G₀, ∃ π : Perm (Fin partsBig.length),
                            ∀ i : Fin partsBig.length,
                              ptOfIdx ⟨(π i).1, hpart_len_eq ▸ (π i).2⟩ =
                                ρA (hG0_to_G0' g) (ptOfIdx ⟨i.1, hpart_len_eq ▸ i.2⟩) := fun g => by
                          let f1 : Fin partsBig.length → Fin partsBig.length := fun i =>
                            let j := Classical.choose (hpt_stab g ⟨i.1, hpart_len_eq ▸ i.2⟩)
                            ⟨j.1, hpart_len_eq.symm ▸ j.2⟩
                          have hf1 : ∀ i, ptOfIdx ⟨(f1 i).1, hpart_len_eq ▸ (f1 i).2⟩ =
                              ρA (hG0_to_G0' g) (ptOfIdx ⟨i.1, hpart_len_eq ▸ i.2⟩) := fun i =>
                            (Classical.choose_spec (hpt_stab g ⟨i.1, hpart_len_eq ▸ i.2⟩)).symm
                          have hinj : Function.Injective f1 := fun i₁ i₂ h => by
                            have h1 := (hf1 i₁).symm.trans ((congrArg (fun x : Fin partsBig.length =>
                              ptOfIdx ⟨x.1, hpart_len_eq ▸ x.2⟩) h).trans (hf1 i₂))
                            exact Fin.ext (by simpa using congrArg Fin.val (hptOfIdx_inj ((ρA (hG0_to_G0' g)).injective h1)))
                          exact ⟨Equiv.ofBijective f1 (Finite.injective_iff_bijective.1 hinj), hf1⟩
                        let act : G₀ →* Perm (Fin partsBig.length) :=
                          { toFun := fun g => Classical.choose (hact_ex g)
                            map_one' := Equiv.ext fun i => by
                              change (Classical.choose (hact_ex 1)) i = i
                              set π : Perm (Fin partsBig.length) := Classical.choose (hact_ex 1) with hπ
                              have h1 : ptOfIdx ⟨(π i).1, hpart_len_eq ▸ (π i).2⟩ =
                                (ρA (hG0_to_G0' 1)) (ptOfIdx ⟨i.1, hpart_len_eq ▸ i.2⟩) := by
                                rw [hπ]
                                exact Classical.choose_spec (hact_ex 1) i
                              have hG1 : hG0_to_G0' 1 = 1 := by
                                apply Subtype.ext
                                simp [hG0_to_G0']
                                exact Equiv.permCongr_refl ι.toEquiv
                              have hρ1 : ρA (hG0_to_G0' 1) = ρA (1 : G₀') := by rw [hG1]
                              rw [hρ1, map_one, Perm.one_apply] at h1
                              exact Fin.ext (by simpa using congrArg Fin.val (hptOfIdx_inj h1))
                            map_mul' := fun g₁ g₂ => Equiv.ext fun i => by
                              change (Classical.choose (hact_ex (g₁ * g₂))) i =
                                (Classical.choose (hact_ex g₁)) ((Classical.choose (hact_ex g₂)) i)
                              set π : Perm (Fin partsBig.length) := Classical.choose (hact_ex (g₁ * g₂)) with hπ
                              set π₂ : Perm (Fin partsBig.length) := Classical.choose (hact_ex g₂) with hπ₂
                              set π₁ : Perm (Fin partsBig.length) := Classical.choose (hact_ex g₁) with hπ₁
                              have h12 : ptOfIdx ⟨(π i).1, hpart_len_eq ▸ (π i).2⟩ =
                                (ρA (hG0_to_G0' (g₁ * g₂))) (ptOfIdx ⟨i.1, hpart_len_eq ▸ i.2⟩) := by
                                rw [hπ]
                                exact Classical.choose_spec (hact_ex (g₁ * g₂)) i
                              have h2 : ptOfIdx ⟨(π₂ i).1, hpart_len_eq ▸ (π₂ i).2⟩ =
                                (ρA (hG0_to_G0' g₂)) (ptOfIdx ⟨i.1, hpart_len_eq ▸ i.2⟩) := by
                                rw [hπ₂]
                                exact Classical.choose_spec (hact_ex g₂) i
                              have h1 : ptOfIdx ⟨(π₁ (π₂ i)).1, hpart_len_eq ▸ (π₁ (π₂ i)).2⟩ =
                                (ρA (hG0_to_G0' g₁)) (ptOfIdx ⟨(π₂ i).1, hpart_len_eq ▸ (π₂ i).2⟩) := by
                                rw [hπ₁, hπ₂]
                                exact Classical.choose_spec (hact_ex g₁) (Classical.choose (hact_ex g₂) i)
                              have hGmul : hG0_to_G0' (g₁ * g₂) = hG0_to_G0' g₁ * hG0_to_G0' g₂ := by
                                apply Subtype.ext
                                simp only [hG0_to_G0', Subgroup.coe_mul, map_mul]
                                ext x
                                simp [Equiv.permCongr_apply]
                              have hρ : ρA (hG0_to_G0' (g₁ * g₂)) = ρA (hG0_to_G0' g₁ * hG0_to_G0' g₂) := by
                                rw [hGmul]
                              have h12' : ptOfIdx ⟨(π i).1, hpart_len_eq ▸ (π i).2⟩ =
                                (ρA (hG0_to_G0' g₁ * hG0_to_G0' g₂)) (ptOfIdx ⟨i.1, hpart_len_eq ▸ i.2⟩) := by
                                rw [← hρ]
                                exact h12
                              rw [map_mul, Perm.mul_apply, ← h2, ← h1] at h12'
                              exact Fin.ext (by simpa using congrArg Fin.val (hptOfIdx_inj h12')) }
                        have hact_pt : ∀ (g : G₀) (i : Fin partsBig.length),
                            ptOfIdx ⟨(act g i).1, hpart_len_eq ▸ (act g i).2⟩ =
                              ρA (hG0_to_G0' g) (ptOfIdx ⟨i.1, hpart_len_eq ▸ i.2⟩) :=
                          fun g => Classical.choose_spec (hact_ex g)
                        have hact_fib : ∀ (g : G₀) (d : Fin f.natDegree) (i : Fin partsBig.length),
                            fibArrBig.getD d.1 none = some i.1 →
                            fibArrBig.getD (g.1.1 d).1 none = some (act g i).1 := by
                          intro g d i hdi
                          have hd_n0 : d ∈ n0 := (hblkB_res.2.2.2.1 d i.1 hdi).1
                          have hgd_n0 : g.1.1 d ∈ n0 := by
                            have h1 := (hn0_inv g.1 d).1 hd_n0
                            have h2 := c2LinPartHom_diff hvi hiv hAGL g.1 src0 d
                            have hg2 : (⇑g.1.1 : Fin f.natDegree → Fin f.natDegree) src0 = src0 := g.2
                            rw [hsrc0_zero, hg2, hsrc0_zero, sub_zero, sub_zero] at h2
                            simpa [h2, hvi] using h1
                          obtain ⟨u, w, hu, hw, hιd⟩ := hn0_pure d hd_n0
                          obtain ⟨σ, σB, gA, gB, _, haA, hsA, haB, hsB, htm⟩ := hG₀'_split _ (hG0_to_G0' g).2
                          have hdi_pt := (hfib_pt d u w hu hw hd_n0 hιd ⟨i.1, hpart_len_eq ▸ i.2⟩).1 hdi
                          have hιgd : ι (vecIdx (g.1.1 d)) = gA u ⊗ₜ[K_q] gB w := by
                            have h1 := c2LinPartHom_diff hvi hiv hAGL g.1 src0 d
                            have hg2 : (⇑g.1.1 : Fin f.natDegree → Fin f.natDegree) src0 = src0 := g.2
                            rw [hsrc0_zero, hg2, hsrc0_zero, sub_zero, sub_zero] at h1
                            have h2 := htm u w; rw [← hιd] at h2
                            simpa [hG0_to_G0', Equiv.permCongr_apply, h1] using h2
                          have hgA0 : gA 0 = 0 := by
                            have h := haA 0 0; rw [add_zero] at h
                            exact add_left_cancel (by rw [add_zero]; exact h.symm)
                          have hgB0 : gB 0 = 0 := by
                            have h := haB 0 0; rw [add_zero] at h
                            exact add_left_cancel (by rw [add_zero]; exact h.symm)
                          have hgu_nz : gA u ≠ 0 := fun h0 => hu (gA.injective (h0.trans hgA0.symm))
                          have hgw_nz : gB w ≠ 0 := fun h0 => hw (gB.injective (h0.trans hgB0.symm))
                          refine (hfib_pt (g.1.1 d) (gA u) (gB w) hgu_nz hgw_nz hgd_n0 hιgd ⟨(act g i).1, hpart_len_eq ▸ (act g i).2⟩).2 ?_
                          rw [hact_pt g i, hdi_pt]
                          change ρA_f (hG0_to_G0' g) (Projectivization.mk K_Q u hu) = Projectivization.mk K_Q (gA u) hgu_nz
                          rw [(hcompat (hG0_to_G0' g) gA gB ⟨σ, haA, hsA⟩ ⟨σB, haB, hsB⟩ htm).1]; rfl
                        have hfib_nonempty : ∀ i : Fin partsBig.length, ∃ d : Fin f.natDegree, fibArrBig.getD d.1 none = some i.1 := by
                          intro i
                          let j : Fin saBig.length := ⟨i.1, hpart_len_eq ▸ i.2⟩
                          let d := (saBig[j.1]'j.2).headD src0
                          have hd_r0 : d ∈ r0 := by
                            cases hC : saBig[j.1]'j.2 with
                            | nil => exact absurd hC (hsaBig_ne_sub _ (List.getElem_mem j.2)).1
                            | cons hd tl => simpa [d, hC] using (hsaBig_ne_sub _ (List.getElem_mem j.2)).2 hd (by simp [hC])
                          have hd_n0 : d ∈ n0 := hr0_in_n0 d hd_r0
                          obtain ⟨u, w, hu, hw, hιd⟩ := hn0_pure d hd_n0
                          refine ⟨d, (hfib_pt d u w hu hw hd_n0 hιd j).2 ?_⟩
                          have hιd_a0 : ι (vecIdx d) = vecA d ⊗ₜ[K_q] Pi.single ⟨0, by omega⟩ 1 := by
                            apply (c2MatTensorEquiv a₀ b).symm.injective; ext t m
                            rw [hι_mat_x d t m, c2MatTensorEquiv_symm_tmul]
                            by_cases hm : m.1 = 0
                            · have hb0 : 0 < b := by omega
                              have hmeq : m = ⟨0, hb0⟩ := Fin.ext hm; subst hmeq
                              simpa [vecA] using (ha0_coords d (hr0_sub d hd_r0).1 t).symm
                            · have hmz : (Pi.single ⟨0, by omega⟩ (1 : K_q) : B) m = 0 :=
                                Pi.single_eq_of_ne (fun h => hm (congrArg Fin.val h)) _
                              simp [hmz, (ha0_full d).1 (hr0_sub d hd_r0).1 m hm t]
                          have hmat := congrArg (c2MatTensorEquiv a₀ b).symm (hιd_a0.symm.trans hιd)
                          obtain ⟨m1, hm1⟩ : ∃ m1 : Fin b, w m1 ≠ 0 := by by_contra h; push Not at h; exact hw (funext h)
                          have hm10 : m1 = ⟨0, by omega⟩ := by
                            by_contra hne
                            obtain ⟨t1, ht1⟩ : ∃ t1 : Fin a₀, u t1 ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
                            have h0 := congrFun (congrFun hmat t1) m1
                            rw [c2MatTensorEquiv_symm_tmul (vecA d) (Pi.single ⟨0, by omega⟩ (1 : K_q)) t1 m1,
                              c2MatTensorEquiv_symm_tmul u w t1 m1] at h0
                            simp [Pi.single_eq_of_ne hne, ht1, (map_ne_zero _).2 hm1] at h0
                          subst hm10
                          rw [Projectivization.mk_eq_mk_iff]
                          refine ⟨Units.mk0 (algebraMap K_q K_Q (w ⟨0, by omega⟩)) ((map_ne_zero _).2 hm1), funext fun t => ?_⟩
                          have h0 := congrFun (congrFun hmat t) ⟨0, by omega⟩
                          rw [c2MatTensorEquiv_symm_tmul (vecA d) (Pi.single ⟨0, by omega⟩ (1 : K_q)) t ⟨0, by omega⟩,
                            c2MatTensorEquiv_symm_tmul u w t ⟨0, by omega⟩] at h0
                          simp only [Pi.single_eq_same, map_one, one_mul] at h0
                          simpa [d, A, Pi.smul_apply, Algebra.smul_def, Pi.mul_apply, Pi.algebraMap_apply] using h0.symm
                        -- Higman primitivity of `act.range` on `Fin partsBig.length`
                        have hPrim_act : IsPreprimitive act.range (Fin partsBig.length) :=
                          (c2CheckG0PrimOnProj_sound hO hg rfl rfl
                            (fun d idx hget => ⟨fun (h0 : d = src0) => hn0_nz (h0 ▸ (hblkB_res.2.2.2.1 d idx hget).1),
                              (hblkB_res.2.2.2.1 d idx hget).2⟩)
                            hfib_nonempty act hact_fib hPrimOk).2
                        have hmain_cases := c2_certify_polar_type hO hPrimLit hg hf0 hdQ1 hfdQ ha0_14 hb h6b hnQ
                          eF he0 alg hvi hiv hAGL rfl hsrc0_zero hpart_len_eq hr0_sub hsaBig_ne_sub hsaBig_uniq
                          hsaBig_same hsaBig_head_nz ι hι_mat ha0_coords ha0_full hW_sem hG₀'_iff hG₀'_add hG₀'_split
                          hG₀'_card hG₀'_big ρA ρB hcompat hH0_big hH0_le_PGL hptOfIdx_inj act hact_pt hPrim_act hpol_res
                        rcases hmain_cases with ⟨hW_lt, X, hX_cl, hX_pol, Xtilde, hXt_le, hXt_norm, ψ, hψ_bij, hψ_tm⟩
                        -- Certify `V_sub ≤ G ∧ (V_sub.subgroupOf G).Normal` via `c2_vsub_le_G`!
                        have ⟨hV_le_G, hV_norm⟩ := c2_vsub_le_G hO hg hf0 hdQ1 hfdQ hb h6b hn he_eq alg
                          hvi hiv hsrc0_zero hV_iff hAGL hprim rfl hokIrredG0 hW_lt
                        have hE : (LinearEquiv.refl K_Q A).toEquiv = Equiv.refl A := rfl
                        have hmap : Subgroup.map (↑(LinearEquiv.refl K_Q A).toEquiv.permCongrHom) X = X := by
                          rw [hE]
                          ext g
                          constructor
                          · rintro ⟨x, hx, rfl⟩
                            exact hx
                          · intro hg
                            exact ⟨g, hg, rfl⟩
                        -- Assemble `F3ClBGe2Model.Valid`!
                        refine ⟨hf0, hk1, hbka, h6b, ha0_14, hG_big, hvi, hiv, hsrc0_zero,
                          hV_le_G, hV_norm, hV_card, htg_trans, hAGL, hchkF,
                          hmonBig, hsepBig, hirrBig, hprimBig, hdegBig_eq,
                          ⟨hp_prime⟩, eF, alg, he0, he1, heAdd, heMul, halg_frob,
                          A, B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
                          φ, ι, LinearEquiv.refl K_Q A, LinearEquiv.refl K_q B,
                          fun _ => rfl, fun _ => rfl, fun x => hι_sum x,
                          by rw [Module.finrank_fin_fun], by rw [Module.finrank_fin_fun],
                          hG₀'_le_Gam, hG₀'_split, X,
                          by simpa [hmap] using hX_cl, ?_, Xtilde, hXt_le, hXt_norm, ψ, hψ_bij, hψ_tm⟩
                        cases hxt : polar.xType <;> rw [hxt] at hX_pol
                        · simpa [hmap] using hX_pol
                        · rcases hX_pol with ⟨Bmat, hBmat, Bform, hAlt, hNd, hBeq, hXeq, hGsp⟩
                          exact ⟨Bmat, hBmat, Bform, hAlt, hNd, hBeq, by simpa [hmap] using hXeq,
                            fun g hg' => by obtain ⟨gA, gB, h1, h2⟩ := hGsp g hg'; exact ⟨gA, gB, by exact h1, h2⟩⟩
                        · rcases hX_pol with ⟨Hmat, hHmat, f_u, σ₀, h2f, hσi, hσn, hσf, hH, hXeq, hGu⟩
                          exact ⟨Hmat, hHmat, f_u, σ₀, h2f, hσi, hσn, hσf, hH, by simpa [hmap] using hXeq,
                            fun g hg' => by obtain ⟨gA, gB, h1, h2⟩ := hGu g hg'; exact ⟨gA, gB, by exact h1, h2⟩⟩
                        · rcases hX_pol with ⟨Qmat, hQmat, Q, hQnd, hQeq, hXeq, hGo⟩
                          exact ⟨Qmat, hQmat, Q, hQnd, hQeq, by simpa [hmap] using hXeq,
                            fun g hg' => by obtain ⟨gA, gB, h1, h2⟩ := hGo g hg'; exact ⟨gA, gB, by exact h1, h2⟩⟩

end

end GaloisGroups.E2E.Primitive.PhaseC_HA
