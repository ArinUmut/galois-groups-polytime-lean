import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.GeomThm32Step
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.GeomO4PlusInst
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.GeomO6MinusInst
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.EntryBounds

/-!
# End-to-End Witness Completeness for `orth2fKSNGeomBuildP`
(`OuterShared.Orth2fKSN.GeomThm32`)

Combines the three geometric non-vanishing theorems:
1. `o4p_mProjKSNMatrix_nonvanishing_of` (`O^+_4(2^f)` base),
2. `o6m_mProjKSNMatrix_nonvanishing_of` (`O^-_6(2^f)` base),
3. `thm32_mProjKSNMatrix_inductive_step` (Theorem 3.2 inductive step for `m₀ ≥ 3`),

with the converse cyclotomic RREF rank theorem (`matRankCyc_eq_of_det_ne_zero`) to prove
`buildZ0WitnessRec_isSome`, `buildZ0Witness_isSome`, and `orth2fKSNGeomBuildP_complete`.
-/

set_option autoImplicit false

open scoped BigOperators
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups.E2E.Primitive.OuterShared

section RankConverse

private lemma polyEvalC_eq_sum_fin' (p : List ℚ) (ζ : ℂ) :
    polyEvalC p ζ = ∑ m : Fin p.length, (p[m] : ℂ) * ζ ^ m.1 := by
  induction p with
  | nil => simp [polyEvalC]
  | cons c t ih =>
    rw [polyEvalC_cons, ih]
    conv_rhs => dsimp only [List.length_cons]; rw [Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, pow_zero, mul_one,
      Fin.val_succ, List.getElem_cons_succ, pow_succ, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring

private lemma evalLinearForm_eq_cast {S : ℕ} (c : ℤ) (terms : List (ℤ × Fin S)) (z : List ℤ) :
    (((c + (terms.map fun (a, s) => a * z.getD s.1 0).sum : ℤ) : ℚ) : ℂ) =
      evalLinearForm (c, terms) (fun s : Fin S => (z.getD s.1 0 : ℂ)) := by
  unfold evalLinearForm
  dsimp only
  rw [Rat.cast_intCast, Int.cast_add]
  congr 1
  induction terms with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨a, s⟩
    simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, ih]

private lemma polyEvalC_evalRingEntryAtZ {S r : ℕ} (e : List (ℤ × List (ℤ × Fin S)))
    (he : e.length = r) (z : List ℤ) (ζ : ℂ) :
    polyEvalC ((evalRingEntryAtZ e z).map fun x : ℤ => (x : ℚ)) ζ =
      ∑ m : Fin r, evalLinearForm (e.getD m.1 (0, [])) (fun s : Fin S => (z.getD s.1 0 : ℂ)) *
        ζ ^ m.1 := by
  subst he
  have hlen : ((evalRingEntryAtZ e z).map fun x : ℤ => (x : ℚ)).length = e.length := by
    simp [evalRingEntryAtZ]
  rw [polyEvalC_eq_sum_fin']
  refine Finset.sum_bij (fun m _ => ⟨m.1, hlen ▸ m.2⟩) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
    (fun m _ => ⟨⟨m.1, hlen.symm ▸ m.2⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun m _ => ?_)
  have hm_lt : m.1 < e.length := hlen ▸ m.2
  dsimp only
  rw [List.getD_eq_getElem _ _ hm_lt]
  have hget : ((evalRingEntryAtZ e z).map fun x : ℤ => (x : ℚ))[m] =
      ((evalRingEntryAtZ e z)[m.1]'(by simpa [evalRingEntryAtZ] using hm_lt) : ℚ) := by
    simp only [Fin.getElem_fin, List.getElem_map]
  rw [hget]
  have hev : (evalRingEntryAtZ e z)[m.1]'(by simpa [evalRingEntryAtZ] using hm_lt) =
      (e[m.1].1 + (e[m.1].2.map fun (a, s) => a * z.getD s.1 0).sum) := by
    simp only [evalRingEntryAtZ, List.getElem_map]
  rw [hev]
  rcases h_em : e[m.1] with ⟨c, terms⟩
  simp only [h_em]
  have heq_c : (((c + (terms.map fun (a, s) => a * z.getD s.1 0).sum : ℤ) : ℚ) : ℂ) =
      evalLinearForm (c, terms) (fun s : Fin S => (z.getD s.1 0 : ℂ)) :=
    evalLinearForm_eq_cast c terms z
  exact congrArg (· * ζ ^ m.1) heq_c

theorem matRankCyc_eq_of_det_ne_zero {ψ : List ℤ}
    (hirr : Irreducible (toPolyQ ((ψ ++ [1]).map fun z : ℤ => (z : ℚ))))
    {ζ : ℂ} (hroot : polyEvalC ((ψ ++ [1]).map fun z : ℤ => (z : ℚ)) ζ = 0)
    (D : ℕ) (rows : List (List (List ℤ))) (hlen : rows.length = D)
    (M : Matrix (Fin D) (Fin D) ℂ)
    (hM : ∀ i j : Fin D,
      M i j = polyEvalC (((rows.getD i.1 []).getD j.1 []).map fun z : ℤ => (z : ℚ)) ζ)
    (hdet : M.det ≠ 0) :
    matRankCyc (ψ ++ [1]) D rows = D := by
  let ψQ : List ℚ := (ψ ++ [1]).map fun z : ℤ => (z : ℚ)
  let rowsQ : List (List (List ℚ)) := rows.map (List.map (List.map fun z : ℤ => (z : ℚ)))
  have hs : EffFieldSound (cycEffOps ψQ) (fun p => polyEvalC p ζ) := cycEffSound hirr hroot
  have hr := rrefSelect_sound (cycEffOps ψQ) (fun p => polyEvalC p ζ) hs D rowsQ
  rcases hr with ⟨_, _, hsel_le, _, hspan⟩
  have hrow_mem : ∀ i : Fin D,
      M i ∈ Submodule.span ℂ (Set.range fun k : Fin (rrefSelect (cycEffOps ψQ) D rowsQ).length =>
        rowVec (cycEffOps ψQ) (fun p => polyEvalC p ζ) D
          (rowsQ.getD ((rrefSelect (cycEffOps ψQ) D rowsQ)[k]) [])) := by
    intro i
    have hi : i.1 < rowsQ.length := by simp [rowsQ, hlen]
    have hmem : rowsQ[i.1] ∈ rowsQ := List.getElem_mem hi
    have hsp := hspan _ hmem
    have hvec : rowVec (cycEffOps ψQ) (fun p => polyEvalC p ζ) D rowsQ[i.1] = M i := by
      ext j
      simp only [rowVec, hM i j]
      congr 1
      have hi_r : i.1 < rows.length := hlen ▸ i.2
      simp only [rowsQ, List.getElem_map, List.getD_eq_getElem _ _ hi_r]
      by_cases hj : j.1 < rows[i.1].length
      · rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getD_eq_getElem _ _ hj, List.getElem_map]
      · rw [List.getD, List.getElem?_eq_none (by simp; omega),
          List.getD, List.getElem?_eq_none (not_lt.1 hj)]
        rfl
    rwa [← hvec]
  have hli : LinearIndependent ℂ (fun i : Fin D => M i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hmul : Mᵀ *ᵥ c = 0 := by
      ext j
      have hj := congrFun hc j
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_comm] using hj
    have hdetT : Mᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hdet
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdetT hmul) i
  have hspan_le : Submodule.span ℂ (Set.range fun i : Fin D => M i) ≤
      Submodule.span ℂ (Set.range fun k : Fin (rrefSelect (cycEffOps ψQ) D rowsQ).length =>
        rowVec (cycEffOps ψQ) (fun p => polyEvalC p ζ) D
          (rowsQ.getD ((rrefSelect (cycEffOps ψQ) D rowsQ)[k]) [])) :=
    Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hrow_mem i)
  have hD_le : D ≤ (rrefSelect (cycEffOps ψQ) D rowsQ).length := by
    calc D = Fintype.card (Fin D) := (Fintype.card_fin D).symm
      _ = Module.finrank ℂ (Submodule.span ℂ (Set.range fun i : Fin D => M i)) :=
          (finrank_span_eq_card hli).symm
      _ ≤ Module.finrank ℂ (Submodule.span ℂ
            (Set.range fun k : Fin (rrefSelect (cycEffOps ψQ) D rowsQ).length =>
              rowVec (cycEffOps ψQ) (fun p => polyEvalC p ζ) D
                (rowsQ.getD ((rrefSelect (cycEffOps ψQ) D rowsQ)[k]) []))) :=
          Submodule.finrank_mono hspan_le
      _ ≤ ((Set.range fun k : Fin (rrefSelect (cycEffOps ψQ) D rowsQ).length =>
              rowVec (cycEffOps ψQ) (fun p => polyEvalC p ζ) D
                (rowsQ.getD ((rrefSelect (cycEffOps ψQ) D rowsQ)[k]) [])).toFinset).card :=
          finrank_span_le_card _
      _ ≤ (rrefSelect (cycEffOps ψQ) D rowsQ).length := by
          rw [Set.toFinset_range]
          exact Finset.card_image_le.trans (by simp)
  change (rrefSelect (cycEffOps ψQ) D rowsQ).length = D
  omega

theorem matRankCyc_mProjKSNMatrix_eq_of_det_ne_zero {ψ : List ℤ}
    (hirr : Irreducible (toPolyQ ((ψ ++ [1]).map fun z : ℤ => (z : ℚ))))
    {d₀ dS S N₁ : ℕ} (hψ : 1 ≤ ψ.length) (transvAct : Fin N₁ → Fin S → Fin S)
    (hinv : ∀ w s, transvAct w (transvAct w s) = s)
    (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ))
    (hB₁ : B₁.length = d₀ + dS) (hWθ : Wθ.length = d₀) (hVS : VS.length = dS)
    (z : List ℤ) {α : ℂ} (hroot : polyEvalC ((ψ ++ [1]).map fun z : ℤ => (z : ℚ)) α = 0)
    (hdet : (mProjKSNMatrix transvAct (mProjB1Mat (d₀ + dS) S B₁)
      (mProjKSNWθMat ψ.length d₀ N₁ Wθ α) (mProjVSMat dS S VS)
      (fun s => (z.getD s.1 0 : ℂ))).det ≠ 0) :
    matRankCyc (ψ ++ [1]) (d₀ + dS)
      (evalRingEntriesAtZ (mProjKSNRingEntries ψ.length S N₁ transvAct B₁ Wθ VS) z) = d₀ + dS := by
  let entries := mProjKSNRingEntries ψ.length S N₁ transvAct B₁ Wθ VS
  have hdims := mProjKSNRingEntries_dims ψ.length S N₁ transvAct B₁ Wθ VS
  have hev := evalRingEntriesAtZ_dims entries z
  let M := ringLinearMatrix (D := d₀ + dS) ψ.length entries (fun s => (z.getD s.1 0 : ℂ)) α
  have hM_eq : M = mProjKSNMatrix transvAct (mProjB1Mat (d₀ + dS) S B₁)
      (mProjKSNWθMat ψ.length d₀ N₁ Wθ α) (mProjVSMat dS S VS) (fun s => (z.getD s.1 0 : ℂ)) :=
    ringLinearMatrix_mProjKSNRingEntries hψ transvAct hinv B₁ Wθ VS hB₁ hWθ hVS _ α
  have hM_det : M.det ≠ 0 := by rw [hM_eq]; exact hdet
  refine matRankCyc_eq_of_det_ne_zero hirr hroot (d₀ + dS) (evalRingEntriesAtZ entries z)
    (hev.1.trans (hdims.1.trans hB₁)) M ?_ hM_det
  intro i j
  have hi_len : i.1 < entries.length := by rw [hdims.1, hB₁]; exact i.2
  have hrow_mem : entries[i.1] ∈ entries := List.getElem_mem hi_len
  have hj_len : j.1 < entries[i.1].length := by
    rw [hdims.2.1 _ hrow_mem, hWθ, hVS]
    exact j.2
  have he_mem : entries[i.1][j.1] ∈ entries[i.1] := List.getElem_mem hj_len
  have he_len : entries[i.1][j.1].length = ψ.length := hdims.2.2.1 _ hrow_mem _ he_mem
  have hrow_ev : ((evalRingEntriesAtZ entries z).getD i.1 []).getD j.1 [] =
      evalRingEntryAtZ (entries[i.1][j.1]) z := by
    unfold evalRingEntriesAtZ
    have hi_map : i.1 < (entries.map (List.map fun e => evalRingEntryAtZ e z)).length := by
      simpa using hi_len
    rw [List.getD_eq_getElem _ _ hi_map, List.getElem_map]
    have hj_map : j.1 < (entries[i.1].map fun e => evalRingEntryAtZ e z).length := by
      simpa using hj_len
    rw [List.getD_eq_getElem _ _ hj_map, List.getElem_map]
  rw [hrow_ev, polyEvalC_evalRingEntryAtZ _ he_len z α]
  simp only [M, ringLinearMatrix, Matrix.of_apply,
    List.getD_eq_getElem _ _ hi_len, List.getD_eq_getElem _ _ hj_len]

end RankConverse

section Helpers

private lemma list_findSome_isSome_of_exists {α β : Type*} {f : α → Option β} :
    ∀ {l : List α}, (∃ a ∈ l, (f a).isSome = true) → (l.findSome? f).isSome = true
  | [], ⟨_, hmem, _⟩ => by cases hmem
  | hd :: tl, ⟨a, ha, hfa⟩ => by
    simp only [List.findSome?_cons]
    cases hhd : f hd with
    | some y => simp
    | none =>
      rcases List.mem_cons.1 ha with rfl | htl
      · rw [hhd] at hfa; simp at hfa
      · exact list_findSome_isSome_of_exists ⟨a, htl, hfa⟩

private lemma buildZ0ScanT_isSome_of_exists (testZ : List ℤ → Bool) (tBound : ℕ)
    (base sOut : List ℤ) :
    ∀ k ≤ tBound,
      (∃ t : ℕ, tBound - k < t ∧ t ≤ tBound ∧ testZ (addScaleZ (t : ℤ) sOut base) = true) →
      (buildZ0ScanT testZ tBound base sOut k).isSome = true
  | 0, _, ⟨t, ht1, ht2, _⟩ => by omega
  | k + 1, hk, ⟨t, ht1, ht2, hok⟩ => by
    unfold buildZ0ScanT
    dsimp only
    let t0 : ℕ := tBound - k
    by_cases htest : testZ (addScaleZ (t0 : ℤ) sOut base) = true
    · simp [t0, htest]
    · have hfl : testZ (addScaleZ (t0 : ℤ) sOut base) = false := Bool.eq_false_iff.2 htest
      simp only [t0, hfl, Bool.false_eq_true, ↓reduceIte]
      have hne : t ≠ t0 := fun heq => by subst heq; exact htest hok
      exact buildZ0ScanT_isSome_of_exists testZ tBound base sOut k (by omega)
        ⟨t, by omega, ht2, hok⟩

private lemma buildZ0ScanT_sound (testZ : List ℤ → Bool) (tBound : ℕ)
    (base sOut : List ℤ) {S : ℕ} (hbase : base.length = S) (hsOut : sOut.length = S) :
    ∀ k {res : List ℤ}, buildZ0ScanT testZ tBound base sOut k = some res →
      testZ res = true ∧ res.length = S
  | 0, res, h => by simp [buildZ0ScanT] at h
  | k + 1, res, h => by
    unfold buildZ0ScanT at h
    dsimp only at h
    split_ifs at h with htest
    · simp only [Option.some.injEq] at h
      subst h
      exact ⟨htest, by simp [addScaleZ, hbase, hsOut]⟩
    · exact buildZ0ScanT_sound testZ tBound base sOut hbase hsOut k h

private lemma addScaleZ_getD {S : ℕ} (c : ℤ) (u v : List ℤ)
    (hu : u.length = S) (hv : v.length = S) (s : Fin S) :
    (addScaleZ c u v).getD s.1 0 = c * u.getD s.1 0 + v.getD s.1 0 := by
  have hs : s.1 < (addScaleZ c u v).length := by simp [addScaleZ, hu, hv, s.2]
  rw [List.getD_eq_getElem _ _ hs]
  simp [addScaleZ]

private lemma sConePoint_val_eq_sPrimeIndices {inp : Orth2fGeomInput} {hv : ValidOrth2fQuad inp}
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    (i : Fin d.inp'.sReps.length) :
    (d.sConePoint hm3 0 i).1 = (sPrimeIndices inp d.ie d.jf).getD i.1 0 := by
  have hsp := sPrimeIndices_spec hv d.hie d.hjf
  have hi_sp : i.1 < (sPrimeIndices inp d.ie d.jf).length := by rw [hsp.2.2.1]; exact i.2
  have hsp_lt : (sPrimeIndices inp d.ie d.jf)[i.1] < inp.sReps.length :=
    hsp.2.1 _ (List.getElem_mem hi_sp)
  have h4 := hsp.2.2.2 i.1 hi_sp i.2
  have hie : d.ie < inp.sReps.length := d.hie
  have hjf : d.jf < inp.sReps.length := d.hjf
  let v : Fin (2 * inp.m₀) → F2qCarrier inp.ops := sVecAt inp ⟨(sPrimeIndices inp d.ie d.jf)[i.1], hsp_lt⟩
  have hv_mem : v ∈ perpSubmodule d.qs (vecToCarrier inp.sReps[d.ie] inp.ops)
      (vecToCarrier inp.sReps[d.jf] inp.ops) := by
    refine ⟨?_, ?_⟩
    · change d.qs.B (fun k => ⟨inp.sReps[d.ie] k⟩)
        (fun k => ⟨inp.sReps[(sPrimeIndices inp d.ie d.jf)[i.1]] k⟩) = 0
      exact (toChar2QuadSpace_B_eq_zero_iff hv.hops hF _ _).2 h4.1
    · change d.qs.B (fun k => ⟨inp.sReps[d.jf] k⟩)
        (fun k => ⟨inp.sReps[(sPrimeIndices inp d.ie d.jf)[i.1]] k⟩) = 0
      exact (toChar2QuadSpace_B_eq_zero_iff hv.hops hF _ _).2 h4.2.1
  have heV_eq : d.eV' ⟨v, hv_mem⟩ = d.sVecAt' i := by
    funext k
    apply F2qCarrier.ext
    change (v ((f2qVPerpBasis inp.ops inp.qMat inp.sReps[d.ie] inp.sReps[d.jf]).1.getD k.1
      ⟨0, by have := hv.hm_ge2; omega⟩)).val = (d.sVecAt' i k).val
    change inp.sReps[(sPrimeIndices inp d.ie d.jf)[i.1]] _ = d.inp'.sReps[i.1] k
    rw [h4.2.2]
  have hv_eq : v = (d.eV'.symm (d.sVecAt' i)).1 := by
    have hsym := congrArg (fun x => (d.eV'.symm x).1) heV_eq
    simpa using hsym
  have huns : d.hypUnsplit (0, 0, d.sVecAt' i) = (d.eV'.symm (d.sVecAt' i)).1 := by
    change d.hypSplit.symm (0, 0, d.sVecAt' i) = _
    change (0 : F2qCarrier inp.ops) • d.e₁ + (0 : F2qCarrier inp.ops) • d.f₁ +
      (d.eV'.symm (d.sVecAt' i)).1 = _
    simp
  have hsvec : sVecAt inp ⟨(sPrimeIndices inp d.ie d.jf)[i.1], hsp_lt⟩ =
      d.hypUnsplit (0, 0, d.sVecAt' i) := by
    rw [huns]; exact hv_eq
  have heq : (⟨(sPrimeIndices inp d.ie d.jf)[i.1], hsp_lt⟩ : Fin inp.sReps.length) =
      d.sConePoint hm3 0 i :=
    sRepOfVec_eq_iff hv hF ⟨1, one_ne_zero, by simpa using hsvec⟩ (d.sConePoint_prop hm3 0 i)
  have hval : (sPrimeIndices inp d.ie d.jf)[i.1] = (d.sConePoint hm3 0 i).1 :=
    congrArg Fin.val heq
  rw [List.getD_eq_getElem _ _ hi_sp]
  exact hval.symm

private lemma list_findIdx?_go_lt {α : Type*} {p : α → Bool} :
    ∀ (l : List α) (i idx : ℕ), List.findIdx?.go p l i = some idx →
      ∃ hlt : idx - i < l.length, i ≤ idx ∧ p (l[idx - i]) = true
  | [], _, _, h => by simp [List.findIdx?.go] at h
  | hd :: tl, i, idx, h => by
    simp only [List.findIdx?.go] at h
    split_ifs at h with hhd
    · simp only [Option.some.injEq] at h
      subst h
      exact ⟨by simp, le_refl _, by simpa [Nat.sub_self] using hhd⟩
    · obtain ⟨hlt, hle, hp⟩ := list_findIdx?_go_lt tl (i + 1) idx h
      have hsub : idx - i = (idx - (i + 1)) + 1 := by omega
      refine ⟨by simp; omega, by omega, ?_⟩
      simpa [hsub] using hp

private lemma list_findIdx?_some_lt {α : Type*} {p : α → Bool}
    {l : List α} {idx : ℕ} (h : l.findIdx? p = some idx) :
    ∃ hlt : idx < l.length, p (l[idx]) = true := by
  have hgo := list_findIdx?_go_lt l 0 idx h
  simpa using hgo

private lemma embedSPrime_getD_eq {inp : Orth2fGeomInput} {hv : ValidOrth2fQuad inp}
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    (z' : List ℤ) (_hz' : z'.length = d.inp'.sReps.length) (s : Fin inp.sReps.length) :
    ((embedSPrime (sPrimeIndices inp d.ie d.jf) inp.sReps.length z').getD s.1 0 : ℂ) =
      embedZeroCone d hm3 (fun i => (z'.getD i.1 0 : ℂ)) s := by
  have hsp := sPrimeIndices_spec hv d.hie d.hjf
  have hlen : (embedSPrime (sPrimeIndices inp d.ie d.jf) inp.sReps.length z').length =
      inp.sReps.length := by
    simp [embedSPrime]
  rw [List.getD_eq_getElem _ _ (by simp [hlen])]
  simp only [embedSPrime, List.getElem_map, List.getElem_range]
  cases hfi : (sPrimeIndices inp d.ie d.jf).findIdx? (· == s.1) with
  | some idx =>
    dsimp only
    obtain ⟨hlt, hsat⟩ := list_findIdx?_some_lt hfi
    have heq_idx : (sPrimeIndices inp d.ie d.jf)[idx] = s.1 := by
      simpa [beq_iff_eq] using hsat
    have hidx' : idx < d.inp'.sReps.length := hsp.2.2.1 ▸ hlt
    have hs_eq : s = d.sConePoint hm3 0 ⟨idx, hidx'⟩ := Fin.ext (by
      rw [sConePoint_val_eq_sPrimeIndices d hm3 ⟨idx, hidx'⟩, List.getD_eq_getElem _ _ hlt]
      exact heq_idx.symm)
    rw [hs_eq, embedZeroCone_cone0]
  | none =>
    dsimp only
    rw [Int.cast_zero]
    symm
    rcases em (d.sOutPred s) with hs_out | hs_perp
    · have hu : d.sOutPoint (d.sOutEquiv ⟨s, hs_out⟩) = s :=
        congrArg Subtype.val (d.sOutEquiv.symm_apply_apply ⟨s, hs_out⟩)
      rw [← hu, embedZeroCone_out]
    · rcases d.sPerp_split hm3 hs_perp with rfl | ⟨c, s', rfl⟩
      · exact embedZeroCone_e1 d hm3 _
      · by_cases hc : c = 0
        · subst hc
          exfalso
          have hval : (d.sConePoint hm3 0 s').1 ∈ sPrimeIndices inp d.ie d.jf := by
            rw [sConePoint_val_eq_sPrimeIndices d hm3 s',
              List.getD_eq_getElem _ _ (hsp.2.2.1.symm ▸ s'.2)]
            exact List.getElem_mem _
          have hnone := List.findIdx?_eq_none_iff.1 hfi _ hval
          simp at hnone
        · exact embedZeroCone_cone_ne d hm3 _ hc s'

private lemma buildZ0ScanT_list_spec (testZ : List ℤ → Bool) (tBound : ℕ)
    (base sOut : List ℤ) {S : ℕ} (hbase : base.length = S) (hsOut : sOut.length = S)
    {k : ℕ} {res : List ℤ} (h : buildZ0ScanT testZ tBound base sOut k = some res) :
    testZ res = true ∧ res.length = S :=
  buildZ0ScanT_sound testZ tBound base sOut hbase hsOut k h

private lemma orth_dims_bounds_for_witness {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    (hm_cases : 3 ≤ inp.m₀ ∨ (inp.m₀ = 2 ∧ inp.ε = 1)) :
    let d₀ := (orthD0 inp.m₀ inp.q inp.ε).toNat
    let dS := (orthDS inp.m₀ inp.q inp.ε).toNat
    d₀ + dS ≤ inp.sReps.length ∧
      (inp.m₀ = 2 → inp.ε = 1 → inp.q ^ 2 + 1 ≤ min ((d₀ + dS) + 1) (2 * inp.sReps.length + 1)) := by
  have hdims := orth_dims_le_S hm_cases hv.hq_ge2 hv.hε
  obtain ⟨_, hsum⟩ := orth_dim_identities inp.m₀ inp.q inp.ε hv.hε hv.hm_ge2 hv.hq_ge2
  have hScard : (inp.sReps.length : ℤ) = orthSCard inp.m₀ inp.q inp.ε := hv.sReps_length_eq
  have hd0dS : (orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat ≤
      inp.sReps.length := by
    have h0 : 0 ≤ orthD0 inp.m₀ inp.q inp.ε := hdims.1
    have h1 : 0 ≤ orthDS inp.m₀ inp.q inp.ε := hdims.2.1
    omega
  refine ⟨hd0dS, fun hm2 hε => ?_⟩
  conv at hScard => rhs; rw [hm2, hε]
  rw [hm2, hε] at hdims
  have hD0_mul := orthD0_mul_add_one 2 inp.q 1 (Or.inl rfl) (by omega)
  have hDS_mul := orthDS_mul_sq_sub_one 2 inp.q 1 (Or.inl rfl) (by omega)
  have hS_mul := orthSCard_mul_sub_one 2 inp.q 1 (Or.inl rfl) (by omega) hv.hq_ge2
  have hq1 : (inp.q : ℤ) + 1 ≠ 0 := by have := hv.hq_ge2; omega
  have hqsub1 : (inp.q : ℤ) - 1 ≠ 0 := by have := hv.hq_ge2; omega
  have hqsq1 : (inp.q : ℤ) ^ 2 - 1 ≠ 0 := by nlinarith [hv.hq_ge2]
  have hd0_val : orthD0 2 inp.q 1 = ((inp.q : ℤ) - 1) ^ 2 := by
    apply mul_right_cancel₀ hq1
    rw [hD0_mul]; ring
  have hdS_val : orthDS 2 inp.q 1 = 2 * (inp.q : ℤ) := by
    apply mul_right_cancel₀ hqsq1
    rw [hDS_mul]; ring
  have hS_val : orthSCard 2 inp.q 1 = ((inp.q : ℤ) + 1) ^ 2 := by
    apply mul_right_cancel₀ hqsub1
    rw [hS_mul]; ring
  have hD_val : (orthD0 2 inp.q 1).toNat + (orthDS 2 inp.q 1).toNat = inp.q ^ 2 + 1 := by
    have : ((orthD0 2 inp.q 1).toNat + (orthDS 2 inp.q 1).toNat : ℤ) = (inp.q : ℤ) ^ 2 + 1 := by
      have h0 : 0 ≤ orthD0 2 inp.q 1 := hdims.1
      have h1 : 0 ≤ orthDS 2 inp.q 1 := hdims.2.1
      rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h1, hd0_val, hdS_val]
      ring
    exact_mod_cast this
  have hS_nat : inp.sReps.length = (inp.q + 1) ^ 2 := by
    have : (inp.sReps.length : ℤ) = ((inp.q : ℤ) + 1) ^ 2 := by rw [hScard, hS_val]
    exact_mod_cast this
  refine le_min ?_ ?_
  · conv_rhs => rw [hm2, hε]
    rw [hD_val]
    omega
  · rw [hS_nat]
    nlinarith [hv.hq_ge2]

end Helpers

section Completeness

private lemma addScaleZ_length (c : ℤ) (u v : List ℤ) :
    (addScaleZ c u v).length = max u.length v.length := by
  simp [addScaleZ]

private lemma buildZ0O6Minus_sound (inp : Orth2fGeomInput) (testZ : List ℤ → Bool)
    (tBound : ℕ) {res : List ℤ} (hres : buildZ0O6Minus inp testZ tBound = some res) :
    testZ res = true ∧ res.length = inp.sReps.length := by
  have hunit_len : ∀ idx, ((List.range inp.sReps.length).map fun k =>
      if k == idx then (1 : ℤ) else 0).length = inp.sReps.length := fun _ => by simp
  have hfindSome : ∀ {α β : Type} {f : α → Option β} {l : List α} {b : β},
      l.findSome? f = some b → ∃ a ∈ l, f a = some b := by
    intro α β f l b h
    induction l with
    | nil => simp at h
    | cons hd tl ih =>
      simp only [List.findSome?_cons] at h
      cases hhd : f hd with
      | none => rw [hhd] at h; rcases ih h with ⟨a, ha, hfa⟩; exact ⟨a, List.mem_cons_of_mem _ ha, hfa⟩
      | some y => rw [hhd] at h; simp only [Option.some.injEq] at h; subst h; exact ⟨hd, List.mem_cons_self, hhd⟩
  unfold buildZ0O6Minus at hres
  dsimp only at hres
  cases hp : findHyperbolicPairs inp.ops inp.qMat inp.sReps inp.m₀ with
  | nil => rw [hp] at hres; simp at hres
  | cons p0_pair rest_pairs =>
    rw [hp] at hres; dsimp only at hres
    have htry : ∀ (tB q0 q1 q2 v1 v2 : ℕ) (s1 s2 u v : ℤ) (res' : List ℤ),
        buildZ0ScanT testZ tB
          (addScaleZ 1 ((List.range inp.sReps.length).map fun k => if k == q0 then 1 else 0)
            (addScaleZ u ((List.range inp.sReps.length).map fun k => if k == q1 then 1 else 0)
              (addScaleZ v ((List.range inp.sReps.length).map fun k => if k == q2 then 1 else 0)
                (addScaleZ s1 ((List.range inp.sReps.length).map fun k => if k == v1 then 1 else 0)
                  (addScaleZ s2 ((List.range inp.sReps.length).map fun k => if k == v2 then 1 else 0)
                    (List.replicate inp.sReps.length 0))))))
          (buildSOutVec inp.ops inp.qMat inp.sReps p0_pair.1) tB = some res' →
        testZ res' = true ∧ res'.length = inp.sReps.length := by
      intro tB q0 q1 q2 v1 v2 s1 s2 u v res' hscan
      have hbase_len : (addScaleZ 1 ((List.range inp.sReps.length).map fun k => if k == q0 then 1 else 0)
          (addScaleZ u ((List.range inp.sReps.length).map fun k => if k == q1 then 1 else 0)
            (addScaleZ v ((List.range inp.sReps.length).map fun k => if k == q2 then 1 else 0)
              (addScaleZ s1 ((List.range inp.sReps.length).map fun k => if k == v1 then 1 else 0)
                (addScaleZ s2 ((List.range inp.sReps.length).map fun k => if k == v2 then 1 else 0)
                  (List.replicate inp.sReps.length 0)))))).length = inp.sReps.length := by
        simp [addScaleZ_length]
      have hsOut_len : (buildSOutVec inp.ops inp.qMat inp.sReps p0_pair.1).length = inp.sReps.length := by
        simp [buildSOutVec]
      exact buildZ0ScanT_sound testZ tB _ _ hbase_len hsOut_len tB hscan
    cases hfast1 : List.findSome? _ _ with
    | some z =>
      rw [hfast1] at hres; simp only [Option.some.injEq] at hres; subst hres
      obtain ⟨_, _, hw⟩ := hfindSome hfast1
      exact htry (min 1 tBound) _ _ _ _ _ 1 1 2 3 z hw
    | none =>
      rw [hfast1] at hres
      cases hfast : List.findSome? _ _ with
      | some z =>
        rw [hfast] at hres; simp only [Option.some.injEq] at hres; subst hres
        obtain ⟨_, _, hw⟩ := hfindSome hfast
        exact htry tBound _ _ _ _ _ 1 1 2 3 z hw
      | none =>
        rw [hfast] at hres
        obtain ⟨v1, _, hv1⟩ := hfindSome hres
        obtain ⟨v2, _, hv2⟩ := hfindSome hv1
        obtain ⟨q0, _, hq0⟩ := hfindSome hv2
        obtain ⟨q1, _, hq1⟩ := hfindSome hq0
        obtain ⟨q2, _, hq2⟩ := hfindSome hq1
        obtain ⟨sp, _, hsp_w⟩ := hfindSome hq2
        obtain ⟨t2, _, ht2_w⟩ := hfindSome hsp_w
        exact htry tBound q0 q1 q2 v1 v2 sp.1 sp.2 (Int.ofNat t2) (Int.ofNat (t2 * t2)) res ht2_w

theorem buildZ0WitnessRec_sound :
    ∀ (fuel : ℕ) {S : ℕ} (inp : Orth2fGeomInput) (ψ : List ℤ)
      (entries : List (List (List (ℤ × List (ℤ × Fin S))))) (D : ℕ) {z₀ : List ℤ},
      buildZ0WitnessRec fuel inp ψ entries D = some z₀ →
      z₀.length = inp.sReps.length ∧
        matRankCyc (ψ ++ [1]) D (evalRingEntriesAtZ entries z₀) = D := by
  intro fuel
  induction fuel with
  | zero => intro S inp ψ entries D z₀ h; simp [buildZ0WitnessRec] at h
  | succ fuel ih =>
    intro S inp ψ entries D z₀ h
    unfold buildZ0WitnessRec at h
    dsimp only at h
    set nS := inp.sReps.length
    set tLim := min (D + 1) (2 * nS + 1)
    have hunit_len : ∀ idx, ((List.range nS).map fun k => if k == idx then (1 : ℤ) else 0).length = nS := by
      intro idx; simp
    have hsOut_len : ∀ ie, (buildSOutVec inp.ops inp.qMat inp.sReps ie).length = nS := by
      intro ie; simp [buildSOutVec, nS]
    split_ifs at h with h2 h3
    · cases hp : findHyperbolicPairs inp.ops inp.qMat inp.sReps inp.m₀ with
      | nil => rw [hp] at h; simp at h
      | cons p0_pair _ =>
        rw [hp] at h; dsimp only at h
        have hs := buildZ0ScanT_sound _ tLim _ _ (hunit_len _) (hsOut_len p0_pair.1) tLim h
        exact ⟨hs.2, by simpa [decide_eq_true_eq, beq_iff_eq] using hs.1⟩
    · have hs := buildZ0O6Minus_sound inp _ tLim h
      exact ⟨hs.2, by simpa [decide_eq_true_eq, beq_iff_eq] using hs.1⟩
    · cases hp : findHyperbolicPairs inp.ops inp.qMat inp.sReps inp.m₀ with
      | nil => rw [hp] at h; simp at h
      | cons p0_pair _ =>
        rw [hp] at h; dsimp only at h
        cases hW : buildWThetaBlock (inducedHyperbolicSubInput inp p0_pair.1 p0_pair.2) with
        | none => rw [hW] at h; simp at h
        | some Wθ' =>
          rw [hW] at h; dsimp only at h
          cases hrec : buildZ0WitnessRec fuel (inducedHyperbolicSubInput inp p0_pair.1 p0_pair.2) ψ _ _ with
          | none => rw [hrec] at h; simp at h
          | some z' =>
            rw [hrec] at h; dsimp only at h
            have hemb_len : (embedSPrime (sPrimeIndices inp p0_pair.1 p0_pair.2) nS z').length = nS := by
              simp [embedSPrime]
            have hs := buildZ0ScanT_sound _ tLim _ _ hemb_len (hsOut_len p0_pair.1) tLim h
            exact ⟨hs.2, by simpa [decide_eq_true_eq, beq_iff_eq] using hs.1⟩

private lemma exists_cycPsi_root (q : ℕ) (hq : 2 ≤ q) (hqeven : 2 ∣ q) :
    let p₀ := smallestOddPrimeDiv (q + 1)
    ∃ α : ℂ, p₀.Prime ∧ Irreducible (toPolyQ ((cycPsi p₀ ++ [1]).map fun z : ℤ => (z : ℚ))) ∧
      polyEvalC ((cycPsi p₀ ++ [1]).map fun z : ℤ => (z : ℚ)) α = 0 ∧
      Polynomial.aeval α (monicPolyOfList (cycPsi p₀)) = 0 ∧ 1 ≤ (cycPsi p₀).length := by
  intro p₀
  have hp3 := three_le_smallestOddPrimeDiv_add_one hq hqeven
  have hp₀ : p₀.Prime := smallestOddPrimeDiv_prime (by omega)
  have hirr : Irreducible (toPolyQ ((cycPsi p₀ ++ [1]).map fun z : ℤ => (z : ℚ))) :=
    irreducible_toPolyQ_cycPsi hp₀
  have hlen : 2 ≤ (cycPsi p₀).length := two_le_buildPsi_length hq hqeven
  have hnat_pos : 0 < ((monicPolyOfList (cycPsi p₀)).map (Int.castRingHom ℂ)).natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective,
      ← Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective]
    exact (irreducible_cycPsi hp₀).natDegree_pos
  have hp_ne : (monicPolyOfList (cycPsi p₀)).map (Int.castRingHom ℂ) ≠ 0 := fun h => by
    simp [h] at hnat_pos
  have hdeg_ne : ((monicPolyOfList (cycPsi p₀)).map (Int.castRingHom ℂ)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hp_ne]
    exact Nat.cast_ne_zero.2 hnat_pos.ne'
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root
    ((monicPolyOfList (cycPsi p₀)).map (Int.castRingHom ℂ)) hdeg_ne
  have hα : Polynomial.aeval α (monicPolyOfList (cycPsi p₀)) = 0 := by
    simpa [Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.aeval_def] using hα_root
  have hroot : polyEvalC ((cycPsi p₀ ++ [1]).map fun z : ℤ => (z : ℚ)) α = 0 :=
    (polyEvalC_cycPsi_eq_zero_iff hp₀.one_le α).2 hα
  exact ⟨α, hp₀, hirr, hroot, hα, by omega⟩

private lemma buildZ0WitnessRec_isSome_o4p (fuel : ℕ) (inp : Orth2fGeomInput)
    (hv : ValidOrth2fGeomInput inp) (Wθ : List (List (List ℤ)))
    (hWθ_eq : buildWThetaBlock inp = some Wθ) (h2 : inp.m₀ = 2 ∧ inp.ε = 1) :
    let d₀ := (orthD0 inp.m₀ inp.q inp.ε).toNat
    let dS := (orthDS inp.m₀ inp.q inp.ε).toNat
    let n1Vecs := enumN1Vecs inp.ops inp.qMat
    let transvAct := buildTransvAct inp.ops inp.qMat n1Vecs
      (fun s : Fin inp.sReps.length => inp.sReps.getD s.1 (fun _ => inp.ops.zero))
    let entries := mProjKSNRingEntries (buildPsi inp.q).length inp.sReps.length
      n1Vecs.length transvAct (buildB1Block inp) Wθ (buildVSBlock inp)
    (buildZ0WitnessRec (fuel + 1) inp (buildPsi inp.q) entries (d₀ + dS)).isSome = true := by
  classical
  intro d₀ dS n1Vecs transvAct entries
  letI : Field (F2qCarrier inp.ops) := F2qOps.toField inp.ops hv.hops
  haveI : CharP (F2qCarrier inp.ops) 2 := f2qCarrier_charP inp.ops hv.hops rfl
  let d := mkHypSplitData hv.toValidOrth2fQuad rfl
  obtain ⟨α, hp₀, hirr, hroot, hα, hψ_pos⟩ := exists_cycPsi_root inp.q hv.hq_ge2 hv.hq_even
  have hWθ_get : Wθ = (buildWThetaBlock inp).get (buildWThetaBlock_isSome hv.toValidOrth2fQuad) := by
    have : some Wθ = some ((buildWThetaBlock inp).get (buildWThetaBlock_isSome hv.toValidOrth2fQuad)) := by
      rw [← hWθ_eq]; simp
    exact Option.some.inj this
  have hdims := orth_dims_bounds_for_witness hv hv.hm_bridge
  have hW_len : Wθ.length = d₀ := by
    rw [hWθ_get]; exact (buildWThetaBlock_spec hv.toValidOrth2fQuad hp₀ hα).1
  have hsrg := hv.b1_vs_srg_spec
  have hB₁_len : (buildB1Block inp).length = d₀ + dS := hsrg.1
  have hVS_len : (buildVSBlock inp).length = dS := hsrg.2.1
  have hinv : ∀ w s, transvAct w (transvAct w s) = s := fun w s => by
    have htb := (checkTransvInv_iff _).1 hv.toValidOrth2fQuad.checkTransvInv_true w s
    simpa [transvAct, buildTransvActFromTable_eq] using htb
  unfold buildZ0WitnessRec
  dsimp only
  set tLim := min ((d₀ + dS) + 1) (2 * inp.sReps.length + 1)
  have h2b : (inp.m₀ == 2 && inp.ε == 1) = true := by simp [h2]
  rw [if_pos h2b, d.hfp]
  dsimp only
  obtain ⟨t, ht, hdet⟩ := o4p_mProjKSNMatrix_nonvanishing_of inp hv h2.1 h2.2 α hp₀ hα rfl d
  have ht_mem := Finset.mem_Icc.1 ht
  have htLim : inp.q ^ 2 + 1 ≤ tLim := hdims.2 h2.1 h2.2
  refine buildZ0ScanT_isSome_of_exists _ tLim _ _ tLim (le_refl _) ⟨t, by omega, by omega, ?_⟩
  simp only [decide_eq_true_eq, beq_iff_eq]
  refine matRankCyc_mProjKSNMatrix_eq_of_det_ne_zero hirr hψ_pos transvAct hinv
    (buildB1Block inp) Wθ (buildVSBlock inp) hB₁_len hW_len hVS_len _ hroot ?_
  rw [hWθ_get]
  have hz_eq : (fun s : Fin inp.sReps.length =>
        ((addScaleZ (t : ℤ) (buildSOutVec inp.ops inp.qMat inp.sReps d.ie)
          ((List.range inp.sReps.length).map fun k =>
            if k = (sPrimeIndices inp d.ie d.jf).getD 0 0 then 1 else 0)).getD s.1 0 : ℂ)) =
      (fun s : Fin inp.sReps.length =>
        (t : ℂ) * (if d.sOutPred s then 1 else 0) +
          (if s.1 = (sPrimeIndices inp d.ie d.jf).getD 0 0 then 1 else 0)) := by
    funext s
    have hunit_len : ((List.range inp.sReps.length).map fun k =>
        if k = (sPrimeIndices inp d.ie d.jf).getD 0 0 then (1 : ℤ) else 0).length =
        inp.sReps.length := by simp
    have hsOut_len : (buildSOutVec inp.ops inp.qMat inp.sReps d.ie).length =
        inp.sReps.length := by simp [buildSOutVec]
    rw [addScaleZ_getD _ _ _ hsOut_len hunit_len s]
    push_cast
    rw [d.buildSOutVec_entry_eq s]
    congr 1
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  have hksn : transvAct = HypSplitData.ksnTransvAct inp := by
    funext w s
    exact (buildTransvActFromTable_eq inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat) _ w s).symm
  rw [hz_eq, hksn]
  exact hdet

private lemma buildZ0WitnessRec_isSome_o6m (fuel : ℕ) (inp : Orth2fGeomInput)
    (hv : ValidOrth2fGeomInput inp) (Wθ : List (List (List ℤ)))
    (hWθ_eq : buildWThetaBlock inp = some Wθ)
    (h2 : ¬(inp.m₀ = 2 ∧ inp.ε = 1)) (h3 : inp.m₀ = 3 ∧ inp.ε = -1) :
    let d₀ := (orthD0 inp.m₀ inp.q inp.ε).toNat
    let dS := (orthDS inp.m₀ inp.q inp.ε).toNat
    let n1Vecs := enumN1Vecs inp.ops inp.qMat
    let transvAct := buildTransvAct inp.ops inp.qMat n1Vecs
      (fun s : Fin inp.sReps.length => inp.sReps.getD s.1 (fun _ => inp.ops.zero))
    let entries := mProjKSNRingEntries (buildPsi inp.q).length inp.sReps.length
      n1Vecs.length transvAct (buildB1Block inp) Wθ (buildVSBlock inp)
    (buildZ0WitnessRec (fuel + 1) inp (buildPsi inp.q) entries (d₀ + dS)).isSome = true := by
  classical
  intro d₀ dS n1Vecs transvAct entries
  letI : Field (F2qCarrier inp.ops) := F2qOps.toField inp.ops hv.hops
  haveI : CharP (F2qCarrier inp.ops) 2 := f2qCarrier_charP inp.ops hv.hops rfl
  let d := mkHypSplitData hv.toValidOrth2fQuad rfl
  obtain ⟨α, hp₀, hirr, hroot, hα, hψ_pos⟩ := exists_cycPsi_root inp.q hv.hq_ge2 hv.hq_even
  have hWθ_get : Wθ = (buildWThetaBlock inp).get (buildWThetaBlock_isSome hv.toValidOrth2fQuad) := by
    have : some Wθ = some ((buildWThetaBlock inp).get (buildWThetaBlock_isSome hv.toValidOrth2fQuad)) := by
      rw [← hWθ_eq]; simp
    exact Option.some.inj this
  have hW_len : Wθ.length = d₀ := by
    rw [hWθ_get]; exact (buildWThetaBlock_spec hv.toValidOrth2fQuad hp₀ hα).1
  have hsrg := hv.b1_vs_srg_spec
  have hB₁_len : (buildB1Block inp).length = d₀ + dS := hsrg.1
  have hVS_len : (buildVSBlock inp).length = dS := hsrg.2.1
  have hinv : ∀ w s, transvAct w (transvAct w s) = s := fun w s => by
    have htb := (checkTransvInv_iff _).1 hv.toValidOrth2fQuad.checkTransvInv_true w s
    simpa [transvAct, buildTransvActFromTable_eq] using htb
  unfold buildZ0WitnessRec
  dsimp only
  set tLim := min ((d₀ + dS) + 1) (2 * inp.sReps.length + 1)
  have h2b : (inp.m₀ == 2 && inp.ε == 1) = false := by
    simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; tauto
  have h3b : (inp.m₀ == 3 && inp.ε == -1) = true := by simp [h3]
  rw [if_neg (by simp [h2b]), if_pos h3b]
  obtain ⟨p₀, p₁, p₂, t₂, s₁, s₂, v₁, v₂, t, ht, hv₁_out, hv₂_out, ht₂_Icc, hdet⟩ :=
    o6m_mProjKSNMatrix_nonvanishing_of inp hv h3.1 h3.2 α hp₀ hα rfl d
  have ht_mem := Finset.mem_Icc.1 ht
  have ht2_mem := Finset.mem_Icc.1 ht₂_Icc
  have hS_card : (inp.sReps.length : ℤ) = orthSCard 3 inp.q (-1) := by
    have hs := hv.sReps_length_eq
    conv at hs => rhs; rw [h3.1, h3.2]
    exact hs
  have hS_val : orthSCard 3 inp.q (-1) = ((inp.q : ℤ) ^ 3 + 1) * ((inp.q : ℤ) + 1) := by
    have hSm := orthSCard_mul_sub_one 3 inp.q (-1) (Or.inr rfl) (by omega) hv.hq_ge2
    have hqsub : (inp.q : ℤ) - 1 ≠ 0 := by have := hv.hq_ge2; omega
    apply mul_right_cancel₀ hqsub
    rw [hSm]; ring
  have hS_nat : inp.sReps.length = (inp.q ^ 3 + 1) * (inp.q + 1) := by
    have : (inp.sReps.length : ℤ) = ((inp.q : ℤ) ^ 3 + 1) * ((inp.q : ℤ) + 1) := by
      rw [hS_card, hS_val]
    exact_mod_cast this
  have hD_val : d₀ + dS = inp.q ^ 4 + inp.q ^ 2 + 1 := by
    have hdims6 := orth_dims_le_S (m₀ := 3) (q := inp.q) (ε := -1) (Or.inl (by decide))
      hv.hq_ge2 (Or.inr rfl)
    have hD0m := orthD0_mul_add_one 3 inp.q (-1) (Or.inr rfl) (by omega)
    have hDSm := orthDS_mul_sq_sub_one 3 inp.q (-1) (Or.inr rfl) (by omega)
    have hq1 : (inp.q : ℤ) + 1 ≠ 0 := by have := hv.hq_ge2; omega
    have hqsq1 : (inp.q : ℤ) ^ 2 - 1 ≠ 0 := by nlinarith [hv.hq_ge2]
    have hd0v : orthD0 3 inp.q (-1) = ((inp.q : ℤ) ^ 2 + 1) * ((inp.q : ℤ) ^ 2 - inp.q + 1) := by
      apply mul_right_cancel₀ hq1; rw [hD0m]; ring
    have hdSv : orthDS 3 inp.q (-1) = (inp.q : ℤ) * ((inp.q : ℤ) ^ 2 - inp.q + 1) := by
      apply mul_right_cancel₀ hqsq1; rw [hDSm]; ring
    have hd0_eq : d₀ = (orthD0 3 inp.q (-1)).toNat := by dsimp only [d₀]; rw [h3.1, h3.2]
    have hdS_eq : dS = (orthDS 3 inp.q (-1)).toNat := by dsimp only [dS]; rw [h3.1, h3.2]
    have hz_eq : ((d₀ + dS : ℕ) : ℤ) = (inp.q : ℤ) ^ 4 + (inp.q : ℤ) ^ 2 + 1 := by
      rw [Nat.cast_add, hd0_eq, hdS_eq, Int.toNat_of_nonneg hdims6.1,
        Int.toNat_of_nonneg hdims6.2.1, hd0v, hdSv]
      ring
    exact_mod_cast hz_eq
  have htLim_o6m : inp.q ^ 4 ≤ tLim := by
    dsimp only [tLim]
    rw [hD_val, hS_nat]
    apply le_min
    · nlinarith [hv.hq_ge2]
    · nlinarith [hv.hq_ge2]
  have ht2_sq : t₂ * t₂ ≤ 4 * inp.sReps.length := by
    rw [hS_nat]
    have hq2 := hv.hq_ge2
    have hsq1 : t₂ * t₂ ≤ (2 * inp.q ^ 2 + 1) * (2 * inp.q ^ 2 + 1) :=
      Nat.mul_le_mul ht2_mem.2 ht2_mem.2
    have hq3_ge : 4 * inp.q ^ 2 + 1 ≤ 4 * inp.q ^ 3 + 4 * inp.q + 4 := by
      nlinarith
    nlinarith
  unfold buildZ0O6Minus
  dsimp only
  rw [d.hfp]
  dsimp only
  split
  · simp
  · split
    · simp
    · have hsp := sPrimeIndices_spec hv.toValidOrth2fQuad d.hie d.hjf
      have hp0_lt : p₀.1 < (sPrimeIndices inp d.ie d.jf).length := hsp.2.2.1.symm ▸ p₀.2
      have hp1_lt : p₁.1 < (sPrimeIndices inp d.ie d.jf).length := hsp.2.2.1.symm ▸ p₁.2
      have hp2_lt : p₂.1 < (sPrimeIndices inp d.ie d.jf).length := hsp.2.2.1.symm ▸ p₂.2
      refine list_findSome_isSome_of_exists ⟨v₁.1, List.mem_range.2 v₁.2, ?_⟩
      refine list_findSome_isSome_of_exists ⟨v₂.1, List.mem_range.2 v₂.2, ?_⟩
      refine list_findSome_isSome_of_exists
        ⟨(sPrimeIndices inp d.ie d.jf)[p₀.1], List.getElem_mem hp0_lt, ?_⟩
      refine list_findSome_isSome_of_exists
        ⟨(sPrimeIndices inp d.ie d.jf)[p₁.1], List.getElem_mem hp1_lt, ?_⟩
      refine list_findSome_isSome_of_exists
        ⟨(sPrimeIndices inp d.ie d.jf)[p₂.1], List.getElem_mem hp2_lt, ?_⟩
      have hs_mem : (((s₁.1 : ℤ), (s₂.1 : ℤ)) : ℤ × ℤ) ∈
          ([(1, 1), (1, 0), (0, 1), (0, 0)] : List (ℤ × ℤ)) := by
        fin_cases s₁ <;> fin_cases s₂ <;> simp
      refine list_findSome_isSome_of_exists ⟨((s₁.1 : ℤ), (s₂.1 : ℤ)), hs_mem, ?_⟩
      have ht2_mem_cands : t₂ ∈ ((List.range (2 * inp.q ^ 2 + 1)).map (· + 1)).filter
          (fun k => k * k ≤ 4 * inp.sReps.length) := by
        rw [List.mem_filter]
        refine ⟨List.mem_map.2 ⟨t₂ - 1, List.mem_range.2 (by omega), by omega⟩, ?_⟩
        simpa [decide_eq_true_eq] using ht2_sq
      refine list_findSome_isSome_of_exists ⟨t₂, ht2_mem_cands, ?_⟩
      refine buildZ0ScanT_isSome_of_exists _ tLim _ _ tLim (le_refl _)
        ⟨t, by omega, by omega, ?_⟩
      simp only [decide_eq_true_eq, beq_iff_eq]
      refine matRankCyc_mProjKSNMatrix_eq_of_det_ne_zero hirr hψ_pos transvAct hinv
        (buildB1Block inp) Wθ (buildVSBlock inp) hB₁_len hW_len hVS_len _ hroot ?_
      have hunit_len : ∀ idx, ((List.range inp.sReps.length).map fun k =>
          if k = idx then (1 : ℤ) else 0).length = inp.sReps.length := fun _ => by simp
      have hsOut_len : (buildSOutVec inp.ops inp.qMat inp.sReps d.ie).length =
          inp.sReps.length := by simp [buildSOutVec]
      have hrep_len : (List.replicate inp.sReps.length (0 : ℤ)).length = inp.sReps.length := by
        simp
      have hunit_get : ∀ (idx : ℕ) (s : Fin inp.sReps.length),
          (((List.range inp.sReps.length).map fun k => if k = idx then (1 : ℤ) else 0).getD s.1 0 : ℂ) =
            if s.1 = idx then 1 else 0 := fun idx s => by
        rw [List.getD_eq_getElem _ _ (by simp [s.2])]
        simp
      have hz_eq : (fun s : Fin inp.sReps.length =>
            ((addScaleZ (t : ℤ) (buildSOutVec inp.ops inp.qMat inp.sReps d.ie)
              (addScaleZ 1 ((List.range inp.sReps.length).map fun k =>
                  if k = (sPrimeIndices inp d.ie d.jf)[p₀.1] then 1 else 0)
                (addScaleZ (Int.ofNat t₂) ((List.range inp.sReps.length).map fun k =>
                    if k = (sPrimeIndices inp d.ie d.jf)[p₁.1] then 1 else 0)
                  (addScaleZ (Int.ofNat (t₂ * t₂)) ((List.range inp.sReps.length).map fun k =>
                      if k = (sPrimeIndices inp d.ie d.jf)[p₂.1] then 1 else 0)
                    (addScaleZ (s₁.1 : ℤ) ((List.range inp.sReps.length).map fun k =>
                        if k = v₁.1 then 1 else 0)
                      (addScaleZ (s₂.1 : ℤ) ((List.range inp.sReps.length).map fun k =>
                          if k = v₂.1 then 1 else 0)
                        (List.replicate inp.sReps.length 0))))))).getD s.1 0 : ℂ)) =
          (fun s : Fin inp.sReps.length =>
            (((((t : ℂ) * (if d.sOutPred s then 1 else 0) +
              ((s₁.1 : ℕ) : ℂ) * (if s = v₁ then 1 else 0)) +
              ((s₂.1 : ℕ) : ℂ) * (if s = v₂ then 1 else 0)) +
              (if s = d.sConePoint (by omega) 0 p₀ then 1 else 0)) +
              (t₂ : ℂ) * (if s = d.sConePoint (by omega) 0 p₁ then 1 else 0)) +
              ((t₂ : ℂ) ^ 2) * (if s = d.sConePoint (by omega) 0 p₂ then 1 else 0)) := by
        funext s
        have hm3_in : 3 ≤ inp.m₀ := by omega
        have hp0_eq : (sPrimeIndices inp d.ie d.jf)[p₀.1] = (d.sConePoint hm3_in 0 p₀).1 := by
          rw [sConePoint_val_eq_sPrimeIndices d hm3_in p₀, List.getD_eq_getElem _ _ hp0_lt]
        have hp1_eq : (sPrimeIndices inp d.ie d.jf)[p₁.1] = (d.sConePoint hm3_in 0 p₁).1 := by
          rw [sConePoint_val_eq_sPrimeIndices d hm3_in p₁, List.getD_eq_getElem _ _ hp1_lt]
        have hp2_eq : (sPrimeIndices inp d.ie d.jf)[p₂.1] = (d.sConePoint hm3_in 0 p₂).1 := by
          rw [sConePoint_val_eq_sPrimeIndices d hm3_in p₂, List.getD_eq_getElem _ _ hp2_lt]
        let u0 := addScaleZ (s₂.1 : ℤ) ((List.range inp.sReps.length).map fun k =>
          if k = v₂.1 then 1 else 0) (List.replicate inp.sReps.length 0)
        have hL0 : u0.length = inp.sReps.length := by simp [u0, addScaleZ]
        let u1 := addScaleZ (s₁.1 : ℤ) ((List.range inp.sReps.length).map fun k =>
          if k = v₁.1 then 1 else 0) u0
        have hL1 : u1.length = inp.sReps.length := by simp [u1, addScaleZ, hL0]
        let u2 := addScaleZ (Int.ofNat (t₂ * t₂)) ((List.range inp.sReps.length).map fun k =>
          if k = (sPrimeIndices inp d.ie d.jf)[p₂.1] then 1 else 0) u1
        have hL2 : u2.length = inp.sReps.length := by simp [u2, addScaleZ, hL1]
        let u3 := addScaleZ (Int.ofNat t₂) ((List.range inp.sReps.length).map fun k =>
          if k = (sPrimeIndices inp d.ie d.jf)[p₁.1] then 1 else 0) u2
        have hL3 : u3.length = inp.sReps.length := by simp [u3, addScaleZ, hL2]
        let u4 := addScaleZ 1 ((List.range inp.sReps.length).map fun k =>
          if k = (sPrimeIndices inp d.ie d.jf)[p₀.1] then 1 else 0) u3
        have hL4 : u4.length = inp.sReps.length := by simp [u4, addScaleZ, hL3]
        rw [addScaleZ_getD _ _ _ hsOut_len hL4 s, addScaleZ_getD _ _ _ (hunit_len _) hL3 s,
          addScaleZ_getD _ _ _ (hunit_len _) hL2 s, addScaleZ_getD _ _ _ (hunit_len _) hL1 s,
          addScaleZ_getD _ _ _ (hunit_len _) hL0 s, addScaleZ_getD _ _ _ (hunit_len _) hrep_len s]
        push_cast
        rw [d.buildSOutVec_entry_eq s, hunit_get _ s, hunit_get _ s, hunit_get _ s,
          hunit_get _ s, hunit_get _ s]
        rw [List.getD_eq_getElem _ _ (by simp [s.2]), List.getElem_replicate, Int.cast_zero]
        rw [hp0_eq, hp1_eq, hp2_eq]
        simp only [Fin.ext_iff, Int.ofNat_eq_natCast]
        push_cast
        ring
      have hksn : transvAct = HypSplitData.ksnTransvAct inp := by
        funext w s
        exact (buildTransvActFromTable_eq inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat) _ w s).symm
      rw [hWθ_get, hz_eq, hksn]
      exact hdet

private lemma buildZ0WitnessRec_isSome_step (fuel : ℕ)
    (ih : ∀ (inp : Orth2fGeomInput), ValidOrth2fGeomInput inp → inp.m₀ ≤ fuel →
      ∀ (Wθ : List (List (List ℤ))), buildWThetaBlock inp = some Wθ →
        let d₀ := (orthD0 inp.m₀ inp.q inp.ε).toNat
        let dS := (orthDS inp.m₀ inp.q inp.ε).toNat
        let n1Vecs := enumN1Vecs inp.ops inp.qMat
        let transvAct := buildTransvAct inp.ops inp.qMat n1Vecs
          (fun s : Fin inp.sReps.length => inp.sReps.getD s.1 (fun _ => inp.ops.zero))
        let entries := mProjKSNRingEntries (buildPsi inp.q).length inp.sReps.length
          n1Vecs.length transvAct (buildB1Block inp) Wθ (buildVSBlock inp)
        (buildZ0WitnessRec fuel inp (buildPsi inp.q) entries (d₀ + dS)).isSome = true)
    (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp) (hfuel : inp.m₀ ≤ fuel + 1)
    (Wθ : List (List (List ℤ))) (hWθ_eq : buildWThetaBlock inp = some Wθ)
    (h2 : ¬(inp.m₀ = 2 ∧ inp.ε = 1)) (h3 : ¬(inp.m₀ = 3 ∧ inp.ε = -1)) :
    let d₀ := (orthD0 inp.m₀ inp.q inp.ε).toNat
    let dS := (orthDS inp.m₀ inp.q inp.ε).toNat
    let n1Vecs := enumN1Vecs inp.ops inp.qMat
    let transvAct := buildTransvAct inp.ops inp.qMat n1Vecs
      (fun s : Fin inp.sReps.length => inp.sReps.getD s.1 (fun _ => inp.ops.zero))
    let entries := mProjKSNRingEntries (buildPsi inp.q).length inp.sReps.length
      n1Vecs.length transvAct (buildB1Block inp) Wθ (buildVSBlock inp)
    (buildZ0WitnessRec (fuel + 1) inp (buildPsi inp.q) entries (d₀ + dS)).isSome = true := by
  classical
  intro d₀ dS n1Vecs transvAct entries
  letI : Field (F2qCarrier inp.ops) := F2qOps.toField inp.ops hv.hops
  haveI : CharP (F2qCarrier inp.ops) 2 := f2qCarrier_charP inp.ops hv.hops rfl
  let d := mkHypSplitData hv.toValidOrth2fQuad rfl
  obtain ⟨α, hp₀, hirr, hroot, hα, hψ_pos⟩ := exists_cycPsi_root inp.q hv.hq_ge2 hv.hq_even
  have hWθ_get : Wθ = (buildWThetaBlock inp).get (buildWThetaBlock_isSome hv.toValidOrth2fQuad) := by
    have : some Wθ = some ((buildWThetaBlock inp).get (buildWThetaBlock_isSome hv.toValidOrth2fQuad)) := by
      rw [← hWθ_eq]; simp
    exact Option.some.inj this
  have hdims := orth_dims_bounds_for_witness hv hv.hm_bridge
  have hW_len : Wθ.length = d₀ := by
    rw [hWθ_get]; exact (buildWThetaBlock_spec hv.toValidOrth2fQuad hp₀ hα).1
  have hsrg := hv.b1_vs_srg_spec
  have hB₁_len : (buildB1Block inp).length = d₀ + dS := hsrg.1
  have hVS_len : (buildVSBlock inp).length = dS := hsrg.2.1
  have hinv : ∀ w s, transvAct w (transvAct w s) = s := fun w s => by
    have htb := (checkTransvInv_iff _).1 hv.toValidOrth2fQuad.checkTransvInv_true w s
    simpa [transvAct, buildTransvActFromTable_eq] using htb
  unfold buildZ0WitnessRec
  dsimp only
  set tLim := min ((d₀ + dS) + 1) (2 * inp.sReps.length + 1)
  have h2b : (inp.m₀ == 2 && inp.ε == 1) = false := by
    simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; tauto
  have h3b : (inp.m₀ == 3 && inp.ε == -1) = false := by
    simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; tauto
  rw [if_neg (by simp [h2b]), if_neg (by simp [h3b]), d.hfp]
  dsimp only
  have hm3 : 3 ≤ inp.m₀ := by
    rcases hv.hm_bridge with hm3 | hm2_eq
    · exact hm3
    · exact absurd hm2_eq h2
  have hv' : ValidOrth2fGeomInput d.inp' := by
    have hq := inducedHyperbolicSubInput_valid hv.toValidOrth2fQuad hm3 d.hie d.hjf d.hBef_fin
    refine ⟨hq, ?_⟩
    rcases (by omega : 4 ≤ inp.m₀ ∨ inp.m₀ = 3) with hm4 | hm3_eq
    · left; change inp.m₀ - 1 ≥ 3; omega
    · have hε1 : inp.ε = 1 := by
        rcases hv.hε with hε1 | hεm1
        · exact hε1
        · exact absurd ⟨hm3_eq, hεm1⟩ h3
      right; exact ⟨by change inp.m₀ - 1 = 2; omega, hε1⟩
  have hW' : ∃ Wθ', buildWThetaBlock d.inp' = some Wθ' := by
    have his := buildWThetaBlock_isSome hv'.toValidOrth2fQuad
    cases hW : buildWThetaBlock d.inp' with
    | none => simp [hW] at his
    | some Wθ' => exact ⟨Wθ', rfl⟩
  obtain ⟨Wθ', hWθ'_eq⟩ := hW'
  rw [hWθ'_eq]
  dsimp only
  let transvAct' := buildTransvAct (N₁ := (enumN1Vecs d.inp'.ops d.inp'.qMat).length)
    (S := d.inp'.sReps.length) d.inp'.ops d.inp'.qMat
    (enumN1Vecs d.inp'.ops d.inp'.qMat)
    (fun s : Fin d.inp'.sReps.length => d.inp'.sReps.getD s.1 (fun _ => d.inp'.ops.zero))
  have hact'_eq : (buildTransvActFromTable d.inp'.sReps.length
      (buildTransvTable (N₁ := (enumN1Vecs d.inp'.ops d.inp'.qMat).length)
        (S := d.inp'.sReps.length) d.inp'.ops d.inp'.qMat
        (enumN1Vecs d.inp'.ops d.inp'.qMat)
        (fun s : Fin d.inp'.sReps.length =>
          d.inp'.sReps.getD s.1 (fun _ => d.inp'.ops.zero)))) = transvAct' := by
    funext w s
    exact buildTransvActFromTable_eq d.inp'.ops d.inp'.qMat
      (enumN1Vecs d.inp'.ops d.inp'.qMat) _ w s
  have hentries'_eq : buildKSNRingEntriesFast (buildPsi inp.q).length d.inp'.sReps.length
      (enumN1Vecs d.inp'.ops d.inp'.qMat).length
      (buildTransvActFromTable d.inp'.sReps.length
        (buildTransvTable (N₁ := (enumN1Vecs d.inp'.ops d.inp'.qMat).length)
          (S := d.inp'.sReps.length) d.inp'.ops d.inp'.qMat
          (enumN1Vecs d.inp'.ops d.inp'.qMat)
          (fun s : Fin d.inp'.sReps.length =>
            d.inp'.sReps.getD s.1 (fun _ => d.inp'.ops.zero))))
      (buildB1Block d.inp') Wθ' (buildVSBlock d.inp') =
      mProjKSNRingEntries (buildPsi inp.q).length d.inp'.sReps.length
        (enumN1Vecs d.inp'.ops d.inp'.qMat).length
        transvAct' (buildB1Block d.inp') Wθ' (buildVSBlock d.inp') := by
    rw [buildKSNRingEntriesFast_eq, hact'_eq]
  rw [hentries'_eq]
  have hih := ih d.inp' hv' (by change inp.m₀ - 1 ≤ fuel; omega) Wθ' hWθ'_eq
  dsimp only at hih
  rw [show buildPsi d.inp'.q = buildPsi inp.q from rfl] at hih
  cases hrec : buildZ0WitnessRec fuel d.inp' (buildPsi inp.q)
      (mProjKSNRingEntries (buildPsi inp.q).length d.inp'.sReps.length
        (enumN1Vecs d.inp'.ops d.inp'.qMat).length
        transvAct' (buildB1Block d.inp') Wθ' (buildVSBlock d.inp'))
      ((orthD0 d.inp'.m₀ d.inp'.q d.inp'.ε).toNat +
        (orthDS d.inp'.m₀ d.inp'.q d.inp'.ε).toNat) with
  | none => rw [hrec] at hih; simp at hih
  | some z' =>
    dsimp only
    have hrec_sound := buildZ0WitnessRec_sound fuel d.inp' (buildPsi inp.q) _ _ hrec
    have hψ_def : buildPsi inp.q = cycPsi (smallestOddPrimeDiv (inp.q + 1)) := rfl
    rw [hψ_def] at hrec_sound
    let d₀' := (orthD0 d.inp'.m₀ d.inp'.q d.inp'.ε).toNat
    let dS' := (orthDS d.inp'.m₀ d.inp'.q d.inp'.ε).toNat
    have hW'get : Wθ' = (buildWThetaBlock d.inp').get
        (buildWThetaBlock_isSome hv'.toValidOrth2fQuad) := by
      have : some Wθ' = some ((buildWThetaBlock d.inp').get
          (buildWThetaBlock_isSome hv'.toValidOrth2fQuad)) := by
        rw [← hWθ'_eq]; simp
      exact Option.some.inj this
    have hp₀' : (smallestOddPrimeDiv (d.inp'.q + 1)).Prime := hp₀
    have hα' : Polynomial.aeval α
        (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0 := hα
    have hW'_len : Wθ'.length = d₀' := by
      rw [hW'get]
      exact (buildWThetaBlock_spec hv'.toValidOrth2fQuad hp₀' hα').1
    have hsrg' := hv'.b1_vs_srg_spec
    have hB₁'_len : (buildB1Block d.inp').length = d₀' + dS' := hsrg'.1
    have hVS'_len : (buildVSBlock d.inp').length = dS' := hsrg'.2.1
    have hinv' : ∀ w s, transvAct' w (transvAct' w s) = s := fun w s => by
      have htb := (checkTransvInv_iff _).1 hv'.toValidOrth2fQuad.checkTransvInv_true w s
      simpa [transvAct', buildTransvActFromTable_eq] using htb
    have hM' : (mProjKSNMatrix transvAct'
        (mProjB1Mat (d₀' + dS') d.inp'.sReps.length (buildB1Block d.inp'))
        (mProjKSNWθMat (cycPsi (smallestOddPrimeDiv (inp.q + 1))).length d₀'
          (enumN1Vecs d.inp'.ops d.inp'.qMat).length Wθ' α)
        (mProjVSMat dS' d.inp'.sReps.length (buildVSBlock d.inp'))
        (fun s => (z'.getD s.1 0 : ℂ))).det ≠ 0 :=
      mProjKSNMatrix_det_ne_zero_of_matRankCyc_eq hirr hψ_pos
        transvAct' hinv' (buildB1Block d.inp') Wθ'
        (buildVSBlock d.inp') hB₁'_len hW'_len hVS'_len z' hrec_sound.2 hα hroot
    have hksn' : transvAct' = HypSplitData.ksnTransvAct d.inp' := by
      funext w s
      exact (buildTransvActFromTable_eq d.inp'.ops d.inp'.qMat
        (enumN1Vecs d.inp'.ops d.inp'.qMat) _ w s).symm
    rw [hksn', hW'get] at hM'
    obtain ⟨t, ht, hdet⟩ := thm32_mProjKSNMatrix_inductive_step inp hv hm3 α hp₀ hα rfl d hv'
      (fun s => (z'.getD s.1 0 : ℂ)) hM'
    have ht_mem := Finset.mem_Icc.1 ht
    have hstep_le : ((d₀ + dS) - (d₀' + dS')) + 1 ≤ tLim := by
      have := hdims.1; omega
    refine buildZ0ScanT_isSome_of_exists _ tLim _ _ tLim (le_refl _) ⟨t, by omega, by omega, ?_⟩
    simp only [decide_eq_true_eq, beq_iff_eq]
    refine matRankCyc_mProjKSNMatrix_eq_of_det_ne_zero hirr hψ_pos transvAct hinv
      (buildB1Block inp) Wθ (buildVSBlock inp) hB₁_len hW_len hVS_len _ hroot ?_
    have hksn : transvAct = HypSplitData.ksnTransvAct inp := by
      funext w s
      exact (buildTransvActFromTable_eq inp.ops inp.qMat
        (enumN1Vecs inp.ops inp.qMat) _ w s).symm
    have hz_eq : (fun s : Fin inp.sReps.length =>
          ((addScaleZ (t : ℤ) (buildSOutVec inp.ops inp.qMat inp.sReps d.ie)
            (embedSPrime (sPrimeIndices inp d.ie d.jf) inp.sReps.length z')).getD
              s.1 0 : ℂ)) =
        (fun s : Fin inp.sReps.length =>
          (t : ℂ) * (if d.sOutPred s then 1 else 0) +
            embedZeroCone d hm3 (fun i => (z'.getD i.1 0 : ℂ)) s) := by
      funext s
      have hemb_len : (embedSPrime (sPrimeIndices inp d.ie d.jf) inp.sReps.length z').length =
          inp.sReps.length := by simp [embedSPrime]
      have hsOut_len : (buildSOutVec inp.ops inp.qMat inp.sReps d.ie).length =
          inp.sReps.length := by simp [buildSOutVec]
      rw [addScaleZ_getD _ _ _ hsOut_len hemb_len s]
      push_cast
      rw [d.buildSOutVec_entry_eq s, embedSPrime_getD_eq d hm3 z' hrec_sound.1 s]
    rw [hWθ_get, hz_eq, hksn]
    exact hdet

theorem buildZ0WitnessRec_isSome :
    ∀ (fuel : ℕ) (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
      (hfuel : inp.m₀ ≤ fuel)
      (Wθ : List (List (List ℤ)))
      (hWθ_eq : buildWThetaBlock inp = some Wθ),
      let d₀ := (orthD0 inp.m₀ inp.q inp.ε).toNat
      let dS := (orthDS inp.m₀ inp.q inp.ε).toNat
      let n1Vecs := enumN1Vecs inp.ops inp.qMat
      let transvAct := buildTransvAct inp.ops inp.qMat n1Vecs
        (fun s : Fin inp.sReps.length => inp.sReps.getD s.1 (fun _ => inp.ops.zero))
      let entries := mProjKSNRingEntries (buildPsi inp.q).length inp.sReps.length
        n1Vecs.length transvAct (buildB1Block inp) Wθ (buildVSBlock inp)
      (buildZ0WitnessRec fuel inp (buildPsi inp.q) entries (d₀ + dS)).isSome = true
  | 0, inp, hv, hfuel, _, _ => by
    have := hv.hm_ge2
    omega
  | fuel + 1, inp, hv, hfuel, Wθ, hWθ_eq => by
    by_cases h2 : inp.m₀ = 2 ∧ inp.ε = 1
    · exact buildZ0WitnessRec_isSome_o4p fuel inp hv Wθ hWθ_eq h2
    · by_cases h3 : inp.m₀ = 3 ∧ inp.ε = -1
      · exact buildZ0WitnessRec_isSome_o6m fuel inp hv Wθ hWθ_eq h2 h3
      · exact buildZ0WitnessRec_isSome_step fuel (buildZ0WitnessRec_isSome fuel)
          inp hv hfuel Wθ hWθ_eq h2 h3

theorem buildZ0Witness_isSome (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    (Wθ : List (List (List ℤ))) (hWθ_eq : buildWThetaBlock inp = some Wθ) :
    let d₀ := (orthD0 inp.m₀ inp.q inp.ε).toNat
    let dS := (orthDS inp.m₀ inp.q inp.ε).toNat
    let n1Vecs := enumN1Vecs inp.ops inp.qMat
    let transvAct := buildTransvAct inp.ops inp.qMat n1Vecs
      (fun s : Fin inp.sReps.length => inp.sReps.getD s.1 (fun _ => inp.ops.zero))
    let entries := mProjKSNRingEntries (buildPsi inp.q).length inp.sReps.length
      n1Vecs.length transvAct (buildB1Block inp) Wθ (buildVSBlock inp)
    (buildZ0Witness inp (buildPsi inp.q) entries (d₀ + dS)).isSome = true :=
  buildZ0WitnessRec_isSome inp.m₀ inp hv (le_refl _) Wθ hWθ_eq

theorem orth2fKSNGeomBuildPure_isSome (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp) :
    (orth2fKSNGeomBuildPure inp).isSome = true := by
  unfold orth2fKSNGeomBuildPure
  dsimp only
  have h1 : (decide (2 ≤ inp.q) && (inp.q % 2 == 0) && (inp.ε == 1 || inp.ε == -1) &&
      (decide (3 ≤ inp.m₀) || (decide (inp.m₀ = 2) && (inp.ε == 1))) &&
      checkF2qOps inp.ops && ((inp.sReps.length : ℤ) == orthSCard inp.m₀ inp.q inp.ε) &&
      decide (1 ≤ (buildPsi inp.q).length)) = true := by
    have hq2 := hv.hq_ge2
    have hqeven := Nat.mod_eq_zero_of_dvd hv.hq_even
    have hε := hv.hε
    have hm_br := hv.hm_bridge
    have hops := hv.hops
    have hScard := hv.sReps_length_eq
    have hψ := two_le_buildPsi_length hv.hq_ge2 hv.hq_even
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨⟨⟨⟨⟨hq2, hqeven⟩, hε⟩, hm_br⟩, hops⟩, hScard⟩, by omega⟩
  rw [if_neg (by simp [h1])]
  have hW : ∃ Wθ, buildWThetaBlock inp = some Wθ := by
    have his := buildWThetaBlock_isSome hv.toValidOrth2fQuad
    cases hW : buildWThetaBlock inp with
    | none => simp [hW] at his
    | some Wθ => exact ⟨Wθ, rfl⟩
  obtain ⟨Wθ, hWθ_eq⟩ := hW
  rw [hWθ_eq]
  dsimp only
  obtain ⟨α, hp₀, _, _, hα, _⟩ := exists_cycPsi_root inp.q hv.hq_ge2 hv.hq_even
  have hWθ_get : Wθ = (buildWThetaBlock inp).get (buildWThetaBlock_isSome hv.toValidOrth2fQuad) := by
    have : some Wθ = some ((buildWThetaBlock inp).get (buildWThetaBlock_isSome hv.toValidOrth2fQuad)) := by
      rw [← hWθ_eq]; simp
    exact Option.some.inj this
  have hW_len : Wθ.length = (orthD0 inp.m₀ inp.q inp.ε).toNat := by
    rw [hWθ_get]; exact (buildWThetaBlock_spec hv.toValidOrth2fQuad hp₀ hα).1
  have hsrg := hv.b1_vs_srg_spec
  have hdims : ((buildB1Block inp).length == (orthD0 inp.m₀ inp.q inp.ε).toNat +
        (orthDS inp.m₀ inp.q inp.ε).toNat &&
      Wθ.length == (orthD0 inp.m₀ inp.q inp.ε).toNat &&
      (buildVSBlock inp).length == (orthDS inp.m₀ inp.q inp.ε).toNat &&
      checkTransvInv (N₁ := (enumN1Vecs inp.ops inp.qMat).length)
        (buildTransvActFromTable inp.sReps.length
          (buildTransvTable (N₁ := (enumN1Vecs inp.ops inp.qMat).length) inp.ops inp.qMat
            (enumN1Vecs inp.ops inp.qMat)
            (fun s : Fin inp.sReps.length => inp.sReps.getD s.1 (fun _ => inp.ops.zero))))) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨⟨hsrg.1, hW_len⟩, hsrg.2.1⟩, hv.toValidOrth2fQuad.checkTransvInv_true⟩
  rw [hdims]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hact_eq : buildTransvActFromTable inp.sReps.length
      (buildTransvTable (N₁ := (enumN1Vecs inp.ops inp.qMat).length) inp.ops inp.qMat
        (enumN1Vecs inp.ops inp.qMat)
        (fun s : Fin inp.sReps.length => inp.sReps.getD s.1 (fun _ => inp.ops.zero))) =
      buildTransvAct (N₁ := (enumN1Vecs inp.ops inp.qMat).length) inp.ops inp.qMat
        (enumN1Vecs inp.ops inp.qMat)
        (fun s : Fin inp.sReps.length => inp.sReps.getD s.1 (fun _ => inp.ops.zero)) := by
    funext w s
    exact buildTransvActFromTable_eq inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat) _ w s
  have hentries_eq : buildKSNRingEntriesFast (buildPsi inp.q).length inp.sReps.length
      (enumN1Vecs inp.ops inp.qMat).length
      (buildTransvActFromTable inp.sReps.length
        (buildTransvTable (N₁ := (enumN1Vecs inp.ops inp.qMat).length) inp.ops inp.qMat
          (enumN1Vecs inp.ops inp.qMat)
          (fun s : Fin inp.sReps.length => inp.sReps.getD s.1 (fun _ => inp.ops.zero))))
      (buildB1Block inp) Wθ (buildVSBlock inp) =
      mProjKSNRingEntries (buildPsi inp.q).length inp.sReps.length
        (enumN1Vecs inp.ops inp.qMat).length
        (buildTransvAct inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)
          (fun s : Fin inp.sReps.length => inp.sReps.getD s.1 (fun _ => inp.ops.zero)))
        (buildB1Block inp) Wθ (buildVSBlock inp) := by
    rw [buildKSNRingEntriesFast_eq, hact_eq]
  rw [hentries_eq]
  have hz_some := buildZ0Witness_isSome inp hv Wθ hWθ_eq
  dsimp only at hz_some
  cases hz : buildZ0Witness inp (buildPsi inp.q)
      (mProjKSNRingEntries (buildPsi inp.q).length inp.sReps.length
        (enumN1Vecs inp.ops inp.qMat).length
        (buildTransvAct inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)
          (fun s : Fin inp.sReps.length => inp.sReps.getD s.1 (fun _ => inp.ops.zero)))
        (buildB1Block inp) Wθ (buildVSBlock inp))
      ((orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat) with
  | none => rw [hz] at hz_some; simp at hz_some
  | some z₀ =>
    dsimp only
    have hsound := buildZ0WitnessRec_sound inp.m₀ inp (buildPsi inp.q) _ _ hz
    rw [if_pos (beq_iff_eq.2 hsound.2)]
    simp

theorem orth2fKSNGeomBuildP_complete (O : GOracle) (inp : Orth2fGeomInput)
    (hv : ValidOrth2fGeomInput inp) :
    ((orth2fKSNGeomBuildP inp).run O).isSome = true := by
  unfold orth2fKSNGeomBuildP
  rw [Prog.run_bind, Prog.run_pure']
  exact orth2fKSNGeomBuildPure_isSome inp hv

end Completeness

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN
