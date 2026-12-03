import Mathlib
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.DispatchAlpha0
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.P1Arena
import GaloisGroups.E2E.CameronGalois.Resolvents
import GaloisGroups.E2E.CameronGalois.LabelsH
import GaloisGroups.E2E.Core.SymSLP
import GaloisGroups.E2E.Core.LabRes
import GaloisGroups.E2E.Core.TupleOrb
import GaloisGroups.E2E.Core.TransTest
import GaloisGroups.E2E.Core.TransCost
import GaloisGroups.E2E.Core.LandauCost

/-!
# P_1^{(m)}(T; X), Vandermonde curve, and outer coset solver

This module builds on P1Arena to provide:
* p1ResSLP and eval_p1ResSLP: computable P_1^{(m)}(t₀; F) via companion matrix Berkowitz
  characteristic polynomial and Vandermonde diagonalization, with polynomial size/degree bounds;
* dmCurveAt, poly_ne_zero_of_box, linForm_vdm_ne_zero, dm_curve_hits_box: the
  3-parameter Vandermonde curve (u) + t v(w) and deterministic hitting bounds;
* pairCheckResP, p1VandermondeSepP, dmBoxScanP, p1OuterP: computable Vandermonde separator
  scanner and resolvent-Landau outer coset filter with soundness, completeness, and cost bounds.
-/

namespace GaloisGroups.E2E.Primitive.ComplexA4Bridge

open Polynomial Equiv Matrix
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
/-! ### `p1ResSLP` and Vandermonde eigenvector proof -/

/-- Build `P_1^{(m)}(t₀; F)` (`∏_{ζ ∈ Φ_m.roots} (t₀ - F(ζ))`) as a single `SLP n`.
For `m = 0` emits `1`; for `m = 1` emits `t₀ - F(1)`; for `m ≥ 2` reduces `F` via companion
powers `C_{Φ_m}^j` and emits `det(t₀ I - F(C_{Φ_m}))` via `arenaBerkowitz` + `emitHorner`. -/
def p1ResSLP {n : ℕ} (m : ℕ) (t₀ : ℤ) (F : List (SLP n)) : SLP n :=
  if m = 0 then ⟨[.const 1]⟩
  else if m = 1 then
    let ar0 := SLPArena.empty n
    let (ar1, ht0) := ar0.emitConst t₀
    let (ar2, fRefs) := F.foldl (fun (st : SLPArena n × List ℕ) P =>
      let (a', h) := st.1.embedSLP P
      (a', st.2 ++ [h])) (ar1, [])
    let (ar3, hSum) := ar2.emitSum fRefs
    let (ar4, hRes) := ar3.emitSub ht0 hSum
    ar4.toSLPAt hRes
  else
    let cl := cyclotomicList m
    let r := cl.length - 1
    let C := companionListZ cl r
    let pows := matPowListZ r C F.length
    let ar0 := SLPArena.empty n
    let (ar1, ht0) := ar0.emitConst t₀
    let (ar2, fRefs) := F.foldl (fun (st : SLPArena n × List ℕ) P =>
      let (a', h) := st.1.embedSLP P
      (a', st.2 ++ [h])) (ar1, [])
    let (ar3, matList) := (List.finRange r).foldl (fun (st : SLPArena n × List (List ℕ)) i =>
      let (aRow, rowHandles) := (List.finRange r).foldl (fun (stR : SLPArena n × List ℕ) k =>
        let ts : List (ℤ × ℕ) := (List.finRange F.length).map fun j =>
          ((pows.getD j.1 (matIdZ r)) i k, fRefs.getD j.1 0)
        let (a', h) := stR.1.emitLinComb ts
        (a', stR.2 ++ [h])) (st.1, [])
      (aRow, st.2 ++ [rowHandles])) (ar2, [])
    let M : Matrix (Fin r) (Fin r) ℕ := Matrix.of fun i k => (matList.getD i.1 []).getD k.1 0
    let (ar4, charHandles) := arenaBerkowitz r ar3 M
    let (ar5, hRes) := ar4.emitHorner charHandles ht0
    ar5.toSLPAt hRes

theorem companion_transpose_vandermonde {Φ : ℤ[X]} (hmon : Φ.Monic) (hr : 0 < Φ.natDegree)
    (ζ : Fin Φ.natDegree → ℂ) (hroots : ∀ j, aeval (ζ j) (Φ.map (Int.castRingHom ℂ)) = 0) :
    let r := Φ.natDegree
    let C : Matrix (Fin r) (Fin r) ℂ :=
      Matrix.of fun i j =>
        if (i : ℕ) = (j : ℕ) + 1 then 1
        else if (j : ℕ) + 1 = r then -(Φ.coeff (i : ℕ) : ℂ)
        else 0
    let V : Matrix (Fin r) (Fin r) ℂ := (Matrix.vandermonde ζ)ᵀ
    Cᵀ * V = V * Matrix.diagonal ζ := by
  intro r C V
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, Matrix.diagonal_apply, V]
  have hsum_eq : (∑ x : Fin r, C x i * ζ j ^ (x : ℕ)) =
      if (i : ℕ) + 1 < r then ζ j ^ ((i : ℕ) + 1)
      else -∑ x : Fin r, (Φ.coeff (x : ℕ) : ℂ) * ζ j ^ (x : ℕ) := by
    by_cases hilt : (i : ℕ) + 1 < r
    · rw [if_pos hilt]
      rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hilt⟩]
      · simp [C]
      · intro x _ hx
        have hne : (x : ℕ) ≠ (i : ℕ) + 1 := fun h => hx (Fin.ext h)
        have hne2 : (i : ℕ) + 1 ≠ r := by omega
        simp [C, hne, hne2]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [if_neg hilt]
      have hieq : (i : ℕ) + 1 = r := by omega
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hne1 : (x : ℕ) ≠ (i : ℕ) + 1 := by omega
      have hne2 : (x : ℕ) ≠ r := by omega
      simp [C, hne1, hne2, hieq]
  rw [hsum_eq]
  have hdiag : (∑ x : Fin r, ζ x ^ (i : ℕ) * (if x = j then ζ x else 0)) = ζ j ^ (i : ℕ) * ζ j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro x _ hx; simp [hx]
    · intro hm; exact absurd (Finset.mem_univ j) hm
  rw [hdiag]
  by_cases hilt : (i : ℕ) + 1 < r
  · rw [if_pos hilt, pow_succ]
  · rw [if_neg hilt]
    have hieq : (i : ℕ) + 1 = r := by omega
    have hroot := hroots j
    simp only [aeval_def, Algebra.algebraMap_self, eval₂_id] at hroot
    have hdeg_map : (Φ.map (Int.castRingHom ℂ)).natDegree = r :=
      natDegree_map_eq_of_injective (RingHom.injective_int _) Φ
    rw [eval_eq_sum_range, hdeg_map] at hroot
    have hsum0 : ∑ k ∈ Finset.range (r + 1), (Φ.coeff k : ℂ) * ζ j ^ k = 0 := by
      simpa [coeff_map, eq_intCast] using hroot
    rw [Finset.sum_range_succ, show Φ.coeff r = 1 from hmon.leadingCoeff, Int.cast_one, one_mul,
      add_eq_zero_iff_eq_neg] at hsum0
    rw [← Fin.sum_univ_eq_sum_range] at hsum0
    rw [hsum0, neg_neg, ← pow_succ, hieq]

theorem eval_p1ResSLP {n : ℕ} (m : ℕ) (hm : 2 ≤ m) (t₀ : ℤ) (F : List (SLP n))
    (x : Fin n → ℂ) :
    (p1ResSLP m t₀ F).eval x =
      ∏ ζ ∈ (Polynomial.cyclotomic m ℂ).rootSet ℂ,
        ((t₀ : ℂ) - ∑ j : Fin F.length, (F.get j).eval x * (ζ : ℂ) ^ (j : ℕ)) := by
  have hm0 : m ≠ 0 := by omega
  have hm1 : m ≠ 1 := by omega
  simp only [p1ResSLP, hm0, ↓reduceIte, hm1]
  have hcyc := cyclotomicList_spec m
  have hmpos : 0 < m := by omega
  obtain ⟨hcl0, _, hclLen⟩ := hcyc.2 hmpos
  set cl := cyclotomicList m
  set r := cl.length - 1
  have hr_eq : r = Nat.totient m := by
    rw [show r = cl.length - 1 by rfl, hclLen, Polynomial.natDegree_cyclotomic m ℤ]
    omega
  have hrpos : 0 < r := by rw [hr_eq]; exact Nat.totient_pos.2 hmpos
  set C : Matrix (Fin r) (Fin r) ℤ := companionListZ cl r
  set pows := matPowListZ r C F.length
  have hpows := matPowListZ_spec r C F.length
  set ar0 := SLPArena.empty n
  set ar1 := (ar0.emitConst t₀).1
  set ht0 := (ar0.emitConst t₀).2
  have hc_t0 := SLPArena.emitConst_val ar0 t₀ x
  have hfFold : ∀ (l : List (SLP n)) (st : SLPArena n × List ℕ),
      ar1.gates <+: st.1.gates → (∀ h ∈ st.2, h < st.1.gates.length) →
      let res := l.foldl (fun (st : SLPArena n × List ℕ) P =>
        let (a', h) := st.1.embedSLP P
        (a', st.2 ++ [h])) st
      ar1.gates <+: res.1.gates ∧ res.2.length = st.2.length + l.length ∧
      (∀ h ∈ res.2, h < res.1.gates.length) ∧
      res.2.map (SLPArena.valAt res.1 x) =
        st.2.map (SLPArena.valAt st.1 x) ++ l.map (fun P => P.eval x) := by
    intro l
    induction l with
    | nil => intro st hpr hhs; exact ⟨hpr, rfl, hhs, by simp⟩
    | cons P l ihl =>
      intro st hpr hhs
      simp only [List.foldl_cons]
      set s1 := st.1.embedSLP P
      have he1 := SLPArena.embedSLP_val st.1 P x
      have hpr1 : ar1.gates <+: s1.1.gates := hpr.trans he1.1
      have hhs1 : ∀ h ∈ st.2 ++ [s1.2], h < s1.1.gates.length := by
        intro h hh
        rcases List.mem_append.1 hh with hh | hh
        · exact lt_of_lt_of_le (hhs h hh) he1.1.length_le
        · rw [List.mem_singleton.1 hh]; exact he1.2.1
      have hmap1 : (st.2 ++ [s1.2]).map (SLPArena.valAt s1.1 x) =
          st.2.map (SLPArena.valAt st.1 x) ++ [P.eval x] := by
        rw [List.map_append, List.map_singleton]
        congr 1
        · refine List.map_congr_left fun h hh => SLPArena.valAt_append _ _ he1.1 x (hhs h hh)
        · exact congrArg (· :: []) he1.2.2
      have ihr := ihl (s1.1, st.2 ++ [s1.2]) hpr1 hhs1
      refine ⟨ihr.1, by rw [ihr.2.1]; simp; omega, ihr.2.2.1, ?_⟩
      rw [ihr.2.2.2, hmap1, List.append_assoc]
      simp
  set fFold := F.foldl _ (ar1, ([] : List ℕ))
  have hfRes := hfFold F (ar1, []) List.prefix_rfl (by simp)
  set ar2 := fFold.1
  set fRefs := fFold.2
  have hfLen : fRefs.length = F.length := by rw [hfRes.2.1]; simp
  have ht0_ar2 : ht0 < ar2.gates.length :=
    lt_of_lt_of_le hc_t0.2.1 hfRes.1.length_le
  have hfVal : ∀ j : Fin F.length, SLPArena.valAt ar2 x (fRefs.getD j.1 0) = (F.get j).eval x := by
    intro j
    have hm' : (fRefs.map (SLPArena.valAt ar2 x)).getD j.1 0 =
        (F.map fun P => P.eval x).getD j.1 0 := by
      have := congrArg (fun l : List ℂ => l.getD j.1 0) hfRes.2.2.2
      simpa using this
    rw [List.getD_eq_getElem _ _ (by simp [hfLen]), List.getElem_map,
      List.getD_eq_getElem _ _ (by simp), List.getElem_map] at hm'
    rw [List.getD_eq_getElem _ _ (by omega)]
    simpa [List.get_eq_getElem] using hm'
  have hmatFold : ∀ (li : List (Fin r)) (st : SLPArena n × List (List ℕ)),
      ar2.gates <+: st.1.gates → (∀ row ∈ st.2, ∀ h ∈ row, h < st.1.gates.length) →
      let res := li.foldl (fun (st : SLPArena n × List (List ℕ)) i =>
        let (aRow, rowHandles) := (List.finRange r).foldl (fun (stR : SLPArena n × List ℕ) k =>
          let ts : List (ℤ × ℕ) := (List.finRange F.length).map fun j =>
            ((pows.getD j.1 (matIdZ r)) i k, fRefs.getD j.1 0)
          let (a', h) := stR.1.emitLinComb ts
          (a', stR.2 ++ [h])) (st.1, [])
        (aRow, st.2 ++ [rowHandles])) st
      st.1.gates <+: res.1.gates ∧ st.2 <+: res.2 ∧ res.2.length = st.2.length + li.length ∧
      (∀ row ∈ res.2, row.length = r ∨ row ∈ st.2) ∧
      (∀ row ∈ res.2, ∀ h ∈ row, h < res.1.gates.length) ∧
      (∀ (idx : Fin li.length),
        let row := res.2.getD (st.2.length + idx.1) []
        row.length = r ∧
        ∀ k : Fin r, SLPArena.valAt res.1 x (row.getD k.1 0) =
          ∑ j : Fin F.length, (((C ^ j.1) (li.get idx) k : ℤ) : ℂ) * (F.get j).eval x) := by
    intro li
    induction li with
    | nil =>
      intro st _ hhs
      refine ⟨List.prefix_rfl, List.prefix_rfl, by simp, fun row hr => Or.inr hr, hhs, fun idx => idx.elim0⟩
    | cons i li ihli =>
      intro st hpr hhs
      simp only [List.foldl_cons]
      have hrowFold : ∀ (lk : List (Fin r)) (stR : SLPArena n × List ℕ),
          st.1.gates <+: stR.1.gates → (∀ h ∈ stR.2, h < stR.1.gates.length) →
          let resR := lk.foldl (fun (stR : SLPArena n × List ℕ) k =>
            let ts : List (ℤ × ℕ) := (List.finRange F.length).map fun j =>
              ((pows.getD j.1 (matIdZ r)) i k, fRefs.getD j.1 0)
            let (a', h) := stR.1.emitLinComb ts
            (a', stR.2 ++ [h])) stR
          st.1.gates <+: resR.1.gates ∧ resR.2.length = stR.2.length + lk.length ∧
          (∀ h ∈ resR.2, h < resR.1.gates.length) ∧
          resR.2.map (SLPArena.valAt resR.1 x) =
            stR.2.map (SLPArena.valAt stR.1 x) ++
              lk.map (fun k => ∑ j : Fin F.length, (((C ^ j.1) i k : ℤ) : ℂ) * (F.get j).eval x) := by
        intro lk
        induction lk with
        | nil => intro stR hprR hhsR; exact ⟨hprR, rfl, hhsR, by simp⟩
        | cons k lk ihlk =>
          intro stR hprR hhsR
          simp only [List.foldl_cons]
          set ts : List (ℤ × ℕ) := (List.finRange F.length).map fun j =>
            ((pows.getD j.1 (matIdZ r)) i k, fRefs.getD j.1 0)
          have hts_lt : ∀ p ∈ ts, p.2 < stR.1.gates.length := fun p hp => by
            obtain ⟨j, _, rfl⟩ := List.mem_map.1 hp
            have hjmem : fRefs.getD j.1 0 ∈ fRefs := by
              rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
            exact lt_of_lt_of_le (hfRes.2.2.1 _ hjmem) (hpr.trans hprR).length_le
          set sL := stR.1.emitLinComb ts
          have hLC := SLPArena.emitLinComb_val stR.1 ts x hts_lt
          have hpr1 : st.1.gates <+: sL.1.gates := hprR.trans hLC.1
          have hhs1 : ∀ h ∈ stR.2 ++ [sL.2], h < sL.1.gates.length := by
            intro h hh
            rcases List.mem_append.1 hh with hh | hh
            · exact lt_of_lt_of_le (hhsR h hh) hLC.1.length_le
            · rw [List.mem_singleton.1 hh]; exact hLC.2.1
          have hmap1 : (stR.2 ++ [sL.2]).map (SLPArena.valAt sL.1 x) =
              stR.2.map (SLPArena.valAt stR.1 x) ++
                [∑ j : Fin F.length, (((C ^ j.1) i k : ℤ) : ℂ) * (F.get j).eval x] := by
            rw [List.map_append, List.map_singleton]
            congr 1
            · refine List.map_congr_left fun h hh => SLPArena.valAt_append _ _ hLC.1 x (hhsR h hh)
            · simp only [List.cons.injEq, and_true]
              rw [hLC.2.2]
              simp only [ts, List.map_map]
              rw [← List.ofFn_eq_map, List.sum_ofFn]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hpj : pows.getD j.1 (matIdZ r) = C ^ j.1 := hpows.2 j.1 j.2
              have hval_j : SLPArena.valAt stR.1 x (fRefs.getD j.1 0) = (F.get j).eval x := by
                have hjmem : fRefs.getD j.1 0 ∈ fRefs := by
                  rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
                rw [SLPArena.valAt_append ar2 stR.1 (hpr.trans hprR) x (hfRes.2.2.1 _ hjmem)]
                exact hfVal j
              dsimp only [Function.comp_apply]
              rw [hpj, hval_j]
          have ihrk := ihlk (sL.1, stR.2 ++ [sL.2]) hpr1 hhs1
          refine ⟨ihrk.1, by rw [ihrk.2.1]; simp; omega, ihrk.2.2.1, ?_⟩
          rw [ihrk.2.2.2, hmap1, List.append_assoc]
          simp
      set rRow := (List.finRange r).foldl _ (st.1, ([] : List ℕ))
      have hrRow := hrowFold (List.finRange r) (st.1, []) List.prefix_rfl (by simp)
      have hpr' : ar2.gates <+: rRow.1.gates := hpr.trans hrRow.1
      have hhs' : ∀ row ∈ st.2 ++ [rRow.2], ∀ h ∈ row, h < rRow.1.gates.length := by
        intro row hr h hh
        rcases List.mem_append.1 hr with hr | hr
        · exact lt_of_lt_of_le (hhs row hr h hh) hrRow.1.length_le
        · rw [List.mem_singleton.1 hr] at hh; exact hrRow.2.2.1 h hh
      have ih_r := ihli (rRow.1, st.2 ++ [rRow.2]) hpr' hhs'
      obtain ⟨hpref_ih, hlistpref_ih, hlen_ih, hrowlen_ih, hlt_ih, hval_ih⟩ := ih_r
      refine ⟨hrRow.1.trans hpref_ih, (List.prefix_append st.2 [rRow.2]).trans hlistpref_ih,
        by rw [hlen_ih]; simp; omega, ?_, hlt_ih, ?_⟩
      · intro row hrow
        rcases hrowlen_ih row hrow with hl | hr
        · exact Or.inl hl
        · rcases List.mem_append.1 hr with hr | hr
          · exact Or.inr hr
          · rw [List.mem_singleton.1 hr]; exact Or.inl (by rw [hrRow.2.1]; simp)
      · intro idx
        cases idx using Fin.cases with
        | zero =>
          simp only [Fin.val_zero, add_zero, List.get_eq_getElem, List.getElem_cons_zero]
          obtain ⟨extra, hex⟩ := hlistpref_ih
          have hrow_eq : (li.foldl (fun (st : SLPArena n × List (List ℕ)) i =>
              let (aRow, rowHandles) := (List.finRange r).foldl (fun (stR : SLPArena n × List ℕ) k =>
                let ts : List (ℤ × ℕ) := (List.finRange F.length).map fun j =>
                  ((pows.getD j.1 (matIdZ r)) i k, fRefs.getD j.1 0)
                let (a', h) := stR.1.emitLinComb ts
                (a', stR.2 ++ [h])) (st.1, [])
              (aRow, st.2 ++ [rowHandles])) (rRow.1, st.2 ++ [rRow.2])).2.getD st.2.length [] = rRow.2 := by
            rw [← hex]
            dsimp only
            rw [List.getD_eq_getElem _ [] (by simp), List.getElem_append_left (by simp)]
            simp
          have hlen_rRow : rRow.2.length = r := by rw [hrRow.2.1]; simp
          refine ⟨by rw [hrow_eq]; exact hlen_rRow, fun k => ?_⟩
          rw [hrow_eq]
          have hmem : rRow.2.getD k.1 0 ∈ rRow.2 := by
            rw [List.getD_eq_getElem _ 0 (by omega)]; exact List.getElem_mem (by omega)
          have hlt_rRow : rRow.2.getD k.1 0 < rRow.1.gates.length := hrRow.2.2.1 _ hmem
          rw [SLPArena.valAt_append rRow.1 _ hpref_ih x hlt_rRow]
          have hk_lt : k.1 < rRow.2.length := by rw [hlen_rRow]; exact k.2
          have hm_eq := congrArg (fun l => l.getD k.1 0) hrRow.2.2.2
          change (rRow.2.map (rRow.1.valAt x)).getD k.1 0 = _ at hm_eq
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem hk_lt,
            List.getElem?_eq_getElem (show k.1 < (List.finRange r).length by simp)] at hm_eq
          rw [List.getD_eq_getElem _ 0 hk_lt]
          simpa using hm_eq
        | succ idx' =>
          have hval' := hval_ih idx'
          simpa [Nat.add_assoc, Nat.add_comm 1 idx'.1] using hval'
  set matFold := (List.finRange r).foldl _ (ar2, ([] : List (List ℕ)))
  have hmatRes := hmatFold (List.finRange r) (ar2, []) List.prefix_rfl (by simp)
  set ar3 := matFold.1
  set matList := matFold.2
  have hi_res : ∀ i : Fin r,
      (matList.getD i.1 []).length = r ∧
      ∀ k : Fin r, SLPArena.valAt ar3 x ((matList.getD i.1 []).getD k.1 0) =
        ∑ j : Fin F.length, (((C ^ j.1) i k : ℤ) : ℂ) * (F.get j).eval x := fun i => by
    have h := hmatRes.2.2.2.2.2 (i.cast (by simp))
    simpa [matList, ar3, matFold] using h
  set M : Matrix (Fin r) (Fin r) ℕ := Matrix.of fun i k => (matList.getD i.1 []).getD k.1 0
  have hM_lt : ∀ i k, M i k < ar3.gates.length := fun i k => by
    have hrow := (hi_res i).1
    have hi_len : i.1 < matList.length := by rw [hmatRes.2.2.1]; simp
    have hrmem : matList.getD i.1 [] ∈ matList := by
      rw [List.getD_eq_getElem _ _ hi_len]; exact List.getElem_mem hi_len
    have hhmem : (matList.getD i.1 []).getD k.1 0 ∈ matList.getD i.1 [] := by
      rw [List.getD_eq_getElem (matList.getD i.1 []) 0 (by rw [hrow]; exact k.2)]
      exact List.getElem_mem (by rw [hrow]; exact k.2)
    exact hmatRes.2.2.2.2.1 _ hrmem _ hhmem
  have hM_val : ∀ i k : Fin r,
      SLPArena.valAt ar3 x (M i k) = ∑ j : Fin F.length, (((C ^ j.1) i k : ℤ) : ℂ) * (F.get j).eval x := fun i k =>
    (hi_res i).2 k
  set berk := arenaBerkowitz r ar3 M
  have hberk := arenaBerkowitz_val r ar3 M x hM_lt
  set ar4 := berk.1
  set charHandles := berk.2
  have ht0_ar4 : ht0 < ar4.gates.length :=
    lt_of_lt_of_le ht0_ar2 (hmatRes.1.trans hberk.1).length_le
  have hhor := SLPArena.emitHorner_val ar4 charHandles ht0 x ht0_ar4 hberk.2.2.1
  set ar5 := (ar4.emitHorner charHandles ht0).1
  set hRes := (ar4.emitHorner charHandles ht0).2
  rw [SLPArena.eval_toSLPAt ar5 hhor.2.1 x, hhor.2.2]
  have ht0_val : SLPArena.valAt ar4 x ht0 = (t₀ : ℂ) := by
    rw [SLPArena.valAt_append ar1 ar4 (hfRes.1.trans (hmatRes.1.trans hberk.1)) x hc_t0.2.1, hc_t0.2.2]
  set M_F : Matrix (Fin r) (Fin r) ℂ := M.map (SLPArena.valAt ar3 x)
  have hMF_eq : M_F = ∑ j : Fin F.length, (F.get j).eval x • ((C.map (Int.castRingHom ℂ)) ^ j.1) := by
    ext i k
    simp only [M_F, Matrix.map_apply, hM_val i k, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpow : (C.map (Int.castRingHom ℂ)) ^ j.1 = (C ^ j.1).map (Int.castRingHom ℂ) := by
      induction j.1 with
      | zero => ext a b; simp [Matrix.one_apply]
      | succ k ih => rw [pow_succ, pow_succ, ih, ← Matrix.map_mul]
    rw [hpow, Matrix.map_apply, mul_comm]
    rfl
  have hsum_eval : ∑ i : Fin charHandles.length, SLPArena.valAt ar4 x (charHandles.get i) *
      (SLPArena.valAt ar4 x ht0) ^ (i : ℕ) = (M_F.charpoly).eval (t₀ : ℂ) := by
    rw [ht0_val]
    have hberk_eq := berkowitzCoeffs_eq_charpoly r M_F
    have heval_sum : (∑ k : Fin (r + 1), Polynomial.C ((berkowitzCoeffs r M_F).getD k.1 0) * Polynomial.X ^ k.1).eval (t₀ : ℂ) =
        ∑ k : Fin (r + 1), ((berkowitzCoeffs r M_F).getD k.1 0) * (t₀ : ℂ) ^ k.1 := by
      change Polynomial.aeval (t₀ : ℂ) _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => by simp
    rw [← hberk_eq, heval_sum]
    refine Fintype.sum_equiv (finCongr hberk.2.1) _ _ fun i => ?_
    have hget : SLPArena.valAt ar4 x (charHandles.get i) = (berkowitzCoeffs r M_F).getD i.1 0 := by
      have hm_eq := congrArg (fun l => l.getD i.1 0) hberk.2.2.2
      have hi_len : i.1 < charHandles.length := i.2
      have hblen : i.1 < (berkowitzCoeffs r M_F).length := by
        rw [berkowitzCoeffs_length]; exact (i.cast hberk.2.1).2
      change (charHandles.map (ar4.valAt x)).getD i.1 0 = (berkowitzCoeffs r M_F).getD i.1 0 at hm_eq
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hi_len, List.getElem?_eq_getElem hblen] at hm_eq
      rw [List.getD_eq_getElem _ 0 hblen]
      simpa [List.getD_eq_getElem?_getD] using hm_eq
    simpa [List.get_eq_getElem] using congrArg (· * (t₀ : ℂ) ^ i.1) hget
  rw [hsum_eval, Matrix.eval_charpoly]
  -- Diagonalize `M_Fᵀ` using Vandermonde of roots of `cyclotomic m ℂ`
  haveI : NeZero (m : ℂ) := ⟨Nat.cast_ne_zero.2 hm0⟩
  have hsep : (Polynomial.cyclotomic m ℂ).Separable := Polynomial.separable_cyclotomic m ℂ
  have hspl : ((Polynomial.cyclotomic m ℂ).map (algebraMap ℂ ℂ)).Splits := IsAlgClosed.splits _
  have hcard : Fintype.card ((Polynomial.cyclotomic m ℂ).rootSet ℂ) = r := by
    rw [card_rootSet_eq_natDegree hsep hspl, Polynomial.natDegree_cyclotomic m ℂ, hr_eq]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let ζ : Fin r → ℂ := fun i => (e i : ℂ)
  have hζ_roots : ∀ j, aeval (ζ j) ((cyclotomicZ m).map (Int.castRingHom ℂ)) = 0 := fun j => by
    rw [cyclotomicZ_map_C]
    exact (mem_rootSet.1 (e j).2).2
  have hdeg_Φ : (cyclotomicZ m).natDegree = r := by rw [cyclotomicZ_natDegree, hr_eq]
  have hV_conj : (C.map (Int.castRingHom ℂ))ᵀ * (Matrix.vandermonde ζ)ᵀ =
      (Matrix.vandermonde ζ)ᵀ * Matrix.diagonal ζ := by
    have hctv := companion_transpose_vandermonde (cyclotomicZ_monic m) (by omega)
      (fun j => ζ (j.cast hdeg_Φ)) (fun j => hζ_roots (j.cast hdeg_Φ))
    ext i k
    have h1 := congrArg (fun M : Matrix (Fin (cyclotomicZ m).natDegree) (Fin (cyclotomicZ m).natDegree) ℂ =>
      M (i.cast hdeg_Φ.symm) (k.cast hdeg_Φ.symm)) hctv
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vandermonde_apply, Matrix.diagonal_apply] at h1 ⊢
    have h1L : (∑ x : Fin (cyclotomicZ m).natDegree,
          (Matrix.of fun (a b : Fin (cyclotomicZ m).natDegree) =>
            if (a : ℕ) = (b : ℕ) + 1 then (1 : ℂ)
            else if (b : ℕ) + 1 = (cyclotomicZ m).natDegree then -((cyclotomicZ m).coeff (a : ℕ) : ℂ)
            else 0) x (i.cast hdeg_Φ.symm) * (ζ ((k.cast hdeg_Φ.symm).cast hdeg_Φ)) ^ (x : ℕ)) =
        ∑ y : Fin r, (C.map (Int.castRingHom ℂ)) y i * (ζ k) ^ (y : ℕ) := by
      refine Fintype.sum_equiv (finCongr hdeg_Φ) _ _ fun x => ?_
      have hcoeff : ((cyclotomicZ m).coeff (x : ℕ) : ℂ) = (cl.getD (x : ℕ) 0 : ℂ) := rfl
      simp only [Matrix.of_apply, Fin.val_cast, finCongr_apply, Matrix.map_apply, C, companionListZ,
        hdeg_Φ, hcoeff, Fin.cast_cast, Fin.cast_refl, id_eq, apply_ite (Int.castRingHom ℂ),
        map_neg, map_one, map_zero, eq_intCast]
    have h1R : (∑ x : Fin (cyclotomicZ m).natDegree,
          (ζ (x.cast hdeg_Φ)) ^ ((i.cast hdeg_Φ.symm : Fin _) : ℕ) *
            (if x = k.cast hdeg_Φ.symm then ζ (x.cast hdeg_Φ) else 0)) =
        ∑ y : Fin r, (ζ y) ^ (i : ℕ) * (if y = k then ζ y else 0) := by
      refine Fintype.sum_equiv (finCongr hdeg_Φ) _ _ fun x => ?_
      have heq : (x = k.cast hdeg_Φ.symm) ↔ (x.cast hdeg_Φ = k) := by
        constructor <;> intro h
        · rw [h, Fin.cast_cast, Fin.cast_refl]; rfl
        · rw [← h, Fin.cast_cast, Fin.cast_refl]; rfl
      simp only [Fin.val_cast, finCongr_apply, heq]
    rw [← h1L, ← h1R]
    exact h1
  have hζ_inj : Function.Injective ζ := fun a b h => e.injective (Subtype.ext h)
  have hV_unit : IsUnit ((Matrix.vandermonde ζ)ᵀ).det := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    refine isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ =>
      Finset.prod_ne_zero_iff.2 fun j hj => ?_)
    have hne : i ≠ j := ne_of_lt (Finset.mem_Ioi.1 hj)
    exact sub_ne_zero.2 (fun heq => hne (hζ_inj heq).symm)
  set V := (Matrix.vandermonde ζ)ᵀ
  have hpow_conj : ∀ k : ℕ, ((C.map (Int.castRingHom ℂ))ᵀ) ^ k * V = V * (Matrix.diagonal ζ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, Matrix.mul_assoc, hV_conj, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  have hMF_conj : M_Fᵀ * V = V * Matrix.diagonal (fun u => ∑ j : Fin F.length, (F.get j).eval x * ζ u ^ j.1) := by
    rw [hMF_eq, Matrix.transpose_sum]
    simp only [Matrix.transpose_smul, Matrix.transpose_pow, Finset.sum_mul, Matrix.smul_mul]
    simp_rw [hpow_conj, Matrix.diagonal_pow, ← Matrix.mul_smul, ← Matrix.mul_sum]
    congr 1
    ext u w
    by_cases h : u = w
    · subst h; simp [Matrix.diagonal_apply]
    · simp [Matrix.diagonal_apply, h]
  have hdet_eq : ((t₀ : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) - M_F).det =
      ((t₀ : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) -
        Matrix.diagonal (fun u => ∑ j : Fin F.length, (F.get j).eval x * ζ u ^ j.1)).det := by
    rw [← Matrix.det_transpose ((t₀ : ℂ) • 1 - M_F), Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one]
    apply hV_unit.mul_right_cancel
    rw [← Matrix.det_mul]
    have hmul : (((t₀ : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) - M_Fᵀ) * V) =
        V * ((t₀ : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) -
          Matrix.diagonal (fun u => ∑ j : Fin F.length, (F.get j).eval x * ζ u ^ j.1)) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
        Matrix.mul_one, hMF_conj]
    rw [hmul, Matrix.det_mul, mul_comm]
  have hsc : Matrix.scalar (Fin r) (t₀ : ℂ) = (t₀ : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
    ext a b
    rw [Matrix.scalar_apply]
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  rw [hsc, hdet_eq]
  have hdiag_sub : ((t₀ : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) -
      Matrix.diagonal (fun u => ∑ j : Fin F.length, (F.get j).eval x * ζ u ^ j.1)) =
      Matrix.diagonal (fun u => (t₀ : ℂ) - ∑ j : Fin F.length, (F.get j).eval x * ζ u ^ j.1) := by
    ext u w
    by_cases h : u = w <;> simp [h]
  rw [hdiag_sub, Matrix.det_diagonal]
  let he2 : Fin r ≃ ((Polynomial.cyclotomic m ℂ).rootSet ℂ).toFinset :=
    { toFun := fun i => ⟨ζ i, (Set.mem_toFinset).2 (e i).2⟩
      invFun := fun u => e.symm ⟨u.1, (Set.mem_toFinset).1 u.2⟩
      left_inv := fun i => by simp [ζ]
      right_inv := fun u => Subtype.ext (by simp [ζ]) }
  rw [← Finset.prod_coe_sort ((Polynomial.cyclotomic m ℂ).rootSet ℂ).toFinset]
  exact Fintype.prod_equiv he2 _ _ (fun u => rfl)

/-! ### Size and formal degree bounds for `SLPArena` and `p1ResSLP` -/

section ArenaBounds

variable {n : ℕ}

/-- Straight-line program bit size of an arena's gate list. -/
def SLPArena.size (a : SLPArena n) : ℕ :=
  a.gates.length + (a.gates.map SLPGate.constBits).sum

/-- Invariant that `a.degs` equals the exact formal degree scan of `a.gates`. -/
def SLPArena.DegOK (a : SLPArena n) : Prop :=
  a.degs = slpScan (fun ds g => g.deg ds) a.gates []

theorem SLPArena.empty_degOK : (SLPArena.empty n).DegOK := rfl

theorem SLPArena.empty_size : (SLPArena.empty n).size = 0 := rfl

theorem SLPArena.degOK_length {a : SLPArena n} (h : a.DegOK) :
    a.degs.length = a.gates.length := by
  rw [h, slpScan_length_eq, List.length_nil, zero_add]

theorem SLPArena.emit_degOK {a : SLPArena n} (h : a.DegOK) (g : SLPGate n) :
    (a.emit g).1.DegOK := by
  unfold SLPArena.DegOK SLPArena.emit
  rw [slpScan_append, slpScan_cons, slpScan_nil, ← h]

theorem SLPArena.emit_size (a : SLPArena n) (g : SLPGate n) :
    (a.emit g).1.size = a.size + 1 + g.constBits := by
  simp only [SLPArena.size, SLPArena.emit, List.length_append, List.length_singleton,
    List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
  omega

theorem SLPArena.emit_degs_prefix (a : SLPArena n) (g : SLPGate n) :
    a.degs <+: (a.emit g).1.degs := ⟨[g.deg a.degs], rfl⟩

theorem SLPArena.emit_degs_getD_lt {a b : SLPArena n}
    (hpref : a.degs <+: b.degs) {j : ℕ} (hj : j < a.degs.length) :
    b.degs.getD j 0 = a.degs.getD j 0 := by
  obtain ⟨extra, hbg⟩ := hpref
  rw [← hbg, List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hj,
    List.getElem_append_left hj]

theorem SLPArena.toSLPAt_size_le (a : SLPArena n) (idx : ℕ) :
    (a.toSLPAt idx).size ≤ a.size + 4 := by
  unfold SLPArena.toSLPAt
  split_ifs with heq
  · simp only [SLP.size, SLPArena.size]; omega
  · have h1 : (a.emitConst 0).1.size = a.size + 1 + (SLPGate.const (n := n) 0).constBits :=
      a.emit_size (.const 0)
    have h2 : ((a.emitConst 0).1.emitAdd idx (a.emitConst 0).2).1.size =
        (a.emitConst 0).1.size + 1 + (SLPGate.add (n := n) idx (a.emitConst 0).2).constBits :=
      (a.emitConst 0).1.emit_size (.add idx (a.emitConst 0).2)
    have hb0 : SLPGate.constBits (n := n) (.const 0) = 1 := by simp [SLPGate.constBits, bitLen]
    have hba : SLPGate.constBits (n := n) (.add idx (a.emitConst 0).2) = 0 := rfl
    have hsz : (⟨((a.emitConst 0).1.emitAdd idx (a.emitConst 0).2).1.gates⟩ : SLP n).size =
        ((a.emitConst 0).1.emitAdd idx (a.emitConst 0).2).1.size := rfl
    rw [hsz, h2, h1, hb0, hba]
    omega

theorem SLPArena.toSLPAt_deg_le {a : SLPArena n} (h : a.DegOK) (idx B : ℕ)
    (hB : ∀ d ∈ a.degs, d ≤ B) :
    (a.toSLPAt idx).deg ≤ B + 2 := by
  unfold SLPArena.toSLPAt SLP.deg SLP.degs
  split_ifs with heq
  · rw [← h]
    exact (foldr_max_le hB).trans (by omega)
  · have h2 := SLPArena.emit_degOK (SLPArena.emit_degOK h (.const 0)) (.add idx (a.emitConst 0).2)
    change ((a.emitConst 0).1.emitAdd idx (a.emitConst 0).2).1.DegOK at h2
    rw [← h2]
    refine foldr_max_le fun d hd => ?_
    simp only [SLPArena.emitAdd, SLPArena.emitConst, SLPArena.emit, List.mem_append,
      List.mem_singleton] at hd
    rcases hd with (hd | rfl) | rfl
    · exact (hB d hd).trans (by omega)
    · simp only [SLPGate.deg]; omega
    · simp only [SLPGate.deg]
      have hlen2 : (a.degs ++ [1]).getD a.gates.length 0 = 1 := by
        rw [← SLPArena.degOK_length h, List.getD_append_right _ _ _ _ le_rfl]; simp
      rw [hlen2]
      have hidx_le : (a.degs ++ [1]).getD idx 0 ≤ B + 1 := by
        by_cases hidx : idx < a.degs.length
        · rw [List.getD_append _ _ _ _ hidx]
          have hm : a.degs.getD idx 0 ∈ a.degs := by
            rw [List.getD_eq_getElem _ _ hidx]; exact List.getElem_mem hidx
          exact (hB _ hm).trans (by omega)
        · by_cases hlen : idx = a.degs.length
          · subst hlen; rw [List.getD_append_right _ _ _ _ le_rfl]; simp
          · rw [List.getD_eq_default _ _ (by simp; omega)]; simp
      omega

theorem SLPArena.emitConst_deg {a : SLPArena n} (h : a.DegOK) (c : ℤ) :
    (a.emitConst c).1.DegOK ∧ (a.emitConst c).2 = a.gates.length ∧
      (a.emitConst c).2 < (a.emitConst c).1.gates.length ∧
      (a.emitConst c).1.degs.getD (a.emitConst c).2 0 = 1 ∧
      a.degs <+: (a.emitConst c).1.degs ∧ a.gates <+: (a.emitConst c).1.gates ∧
      (a.emitConst c).1.size = a.size + 1 + bitLen c ∧
      ∀ d ∈ (a.emitConst c).1.degs, d ∈ a.degs ∨ d = 1 := by
  refine ⟨SLPArena.emit_degOK h _, rfl, by simp [emitConst, emit],
    by simp [emitConst, emit, SLPArena.degOK_length h, SLPGate.deg], a.emit_degs_prefix _,
    a.emit_prefix _, by rw [emitConst, a.emit_size]; rfl, fun d hd => ?_⟩
  simp only [emitConst, emit, List.mem_append, List.mem_singleton, SLPGate.deg] at hd
  exact hd

theorem SLPArena.emitAdd_deg {a : SLPArena n} (h : a.DegOK) (j k : ℕ) :
    (a.emitAdd j k).1.DegOK ∧ (a.emitAdd j k).2 = a.gates.length ∧
      (a.emitAdd j k).2 < (a.emitAdd j k).1.gates.length ∧
      (a.emitAdd j k).1.degs.getD (a.emitAdd j k).2 0 = max (a.degs.getD j 0) (a.degs.getD k 0) + 1 ∧
      a.degs <+: (a.emitAdd j k).1.degs ∧ a.gates <+: (a.emitAdd j k).1.gates ∧
      (a.emitAdd j k).1.size = a.size + 1 :=
  ⟨SLPArena.emit_degOK h _, rfl, by simp [emitAdd, emit],
    by simp [emitAdd, emit, SLPArena.degOK_length h, SLPGate.deg],
    a.emit_degs_prefix _, a.emit_prefix _, by rw [emitAdd, a.emit_size]; rfl⟩

theorem SLPArena.emitSub_deg {a : SLPArena n} (h : a.DegOK) (j k : ℕ) :
    (a.emitSub j k).1.DegOK ∧ (a.emitSub j k).2 = a.gates.length ∧
      (a.emitSub j k).2 < (a.emitSub j k).1.gates.length ∧
      (a.emitSub j k).1.degs.getD (a.emitSub j k).2 0 = max (a.degs.getD j 0) (a.degs.getD k 0) + 1 ∧
      a.degs <+: (a.emitSub j k).1.degs ∧ a.gates <+: (a.emitSub j k).1.gates ∧
      (a.emitSub j k).1.size = a.size + 1 :=
  ⟨SLPArena.emit_degOK h _, rfl, by simp [emitSub, emit],
    by simp [emitSub, emit, SLPArena.degOK_length h, SLPGate.deg],
    a.emit_degs_prefix _, a.emit_prefix _, by rw [emitSub, a.emit_size]; rfl⟩

theorem SLPArena.emitMul_deg {a : SLPArena n} (h : a.DegOK) (j k : ℕ) :
    (a.emitMul j k).1.DegOK ∧ (a.emitMul j k).2 = a.gates.length ∧
      (a.emitMul j k).2 < (a.emitMul j k).1.gates.length ∧
      (a.emitMul j k).1.degs.getD (a.emitMul j k).2 0 = a.degs.getD j 0 + a.degs.getD k 0 ∧
      a.degs <+: (a.emitMul j k).1.degs ∧ a.gates <+: (a.emitMul j k).1.gates ∧
      (a.emitMul j k).1.size = a.size + 1 :=
  ⟨SLPArena.emit_degOK h _, rfl, by simp [emitMul, emit],
    by simp [emitMul, emit, SLPArena.degOK_length h, SLPGate.deg],
    a.emit_degs_prefix _, a.emit_prefix _, by rw [emitMul, a.emit_size]; rfl⟩

private theorem SLPArena.shiftGate_constBits (off idx : ℕ) (g : SLPGate n) :
    (SLPArena.shiftGate off idx g).constBits = g.constBits := by
  cases g <;> rfl

private theorem SLPArena.embedLoop_bounds (off idx : ℕ) (cur : SLPArena n)
    (gs : List (SLPGate n)) (dacc : List ℕ)
    (hcur : cur.DegOK) (hoff : cur.gates.length = off + idx) (hdlen : dacc.length = idx)
    (hmatch : ∀ k < idx, cur.degs.getD (off + k) 0 = dacc.getD k 0) :
    let res := SLPArena.embedLoop off idx cur gs
    res.1.DegOK ∧ cur.degs <+: res.1.degs ∧ cur.gates <+: res.1.gates ∧
    res.1.size = cur.size + gs.length + (gs.map SLPGate.constBits).sum ∧
    (0 < gs.length → res.2 < res.1.gates.length ∧
      res.1.degs.getD res.2 0 = (slpScan (fun ds g => g.deg ds) gs dacc).getLastD 0) ∧
    ∀ d ∈ res.1.degs, d ∈ cur.degs ∨ d ∈ slpScan (fun ds g => g.deg ds) gs dacc := by
  induction gs generalizing idx cur dacc with
  | nil =>
    simp only [embedLoop, List.length_nil, List.map_nil, List.sum_nil, add_zero]
    exact ⟨hcur, List.prefix_rfl, List.prefix_rfl, trivial, fun h => absurd h (Nat.lt_irrefl 0),
      fun d hd => Or.inl hd⟩
  | cons g gs ih =>
    simp only [embedLoop, List.length_cons, List.map_cons, List.sum_cons]
    set g' := shiftGate off idx g
    set cur' := (cur.emit g').1
    have hdeg' : cur'.DegOK := SLPArena.emit_degOK hcur g'
    have hsz' : cur'.size = cur.size + 1 + g.constBits := by
      rw [cur.emit_size g', shiftGate_constBits]
    have hlen' : cur'.gates.length = off + (idx + 1) := by
      simp only [cur', emit, List.length_append, List.length_singleton, hoff]; omega
    have hgdeg : g'.deg cur.degs = g.deg dacc := by
      have href : ∀ j, cur.degs.getD (if j < idx then j + off else idx + off) 0 = dacc.getD j 0 := by
        intro j
        by_cases hj : j < idx
        · rw [if_pos hj, add_comm j off]; exact hmatch j hj
        · rw [if_neg hj, List.getD_eq_default _ _ (by rw [SLPArena.degOK_length hcur, hoff]; omega),
            List.getD_eq_default _ _ (by omega)]
      cases g <;> simp only [g', shiftGate, SLPGate.deg, href]
    have hmatch' : ∀ k < idx + 1, cur'.degs.getD (off + k) 0 = (dacc ++ [g.deg dacc]).getD k 0 := by
      intro k hk
      by_cases hlt : k < idx
      · rw [cur.emit_degs_getD_lt (cur.emit_degs_prefix g') (by rw [SLPArena.degOK_length hcur, hoff]; omega),
          hmatch k hlt, List.getD_append _ _ _ _ (by omega)]
      · have hkeq : k = idx := by omega
        rw [hkeq]
        rw [show off + idx = cur.degs.length by rw [SLPArena.degOK_length hcur, hoff]]
        simp only [cur', emit, List.getD_append_right, le_refl, Nat.sub_self, List.getD_cons_zero,
          hgdeg, hdlen]
    have ihr := ih (idx + 1) cur' (dacc ++ [g.deg dacc]) hdeg' hlen' (by simp [hdlen]) hmatch'
    refine ⟨ihr.1, (cur.emit_degs_prefix g').trans ihr.2.1, (cur.emit_prefix g').trans ihr.2.2.1, ?_, ?_, ?_⟩
    · rw [ihr.2.2.2.1, hsz']; omega
    · intro _
      cases gs with
      | nil =>
        simp only [embedLoop, slpScan_cons, slpScan_nil]
        have hlast : (dacc ++ [g.deg dacc]).getLastD 0 = g.deg dacc := by simp
        rw [hlast, show off + (idx + 1) - 1 = cur.gates.length by omega]
        refine ⟨by simp [cur', emit], ?_⟩
        rw [show cur.gates.length = cur.degs.length from (SLPArena.degOK_length hcur).symm]
        simp [cur', emit, hgdeg]
      | cons g2 gs2 =>
        exact ihr.2.2.2.2.1 (by simp)
    · intro d hd
      rcases ihr.2.2.2.2.2 d hd with hd1 | hd1
      · simp only [cur', emit, List.mem_append, List.mem_singleton] at hd1
        rcases hd1 with hd1 | rfl
        · exact Or.inl hd1
        · rw [hgdeg]; exact Or.inr (step_mem_slpScan _ g gs dacc)
      · exact Or.inr hd1

theorem SLPArena.embedSLP_bounds {a : SLPArena n} (h : a.DegOK) (P : SLP n) :
    let res := a.embedSLP P
    res.1.DegOK ∧ a.degs <+: res.1.degs ∧ a.gates <+: res.1.gates ∧
    res.2 < res.1.gates.length ∧ res.1.size ≤ a.size + P.size + 2 ∧
    res.1.degs.getD res.2 0 ≤ P.deg + 1 ∧
    ∀ d ∈ res.1.degs, d ≤ max (a.degs.foldr max 0) (P.deg + 1) := by
  unfold SLPArena.embedSLP
  cases hg : P.gates with
  | nil =>
    dsimp only
    have hc := a.emitConst_deg h 0
    have hb0 : bitLen 0 = 1 := by simp [bitLen]
    have hsz := hc.2.2.2.2.2.2.1
    rw [hb0] at hsz
    refine ⟨hc.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.1, hsz.trans_le (by omega),
      by rw [hc.2.2.2.1]; omega, fun d hd => ?_⟩
    rcases hc.2.2.2.2.2.2.2 d hd with hd1 | rfl
    · exact (le_foldr_max hd1).trans (le_max_left _ _)
    · exact le_trans (by omega) (le_max_right _ _)
  | cons g gs =>
    have hb := SLPArena.embedLoop_bounds a.gates.length 0 a (g :: gs) [] h (by omega) rfl
      (fun k hk => by omega)
    have hP_deg : ∀ d ∈ slpScan (fun ds g => g.deg ds) (g :: gs) [], d ≤ P.deg := fun d hd => by
      have : d ∈ P.degs := by unfold SLP.degs; rw [hg]; exact hd
      exact le_foldr_max this
    have hP_sz : (g :: gs).length + ((g :: gs).map SLPGate.constBits).sum = P.size := by
      unfold SLP.size; rw [hg]
    have hsz_le : (SLPArena.embedLoop a.gates.length 0 a (g :: gs)).1.size ≤ a.size + P.size + 2 := by
      rw [hb.2.2.2.1, add_assoc, hP_sz]; omega
    refine ⟨hb.1, hb.2.1, hb.2.2.1, (hb.2.2.2.2.1 (by simp)).1, hsz_le, ?_,
      fun d hd => ?_⟩
    · rw [(hb.2.2.2.2.1 (by simp)).2]
      rcases (slpScan (fun ds g => g.deg ds) (g :: gs) []).eq_nil_or_concat with he | ⟨L, b, hbL⟩
      · simp [he]
      · rw [hbL, List.concat_eq_append]
        have hlast : (L ++ [b]).getLastD 0 = b := by
          induction L <;> simp [List.getLastD]
        rw [hlast]
        exact (hP_deg b (by rw [hbL]; simp)).trans (by omega)
    · rcases hb.2.2.2.2.2 d hd with hd1 | hd1
      · exact (le_foldr_max hd1).trans (le_max_left _ _)
      · exact ((hP_deg d hd1).trans (by omega)).trans (le_max_right _ _)

theorem SLPArena.emitLinComb_bounds {a : SLPArena n} (h : a.DegOK) (ts : List (ℤ × ℕ)) (D B : ℕ)
    (hts : ∀ p ∈ ts, p.2 < a.gates.length ∧ a.degs.getD p.2 0 ≤ D)
    (hbits : ∀ p ∈ ts, bitLen p.1 ≤ B) :
    let res := a.emitLinComb ts
    res.1.DegOK ∧ a.degs <+: res.1.degs ∧ a.gates <+: res.1.gates ∧
    res.2 < res.1.gates.length ∧
    res.1.size ≤ a.size + 2 + ts.length * (3 + B) ∧
    res.1.degs.getD res.2 0 ≤ D + ts.length + 1 ∧
    ∀ d ∈ res.1.degs, d ≤ max (a.degs.foldr max 0) (D + ts.length + 1) := by
  unfold SLPArena.emitLinComb
  have h0 := a.emitConst_deg h 0
  have hb0 : bitLen 0 = 1 := by simp [bitLen]
  have hfold : ∀ (l : List (ℤ × ℕ)) (st : SLPArena n × ℕ) (D₀ : ℕ),
      D + 1 ≤ D₀ →
      st.1.DegOK → a.degs <+: st.1.degs → a.gates <+: st.1.gates →
      st.2 < st.1.gates.length → st.1.degs.getD st.2 0 ≤ D₀ →
      (∀ d ∈ st.1.degs, d ≤ max (a.degs.foldr max 0) (D₀ + l.length)) →
      (∀ p ∈ l, p.2 < a.gates.length ∧ a.degs.getD p.2 0 ≤ D) → (∀ p ∈ l, bitLen p.1 ≤ B) →
      let res := l.foldl (fun (st : SLPArena n × ℕ) p =>
        if p.1 = (0 : ℤ) then st
        else
          let (a1, hc) := st.1.emitConst p.1
          let (a2, hm) := a1.emitMul hc p.2
          a2.emitAdd st.2 hm) st
      res.1.DegOK ∧ a.degs <+: res.1.degs ∧ a.gates <+: res.1.gates ∧
      res.2 < res.1.gates.length ∧
      res.1.size ≤ st.1.size + l.length * (3 + B) ∧
      res.1.degs.getD res.2 0 ≤ D₀ + l.length ∧
      ∀ d ∈ res.1.degs, d ≤ max (a.degs.foldr max 0) (D₀ + l.length) := by
    intro l
    induction l with
    | nil =>
      intro st D₀ _ hd hp hpg hlt hst hmax _ _
      exact ⟨hd, hp, hpg, hlt, by simp, hst, hmax⟩
    | cons p l ih =>
      intro st D₀ hD₀ hd hp hpg hlt hst hmax hl1 hl2
      simp only [List.foldl_cons, List.length_cons]
      have hp1 := hl1 p (List.mem_cons.2 (Or.inl rfl))
      have hp2 := hl2 p (List.mem_cons.2 (Or.inl rfl))
      have hl1' : ∀ q ∈ l, q.2 < a.gates.length ∧ a.degs.getD q.2 0 ≤ D :=
        fun q hq => hl1 q (List.mem_cons_of_mem _ hq)
      have hl2' : ∀ q ∈ l, bitLen q.1 ≤ B := fun q hq => hl2 q (List.mem_cons_of_mem _ hq)
      simp only [List.length_cons] at hmax
      have hmax_next : ∀ d ∈ st.1.degs, d ≤ max (a.degs.foldr max 0) ((D₀ + 1) + l.length) :=
        fun d hd' => (hmax d hd').trans (max_le_max_left _ (by omega))
      split_ifs with hzero
      · have ihr := ih st (D₀ + 1) (by omega) hd hp hpg hlt (hst.trans (by omega)) hmax_next hl1' hl2'
        have hmul_le : l.length * (3 + B) ≤ (l.length + 1) * (3 + B) :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
        refine ⟨ihr.1, ihr.2.1, ihr.2.2.1, ihr.2.2.2.1, ihr.2.2.2.2.1.trans (Nat.add_le_add_left hmul_le _),
          ihr.2.2.2.2.2.1.trans (by omega), ?_⟩
        · intro d hd'; exact (ihr.2.2.2.2.2.2 d hd').trans (max_le_max_left _ (by omega))
      · have hc := st.1.emitConst_deg hd p.1
        have hm := (st.1.emitConst p.1).1.emitMul_deg hc.1 (st.1.emitConst p.1).2 p.2
        have ha := ((st.1.emitConst p.1).1.emitMul (st.1.emitConst p.1).2 p.2).1.emitAdd_deg hm.1
          st.2 ((st.1.emitConst p.1).1.emitMul (st.1.emitConst p.1).2 p.2).2
        set a1 := (st.1.emitConst p.1).1
        set hcIdx := (st.1.emitConst p.1).2
        set a2 := (a1.emitMul hcIdx p.2).1
        set hmIdx := (a1.emitMul hcIdx p.2).2
        set a3 := (a2.emitAdd st.2 hmIdx).1
        set haIdx := (a2.emitAdd st.2 hmIdx).2
        have hpref_st_a1 : st.1.degs <+: a1.degs := hc.2.2.2.2.1
        have hpref_st_a2 : st.1.degs <+: a2.degs := hpref_st_a1.trans hm.2.2.2.2.1
        have hpref_st_a3 : st.1.degs <+: a3.degs := hpref_st_a2.trans ha.2.2.2.2.1
        have hpg_st_a3 : st.1.gates <+: a3.gates :=
          hc.2.2.2.2.2.1.trans (hm.2.2.2.2.2.1.trans ha.2.2.2.2.2.1)
        have hp2_val : a1.degs.getD p.2 0 ≤ D := by
          rw [emit_degs_getD_lt (hp.trans hpref_st_a1) (by rw [SLPArena.degOK_length h]; exact hp1.1)]
          exact hp1.2
        have hhm_deg : a2.degs.getD hmIdx 0 ≤ D₀ := by
          rw [hm.2.2.2.1, hc.2.2.2.1]; omega
        have hst2_deg : a2.degs.getD st.2 0 ≤ D₀ := by
          rw [emit_degs_getD_lt hpref_st_a2 (by rw [SLPArena.degOK_length hd]; exact hlt)]
          exact hst
        have hha_deg : a3.degs.getD haIdx 0 ≤ D₀ + 1 := by
          rw [ha.2.2.2.1]; exact Nat.succ_le_succ (max_le hst2_deg hhm_deg)
        have hmax3 : ∀ d ∈ a3.degs, d ≤ max (a.degs.foldr max 0) ((D₀ + 1) + l.length) := by
          intro d hd3
          simp only [a3, emitAdd, emit, List.mem_append, List.mem_singleton] at hd3
          rcases hd3 with hd2 | rfl
          · simp only [a2, emitMul, emit, List.mem_append, List.mem_singleton] at hd2
            rcases hd2 with hd1 | rfl
            · rcases hc.2.2.2.2.2.2.2 d hd1 with hds | rfl
              · exact hmax_next d hds
              · exact le_trans (by omega) (le_max_right _ _)
            · have hdeg : SLPGate.deg (n := n) a1.degs (SLPGate.mul hcIdx p.2) ≤ D₀ := by
                dsimp only [SLPGate.deg]; rw [← hm.2.2.2.1]; exact hhm_deg
              exact hdeg.trans (le_trans (by omega) (le_max_right _ _))
          · have hdeg : SLPGate.deg (n := n) a2.degs (SLPGate.add st.2 hmIdx) ≤ D₀ + 1 := by
              dsimp only [SLPGate.deg]; rw [← ha.2.2.2.1]; exact hha_deg
            exact hdeg.trans (le_trans (by omega) (le_max_right _ _))
        have hsz3 : a3.size ≤ st.1.size + (3 + B) := by
          have hs1 := hc.2.2.2.2.2.2.1
          have hs2 := hm.2.2.2.2.2.2
          have hs3 := ha.2.2.2.2.2.2
          omega
        have ihr := ih (a3, haIdx) (D₀ + 1) (by omega) ha.1 (hp.trans hpref_st_a3)
          (hpg.trans hpg_st_a3) ha.2.2.1 hha_deg hmax3 hl1' hl2'
        refine ⟨ihr.1, ihr.2.1, ihr.2.2.1, ihr.2.2.2.1, ?_, ihr.2.2.2.2.2.1.trans (by omega), ?_⟩
        · calc (l.foldl _ (a3, haIdx)).1.size ≤ a3.size + l.length * (3 + B) := ihr.2.2.2.2.1
            _ ≤ st.1.size + (3 + B) + l.length * (3 + B) := by omega
            _ = st.1.size + (l.length + 1) * (3 + B) := by ring
        · intro d hd'; exact (ihr.2.2.2.2.2.2 d hd').trans (max_le_max_left _ (by omega))
  have hmax0 : ∀ d ∈ (a.emitConst 0).1.degs, d ≤ max (a.degs.foldr max 0) ((D + 1) + ts.length) := fun d hd => by
    rcases h0.2.2.2.2.2.2.2 d hd with hd1 | rfl
    · exact (le_foldr_max hd1).trans (le_max_left _ _)
    · exact le_trans (by omega) (le_max_right _ _)
  have res := hfold ts (a.emitConst 0) (D + 1) le_rfl h0.1 h0.2.2.2.2.1 h0.2.2.2.2.2.1 h0.2.2.1
    (by rw [h0.2.2.2.1]; omega) hmax0 hts hbits
  have hsz0 : (a.emitConst 0).1.size = a.size + 2 := by rw [h0.2.2.2.2.2.2.1, hb0]
  have hszr := res.2.2.2.2.1
  refine ⟨res.1, res.2.1, res.2.2.1, res.2.2.2.1, hszr.trans (by omega),
    res.2.2.2.2.2.1.trans (by omega), ?_⟩
  · intro d hd'; exact (res.2.2.2.2.2.2 d hd').trans (max_le_max_left _ (by omega))

theorem SLPArena.emitSum_bounds {a : SLPArena n} (h : a.DegOK) (xs : List ℕ) (D : ℕ)
    (hxs : ∀ x ∈ xs, x < a.gates.length ∧ a.degs.getD x 0 ≤ D) :
    let res := a.emitSum xs
    res.1.DegOK ∧ a.degs <+: res.1.degs ∧ a.gates <+: res.1.gates ∧
    res.2 < res.1.gates.length ∧
    res.1.size ≤ a.size + xs.length + 2 ∧
    res.1.degs.getD res.2 0 ≤ D + xs.length + 1 ∧
    ∀ d ∈ res.1.degs, d ≤ max (a.degs.foldr max 0) (D + xs.length + 1) := by
  unfold SLPArena.emitSum
  cases xs with
  | nil =>
    have hc := a.emitConst_deg h 0
    have hb0 : bitLen 0 = 1 := by simp [bitLen]
    have hsz := hc.2.2.2.2.2.2.1
    rw [hb0] at hsz
    refine ⟨hc.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.1, hsz.trans_le (by omega),
      by rw [hc.2.2.2.1]; omega, fun d hd => ?_⟩
    rcases hc.2.2.2.2.2.2.2 d hd with hd1 | rfl
    · exact (le_foldr_max hd1).trans (le_max_left _ _)
    · exact le_trans (by omega) (le_max_right _ _)
  | cons y ys =>
    have hfold : ∀ (l : List ℕ) (st : SLPArena n × ℕ) (D₀ : ℕ),
        D ≤ D₀ → st.1.DegOK → a.degs <+: st.1.degs → a.gates <+: st.1.gates →
        st.2 < st.1.gates.length → st.1.degs.getD st.2 0 ≤ D₀ →
        (∀ d ∈ st.1.degs, d ≤ max (a.degs.foldr max 0) (D₀ + l.length)) →
        (∀ x ∈ l, x < a.gates.length ∧ a.degs.getD x 0 ≤ D) →
        let res := l.foldl (fun st z => st.1.emitAdd st.2 z) st
        res.1.DegOK ∧ a.degs <+: res.1.degs ∧ a.gates <+: res.1.gates ∧
        res.2 < res.1.gates.length ∧
        res.1.size ≤ st.1.size + l.length ∧
        res.1.degs.getD res.2 0 ≤ D₀ + l.length ∧
        ∀ d ∈ res.1.degs, d ≤ max (a.degs.foldr max 0) (D₀ + l.length) := by
      intro l
      induction l with
      | nil => intro st D₀ _ hd hp hpg hlt hst hmax _; exact ⟨hd, hp, hpg, hlt, by simp, hst, hmax⟩
      | cons z zs ih =>
        intro st D₀ hD₀ hd hp hpg hlt hst hmax hl
        simp only [List.foldl_cons, List.length_cons]
        have hz := hl z (List.mem_cons.2 (Or.inl rfl))
        have ha := st.1.emitAdd_deg hd st.2 z
        have hz_deg : st.1.degs.getD z 0 ≤ D₀ := by
          rw [emit_degs_getD_lt hp (by rw [SLPArena.degOK_length h]; exact hz.1)]
          exact hz.2.trans hD₀
        have hha_deg : (st.1.emitAdd st.2 z).1.degs.getD (st.1.emitAdd st.2 z).2 0 ≤ D₀ + 1 := by
          rw [ha.2.2.2.1]; exact Nat.succ_le_succ (max_le hst hz_deg)
        simp only [List.length_cons] at hmax
        have hmax_next : ∀ d ∈ st.1.degs, d ≤ max (a.degs.foldr max 0) ((D₀ + 1) + zs.length) :=
          fun d hd' => (hmax d hd').trans (max_le_max_left _ (by omega))
        have hmax1 : ∀ d ∈ (st.1.emitAdd st.2 z).1.degs, d ≤ max (a.degs.foldr max 0) ((D₀ + 1) + zs.length) := by
          intro d hd1
          simp only [emitAdd, emit, List.mem_append, List.mem_singleton] at hd1
          rcases hd1 with hd0 | rfl
          · exact hmax_next d hd0
          · have hdeg : SLPGate.deg (n := n) st.1.degs (SLPGate.add st.2 z) ≤ D₀ + 1 := by
              simpa [emitAdd, emit, SLPArena.degOK_length hd] using hha_deg
            exact hdeg.trans (le_trans (by omega) (le_max_right _ _))
        have ihr := ih (st.1.emitAdd st.2 z) (D₀ + 1) (by omega) ha.1 (hp.trans ha.2.2.2.2.1)
          (hpg.trans ha.2.2.2.2.2.1) ha.2.2.1 hha_deg hmax1 (fun w hw => hl w (List.mem_cons_of_mem _ hw))
        have hsz1 := ha.2.2.2.2.2.2
        have hszr := ihr.2.2.2.2.1
        refine ⟨ihr.1, ihr.2.1, ihr.2.2.1, ihr.2.2.2.1, hszr.trans (by omega),
          ihr.2.2.2.2.2.1.trans (by omega), ?_⟩
        · intro d hd'; exact (ihr.2.2.2.2.2.2 d hd').trans (max_le_max_left _ (by omega))
    have hy := hxs y (List.mem_cons.2 (Or.inl rfl))
    have res := hfold ys (a, y) D le_rfl h List.prefix_rfl List.prefix_rfl hy.1 hy.2
      (fun d hd => (le_foldr_max hd).trans (le_max_left _ _))
      (fun w hw => hxs w (List.mem_cons_of_mem _ hw))
    have hszr := res.2.2.2.2.1
    dsimp only at hszr
    simp only [List.length_cons]
    refine ⟨res.1, res.2.1, res.2.2.1, res.2.2.2.1, hszr.trans (by omega),
      res.2.2.2.2.2.1.trans (by omega), ?_⟩
    · intro d hd'; exact (res.2.2.2.2.2.2 d hd').trans (max_le_max_left _ (by omega))

theorem SLPArena.emitHorner_bounds {a : SLPArena n} (h : a.DegOK) (cs : List ℕ) (x D : ℕ)
    (hx : x < a.gates.length) (hxd : a.degs.getD x 0 ≤ 1)
    (hcs : ∀ c ∈ cs, c < a.gates.length ∧ a.degs.getD c 0 ≤ D) :
    let res := a.emitHorner cs x
    res.1.DegOK ∧ a.degs <+: res.1.degs ∧ a.gates <+: res.1.gates ∧
    res.2 < res.1.gates.length ∧
    res.1.size ≤ a.size + 2 * cs.length + 2 ∧
    res.1.degs.getD res.2 0 ≤ D + 2 * cs.length + 1 ∧
    ∀ d ∈ res.1.degs, d ≤ max (a.degs.foldr max 0) (D + 2 * cs.length + 1) := by
  unfold SLPArena.emitHorner
  cases hrev : cs.reverse with
  | nil =>
    have hc := a.emitConst_deg h 0
    have hb0 : bitLen 0 = 1 := by simp [bitLen]
    have hsz := hc.2.2.2.2.2.2.1
    rw [hb0] at hsz
    refine ⟨hc.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.1, hsz.trans_le (by omega),
      by rw [hc.2.2.2.1]; omega, fun d hd => ?_⟩
    rcases hc.2.2.2.2.2.2.2 d hd with hd1 | rfl
    · exact (le_foldr_max hd1).trans (le_max_left _ _)
    · exact le_trans (by omega) (le_max_right _ _)
  | cons cLast rest =>
    have hfold : ∀ (l : List ℕ) (st : SLPArena n × ℕ) (D₀ : ℕ),
        D ≤ D₀ → st.1.DegOK → a.degs <+: st.1.degs → a.gates <+: st.1.gates →
        st.2 < st.1.gates.length → st.1.degs.getD st.2 0 ≤ D₀ →
        (∀ d ∈ st.1.degs, d ≤ max (a.degs.foldr max 0) (D₀ + 2 * l.length)) →
        (∀ c ∈ l, c < a.gates.length ∧ a.degs.getD c 0 ≤ D) →
        let res := l.foldl (fun (st : SLPArena n × ℕ) ci =>
          let (a1, hp) := st.1.emitMul st.2 x
          a1.emitAdd hp ci) st
        res.1.DegOK ∧ a.degs <+: res.1.degs ∧ a.gates <+: res.1.gates ∧
        res.2 < res.1.gates.length ∧
        res.1.size ≤ st.1.size + 2 * l.length ∧
        res.1.degs.getD res.2 0 ≤ D₀ + 2 * l.length ∧
        ∀ d ∈ res.1.degs, d ≤ max (a.degs.foldr max 0) (D₀ + 2 * l.length) := by
      intro l
      induction l with
      | nil => intro st D₀ _ hd hp hpg hlt hst hmax _; exact ⟨hd, hp, hpg, hlt, by simp, hst, hmax⟩
      | cons ci l ih =>
        intro st D₀ hD₀ hd hp hpg hlt hst hmax hl
        simp only [List.foldl_cons, List.length_cons]
        have hci := hl ci (List.mem_cons.2 (Or.inl rfl))
        have hm := st.1.emitMul_deg hd st.2 x
        set a1 := (st.1.emitMul st.2 x).1
        set hpIdx := (st.1.emitMul st.2 x).2
        have ha := a1.emitAdd_deg hm.1 hpIdx ci
        set a2 := (a1.emitAdd hpIdx ci).1
        set haIdx := (a1.emitAdd hpIdx ci).2
        have hx_deg : st.1.degs.getD x 0 ≤ 1 := by
          rw [emit_degs_getD_lt hp (by rw [SLPArena.degOK_length h]; exact hx)]; exact hxd
        have hhp_deg : a1.degs.getD hpIdx 0 ≤ D₀ + 1 := by
          rw [hm.2.2.2.1]; exact add_le_add hst hx_deg
        have hci_deg : a1.degs.getD ci 0 ≤ D₀ := by
          rw [emit_degs_getD_lt (hp.trans hm.2.2.2.2.1) (by rw [SLPArena.degOK_length h]; exact hci.1)]
          exact hci.2.trans hD₀
        have hha_deg : a2.degs.getD haIdx 0 ≤ D₀ + 2 := by
          rw [ha.2.2.2.1]; exact Nat.succ_le_succ (max_le hhp_deg (hci_deg.trans (by omega)))
        simp only [List.length_cons] at hmax
        have hmax_next : ∀ d ∈ st.1.degs, d ≤ max (a.degs.foldr max 0) ((D₀ + 2) + 2 * l.length) :=
          fun d hd' => (hmax d hd').trans (max_le_max_left _ (by omega))
        have hmax2 : ∀ d ∈ a2.degs, d ≤ max (a.degs.foldr max 0) ((D₀ + 2) + 2 * l.length) := by
          intro d hd2
          simp only [a2, emitAdd, emit, List.mem_append, List.mem_singleton] at hd2
          rcases hd2 with hd1 | rfl
          · simp only [a1, emitMul, emit, List.mem_append, List.mem_singleton] at hd1
            rcases hd1 with hd0 | rfl
            · exact hmax_next d hd0
            · have hdeg : SLPGate.deg (n := n) st.1.degs (SLPGate.mul st.2 x) ≤ D₀ + 1 := by
                dsimp only [SLPGate.deg]; rw [← hm.2.2.2.1]; exact hhp_deg
              exact hdeg.trans (le_trans (by omega) (le_max_right _ _))
          · have hdeg : SLPGate.deg (n := n) a1.degs (SLPGate.add hpIdx ci) ≤ D₀ + 2 := by
              dsimp only [SLPGate.deg]; rw [← ha.2.2.2.1]; exact hha_deg
            exact hdeg.trans (le_trans (by omega) (le_max_right _ _))
        have ihr := ih (a2, haIdx) (D₀ + 2) (by omega) ha.1
          (hp.trans (hm.2.2.2.2.1.trans ha.2.2.2.2.1))
          (hpg.trans (hm.2.2.2.2.2.1.trans ha.2.2.2.2.2.1)) ha.2.2.1 hha_deg hmax2
          (fun w hw => hl w (List.mem_cons_of_mem _ hw))
        have hsz1 := ha.2.2.2.2.2.2
        have hsz2 := hm.2.2.2.2.2.2
        have hszr := ihr.2.2.2.2.1
        dsimp only at hszr
        refine ⟨ihr.1, ihr.2.1, ihr.2.2.1, ihr.2.2.2.1, hszr.trans (by omega),
          ihr.2.2.2.2.2.1.trans (by omega), ?_⟩
        · intro d hd'; exact (ihr.2.2.2.2.2.2 d hd').trans (max_le_max_left _ (by omega))
    have hcLast : cLast ∈ cs := List.mem_reverse.1 (by rw [hrev]; exact List.mem_cons.2 (Or.inl rfl))
    have hcLast_spec := hcs cLast hcLast
    have hrest_spec : ∀ c ∈ rest, c < a.gates.length ∧ a.degs.getD c 0 ≤ D := fun c hc =>
      hcs c (List.mem_reverse.1 (by rw [hrev]; exact List.mem_cons_of_mem _ hc))
    have hlen : cs.length = rest.length + 1 := by
      have := congrArg List.length hrev; rw [List.length_reverse] at this; simp [this]
    have res := hfold rest (a, cLast) D le_rfl h List.prefix_rfl List.prefix_rfl hcLast_spec.1 hcLast_spec.2
      (fun d hd => (le_foldr_max hd).trans (le_max_left _ _)) hrest_spec
    have hszr := res.2.2.2.2.1
    dsimp only at hszr
    refine ⟨res.1, res.2.1, res.2.2.1, res.2.2.2.1, hszr.trans (by omega),
      res.2.2.2.2.2.1.trans (by omega), ?_⟩
    · intro d hd'; exact (res.2.2.2.2.2.2 d hd').trans (max_le_max_left _ (by omega))

/-- `SLPGate.relabel` preserves `constBits`. -/
theorem SLPGate.constBits_relabel {n m : ℕ} (π : Fin n → Fin m) (g : SLPGate n) :
    (g.relabel π).constBits = g.constBits := by
  cases g <;> rfl

/-- `SLPGate.relabel` preserves `deg`. -/
theorem SLPGate.deg_relabel {n m : ℕ} (π : Fin n → Fin m) (ds : List ℕ) (g : SLPGate n) :
    (g.relabel π).deg ds = g.deg ds := by
  cases g <;> rfl

/-- `SLP.relabel` preserves `size`. -/
theorem slp_size_relabel {n m : ℕ} (π : Fin n → Fin m) (P : SLP n) :
    (P.relabel π).size = P.size := by
  unfold SLP.size SLP.relabel
  simp only [List.length_map, List.map_map]
  congr 1
  congr 1
  congr 1
  funext g
  exact SLPGate.constBits_relabel π g

/-- `SLP.relabel` preserves `deg`. -/
theorem slp_deg_relabel {n m : ℕ} (π : Fin n → Fin m) (P : SLP n) :
    (P.relabel π).deg = P.deg := by
  unfold SLP.deg SLP.degs SLP.relabel
  have hscan : ∀ (gs : List (SLPGate n)) (acc : List ℕ),
      slpScan (fun ds g => g.deg ds) (gs.map (SLPGate.relabel π)) acc =
        slpScan (fun ds g => g.deg ds) gs acc := by
    intro gs
    induction gs with
    | nil => intro acc; rfl
    | cons g gs ih =>
      intro acc
      simp only [List.map_cons, slpScan_cons, SLPGate.deg_relabel]
      exact ih _
  rw [hscan]

/-- `SLP.relabel` preserves `slpMeasure`. -/
theorem slpMeasure_relabel {n m : ℕ} (π : Fin n → Fin m) (P : SLP n) :
    slpMeasure (P.relabel π) = slpMeasure P := by
  unfold slpMeasure
  rw [slp_size_relabel, slp_deg_relabel]

theorem bitLen_le_of_natAbs_le (c : ℤ) {B : ℕ} (h : c.natAbs ≤ 2 ^ B) : bitLen c ≤ B + 2 := by
  unfold bitLen
  have hsz : Nat.size c.natAbs ≤ B + 1 :=
    Nat.size_le.2 (lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self B)))
  omega

theorem natAbs_le_two_pow_bitLen (c : ℤ) : c.natAbs ≤ 2 ^ bitLen c := by
  unfold bitLen
  exact (Nat.lt_size_self c.natAbs).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

end ArenaBounds

section BerkowitzBounds

variable {n : ℕ}

private theorem arenaBerkowitzVecSeq_bounds {m : ℕ} (row0 : Fin m → ℕ)
    (M' : Matrix (Fin m) (Fin m) ℕ) (s : ℕ) (ar : SLPArena n) (v : Fin m → ℕ) (D V B : ℕ)
    (har : ar.DegOK) (harB : ∀ d ∈ ar.degs, d ≤ B)
    (hrow : ∀ j, row0 j < ar.gates.length ∧ ar.degs.getD (row0 j) 0 ≤ D)
    (hM' : ∀ i j, M' i j < ar.gates.length ∧ ar.degs.getD (M' i j) 0 ≤ D)
    (hv : ∀ j, v j < ar.gates.length ∧ ar.degs.getD (v j) 0 ≤ V) :
    let res := arenaBerkowitzVecSeq row0 M' s ar v
    res.1.DegOK ∧ ar.degs <+: res.1.degs ∧ ar.gates <+: res.1.gates ∧
    res.2.length = s ∧
    res.1.size ≤ ar.size + s * ((m + 1) * (2 * m + 2)) ∧
    (∀ k : ℕ, k < s → res.2.getD k 0 < res.1.gates.length ∧
      res.1.degs.getD (res.2.getD k 0) 0 ≤ (k + 1) * (D + m + 1) + V) ∧
    ∀ d ∈ res.1.degs, d ≤ max B (s * (D + m + 1) + V) := by
  induction s generalizing ar v V B with
  | zero =>
    simp only [arenaBerkowitzVecSeq, zero_mul, add_zero]
    exact ⟨har, List.prefix_rfl, List.prefix_rfl, rfl, le_rfl, fun _ hk => absurd hk (Nat.not_lt_zero _),
      fun d hd => (harB d hd).trans (le_max_left _ _)⟩
  | succ s ih =>
    dsimp only [arenaBerkowitzVecSeq]
    set Dstep := D + m + 1
    have hdotL : ∀ (l : List (Fin m)) (st : SLPArena n × List ℕ),
        st.1.DegOK → ar.degs <+: st.1.degs → ar.gates <+: st.1.gates →
        (∀ h ∈ st.2, h < st.1.gates.length ∧ st.1.degs.getD h 0 ≤ D + V) →
        (∀ d ∈ st.1.degs, d ≤ max B (D + m + 1 + V)) →
        let res := l.foldl (fun (st : SLPArena n × List ℕ) j =>
          let (a', h) := st.1.emitMul (row0 j) (v j)
          (a', st.2 ++ [h])) st
        res.1.DegOK ∧ ar.degs <+: res.1.degs ∧ ar.gates <+: res.1.gates ∧
        res.2.length = st.2.length + l.length ∧
        (∀ h ∈ res.2, h < res.1.gates.length ∧ res.1.degs.getD h 0 ≤ D + V) ∧
        res.1.size ≤ st.1.size + l.length ∧
        ∀ d ∈ res.1.degs, d ≤ max B (D + m + 1 + V) := by
      intro l
      induction l with
      | nil =>
        intro st h1 h2 h3 h4 h6
        exact ⟨h1, h2, h3, by simp, h4, by simp, h6⟩
      | cons j l ihl =>
        intro st h1 h2 h3 h4 h6
        simp only [List.foldl_cons, List.length_cons]
        have hm := st.1.emitMul_deg h1 (row0 j) (v j)
        set a1 := (st.1.emitMul (row0 j) (v j)).1
        set hIdx := (st.1.emitMul (row0 j) (v j)).2
        have hr_deg : st.1.degs.getD (row0 j) 0 ≤ D := by
          rw [SLPArena.emit_degs_getD_lt h2 (by rw [SLPArena.degOK_length har]; exact (hrow j).1)]
          exact (hrow j).2
        have hv_deg : st.1.degs.getD (v j) 0 ≤ V := by
          rw [SLPArena.emit_degs_getD_lt h2 (by rw [SLPArena.degOK_length har]; exact (hv j).1)]
          exact (hv j).2
        have hIdx_deg : a1.degs.getD hIdx 0 ≤ D + V := by
          rw [hm.2.2.2.1]; exact add_le_add hr_deg hv_deg
        have h4' : ∀ h ∈ st.2 ++ [hIdx], h < a1.gates.length ∧ a1.degs.getD h 0 ≤ D + V := by
          intro h hh
          rcases List.mem_append.1 hh with hh | hh
          · have hst := h4 h hh
            refine ⟨lt_of_lt_of_le hst.1 hm.2.2.2.2.2.1.length_le, ?_⟩
            rw [SLPArena.emit_degs_getD_lt hm.2.2.2.2.1 (by rw [SLPArena.degOK_length h1]; exact hst.1)]
            exact hst.2
          · rw [List.mem_singleton.1 hh]; exact ⟨hm.2.2.1, hIdx_deg⟩
        have h6' : ∀ d ∈ a1.degs, d ≤ max B (D + m + 1 + V) := by
          intro d hd1
          simp only [a1, SLPArena.emitMul, SLPArena.emit, List.mem_append, List.mem_singleton] at hd1
          rcases hd1 with hd0 | rfl
          · exact h6 d hd0
          · have hdeg : SLPGate.deg (n := n) st.1.degs (SLPGate.mul (row0 j) (v j)) ≤ D + V := by
              dsimp only [SLPGate.deg]; rw [← hm.2.2.2.1]; exact hIdx_deg
            exact hdeg.trans (le_trans (by omega) (le_max_right _ _))
        have ihr := ihl (a1, st.2 ++ [hIdx]) hm.1 (h2.trans hm.2.2.2.2.1) (h3.trans hm.2.2.2.2.2.1)
          h4' h6'
        have hm_sz : a1.size = st.1.size + 1 := hm.2.2.2.2.2.2
        have ih_sz : (l.foldl _ (a1, st.2 ++ [hIdx])).1.size ≤ a1.size + l.length := ihr.2.2.2.2.2.1
        refine ⟨ihr.1, ihr.2.1, ihr.2.2.1, by rw [ihr.2.2.2.1]; simp; omega, ihr.2.2.2.2.1,
          ih_sz.trans (by omega), ihr.2.2.2.2.2.2⟩
    set cur1 := (List.finRange m).foldl (fun (st : SLPArena n × List ℕ) j =>
      let (a', h) := st.1.emitMul (row0 j) (v j)
      (a', st.2 ++ [h])) (ar, [])
    have hdot := hdotL (List.finRange m) (ar, []) har List.prefix_rfl List.prefix_rfl
      (by simp) (fun d hd => (harB d hd).trans (le_max_left _ _))
    have hlen_dot : cur1.2.length = m := by
      have h := hdot.2.2.2.1; simpa [cur1] using h
    have hsum1 := SLPArena.emitSum_bounds hdot.1 cur1.2 (D + V) hdot.2.2.2.2.1
    set cur2 := (cur1.1.emitSum cur1.2).1
    set cs0 := (cur1.1.emitSum cur1.2).2
    have hpref_ar_cur2 : ar.degs <+: cur2.degs := hdot.2.1.trans hsum1.2.1
    have hpg_ar_cur2 : ar.gates <+: cur2.gates := hdot.2.2.1.trans hsum1.2.2.1
    have hmax_cur2 : ∀ d ∈ cur2.degs, d ≤ max B (D + m + 1 + V) := fun d hd => by
      have h1 := hsum1.2.2.2.2.2.2 d hd
      rw [hlen_dot] at h1
      exact h1.trans (max_le (foldr_max_le hdot.2.2.2.2.2.2) (le_trans (by omega) (le_max_right _ _)))
    have hsz_cur2 : cur2.size ≤ ar.size + (2 * m + 2) := by
      have h1 : cur1.1.size ≤ ar.size + m := by
        have h := hdot.2.2.2.2.2.1; simpa [cur1] using h
      have h2 : cur2.size ≤ cur1.1.size + cur1.2.length + 2 := hsum1.2.2.2.2.1
      rw [hlen_dot] at h2
      omega
    have hmatvec : ∀ (li : List (Fin m)) (st : SLPArena n × List ℕ),
        st.1.DegOK → cur2.degs <+: st.1.degs → cur2.gates <+: st.1.gates →
        (∀ h ∈ st.2, h < st.1.gates.length ∧ st.1.degs.getD h 0 ≤ D + m + 1 + V) →
        (∀ d ∈ st.1.degs, d ≤ max B (D + m + 1 + V)) →
        let res := li.foldl (fun (st : SLPArena n × List ℕ) i =>
          let (rRow, rowList) := (List.finRange m).foldl (fun (st2 : SLPArena n × List ℕ) j =>
            let (a', h) := st2.1.emitMul (M' i j) (v j)
            (a', st2.2 ++ [h])) (st.1, [])
          let (a', vi) := rRow.emitSum rowList
          (a', st.2 ++ [vi])) st
        res.1.DegOK ∧ cur2.degs <+: res.1.degs ∧ cur2.gates <+: res.1.gates ∧
        res.2.length = st.2.length + li.length ∧
        (∀ h ∈ res.2, h < res.1.gates.length ∧ res.1.degs.getD h 0 ≤ D + m + 1 + V) ∧
        res.1.size ≤ st.1.size + li.length * (2 * m + 2) ∧
        ∀ d ∈ res.1.degs, d ≤ max B (D + m + 1 + V) := by
      intro li
      induction li with
      | nil => intro st h1 h2 h3 h5 h6; exact ⟨h1, h2, h3, by simp, h5, by simp, h6⟩
      | cons i li ihli =>
        intro st h1 h2 h3 h5 h6
        simp only [List.foldl_cons, List.length_cons]
        have hrowL : ∀ (lj : List (Fin m)) (st2 : SLPArena n × List ℕ),
            st2.1.DegOK → st.1.degs <+: st2.1.degs → st.1.gates <+: st2.1.gates →
            (∀ h ∈ st2.2, h < st2.1.gates.length ∧ st2.1.degs.getD h 0 ≤ D + V) →
            (∀ d ∈ st2.1.degs, d ≤ max B (D + m + 1 + V)) →
            let res2 := lj.foldl (fun (st2 : SLPArena n × List ℕ) j =>
              let (a', h) := st2.1.emitMul (M' i j) (v j)
              (a', st2.2 ++ [h])) st2
            res2.1.DegOK ∧ st.1.degs <+: res2.1.degs ∧ st.1.gates <+: res2.1.gates ∧
            res2.2.length = st2.2.length + lj.length ∧
            (∀ h ∈ res2.2, h < res2.1.gates.length ∧ res2.1.degs.getD h 0 ≤ D + V) ∧
            res2.1.size ≤ st2.1.size + lj.length ∧
            ∀ d ∈ res2.1.degs, d ≤ max B (D + m + 1 + V) := by
          intro lj
          induction lj with
          | nil => intro st2 a1 a2 a3 a5 a6; exact ⟨a1, a2, a3, by simp, a5, by simp, a6⟩
          | cons j lj ihlj =>
            intro st2 a1 a2 a3 a5 a6
            simp only [List.foldl_cons, List.length_cons]
            have hm := st2.1.emitMul_deg a1 (M' i j) (v j)
            set a' := (st2.1.emitMul (M' i j) (v j)).1
            set h' := (st2.1.emitMul (M' i j) (v j)).2
            have hM_deg : st2.1.degs.getD (M' i j) 0 ≤ D := by
              rw [SLPArena.emit_degs_getD_lt (hpref_ar_cur2.trans (h2.trans a2))
                (by rw [SLPArena.degOK_length har]; exact (hM' i j).1)]
              exact (hM' i j).2
            have hv_deg : st2.1.degs.getD (v j) 0 ≤ V := by
              rw [SLPArena.emit_degs_getD_lt (hpref_ar_cur2.trans (h2.trans a2))
                (by rw [SLPArena.degOK_length har]; exact (hv j).1)]
              exact (hv j).2
            have hh_deg : a'.degs.getD h' 0 ≤ D + V := by
              rw [hm.2.2.2.1]; exact add_le_add hM_deg hv_deg
            have a5' : ∀ h ∈ st2.2 ++ [h'], h < a'.gates.length ∧ a'.degs.getD h 0 ≤ D + V := by
              intro h hh
              rcases List.mem_append.1 hh with hh | hh
              · have hst := a5 h hh
                refine ⟨lt_of_lt_of_le hst.1 hm.2.2.2.2.2.1.length_le, ?_⟩
                rw [SLPArena.emit_degs_getD_lt hm.2.2.2.2.1 (by rw [SLPArena.degOK_length a1]; exact hst.1)]
                exact hst.2
              · rw [List.mem_singleton.1 hh]; exact ⟨hm.2.2.1, hh_deg⟩
            have a6' : ∀ d ∈ a'.degs, d ≤ max B (D + m + 1 + V) := by
              intro d hd'
              simp only [a', SLPArena.emitMul, SLPArena.emit, List.mem_append, List.mem_singleton] at hd'
              rcases hd' with hd0 | rfl
              · exact a6 d hd0
              · have hdeg : SLPGate.deg (n := n) st2.1.degs (SLPGate.mul (M' i j) (v j)) ≤ D + V := by
                  dsimp only [SLPGate.deg]; rw [← hm.2.2.2.1]; exact hh_deg
                exact hdeg.trans (le_trans (by omega) (le_max_right _ _))
            have ih2 := ihlj (a', st2.2 ++ [h']) hm.1 (a2.trans hm.2.2.2.2.1) (a3.trans hm.2.2.2.2.2.1)
              a5' a6'
            have hm_sz : a'.size = st2.1.size + 1 := hm.2.2.2.2.2.2
            have ih2_sz : (lj.foldl _ (a', st2.2 ++ [h'])).1.size ≤ a'.size + lj.length := ih2.2.2.2.2.2.1
            refine ⟨ih2.1, ih2.2.1, ih2.2.2.1, by rw [ih2.2.2.2.1]; simp; omega, ih2.2.2.2.2.1,
              ih2_sz.trans (by omega), ih2.2.2.2.2.2.2⟩
        set rRow := (List.finRange m).foldl (fun (st2 : SLPArena n × List ℕ) j =>
          let (a', h) := st2.1.emitMul (M' i j) (v j)
          (a', st2.2 ++ [h])) (st.1, [])
        have hrR := hrowL (List.finRange m) (st.1, []) h1 List.prefix_rfl List.prefix_rfl
          (by simp) h6
        have hlenR : rRow.2.length = m := by
          have h := hrR.2.2.2.1; simpa [rRow] using h
        have hsumR := SLPArena.emitSum_bounds hrR.1 rRow.2 (D + V) hrR.2.2.2.2.1
        set a' := (rRow.1.emitSum rRow.2).1
        set vi := (rRow.1.emitSum rRow.2).2
        have hpr_st_a' : st.1.degs <+: a'.degs := hrR.2.1.trans hsumR.2.1
        have hpg_st_a' : st.1.gates <+: a'.gates := hrR.2.2.1.trans hsumR.2.2.1
        have hvi_deg : a'.degs.getD vi 0 ≤ D + m + 1 + V := by
          have h := hsumR.2.2.2.2.2.1; rw [hlenR] at h; exact h.trans (by omega)
        have h5' : ∀ h ∈ st.2 ++ [vi], h < a'.gates.length ∧ a'.degs.getD h 0 ≤ D + m + 1 + V := by
          intro h hh
          rcases List.mem_append.1 hh with hh | hh
          · have hst := h5 h hh
            refine ⟨lt_of_lt_of_le hst.1 hpg_st_a'.length_le, ?_⟩
            rw [SLPArena.emit_degs_getD_lt hpr_st_a' (by rw [SLPArena.degOK_length h1]; exact hst.1)]
            exact hst.2
          · rw [List.mem_singleton.1 hh]; exact ⟨hsumR.2.2.2.1, hvi_deg⟩
        have h6' : ∀ d ∈ a'.degs, d ≤ max B (D + m + 1 + V) := fun d hd => by
          have h := hsumR.2.2.2.2.2.2 d hd
          rw [hlenR] at h
          exact h.trans (max_le (foldr_max_le hrR.2.2.2.2.2.2) (le_trans (by omega) (le_max_right _ _)))
        have hsz' : a'.size ≤ st.1.size + (2 * m + 2) := by
          have h1s : rRow.1.size ≤ st.1.size + m := by
            have h := hrR.2.2.2.2.2.1; simpa [rRow] using h
          have h2s : a'.size ≤ rRow.1.size + rRow.2.length + 2 := hsumR.2.2.2.2.1
          rw [hlenR] at h2s
          omega
        have ihr := ihli (a', st.2 ++ [vi]) hsumR.1 (h2.trans hpr_st_a') (h3.trans hpg_st_a')
          h5' h6'
        have ih_sz : (li.foldl _ (a', st.2 ++ [vi])).1.size ≤ a'.size + li.length * (2 * m + 2) :=
          ihr.2.2.2.2.2.1
        have hmul_eq : (li.length + 1) * (2 * m + 2) = (2 * m + 2) + li.length * (2 * m + 2) := by ring
        refine ⟨ihr.1, ihr.2.1, ihr.2.2.1, by rw [ihr.2.2.2.1]; simp; omega, ihr.2.2.2.2.1,
          ih_sz.trans (by rw [hmul_eq]; omega), ihr.2.2.2.2.2.2⟩
    set r2 := (List.finRange m).foldl (fun (st : SLPArena n × List ℕ) i =>
      let (rRow, rowList) := (List.finRange m).foldl (fun (st2 : SLPArena n × List ℕ) j =>
        let (a', h) := st2.1.emitMul (M' i j) (v j)
        (a', st2.2 ++ [h])) (st.1, [])
      let (a', vi) := rRow.emitSum rowList
      (a', st.2 ++ [vi])) (cur2, [])
    have hr2 := hmatvec (List.finRange m) (cur2, []) hsum1.1 List.prefix_rfl List.prefix_rfl
      (by simp) hmax_cur2
    set cur3 := r2.1
    set vNextList := r2.2
    have hvNext_len : vNextList.length = m := by
      have h := hr2.2.2.2.1; simpa [vNextList, r2] using h
    set vNext : Fin m → ℕ := fun i => vNextList.getD i.1 0
    have hvNext_spec : ∀ i : Fin m, vNext i < cur3.gates.length ∧
        cur3.degs.getD (vNext i) 0 ≤ D + m + 1 + V := by
      intro i
      apply hr2.2.2.2.2.1
      dsimp only [vNext]
      rw [List.getD_eq_getElem _ _ (by rw [hvNext_len]; exact i.2)]
      exact List.getElem_mem (by rw [hvNext_len]; exact i.2)
    have hpref_ar_cur3 : ar.degs <+: cur3.degs := hpref_ar_cur2.trans hr2.2.1
    have hpg_ar_cur3 : ar.gates <+: cur3.gates := hpg_ar_cur2.trans hr2.2.2.1
    have hrow3 : ∀ j, row0 j < cur3.gates.length ∧ cur3.degs.getD (row0 j) 0 ≤ D := fun j =>
      ⟨lt_of_lt_of_le (hrow j).1 hpg_ar_cur3.length_le,
        by rw [SLPArena.emit_degs_getD_lt hpref_ar_cur3 (by rw [SLPArena.degOK_length har]; exact (hrow j).1)]; exact (hrow j).2⟩
    have hM'3 : ∀ i j, M' i j < cur3.gates.length ∧ cur3.degs.getD (M' i j) 0 ≤ D := fun i j =>
      ⟨lt_of_lt_of_le (hM' i j).1 hpg_ar_cur3.length_le,
        by rw [SLPArena.emit_degs_getD_lt hpref_ar_cur3 (by rw [SLPArena.degOK_length har]; exact (hM' i j).1)]; exact (hM' i j).2⟩
    have ih_r := ih cur3 vNext (D + m + 1 + V) (max B (D + m + 1 + V)) hr2.1 hr2.2.2.2.2.2.2 hrow3 hM'3 hvNext_spec
    refine ⟨ih_r.1, hpref_ar_cur3.trans ih_r.2.1, hpg_ar_cur3.trans ih_r.2.2.1,
      by simp [ih_r.2.2.2.1], ?_, ?_, ?_⟩
    · have hsz3 : cur3.size ≤ ar.size + (m + 1) * (2 * m + 2) := by
        have h1 : cur3.size ≤ cur2.size + m * (2 * m + 2) := by
          have h := hr2.2.2.2.2.2.1; simpa [cur3, r2] using h
        have hm1 : (m + 1) * (2 * m + 2) = (2 * m + 2) + m * (2 * m + 2) := by ring
        omega
      have h4 := ih_r.2.2.2.2.1
      calc (arenaBerkowitzVecSeq row0 M' s cur3 vNext).1.size
          ≤ cur3.size + s * ((m + 1) * (2 * m + 2)) := h4
        _ ≤ ar.size + (m + 1) * (2 * m + 2) + s * ((m + 1) * (2 * m + 2)) := by omega
        _ = ar.size + (s + 1) * ((m + 1) * (2 * m + 2)) := by ring
    · intro k hk
      cases k with
      | zero =>
        refine ⟨lt_of_lt_of_le hsum1.2.2.2.1 (hr2.2.2.1.trans ih_r.2.2.1).length_le, ?_⟩
        simp only [List.getD_cons_zero]
        have hdeg0 : (arenaBerkowitzVecSeq row0 M' s cur3 vNext).1.degs.getD cs0 0 = cur2.degs.getD cs0 0 :=
          SLPArena.emit_degs_getD_lt (hr2.2.1.trans ih_r.2.1) (by rw [SLPArena.degOK_length hsum1.1]; exact hsum1.2.2.2.1)
        rw [hdeg0]
        have h := hsum1.2.2.2.2.2.1; rw [hlen_dot] at h
        exact h.trans (by simp only [zero_add, one_mul]; omega)
      | succ k' =>
        have hk' := ih_r.2.2.2.2.2.1 k' (by omega)
        simp only [List.getD_cons_succ]
        refine ⟨hk'.1, ?_⟩
        have hmul_eq : (k' + 1) * (D + m + 1) + (D + m + 1 + V) = (k' + 1 + 1) * (D + m + 1) + V := by ring
        rw [← hmul_eq]; exact hk'.2
    · intro d hd
      have := ih_r.2.2.2.2.2.2 d hd
      have h1_le : D + m + 1 + V ≤ (s + 1) * (D + m + 1) + V :=
        Nat.add_le_add_right (Nat.le_mul_of_pos_left (D + m + 1) (Nat.succ_pos s)) V
      have hle : max (max B (D + m + 1 + V)) (s * (D + m + 1) + (D + m + 1 + V)) ≤
          max B ((s + 1) * (D + m + 1) + V) := by
        refine max_le (max_le (le_max_left _ _) (h1_le.trans (le_max_right _ _))) ?_
        rw [show s * (D + m + 1) + (D + m + 1 + V) = (s + 1) * (D + m + 1) + V by ring]
        exact le_max_right _ _
      exact this.trans hle

private theorem arenaBerkowitz_bounds {r : ℕ} (ar : SLPArena n) (M : Matrix (Fin r) (Fin r) ℕ)
    (D B : ℕ) (har : ar.DegOK) (harB : ∀ d ∈ ar.degs, d ≤ B)
    (hM : ∀ i j, M i j < ar.gates.length ∧ ar.degs.getD (M i j) 0 ≤ D) :
    let res := arenaBerkowitz r ar M
    res.1.DegOK ∧ ar.degs <+: res.1.degs ∧ ar.gates <+: res.1.gates ∧
    res.2.length = r + 1 ∧
    res.1.size ≤ ar.size + 8 * (r + 1) ^ 4 ∧
    (∀ h ∈ res.2, h < res.1.gates.length) ∧
    ∀ d ∈ res.1.degs, d ≤ B + (2 * r ^ 2 + 2) * (D + r + 2) := by
  induction r generalizing ar with
  | zero =>
    simp only [arenaBerkowitz]
    have hc := ar.emitConst_deg har 1
    have hb1 : bitLen 1 = 2 := by simp [bitLen]
    have hsz := hc.2.2.2.2.2.2.1
    rw [hb1] at hsz
    refine ⟨hc.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, rfl, by omega,
      fun h hh => by simp only [List.mem_singleton] at hh; subst hh; exact hc.2.2.1,
      fun d hd => ?_⟩
    rcases hc.2.2.2.2.2.2.2 d hd with hd0 | rfl
    · exact (harB d hd0).trans (Nat.le_add_right _ _)
    · omega
  | succ m ih =>
    dsimp only [arenaBerkowitz]
    set a := M 0 0
    set row0 : Fin m → ℕ := fun j => M 0 j.succ
    set col0 : Fin m → ℕ := fun i => M i.succ 0
    set M' : Matrix (Fin m) (Fin m) ℕ := Matrix.of fun i j => M i.succ j.succ
    have hM' : ∀ i j, M' i j < ar.gates.length ∧ ar.degs.getD (M' i j) 0 ≤ D :=
      fun i j => hM i.succ j.succ
    have ih1 := ih ar M' har harB hM'
    set ar1 := (arenaBerkowitz m ar M').1
    set p := (arenaBerkowitz m ar M').2
    set B1 := B + (2 * m ^ 2 + 2) * (D + m + 2)
    set Btop := B + (2 * (m + 1) ^ 2 + 2) * (D + (m + 1) + 2)
    have hp_deg : ∀ h ∈ p, h < ar1.gates.length ∧ ar1.degs.getD h 0 ≤ B1 := fun h hh => by
      have hlt := ih1.2.2.2.2.2.1 h hh
      refine ⟨hlt, ih1.2.2.2.2.2.2 _ ?_⟩
      rw [List.getD_eq_getElem _ _ (by rw [SLPArena.degOK_length ih1.1]; exact hlt)]
      exact List.getElem_mem _
    have hrow1 : ∀ j, row0 j < ar1.gates.length ∧ ar1.degs.getD (row0 j) 0 ≤ D := fun j =>
      ⟨lt_of_lt_of_le (hM 0 j.succ).1 ih1.2.2.1.length_le,
        by rw [SLPArena.emit_degs_getD_lt ih1.2.1 (by rw [SLPArena.degOK_length har]; exact (hM 0 j.succ).1)]; exact (hM 0 j.succ).2⟩
    have hM'1 : ∀ i j, M' i j < ar1.gates.length ∧ ar1.degs.getD (M' i j) 0 ≤ D := fun i j =>
      ⟨lt_of_lt_of_le (hM' i j).1 ih1.2.2.1.length_le,
        by rw [SLPArena.emit_degs_getD_lt ih1.2.1 (by rw [SLPArena.degOK_length har]; exact (hM' i j).1)]; exact (hM' i j).2⟩
    have hcol1 : ∀ i, col0 i < ar1.gates.length ∧ ar1.degs.getD (col0 i) 0 ≤ D := fun i =>
      ⟨lt_of_lt_of_le (hM i.succ 0).1 ih1.2.2.1.length_le,
        by rw [SLPArena.emit_degs_getD_lt ih1.2.1 (by rw [SLPArena.degOK_length har]; exact (hM i.succ 0).1)]; exact (hM i.succ 0).2⟩
    have hvec := arenaBerkowitzVecSeq_bounds row0 M' m ar1 col0 D D B1
      ih1.1 ih1.2.2.2.2.2.2 hrow1 hM'1 hcol1
    set ar2 := (arenaBerkowitzVecSeq row0 M' m ar1 col0).1
    set cSeq := (arenaBerkowitzVecSeq row0 M' m ar1 col0).2
    have hcZ := ar2.emitConst_deg hvec.1 0
    have hb0 : bitLen 0 = 1 := by simp [bitLen]
    set arZ := (ar2.emitConst 0).1
    set hz := (ar2.emitConst 0).2
    have hpref_ar_arZ : ar.degs <+: arZ.degs := ih1.2.1.trans (hvec.2.1.trans hcZ.2.2.2.2.1)
    have hpg_ar_arZ : ar.gates <+: arZ.gates := ih1.2.2.1.trans (hvec.2.2.1.trans hcZ.2.2.2.2.2.1)
    have hpref_ar1_arZ : ar1.degs <+: arZ.degs := hvec.2.1.trans hcZ.2.2.2.2.1
    have hpg_ar1_arZ : ar1.gates <+: arZ.gates := hvec.2.2.1.trans hcZ.2.2.2.2.2.1
    have hpref_ar2_arZ : ar2.degs <+: arZ.degs := hcZ.2.2.2.2.1
    have hpg_ar2_arZ : ar2.gates <+: arZ.gates := hcZ.2.2.2.2.2.1
    have hD_le_m : m * (D + m + 1) + D ≤ (m + 1) * (D + m + 2) := by nlinarith
    have hm1B1 : (m + 1) * (D + m + 2) ≤ B1 := by
      have : m + 1 ≤ 2 * m ^ 2 + 2 := by nlinarith
      exact (Nat.mul_le_mul_right _ this).trans (Nat.le_add_left _ _)
    have hB1_step : B1 + (m + 1) * (D + m + 2) + m + 2 ≤ Btop := by
      have h1 : (2 * m ^ 2 + 2) * (D + m + 2) ≤ (2 * m ^ 2 + 2) * (D + (m + 1) + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : (m + 1) * (D + m + 2) + m + 2 ≤ (m + 2) * (D + (m + 1) + 2) := by nlinarith
      have h3 : (2 * m ^ 2 + 2) + (m + 2) ≤ 2 * (m + 1) ^ 2 + 2 := by nlinarith
      have h4 : (2 * m ^ 2 + 2) * (D + (m + 1) + 2) + (m + 2) * (D + (m + 1) + 2) ≤
          (2 * (m + 1) ^ 2 + 2) * (D + (m + 1) + 2) := by
        rw [← add_mul]; exact Nat.mul_le_mul_right _ h3
      simp only [B1, Btop] at h1 ⊢
      omega
    have hmax_arZ : ∀ d ∈ arZ.degs, d ≤ Btop := fun d hd => by
      rcases hcZ.2.2.2.2.2.2.2 d hd with hd2 | rfl
      · have hle : max B1 (m * (D + m + 1) + D) ≤ B1 :=
          max_le le_rfl (hD_le_m.trans hm1B1)
        exact ((hvec.2.2.2.2.2.2 d hd2).trans hle).trans (by omega)
      · exact Nat.le_trans (by omega : 1 ≤ B1 + (m + 1) * (D + m + 2) + m + 2) hB1_step
    have hp_arZ : ∀ j : Fin (m + 1),
        p.get ⟨j.1, by rw [ih1.2.2.2.1]; exact j.2⟩ < arZ.gates.length ∧
          arZ.degs.getD (p.get ⟨j.1, by rw [ih1.2.2.2.1]; exact j.2⟩) 0 ≤ B1 := fun j => by
      have hj := hp_deg _ (List.get_mem p ⟨j.1, by rw [ih1.2.2.2.1]; exact j.2⟩)
      refine ⟨lt_of_lt_of_le hj.1 hpg_ar1_arZ.length_le, ?_⟩
      rw [SLPArena.emit_degs_getD_lt hpref_ar1_arZ (by rw [SLPArena.degOK_length ih1.1]; exact hj.1)]
      exact hj.2
    have hc_arZ : ∀ s : Fin m,
        cSeq.get ⟨s.1, by rw [hvec.2.2.2.1]; exact s.2⟩ < arZ.gates.length ∧
          arZ.degs.getD (cSeq.get ⟨s.1, by rw [hvec.2.2.2.1]; exact s.2⟩) 0 ≤ (m + 1) * (D + m + 2) := fun s => by
      have hs := hvec.2.2.2.2.2.1 s.1 s.2
      have hsq : cSeq.get ⟨s.1, by rw [hvec.2.2.2.1]; exact s.2⟩ = cSeq.getD s.1 0 := by
        simp only [List.get_eq_getElem]
        exact (List.getD_eq_getElem cSeq 0 (by rw [hvec.2.2.2.1]; exact s.2)).symm
      rw [hsq]
      refine ⟨lt_of_lt_of_le hs.1 hpg_ar2_arZ.length_le, ?_⟩
      rw [SLPArena.emit_degs_getD_lt hpref_ar2_arZ (by rw [SLPArena.degOK_length hvec.1]; exact hs.1)]
      have hsle : s.1 + 1 ≤ m := by omega
      have h1 : (s.1 + 1) * (D + m + 1) + D ≤ m * (D + m + 1) + D := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hsle) D
      exact (hs.2.trans h1).trans hD_le_m
    have ha_arZ : a < arZ.gates.length ∧ arZ.degs.getD a 0 ≤ D :=
      ⟨lt_of_lt_of_le (hM 0 0).1 hpg_ar_arZ.length_le,
        by rw [SLPArena.emit_degs_getD_lt hpref_ar_arZ (by rw [SLPArena.degOK_length har]; exact (hM 0 0).1)]; exact (hM 0 0).2⟩
    have hloop : ∀ (lk : List (Fin (m + 2))) (st : SLPArena n × List ℕ),
        st.1.DegOK → arZ.degs <+: st.1.degs → arZ.gates <+: st.1.gates →
        (∀ h ∈ st.2, h < st.1.gates.length) →
        (∀ d ∈ st.1.degs, d ≤ Btop) →
        let res := lk.foldl (fun (st : SLPArena n × List ℕ) k =>
          let prevP : ℕ := if 0 < k.1 then p.getD (k.1 - 1) hz else hz
          let currP : ℕ := p.getD k.1 hz
          let (c1, hMul) := st.1.emitMul a currP
          let (c2, hBase) := c1.emitSub prevP hMul
          if hk : k.1 < m then
            let (c3, corrTerms) := (List.finRange (m - k.1)).foldl (fun (st2 : SLPArena n × List ℕ) s =>
              let psHandle := p.getD (k.1 + 1 + s.1) hz
              let csHandle := cSeq.getD s.1 hz
              let (c', h) := st2.1.emitMul psHandle csHandle
              (c', st2.2 ++ [h])) (c2, [])
            let (c4, hCorr) := c3.emitSum corrTerms
            let (c5, hCoeff) := c4.emitSub hBase hCorr
            (c5, st.2 ++ [hCoeff])
          else
            (c2, st.2 ++ [hBase])) st
        res.1.DegOK ∧ arZ.degs <+: res.1.degs ∧ arZ.gates <+: res.1.gates ∧
        res.2.length = st.2.length + lk.length ∧
        (∀ h ∈ res.2, h < res.1.gates.length) ∧
        res.1.size ≤ st.1.size + lk.length * (2 * m + 6) ∧
        ∀ d ∈ res.1.degs, d ≤ Btop := by
      intro lk
      induction lk with
      | nil => intro st h1 h2 h3 h4 h5; exact ⟨h1, h2, h3, by simp, h4, by simp, h5⟩
      | cons k lk ihlk =>
        intro st h1 h2 h3 h4 h5
        simp only [List.foldl_cons, List.length_cons]
        set pk := p.getD k.1 hz
        set pk1 := if 0 < k.1 then p.getD (k.1 - 1) hz else hz
        have h1le_m : 1 ≤ (m + 1) * (D + m + 2) := by nlinarith
        have hpk_spec : pk < arZ.gates.length ∧ arZ.degs.getD pk 0 ≤ B1 := by
          by_cases hk : k.1 < m + 1
          · have hpeq : pk = p.get ⟨k.1, by rw [ih1.2.2.2.1]; exact hk⟩ := by
              simp only [pk, List.get_eq_getElem]
              exact List.getD_eq_getElem p hz (by rw [ih1.2.2.2.1]; exact hk)
            rw [hpeq]
            exact hp_arZ ⟨k.1, hk⟩
          · have hpeq : pk = hz := List.getD_eq_default _ _ (by rw [ih1.2.2.2.1]; omega)
            rw [hpeq]
            exact ⟨hcZ.2.2.1, by rw [hcZ.2.2.2.1]; exact h1le_m.trans hm1B1⟩
        have hpk1_spec : pk1 < arZ.gates.length ∧ arZ.degs.getD pk1 0 ≤ B1 := by
          by_cases hk0 : 0 < k.1
          · have hlt : k.1 - 1 < m + 1 := by omega
            have hpeq : pk1 = p.get ⟨k.1 - 1, by rw [ih1.2.2.2.1]; exact hlt⟩ := by
              simp only [pk1, ite_eq_left hk0, List.get_eq_getElem]
              exact List.getD_eq_getElem p hz (by rw [ih1.2.2.2.1]; exact hlt)
            rw [hpeq]
            exact hp_arZ ⟨k.1 - 1, hlt⟩
          · simp only [pk1, ite_eq_right hk0]
            exact ⟨hcZ.2.2.1, by rw [hcZ.2.2.2.1]; exact h1le_m.trans hm1B1⟩
        have hm1 := st.1.emitMul_deg h1 a pk
        set a1 := (st.1.emitMul a pk).1
        set hm1Idx := (st.1.emitMul a pk).2
        have ha_deg : st.1.degs.getD a 0 ≤ D := by
          rw [SLPArena.emit_degs_getD_lt h2 (by rw [SLPArena.degOK_length hcZ.1]; exact ha_arZ.1)]; exact ha_arZ.2
        have hpk_deg : st.1.degs.getD pk 0 ≤ B1 := by
          rw [SLPArena.emit_degs_getD_lt h2 (by rw [SLPArena.degOK_length hcZ.1]; exact hpk_spec.1)]; exact hpk_spec.2
        have hhm1_deg : a1.degs.getD hm1Idx 0 ≤ Btop - 2 := by
          rw [hm1.2.2.2.1]
          have : D ≤ (m + 1) * (D + m + 2) := by nlinarith
          omega
        have hhm1_le : a1.degs.getD hm1Idx 0 ≤ Btop := hhm1_deg.trans (Nat.sub_le _ _)
        have ha2 := a1.emitSub_deg hm1.1 pk1 hm1Idx
        set a2 := (a1.emitSub pk1 hm1Idx).1
        set hbIdx := (a1.emitSub pk1 hm1Idx).2
        have hpk1_deg : a1.degs.getD pk1 0 ≤ Btop - 2 := by
          rw [SLPArena.emit_degs_getD_lt (h2.trans hm1.2.2.2.2.1) (by rw [SLPArena.degOK_length hcZ.1]; exact hpk1_spec.1)]
          have := hpk1_spec.2
          omega
        have hhb_deg : a2.degs.getD hbIdx 0 ≤ Btop := by
          rw [ha2.2.2.2.1]; have := max_le hpk1_deg hhm1_deg; omega
        have ha2_max : ∀ d ∈ a2.degs, d ≤ Btop := by
          intro d hd2
          simp only [a2, SLPArena.emitSub, SLPArena.emit, List.mem_append, List.mem_singleton] at hd2
          rcases hd2 with hd1 | rfl
          · simp only [a1, SLPArena.emitMul, SLPArena.emit, List.mem_append, List.mem_singleton] at hd1
            rcases hd1 with hd0 | rfl
            · exact h5 d hd0
            · have hdeg : SLPGate.deg (n := n) st.1.degs (SLPGate.mul a pk) ≤ Btop := by
                dsimp only [SLPGate.deg]; rw [← hm1.2.2.2.1]; exact hhm1_le
              exact hdeg
          · have hdeg : SLPGate.deg (n := n) a1.degs (SLPGate.sub pk1 hm1Idx) ≤ Btop := by
              dsimp only [SLPGate.deg]; rw [← ha2.2.2.2.1]; exact hhb_deg
            exact hdeg
        have hpr_st_a2 : st.1.degs <+: a2.degs := hm1.2.2.2.2.1.trans ha2.2.2.2.2.1
        have hpg_st_a2 : st.1.gates <+: a2.gates := hm1.2.2.2.2.2.1.trans ha2.2.2.2.2.2.1
        have hsz_a2 : a2.size = st.1.size + 2 := by
          rw [ha2.2.2.2.2.2.2, hm1.2.2.2.2.2.2]
        by_cases hklt : k.1 < m
        · rw [dif_pos hklt]
          have hcorr : ∀ (ls : List (Fin (m - k.1))) (stC : SLPArena n × List ℕ),
              stC.1.DegOK → a2.degs <+: stC.1.degs → a2.gates <+: stC.1.gates →
              (∀ h ∈ stC.2, h < stC.1.gates.length ∧ stC.1.degs.getD h 0 ≤ B1 + (m + 1) * (D + m + 2)) →
              (∀ d ∈ stC.1.degs, d ≤ Btop) →
              let resC := ls.foldl (fun (stC : SLPArena n × List ℕ) s =>
                let ps := p.getD (k.1 + 1 + s.1) hz
                let cs := cSeq.getD s.1 hz
                let (ac, hms) := stC.1.emitMul ps cs
                (ac, stC.2 ++ [hms])) stC
              resC.1.DegOK ∧ a2.degs <+: resC.1.degs ∧ a2.gates <+: resC.1.gates ∧
              resC.2.length = stC.2.length + ls.length ∧
              (∀ h ∈ resC.2, h < resC.1.gates.length ∧ resC.1.degs.getD h 0 ≤ B1 + (m + 1) * (D + m + 2)) ∧
              resC.1.size ≤ stC.1.size + ls.length ∧
              ∀ d ∈ resC.1.degs, d ≤ Btop := by
            intro ls
            induction ls with
            | nil => intro stC c1 c2 c3 c4 c5; exact ⟨c1, c2, c3, by simp, c4, by simp, c5⟩
            | cons s ls ihls =>
              intro stC c1 c2 c3 c4 c5
              simp only [List.foldl_cons, List.length_cons]
              set ps := p.getD (k.1 + 1 + s.1) hz
              set cs := cSeq.getD s.1 hz
              have hps_lt : k.1 + 1 + s.1 < m + 1 := by omega
              have hcs_lt : s.1 < m := by omega
              have hps_spec := hp_arZ ⟨k.1 + 1 + s.1, hps_lt⟩
              have hcs_spec := hc_arZ ⟨s.1, hcs_lt⟩
              have hps_eq : ps = p.get ⟨k.1 + 1 + s.1, by rw [ih1.2.2.2.1]; exact hps_lt⟩ := by
                simp only [ps, List.get_eq_getElem]
                exact List.getD_eq_getElem p hz (by rw [ih1.2.2.2.1]; exact hps_lt)
              have hcs_eq : cs = cSeq.get ⟨s.1, by rw [hvec.2.2.2.1]; exact hcs_lt⟩ := by
                simp only [cs, List.get_eq_getElem]
                exact List.getD_eq_getElem cSeq hz (by rw [hvec.2.2.2.1]; exact hcs_lt)
              have hpr_arZ_stC : arZ.degs <+: stC.1.degs := h2.trans (hpr_st_a2.trans c2)
              have hps_deg : stC.1.degs.getD ps 0 ≤ B1 := by
                rw [hps_eq, SLPArena.emit_degs_getD_lt hpr_arZ_stC (by rw [SLPArena.degOK_length hcZ.1]; exact hps_spec.1)]
                exact hps_spec.2
              have hcs_deg : stC.1.degs.getD cs 0 ≤ (m + 1) * (D + m + 2) := by
                rw [hcs_eq, SLPArena.emit_degs_getD_lt hpr_arZ_stC (by rw [SLPArena.degOK_length hcZ.1]; exact hcs_spec.1)]
                exact hcs_spec.2
              have hmC := stC.1.emitMul_deg c1 ps cs
              set ac := (stC.1.emitMul ps cs).1
              set hms := (stC.1.emitMul ps cs).2
              have hhms_deg : ac.degs.getD hms 0 ≤ B1 + (m + 1) * (D + m + 2) := by
                rw [hmC.2.2.2.1]; exact add_le_add hps_deg hcs_deg
              have c4' : ∀ h ∈ stC.2 ++ [hms], h < ac.gates.length ∧ ac.degs.getD h 0 ≤ B1 + (m + 1) * (D + m + 2) := by
                intro h hh
                rcases List.mem_append.1 hh with hh | hh
                · have hc4 := c4 h hh
                  refine ⟨lt_of_lt_of_le hc4.1 hmC.2.2.2.2.2.1.length_le, ?_⟩
                  rw [SLPArena.emit_degs_getD_lt hmC.2.2.2.2.1 (by rw [SLPArena.degOK_length c1]; exact hc4.1)]
                  exact hc4.2
                · rw [List.mem_singleton.1 hh]; exact ⟨hmC.2.2.1, hhms_deg⟩
              have c5' : ∀ d ∈ ac.degs, d ≤ Btop := by
                intro d hdc
                simp only [ac, SLPArena.emitMul, SLPArena.emit, List.mem_append, List.mem_singleton] at hdc
                rcases hdc with hd0 | rfl
                · exact c5 d hd0
                · have hdeg : SLPGate.deg (n := n) stC.1.degs (SLPGate.mul ps cs) ≤ B1 + (m + 1) * (D + m + 2) := by
                    dsimp only [SLPGate.deg]; rw [← hmC.2.2.2.1]; exact hhms_deg
                  exact hdeg.trans (by omega)
              have ihc := ihls (ac, stC.2 ++ [hms]) hmC.1 (c2.trans hmC.2.2.2.2.1)
                (c3.trans hmC.2.2.2.2.2.1) c4' c5'
              have hmc_sz : ac.size = stC.1.size + 1 := hmC.2.2.2.2.2.2
              have ihc_sz : (ls.foldl _ (ac, stC.2 ++ [hms])).1.size ≤ ac.size + ls.length := ihc.2.2.2.2.2.1
              refine ⟨ihc.1, ihc.2.1, ihc.2.2.1, by rw [ihc.2.2.2.1]; simp; omega, ihc.2.2.2.2.1,
                ihc_sz.trans (by omega), ihc.2.2.2.2.2.2⟩
          set resC := (List.finRange (m - k.1)).foldl (fun (stC : SLPArena n × List ℕ) s =>
            let ps := p.getD (k.1 + 1 + s.1) hz
            let cs := cSeq.getD s.1 hz
            let (ac, hms) := stC.1.emitMul ps cs
            (ac, stC.2 ++ [hms])) (a2, [])
          have hcRes := hcorr (List.finRange (m - k.1)) (a2, []) ha2.1 List.prefix_rfl List.prefix_rfl
            (by simp) ha2_max
          have hlenC : resC.2.length = m - k.1 := by
            have h := hcRes.2.2.2.1; simpa [resC] using h
          have hsum4 := SLPArena.emitSum_bounds hcRes.1 resC.2 (B1 + (m + 1) * (D + m + 2)) hcRes.2.2.2.2.1
          set a4 := (resC.1.emitSum resC.2).1
          set hsum := (resC.1.emitSum resC.2).2
          have ha5 := a4.emitSub_deg hsum4.1 hbIdx hsum
          set a5 := (a4.emitSub hbIdx hsum).1
          set hTerm := (a4.emitSub hbIdx hsum).2
          have hpr_st_a5 : st.1.degs <+: a5.degs :=
            hpr_st_a2.trans (hcRes.2.1.trans (hsum4.2.1.trans ha5.2.2.2.2.1))
          have hpg_st_a5 : st.1.gates <+: a5.gates :=
            hpg_st_a2.trans (hcRes.2.2.1.trans (hsum4.2.2.1.trans ha5.2.2.2.2.2.1))
          have hhb_a4 : a4.degs.getD hbIdx 0 ≤ Btop - 1 := by
            rw [SLPArena.emit_degs_getD_lt (hcRes.2.1.trans hsum4.2.1) (by rw [SLPArena.degOK_length ha2.1]; exact ha2.2.2.1)]
            rw [ha2.2.2.2.1]
            have := max_le hpk1_deg hhm1_deg
            omega
          have hsum_le : a4.degs.getD hsum 0 ≤ Btop - 1 := by
            have h := hsum4.2.2.2.2.2.1
            rw [hlenC] at h
            exact h.trans (by omega)
          have hhTerm_deg : a5.degs.getD hTerm 0 ≤ Btop := by
            rw [ha5.2.2.2.1]; have := max_le hhb_a4 hsum_le; omega
          have h5' : ∀ d ∈ a5.degs, d ≤ Btop := by
            intro d hd5
            simp only [a5, SLPArena.emitSub, SLPArena.emit, List.mem_append, List.mem_singleton] at hd5
            rcases hd5 with hd4 | rfl
            · have h4m := hsum4.2.2.2.2.2.2 d hd4
              rw [hlenC] at h4m
              exact h4m.trans (max_le (foldr_max_le hcRes.2.2.2.2.2.2) (by omega))
            · have hdeg : SLPGate.deg (n := n) a4.degs (SLPGate.sub hbIdx hsum) ≤ Btop := by
                dsimp only [SLPGate.deg]; rw [← ha5.2.2.2.1]; exact hhTerm_deg
              exact hdeg
          have h4' : ∀ h ∈ st.2 ++ [hTerm], h < a5.gates.length := by
            intro h hh
            rcases List.mem_append.1 hh with hh | hh
            · exact lt_of_lt_of_le (h4 h hh) hpg_st_a5.length_le
            · rw [List.mem_singleton.1 hh]; exact ha5.2.2.1
          have hsz5 : a5.size ≤ st.1.size + (2 * m + 6) := by
            have hsz_c : resC.1.size ≤ a2.size + (m - k.1) := by
              simpa [resC] using hcRes.2.2.2.2.2.1
            have hsz_4 : a4.size ≤ resC.1.size + (m - k.1) + 2 := by
              have h := hsum4.2.2.2.2.1; rw [hlenC] at h; simpa [a4, resC] using h
            have hsz_5 := ha5.2.2.2.2.2.2
            have hmk : m - k.1 ≤ m := Nat.sub_le m k.1
            omega
          have ihr := ihlk (a5, st.2 ++ [hTerm]) ha5.1 (h2.trans hpr_st_a5) (h3.trans hpg_st_a5) h4' h5'
          have ih_sz : (lk.foldl _ (a5, st.2 ++ [hTerm])).1.size ≤ a5.size + lk.length * (2 * m + 6) :=
            ihr.2.2.2.2.2.1
          have hmul_eq : (lk.length + 1) * (2 * m + 6) = (2 * m + 6) + lk.length * (2 * m + 6) := by ring
          refine ⟨ihr.1, ihr.2.1, ihr.2.2.1, by rw [ihr.2.2.2.1]; simp; omega, ihr.2.2.2.2.1,
            ih_sz.trans (by rw [hmul_eq]; omega), ihr.2.2.2.2.2.2⟩
        · rw [dif_neg hklt]
          have h4' : ∀ h ∈ st.2 ++ [hbIdx], h < a2.gates.length := by
            intro h hh
            rcases List.mem_append.1 hh with hh | hh
            · exact lt_of_lt_of_le (h4 h hh) hpg_st_a2.length_le
            · rw [List.mem_singleton.1 hh]; exact ha2.2.2.1
          have ihr := ihlk (a2, st.2 ++ [hbIdx]) ha2.1 (h2.trans hpr_st_a2) (h3.trans hpg_st_a2) h4' ha2_max
          have ih_sz : (lk.foldl _ (a2, st.2 ++ [hbIdx])).1.size ≤ a2.size + lk.length * (2 * m + 6) :=
            ihr.2.2.2.2.2.1
          have hmul_eq : (lk.length + 1) * (2 * m + 6) = (2 * m + 6) + lk.length * (2 * m + 6) := by ring
          refine ⟨ihr.1, ihr.2.1, ihr.2.2.1, by rw [ihr.2.2.2.1]; simp; omega, ihr.2.2.2.2.1,
            ih_sz.trans (by rw [hmul_eq]; omega), ihr.2.2.2.2.2.2⟩
    have hloopRes := hloop (List.finRange (m + 2)) (arZ, []) hcZ.1 List.prefix_rfl List.prefix_rfl
      (by simp) hmax_arZ
    refine ⟨hloopRes.1, hpref_ar_arZ.trans hloopRes.2.1, hpg_ar_arZ.trans hloopRes.2.2.1,
      by simpa using hloopRes.2.2.2.1, ?_, hloopRes.2.2.2.2.1, hloopRes.2.2.2.2.2.2⟩
    have hszZ : arZ.size = ar2.size + 2 := by rw [hcZ.2.2.2.2.2.2.1, hb0]
    have hsz2 : ar2.size ≤ ar1.size + m * ((m + 1) * (2 * m + 2)) := hvec.2.2.2.2.1
    have hsz1 : ar1.size ≤ ar.size + 8 * (m + 1) ^ 4 := ih1.2.2.2.2.1
    have hszL : (arenaBerkowitz (m + 1) ar M).1.size ≤ arZ.size + (m + 2) * (2 * m + 6) := by
      have h := hloopRes.2.2.2.2.2.1
      simp only [List.length_finRange] at h
      exact h
    have hpoly : m * ((m + 1) * (2 * m + 2)) + 2 + (m + 2) * (2 * m + 6) ≤
        8 * (m + 2) ^ 4 - 8 * (m + 1) ^ 4 := by
      have hsub : 8 * (m + 2) ^ 4 = 8 * (m + 1) ^ 4 + (32 * m ^ 3 + 144 * m ^ 2 + 224 * m + 120) := by ring
      have hexp : m * ((m + 1) * (2 * m + 2)) + 2 + (m + 2) * (2 * m + 6) =
          2 * m ^ 3 + 6 * m ^ 2 + 12 * m + 14 := by ring
      have hm3 : 2 * m ^ 3 ≤ 32 * m ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
      have hm2 : 6 * m ^ 2 ≤ 144 * m ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
      have hpos : m * ((m + 1) * (2 * m + 2)) + 2 + (m + 2) * (2 * m + 6) ≤
          32 * m ^ 3 + 144 * m ^ 2 + 224 * m + 120 := by
        rw [hexp]; linarith
      omega
    have h8le : 8 * (m + 1) ^ 4 ≤ 8 * (m + 2) ^ 4 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 4)
    calc (arenaBerkowitz (m + 1) ar M).1.size
        ≤ arZ.size + (m + 2) * (2 * m + 6) := hszL
      _ = ar2.size + 2 + (m + 2) * (2 * m + 6) := by rw [hszZ]
      _ ≤ (ar1.size + m * ((m + 1) * (2 * m + 2))) + 2 + (m + 2) * (2 * m + 6) := Nat.add_le_add_right (Nat.add_le_add_right hsz2 _) _
      _ ≤ (ar.size + 8 * (m + 1) ^ 4 + m * ((m + 1) * (2 * m + 2))) + 2 + (m + 2) * (2 * m + 6) := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hsz1 _) _) _
      _ = ar.size + (8 * (m + 1) ^ 4 + (m * ((m + 1) * (2 * m + 2)) + 2 + (m + 2) * (2 * m + 6))) := by ring
      _ ≤ ar.size + 8 * (m + 2) ^ 4 := by omega

private theorem matMulZ_natAbs_le (r : ℕ) (A B : Matrix (Fin r) (Fin r) ℤ) {M₁ M₂ : ℕ}
    (hA : ∀ i j, (A i j).natAbs ≤ M₁) (hB : ∀ i j, (B i j).natAbs ≤ M₂) (i j : Fin r) :
    (matMulZ r A B i j).natAbs ≤ r * M₁ * M₂ := by
  rw [matMulZ_eq, Matrix.mul_apply]
  calc (∑ k : Fin r, A i k * B k j).natAbs
      ≤ ∑ k : Fin r, (A i k * B k j).natAbs := Int.natAbs_sum_le _ _
    _ = ∑ k : Fin r, (A i k).natAbs * (B k j).natAbs := by
        refine Finset.sum_congr rfl fun k _ => Int.natAbs_mul _ _
    _ ≤ ∑ _k : Fin r, M₁ * M₂ := Finset.sum_le_sum fun k _ => Nat.mul_le_mul (hA i k) (hB k j)
    _ = r * M₁ * M₂ := by simp [mul_assoc]

private theorem matPowZ_natAbs_le (r : ℕ) (C : Matrix (Fin r) (Fin r) ℤ) {MC : ℕ}
    (hC : ∀ i j, (C i j).natAbs ≤ MC) (k : ℕ) (i₀ j₀ : Fin r) :
    ((C ^ k) i₀ j₀).natAbs ≤ (max 1 r * max 1 MC) ^ k := by
  induction k generalizing i₀ j₀ with
  | zero =>
    simp only [pow_zero]
    change (if i₀ = j₀ then (1 : ℤ) else 0).natAbs ≤ 1
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ]
    have hmul : (C ^ k * C) i₀ j₀ = matMulZ r (C ^ k) C i₀ j₀ := by
      rw [matMulZ_eq]
    rw [hmul]
    have h1 := matMulZ_natAbs_le r (C ^ k) C ih hC i₀ j₀
    have hle1 : r ≤ max 1 r := le_max_right _ _
    have hle2 : MC ≤ max 1 MC := le_max_right _ _
    calc (matMulZ r (C ^ k) C i₀ j₀).natAbs
        ≤ r * (max 1 r * max 1 MC) ^ k * MC := h1
      _ ≤ max 1 r * (max 1 r * max 1 MC) ^ k * max 1 MC := by gcongr
      _ = (max 1 r * max 1 MC) ^ (k + 1) := by rw [pow_succ]; ring

private theorem matPowListZ_natAbs_le (r : ℕ) (C : Matrix (Fin r) (Fin r) ℤ) {MC : ℕ}
    (hC : ∀ i j, (C i j).natAbs ≤ MC) (k j : ℕ) (i₀ j₀ : Fin r) :
    ((matPowListZ r C k).getD j (matIdZ r) i₀ j₀).natAbs ≤ (max 1 r * max 1 MC) ^ j := by
  obtain ⟨hlen, hget⟩ := matPowListZ_spec r C k
  by_cases hj : j < k
  · rw [hget j hj]
    exact matPowZ_natAbs_le r C hC j i₀ j₀
  · rw [List.getD_eq_default _ _ (by omega)]
    unfold matIdZ
    simp only [Matrix.of_apply]
    split_ifs <;> simp [Nat.one_le_pow]

theorem p1ResSLP_size_deg_le {n : ℕ} (m : ℕ) (t₀ : ℤ) (F : List (SLP n)) :
    (p1ResSLP m t₀ F).size ≤
      bitLen t₀ + (F.map SLP.size).sum + 2 * F.length +
        m ^ 2 * (2 + F.length * (5 + F.length * (m + (m + 1) * (m + 2)))) +
        8 * (m + 1) ^ 4 + 2 * m + 16 ∧
    (p1ResSLP m t₀ F).deg ≤ (2 * m ^ 2 + 4) * ((F.map SLP.deg).foldr max 0 + F.length + m + 5) := by
  unfold p1ResSLP
  split_ifs with hm0 hm1
  · have hb1 : bitLen 1 = 2 := by simp [bitLen]
    refine ⟨?_, ?_⟩
    · change 1 + (bitLen 1 + 0) ≤ _; rw [hb1]; omega
    · simp only [SLP.deg, SLP.degs, slpScan_cons, slpScan_nil, List.nil_append, SLPGate.deg,
        List.foldr_cons, List.foldr_nil, Nat.max_zero]
      exact Nat.mul_pos (by omega) (by omega)
  · set ar0 := SLPArena.empty n
    have hc := ar0.emitConst_deg SLPArena.empty_degOK t₀
    set ar1 := (ar0.emitConst t₀).1
    set ht0 := (ar0.emitConst t₀).2
    have hfFold : ∀ (l : List (SLP n)) (st : SLPArena n × List ℕ) (D0 : ℕ),
        st.1.DegOK → (∀ h ∈ st.2, h < st.1.gates.length) →
        (∀ d ∈ st.1.degs, d ≤ D0) →
        let res := l.foldl (fun (st : SLPArena n × List ℕ) P =>
          let (a', h) := st.1.embedSLP P
          (a', st.2 ++ [h])) st
        res.1.DegOK ∧ (∀ h ∈ res.2, h < res.1.gates.length) ∧
        res.1.size ≤ st.1.size + (l.map SLP.size).sum + 2 * l.length ∧
        res.2.length = st.2.length + l.length ∧
        ∀ d ∈ res.1.degs, d ≤ max D0 ((l.map SLP.deg).foldr max 0 + 1) := by
      intro l
      induction l with
      | nil =>
        intro st D0 hd hlt hD0
        exact ⟨hd, hlt, by simp, by simp, fun d hd' => (hD0 d hd').trans (le_max_left _ _)⟩
      | cons P l ihl =>
        intro st D0 hd hlt hD0
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons, List.foldr_cons]
        have he := st.1.embedSLP_bounds hd P
        have hlt' : ∀ h ∈ st.2 ++ [(st.1.embedSLP P).2], h < (st.1.embedSLP P).1.gates.length := by
          intro h hh
          rcases List.mem_append.1 hh with hh | hh
          · exact lt_of_lt_of_le (hlt h hh) he.2.2.1.length_le
          · rw [List.mem_singleton.1 hh]; exact he.2.2.2.1
        have hD1 : ∀ d ∈ (st.1.embedSLP P).1.degs, d ≤ max D0 (P.deg + 1) := fun d hd' =>
          (he.2.2.2.2.2.2 d hd').trans (max_le (foldr_max_le fun d0 hd0 => (hD0 d0 hd0).trans (le_max_left _ _)) (le_max_right _ _))
        have ihr := ihl ((st.1.embedSLP P).1, st.2 ++ [(st.1.embedSLP P).2]) (max D0 (P.deg + 1)) he.1 hlt' hD1
        have hsz1 := he.2.2.2.2.1
        have hsz2 := ihr.2.2.1
        dsimp only at hsz2
        refine ⟨ihr.1, ihr.2.1, hsz2.trans (by omega), by rw [ihr.2.2.2.1]; simp; omega, fun d hd' => ?_⟩
        refine (ihr.2.2.2.2 d hd').trans ?_
        have : max (P.deg + 1) ((l.map SLP.deg).foldr max 0 + 1) =
            max P.deg ((l.map SLP.deg).foldr max 0) + 1 := by omega
        rw [max_assoc, this]
    set fFold := F.foldl _ (ar1, ([] : List ℕ))
    have har1_D : ∀ d ∈ ar1.degs, d ≤ 1 := fun d hd => by
      rcases hc.2.2.2.2.2.2.2 d hd with hd0 | rfl <;> [simp [ar0, SLPArena.empty] at hd0; exact le_rfl]
    have hf := hfFold F (ar1, []) 1 hc.1 (by simp) har1_D
    set ar2 := fFold.1
    set fRefs := fFold.2
    have hD2_le : ∀ d ∈ ar2.degs, d ≤ (F.map SLP.deg).foldr max 0 + 1 := fun d hd => by
      have h := hf.2.2.2.2 d hd
      exact h.trans (max_le (by omega) le_rfl)
    have hsum := SLPArena.emitSum_bounds hf.1 fRefs ((F.map SLP.deg).foldr max 0 + 1)
      (fun x hx => ⟨hf.2.1 x hx, hD2_le _ (by
        rw [List.getD_eq_getElem _ _ (by rw [SLPArena.degOK_length hf.1]; exact hf.2.1 x hx)]
        exact List.getElem_mem _)⟩)
    set ar3 := (ar2.emitSum fRefs).1
    set hSum := (ar2.emitSum fRefs).2
    have hsub := ar3.emitSub_deg hsum.1 ht0 hSum
    set ar4 := (ar3.emitSub ht0 hSum).1
    set hRes := (ar3.emitSub ht0 hSum).2
    have hto := ar4.toSLPAt_size_le hRes
    have har1_sz : ar1.size = 1 + bitLen t₀ := by rw [hc.2.2.2.2.2.2.1]; rfl
    have hfLen : fRefs.length = F.length := by
      have h := hf.2.2.2.1; simpa [fRefs, fFold] using h
    have hsz2 : ar2.size ≤ ar1.size + (F.map SLP.size).sum + 2 * F.length := by
      have h := hf.2.2.1; simpa [ar2, fFold] using h
    have hsz3 : ar3.size ≤ ar2.size + fRefs.length + 2 := hsum.2.2.2.2.1
    have hsz4 : ar4.size = ar3.size + 1 := hsub.2.2.2.2.2.2
    have hdeg_ar4 : ∀ d ∈ ar4.degs, d ≤ (F.map SLP.deg).foldr max 0 + F.length + 3 := fun d hd => by
      have hdeg_ar3 : ∀ d' ∈ ar3.degs, d' ≤ (F.map SLP.deg).foldr max 0 + F.length + 2 := fun d' hd3 => by
        have h := hsum.2.2.2.2.2.2 d' hd3
        rw [hfLen] at h
        exact h.trans (max_le ((foldr_max_le hD2_le).trans (by omega)) (by omega))
      simp only [ar4, SLPArena.emitSub, SLPArena.emit, List.mem_append, List.mem_singleton] at hd
      rcases hd with hd3 | rfl
      · exact (hdeg_ar3 d hd3).trans (by omega)
      · have h1 : ar3.degs.getD ht0 0 ≤ (F.map SLP.deg).foldr max 0 + F.length + 2 :=
          (getD_le_foldr_max ar3.degs ht0).trans (foldr_max_le hdeg_ar3)
        have h2 : ar3.degs.getD hSum 0 ≤ (F.map SLP.deg).foldr max 0 + F.length + 2 :=
          (getD_le_foldr_max ar3.degs hSum).trans (foldr_max_le hdeg_ar3)
        simp only [SLPGate.deg]; omega
    have hto_deg := ar4.toSLPAt_deg_le hsub.1 hRes _ hdeg_ar4
    refine ⟨?_, hto_deg.trans ?_⟩
    · calc (ar4.toSLPAt hRes).size ≤ ar4.size + 4 := hto
        _ = ar3.size + 5 := by rw [hsz4]
        _ ≤ ar2.size + F.length + 7 := by rw [← hfLen]; omega
        _ ≤ (1 + bitLen t₀) + (F.map SLP.size).sum + 2 * F.length + F.length + 7 := by
          rw [← har1_sz]; omega
        _ ≤ bitLen t₀ + (F.map SLP.size).sum + 2 * F.length +
              m ^ 2 * (2 + F.length * (5 + F.length * (m + (m + 1) * (m + 2)))) +
              8 * (m + 1) ^ 4 + 2 * m + 16 := by
          have hm_eq : m = 1 := by omega
          subst hm_eq
          nlinarith
    · have hm_eq : m = 1 := by omega
      subst hm_eq
      nlinarith
  · set cl := cyclotomicList m
    set r := cl.length - 1
    set C := companionListZ cl r
    have hmpos : 0 < m := by omega
    have hcyc := cyclotomicList_spec m
    obtain ⟨hcl0, _, hclLen⟩ := hcyc.2 hmpos
    have hr_eq : r = Nat.totient m := by
      rw [show r = cl.length - 1 by rfl, hclLen, Polynomial.natDegree_cyclotomic m ℤ]; omega
    have hr_le : r ≤ m := hr_eq ▸ Nat.totient_le m
    have hcyc_sz := cyclotomicZ_polySize_le m
    have hcl_natAbs : ∀ k : ℕ, (cl.getD k 0).natAbs ≤ 2 ^ ((m + 1) * (m + 2)) := fun k => by
      have hcoeff : cl.getD k 0 = (cyclotomicZ m).coeff k := by
        rw [cyclotomicZ_eq_cyclotomic m, ← hcyc.1, coeff_intPoly_eq]
      rw [hcoeff]
      by_cases hk : k ≤ (cyclotomicZ m).natDegree
      · have hmem : k ∈ Finset.range ((cyclotomicZ m).natDegree + 1) := Finset.mem_range.2 (by omega)
        have hbit : bitLen ((cyclotomicZ m).coeff k) ≤ polySize (cyclotomicZ m) := by
          unfold polySize
          exact Finset.single_le_sum (f := fun i => bitLen ((cyclotomicZ m).coeff i))
            (fun _ _ => Nat.zero_le _) hmem
        exact (natAbs_le_two_pow_bitLen _).trans (Nat.pow_le_pow_right (by norm_num) (hbit.trans hcyc_sz))
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp [Nat.one_le_pow]
    have hC_natAbs : ∀ i j : Fin r, (C i j).natAbs ≤ 2 ^ ((m + 1) * (m + 2)) := fun i j => by
      dsimp only [C, companionListZ]
      simp only [Matrix.of_apply]
      split_ifs
      · simp [Nat.one_le_pow]
      · simpa using hcl_natAbs i.1
      · simp
    set pows := matPowListZ r C F.length
    have hB_pow : ∀ (j : Fin F.length) (i k : Fin r),
        bitLen ((pows.getD j.1 (matIdZ r)) i k) ≤ F.length * (m + (m + 1) * (m + 2)) + 2 := by
      intro j i k
      have hna := matPowListZ_natAbs_le r C hC_natAbs F.length j.1 i k
      have hr1 : max 1 r ≤ 2 ^ m := max_le (Nat.one_le_pow _ _ (by norm_num))
        (hr_le.trans (Nat.lt_pow_self (by norm_num : 1 < 2)).le)
      have hMC1 : max 1 (2 ^ ((m + 1) * (m + 2))) = 2 ^ ((m + 1) * (m + 2)) :=
        max_eq_right (Nat.one_le_pow _ _ (by norm_num))
      have hbase : max 1 r * max 1 (2 ^ ((m + 1) * (m + 2))) ≤ 2 ^ (m + (m + 1) * (m + 2)) := by
        rw [hMC1]
        calc max 1 r * 2 ^ ((m + 1) * (m + 2))
            ≤ 2 ^ m * 2 ^ ((m + 1) * (m + 2)) := Nat.mul_le_mul_right _ hr1
          _ = 2 ^ (m + (m + 1) * (m + 2)) := (pow_add _ _ _).symm
      have hj : j.1 ≤ F.length := j.2.le
      have hpow_le : (max 1 r * max 1 (2 ^ ((m + 1) * (m + 2)))) ^ j.1 ≤
          2 ^ (F.length * (m + (m + 1) * (m + 2))) := by
        calc _ ≤ (2 ^ (m + (m + 1) * (m + 2))) ^ j.1 := Nat.pow_le_pow_left hbase j.1
          _ = 2 ^ (j.1 * (m + (m + 1) * (m + 2))) := by rw [← pow_mul, mul_comm j.1 _]
          _ ≤ 2 ^ (F.length * (m + (m + 1) * (m + 2))) :=
              Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hj)
      exact bitLen_le_of_natAbs_le _ (hna.trans hpow_le)
    set ar0 := SLPArena.empty n
    have hc_t0 := ar0.emitConst_deg SLPArena.empty_degOK t₀
    set ar1 := (ar0.emitConst t₀).1
    set ht0 := (ar0.emitConst t₀).2
    have hfFold : ∀ (l : List (SLP n)) (st : SLPArena n × List ℕ) (D0 : ℕ),
        st.1.DegOK → (∀ h ∈ st.2, h < st.1.gates.length) →
        (∀ d ∈ st.1.degs, d ≤ D0) →
        let res := l.foldl (fun (st : SLPArena n × List ℕ) P =>
          let (a', h) := st.1.embedSLP P
          (a', st.2 ++ [h])) st
        res.1.DegOK ∧ st.1.degs <+: res.1.degs ∧ st.1.gates <+: res.1.gates ∧
        (∀ h ∈ res.2, h < res.1.gates.length) ∧
        res.1.size ≤ st.1.size + (l.map SLP.size).sum + 2 * l.length ∧
        res.2.length = st.2.length + l.length ∧
        ∀ d ∈ res.1.degs, d ≤ max D0 ((l.map SLP.deg).foldr max 0 + 1) := by
      intro l
      induction l with
      | nil =>
        intro st D0 hd hlt hD0
        exact ⟨hd, List.prefix_rfl, List.prefix_rfl, hlt, by simp, by simp,
          fun d hd' => (hD0 d hd').trans (le_max_left _ _)⟩
      | cons P l ihl =>
        intro st D0 hd hlt hD0
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons, List.foldr_cons]
        have he := st.1.embedSLP_bounds hd P
        have hlt' : ∀ h ∈ st.2 ++ [(st.1.embedSLP P).2], h < (st.1.embedSLP P).1.gates.length := by
          intro h hh
          rcases List.mem_append.1 hh with hh | hh
          · exact lt_of_lt_of_le (hlt h hh) he.2.2.1.length_le
          · rw [List.mem_singleton.1 hh]; exact he.2.2.2.1
        have hD1 : ∀ d ∈ (st.1.embedSLP P).1.degs, d ≤ max D0 (P.deg + 1) := fun d hd' =>
          (he.2.2.2.2.2.2 d hd').trans (max_le (foldr_max_le fun d0 hd0 => (hD0 d0 hd0).trans (le_max_left _ _)) (le_max_right _ _))
        have ihr := ihl ((st.1.embedSLP P).1, st.2 ++ [(st.1.embedSLP P).2]) (max D0 (P.deg + 1)) he.1 hlt' hD1
        have hsz1 := he.2.2.2.2.1
        have hsz2 := ihr.2.2.2.2.1
        dsimp only at hsz2
        refine ⟨ihr.1, he.2.1.trans ihr.2.1, he.2.2.1.trans ihr.2.2.1, ihr.2.2.2.1, hsz2.trans (by omega),
          by rw [ihr.2.2.2.2.2.1]; simp; omega, fun d hd' => ?_⟩
        refine (ihr.2.2.2.2.2.2 d hd').trans ?_
        have : max (P.deg + 1) ((l.map SLP.deg).foldr max 0 + 1) =
            max P.deg ((l.map SLP.deg).foldr max 0) + 1 := by omega
        rw [max_assoc, this]
    set fFold := F.foldl _ (ar1, ([] : List ℕ))
    have har1_D : ∀ d ∈ ar1.degs, d ≤ 1 := fun d hd => by
      rcases hc_t0.2.2.2.2.2.2.2 d hd with hd0 | rfl <;>
        [simp [ar0, SLPArena.empty] at hd0; exact le_rfl]
    have hfRes := hfFold F (ar1, []) 1 hc_t0.1 (by simp) har1_D
    set ar2 := fFold.1
    set fRefs := fFold.2
    have hfLen : fRefs.length = F.length := by
      have h := hfRes.2.2.2.2.2.1; simpa [fRefs, fFold] using h
    have ht0_ar2 : ht0 < ar2.gates.length :=
      lt_of_lt_of_le hc_t0.2.2.1 hfRes.2.2.1.length_le
    set B_c := F.length * (m + (m + 1) * (m + 2)) + 2
    set D1 := (F.map SLP.deg).foldr max 0 + 1
    set D2 := D1 + F.length + 1
    have hD1_ar2 : ∀ d ∈ ar2.degs, d ≤ D1 := fun d hd => by
      have h := hfRes.2.2.2.2.2.2 d hd
      exact h.trans (max_le (by omega) le_rfl)
    have hD2_ar2 : ∀ d ∈ ar2.degs, d ≤ D2 := fun d hd => (hD1_ar2 d hd).trans (by omega)
    have hmatFold : ∀ (li : List (Fin r)) (st : SLPArena n × List (List ℕ)),
        st.1.DegOK → ar2.degs <+: st.1.degs → ar2.gates <+: st.1.gates →
        (∀ row ∈ st.2, ∀ h ∈ row, h < st.1.gates.length ∧ st.1.degs.getD h 0 ≤ D2) →
        (∀ d ∈ st.1.degs, d ≤ D2) →
        let res := li.foldl (fun (st : SLPArena n × List (List ℕ)) i =>
          let (aRow, rowHandles) := (List.finRange r).foldl (fun (stR : SLPArena n × List ℕ) k =>
            let ts : List (ℤ × ℕ) := (List.finRange F.length).map fun j =>
              ((pows.getD j.1 (matIdZ r)) i k, fRefs.getD j.1 0)
            let (a', h) := stR.1.emitLinComb ts
            (a', stR.2 ++ [h])) (st.1, [])
          (aRow, st.2 ++ [rowHandles])) st
        res.1.DegOK ∧ ar2.degs <+: res.1.degs ∧ ar2.gates <+: res.1.gates ∧
        res.2.length = st.2.length + li.length ∧
        (∀ row ∈ res.2, row.length = r ∨ row ∈ st.2) ∧
        (∀ row ∈ res.2, ∀ h ∈ row, h < res.1.gates.length ∧ res.1.degs.getD h 0 ≤ D2) ∧
        res.1.size ≤ st.1.size + li.length * r * (2 + F.length * (3 + B_c)) ∧
        ∀ d ∈ res.1.degs, d ≤ D2 := by
      intro li
      induction li with
      | nil => intro st h1 h2 h3 h4 h5; exact ⟨h1, h2, h3, by simp, fun row hr => Or.inr hr, h4, by simp, h5⟩
      | cons i li ihli =>
        intro st h1 h2 h3 h4 h5
        simp only [List.foldl_cons, List.length_cons]
        have hrowFold : ∀ (lk : List (Fin r)) (stR : SLPArena n × List ℕ),
            stR.1.DegOK → st.1.degs <+: stR.1.degs → st.1.gates <+: stR.1.gates →
            (∀ h ∈ stR.2, h < stR.1.gates.length ∧ stR.1.degs.getD h 0 ≤ D2) →
            (∀ d ∈ stR.1.degs, d ≤ D2) →
            let resR := lk.foldl (fun (stR : SLPArena n × List ℕ) k =>
              let ts : List (ℤ × ℕ) := (List.finRange F.length).map fun j =>
                ((pows.getD j.1 (matIdZ r)) i k, fRefs.getD j.1 0)
              let (a', h) := stR.1.emitLinComb ts
              (a', stR.2 ++ [h])) stR
            resR.1.DegOK ∧ st.1.degs <+: resR.1.degs ∧ st.1.gates <+: resR.1.gates ∧
            resR.2.length = stR.2.length + lk.length ∧
            (∀ h ∈ resR.2, h < resR.1.gates.length ∧ resR.1.degs.getD h 0 ≤ D2) ∧
            resR.1.size ≤ stR.1.size + lk.length * (2 + F.length * (3 + B_c)) ∧
            ∀ d ∈ resR.1.degs, d ≤ D2 := by
          intro lk
          induction lk with
          | nil => intro stR r1 r2 r3 r4 r5; exact ⟨r1, r2, r3, by simp, r4, by simp, r5⟩
          | cons k lk ihlk =>
            intro stR r1 r2 r3 r4 r5
            simp only [List.foldl_cons, List.length_cons]
            set ts : List (ℤ × ℕ) := (List.finRange F.length).map fun j =>
              ((pows.getD j.1 (matIdZ r)) i k, fRefs.getD j.1 0)
            have hts1 : ∀ p ∈ ts, p.2 < stR.1.gates.length ∧ stR.1.degs.getD p.2 0 ≤ D1 := by
              intro p hp
              obtain ⟨j, _, rfl⟩ := List.mem_map.1 hp
              have hjmem : fRefs.getD j.1 0 ∈ fRefs := by
                rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
              have hj_lt := hfRes.2.2.2.1 _ hjmem
              refine ⟨lt_of_lt_of_le hj_lt (h3.trans r3).length_le, ?_⟩
              rw [SLPArena.emit_degs_getD_lt (h2.trans r2) (by rw [SLPArena.degOK_length hfRes.1]; exact hj_lt)]
              exact hD1_ar2 _ (by
                rw [List.getD_eq_getElem _ _ (by rw [SLPArena.degOK_length hfRes.1]; exact hj_lt)]
                exact List.getElem_mem _)
            have hts2 : ∀ p ∈ ts, bitLen p.1 ≤ B_c := by
              intro p hp
              obtain ⟨j, _, rfl⟩ := List.mem_map.1 hp
              exact hB_pow j i k
            have hlc := stR.1.emitLinComb_bounds r1 ts D1 B_c hts1 hts2
            set sL := stR.1.emitLinComb ts
            have hts_len : ts.length = F.length := by simp [ts]
            have hr4' : ∀ h ∈ stR.2 ++ [sL.2], h < sL.1.gates.length ∧ sL.1.degs.getD h 0 ≤ D2 := by
              intro h hh
              rcases List.mem_append.1 hh with hh | hh
              · have hr := r4 h hh
                refine ⟨lt_of_lt_of_le hr.1 hlc.2.2.1.length_le, ?_⟩
                rw [SLPArena.emit_degs_getD_lt hlc.2.1 (by rw [SLPArena.degOK_length r1]; exact hr.1)]
                exact hr.2
              · rw [List.mem_singleton.1 hh]
                have hd_le := hlc.2.2.2.2.2.1; rw [hts_len] at hd_le
                exact ⟨hlc.2.2.2.1, hd_le⟩
            have hr5' : ∀ d ∈ sL.1.degs, d ≤ D2 := fun d hd => by
              have h := hlc.2.2.2.2.2.2 d hd; rw [hts_len] at h
              exact h.trans (max_le (foldr_max_le r5) le_rfl)
            have ihR := ihlk (sL.1, stR.2 ++ [sL.2]) hlc.1 (r2.trans hlc.2.1) (r3.trans hlc.2.2.1) hr4' hr5'
            have hsz := hlc.2.2.2.2.1; rw [hts_len] at hsz
            have hszR := ihR.2.2.2.2.2.1
            refine ⟨ihR.1, ihR.2.1, ihR.2.2.1, by rw [ihR.2.2.2.1]; simp; omega, ihR.2.2.2.2.1, ?_, ihR.2.2.2.2.2.2⟩
            calc (lk.foldl _ (sL.1, stR.2 ++ [sL.2])).1.size
                ≤ sL.1.size + lk.length * (2 + F.length * (3 + B_c)) := hszR
              _ ≤ stR.1.size + (2 + F.length * (3 + B_c)) + lk.length * (2 + F.length * (3 + B_c)) := by omega
              _ = stR.1.size + (lk.length + 1) * (2 + F.length * (3 + B_c)) := by ring
        set rR := (List.finRange r).foldl (fun (stR : SLPArena n × List ℕ) k =>
          let ts : List (ℤ × ℕ) := (List.finRange F.length).map fun j =>
            ((pows.getD j.1 (matIdZ r)) i k, fRefs.getD j.1 0)
          let (a', h) := stR.1.emitLinComb ts
          (a', stR.2 ++ [h])) (st.1, [])
        have hrR := hrowFold (List.finRange r) (st.1, []) h1 List.prefix_rfl List.prefix_rfl (by simp) h5
        have h4' : ∀ row ∈ st.2 ++ [rR.2], ∀ h ∈ row, h < rR.1.gates.length ∧ rR.1.degs.getD h 0 ≤ D2 := by
          intro row hrow h hh
          rcases List.mem_append.1 hrow with hrow | hrow
          · have hr := h4 row hrow h hh
            refine ⟨lt_of_lt_of_le hr.1 hrR.2.2.1.length_le, ?_⟩
            rw [SLPArena.emit_degs_getD_lt hrR.2.1 (by rw [SLPArena.degOK_length h1]; exact hr.1)]
            exact hr.2
          · rw [List.mem_singleton.1 hrow] at hh; exact hrR.2.2.2.2.1 h hh
        have ihI := ihli (rR.1, st.2 ++ [rR.2]) hrR.1 (h2.trans hrR.2.1) (h3.trans hrR.2.2.1) h4' hrR.2.2.2.2.2.2
        have hszR : rR.1.size ≤ st.1.size + r * (2 + F.length * (3 + B_c)) := by
          have h := hrR.2.2.2.2.2.1; simpa [rR] using h
        have hszI := ihI.2.2.2.2.2.2.1
        refine ⟨ihI.1, ihI.2.1, ihI.2.2.1, by rw [ihI.2.2.2.1]; simp; omega, fun row hrow => ?_,
          ihI.2.2.2.2.2.1, ?_, ihI.2.2.2.2.2.2.2⟩
        · rcases ihI.2.2.2.2.1 row hrow with hlen | hmem
          · exact Or.inl hlen
          · rcases List.mem_append.1 hmem with hmem | hmem
            · exact Or.inr hmem
            · rw [List.mem_singleton.1 hmem]
              exact Or.inl (by have h := hrR.2.2.2.1; simpa [rR] using h)
        · calc (li.foldl _ (rR.1, st.2 ++ [rR.2])).1.size
              ≤ rR.1.size + li.length * r * (2 + F.length * (3 + B_c)) := hszI
            _ ≤ st.1.size + r * (2 + F.length * (3 + B_c)) + li.length * r * (2 + F.length * (3 + B_c)) := by omega
            _ = st.1.size + (li.length + 1) * r * (2 + F.length * (3 + B_c)) := by ring
    set matRes := (List.finRange r).foldl _ (ar2, ([] : List (List ℕ)))
    have hmRes := hmatFold (List.finRange r) (ar2, []) hfRes.1 List.prefix_rfl List.prefix_rfl (by simp) hD2_ar2
    set ar3 := matRes.1
    set matList := matRes.2
    set M : Matrix (Fin r) (Fin r) ℕ := Matrix.of fun i k => (matList.getD i.1 []).getD k.1 0
    have hmatLen : matList.length = r := by
      have h := hmRes.2.2.2.1; simpa [matList, matRes] using h
    have hM_spec : ∀ i k : Fin r, M i k < ar3.gates.length ∧ ar3.degs.getD (M i k) 0 ≤ D2 := by
      intro i k
      have hrow_mem : matList.getD i.1 [] ∈ matList := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
      have hrow_len : (matList.getD i.1 []).length = r := by
        rcases hmRes.2.2.2.2.1 _ hrow_mem with hlen | hnil
        · exact hlen
        · simp at hnil
      have hk_mem : (matList.getD i.1 []).getD k.1 0 ∈ matList.getD i.1 [] := by
        rw [List.getD_eq_getElem (matList.getD i.1 []) 0 (by rw [hrow_len]; exact k.2)]
        exact List.getElem_mem (by rw [hrow_len]; exact k.2)
      exact hmRes.2.2.2.2.2.1 _ hrow_mem _ hk_mem
    have hberk := arenaBerkowitz_bounds ar3 M D2 D2 hmRes.1 hmRes.2.2.2.2.2.2.2 hM_spec
    set ar4 := (arenaBerkowitz r ar3 M).1
    set charHandles := (arenaBerkowitz r ar3 M).2
    have ht0_ar4 : ht0 < ar4.gates.length :=
      lt_of_lt_of_le ht0_ar2 (hmRes.2.2.1.trans hberk.2.2.1).length_le
    have ht0_deg4 : ar4.degs.getD ht0 0 ≤ 1 := by
      have hpr : ar1.degs <+: ar4.degs := hfRes.2.1.trans (hmRes.2.1.trans hberk.2.1)
      rw [SLPArena.emit_degs_getD_lt hpr (by rw [SLPArena.degOK_length hc_t0.1]; exact hc_t0.2.2.1),
        hc_t0.2.2.2.1]
    set D4 := D2 + (2 * r ^ 2 + 2) * (D2 + r + 2)
    have hD4_ar4 : ∀ d ∈ ar4.degs, d ≤ D4 := hberk.2.2.2.2.2.2
    have hchar_spec : ∀ c ∈ charHandles, c < ar4.gates.length ∧ ar4.degs.getD c 0 ≤ D4 := fun c hc =>
      ⟨hberk.2.2.2.2.2.1 c hc, hD4_ar4 _ (by
        rw [List.getD_eq_getElem _ _ (by rw [SLPArena.degOK_length hberk.1]; exact hberk.2.2.2.2.2.1 c hc)]
        exact List.getElem_mem _)⟩
    have hhor := SLPArena.emitHorner_bounds hberk.1 charHandles ht0 D4 ht0_ar4 ht0_deg4 hchar_spec
    set ar5 := (ar4.emitHorner charHandles ht0).1
    set hRes := (ar4.emitHorner charHandles ht0).2
    have hto_sz := ar5.toSLPAt_size_le hRes
    have hto_deg := ar5.toSLPAt_deg_le hhor.1 hRes (D4 + 2 * charHandles.length + 1) (fun d hd =>
      (hhor.2.2.2.2.2.2 d hd).trans (max_le (foldr_max_le fun d0 hd0 =>
        (hD4_ar4 d0 hd0).trans (by omega)) le_rfl))
    have har1_sz : ar1.size = 1 + bitLen t₀ := by rw [hc_t0.2.2.2.2.2.2.1]; rfl
    have hsz2 : ar2.size ≤ ar1.size + (F.map SLP.size).sum + 2 * F.length := hfRes.2.2.2.2.1
    have hsz3 : ar3.size ≤ ar2.size + r * r * (2 + F.length * (3 + B_c)) := by
      simpa [ar3, matRes] using hmRes.2.2.2.2.2.2.1
    have hsz4 : ar4.size ≤ ar3.size + 8 * (r + 1) ^ 4 := hberk.2.2.2.2.1
    have hsz5 : ar5.size ≤ ar4.size + 2 * charHandles.length + 2 := hhor.2.2.2.2.1
    rw [hberk.2.2.2.1] at hsz5
    refine ⟨?_, ?_⟩
    · have hmul1 : r * r * (2 + F.length * (3 + B_c)) ≤
          m ^ 2 * (2 + F.length * (5 + F.length * (m + (m + 1) * (m + 2)))) := by
        have hr2 : r * r ≤ m ^ 2 := by rw [sq]; exact Nat.mul_le_mul hr_le hr_le
        have hbc : 2 + F.length * (3 + B_c) = 2 + F.length * (5 + F.length * (m + (m + 1) * (m + 2))) := by
          simp only [B_c]; ring
        rw [hbc]
        exact Nat.mul_le_mul_right _ hr2
      have h8 : 8 * (r + 1) ^ 4 ≤ 8 * (m + 1) ^ 4 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 4)
      calc (ar5.toSLPAt hRes).size ≤ ar5.size + 4 := hto_sz
        _ ≤ ar4.size + 2 * (r + 1) + 6 := Nat.add_le_add_right hsz5 4
        _ ≤ ar3.size + 8 * (r + 1) ^ 4 + 2 * (r + 1) + 6 := Nat.add_le_add_right (Nat.add_le_add_right hsz4 _) _
        _ ≤ ar2.size + r * r * (2 + F.length * (3 + B_c)) + 8 * (r + 1) ^ 4 + 2 * (r + 1) + 6 :=
            Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hsz3 _) _) _
        _ ≤ (1 + bitLen t₀) + (F.map SLP.size).sum + 2 * F.length +
              r * r * (2 + F.length * (3 + B_c)) + 8 * (r + 1) ^ 4 + 2 * (r + 1) + 6 := by
            have h := hsz2; rw [har1_sz] at h; linarith
        _ ≤ bitLen t₀ + (F.map SLP.size).sum + 2 * F.length +
              m ^ 2 * (2 + F.length * (5 + F.length * (m + (m + 1) * (m + 2)))) +
              8 * (m + 1) ^ 4 + 2 * m + 16 := by omega
    · have hD4_le : D4 + 2 * charHandles.length + 3 ≤
          (2 * m ^ 2 + 4) * ((F.map SLP.deg).foldr max 0 + F.length + m + 5) := by
        rw [hberk.2.2.2.1]
        have hr2 : r ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hr_le 2
        have hD2_le : D2 + r + 2 ≤ (F.map SLP.deg).foldr max 0 + F.length + m + 4 := by
          simp only [D2, D1]; omega
        set U := (F.map SLP.deg).foldr max 0 + F.length + m + 4
        have h1 : (2 * r ^ 2 + 2) * (D2 + r + 2) ≤ (2 * m ^ 2 + 2) * U :=
          Nat.mul_le_mul (by omega) hD2_le
        have h2 : D2 + (2 * r ^ 2 + 2) * (D2 + r + 2) + 2 * (r + 1) + 3 ≤
            (2 * m ^ 2 + 2) * U + (U + m + 3) := by
          have hrem : D2 + 2 * (r + 1) + 3 ≤ U + m + 3 := by
            dsimp only [U, D2, D1]; omega
          rw [show D2 + (2 * r ^ 2 + 2) * (D2 + r + 2) + 2 * (r + 1) + 3 =
              (2 * r ^ 2 + 2) * (D2 + r + 2) + (D2 + 2 * (r + 1) + 3) by ring]
          exact Nat.add_le_add h1 hrem
        have hm3 : m + 3 ≤ U := by dsimp only [U]; omega
        calc D2 + (2 * r ^ 2 + 2) * (D2 + r + 2) + 2 * (r + 1) + 3
            ≤ (2 * m ^ 2 + 2) * U + (U + m + 3) := h2
          _ ≤ (2 * m ^ 2 + 2) * U + (U + U) := by omega
          _ = (2 * m ^ 2 + 4) * U := by ring
          _ ≤ (2 * m ^ 2 + 4) * (U + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
          _ = (2 * m ^ 2 + 4) * ((F.map SLP.deg).foldr max 0 + F.length + m + 5) := by ring
      exact hto_deg.trans hD4_le

theorem size_p1ResSLP_le {n : ℕ} (m : ℕ) (t₀ : ℤ) (F : List (SLP n)) :
    (p1ResSLP m t₀ F).size ≤
      bitLen t₀ + (F.map SLP.size).sum + 2 * F.length +
        m ^ 2 * (2 + F.length * (5 + F.length * (m + (m + 1) * (m + 2)))) +
        8 * (m + 1) ^ 4 + 2 * m + 16 :=
  (p1ResSLP_size_deg_le m t₀ F).1

theorem deg_p1ResSLP_le {n : ℕ} (m : ℕ) (t₀ : ℤ) (F : List (SLP n)) :
    (p1ResSLP m t₀ F).deg ≤
      (2 * m ^ 2 + 4) * ((F.map SLP.deg).foldr max 0 + F.length + m + 5) :=
  (p1ResSLP_size_deg_le m t₀ F).2

theorem slpMeasure_p1ResSLP_le {n : ℕ} (m : ℕ) (t₀ : ℤ) (F : List (SLP n)) :
    slpMeasure (p1ResSLP m t₀ F) ≤
      bitLen t₀ + (F.map SLP.size).sum + 2 * F.length +
        m ^ 2 * (2 + F.length * (5 + F.length * (m + (m + 1) * (m + 2)))) +
        8 * (m + 1) ^ 4 + 2 * m + 16 +
        (2 * m ^ 2 + 4) * ((F.map SLP.deg).foldr max 0 + F.length + m + 5) := by
  unfold slpMeasure
  exact Nat.add_le_add (size_p1ResSLP_le m t₀ F) (deg_p1ResSLP_le m t₀ F)

end BerkowitzBounds

/-! ### Vandermonde curve `v(u) + t v(w)` and deterministic hitting bounds -/

section VandermondeCurve

/-- Coefficient `u ^ j + t * w ^ j` along the 3-parameter Vandermonde curve. -/
def vdmCoeff (u w t : ℤ) (j : ℕ) : ℤ := u ^ j + t * w ^ j

/-- Straight-line program evaluating `∑_{j} (u^j + t w^j) * yBase[j]`. -/
def vdmCurveAt {n : ℕ} (yBase : List (SLP n)) (u w t : ℤ) : SLP n :=
  let ar0 := SLPArena.empty n
  let (ar1, refs) := yBase.foldl (fun (st : SLPArena n × List ℕ) P =>
    let (a', h) := st.1.embedSLP P
    (a', st.2 ++ [h])) (ar0, [])
  let ts : List (ℤ × ℕ) := (List.finRange yBase.length).map fun j =>
    (vdmCoeff u w t j.1, refs.getD j.1 0)
  let (ar2, hOut) := ar1.emitLinComb ts
  ar2.toSLPAt hOut

theorem eval_vdmCurveAt {n : ℕ} {R : Type*} [CommRing R] (yBase : List (SLP n)) (u w t : ℤ)
    (x : Fin n → R) :
    (vdmCurveAt yBase u w t).eval x =
      ∑ j : Fin yBase.length, ((u : R) ^ j.1 + (t : R) * (w : R) ^ j.1) * (yBase.get j).eval x := by
  unfold vdmCurveAt
  set ar0 := SLPArena.empty n
  have hfFold : ∀ (l : List (SLP n)) (st : SLPArena n × List ℕ),
      (∀ h ∈ st.2, h < st.1.gates.length) →
      let res := l.foldl (fun (st : SLPArena n × List ℕ) P =>
        let (a', h) := st.1.embedSLP P
        (a', st.2 ++ [h])) st
      res.2.length = st.2.length + l.length ∧
      (∀ h ∈ res.2, h < res.1.gates.length) ∧
      res.2.map (SLPArena.valAt res.1 x) =
        st.2.map (SLPArena.valAt st.1 x) ++ l.map (fun P => P.eval x) := by
    intro l
    induction l with
    | nil => intro st hhs; exact ⟨by simp, hhs, by simp⟩
    | cons P l ihl =>
      intro st hhs
      simp only [List.foldl_cons]
      set s1 := st.1.embedSLP P
      have he1 := SLPArena.embedSLP_val st.1 P x
      have hhs1 : ∀ h ∈ st.2 ++ [s1.2], h < s1.1.gates.length := by
        intro h hh
        rcases List.mem_append.1 hh with hh | hh
        · exact lt_of_lt_of_le (hhs h hh) he1.1.length_le
        · rw [List.mem_singleton.1 hh]; exact he1.2.1
      have hmap1 : (st.2 ++ [s1.2]).map (SLPArena.valAt s1.1 x) =
          st.2.map (SLPArena.valAt st.1 x) ++ [P.eval x] := by
        rw [List.map_append, List.map_singleton]
        congr 1
        · refine List.map_congr_left fun h hh => SLPArena.valAt_append _ _ he1.1 x (hhs h hh)
        · exact congrArg List.singleton he1.2.2
      have ihr := ihl (s1.1, st.2 ++ [s1.2]) hhs1
      refine ⟨by rw [ihr.1]; simp; omega, ihr.2.1, ?_⟩
      rw [ihr.2.2, hmap1, List.append_assoc]; simp
  set fFold := yBase.foldl _ (ar0, ([] : List ℕ))
  have hf := hfFold yBase (ar0, []) (by simp)
  set ar1 := fFold.1
  set refs := fFold.2
  have hrefLen : refs.length = yBase.length := by rw [hf.1]; simp
  set ts : List (ℤ × ℕ) := (List.finRange yBase.length).map fun j =>
    (vdmCoeff u w t j.1, refs.getD j.1 0)
  have hts_lt : ∀ p ∈ ts, p.2 < ar1.gates.length := fun p hp => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hp
    apply hf.2.1
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem (by omega)
  have hlc := SLPArena.emitLinComb_val ar1 ts x hts_lt
  set ar2 := (ar1.emitLinComb ts).1
  set hOut := (ar1.emitLinComb ts).2
  rw [SLPArena.eval_toSLPAt ar2 hlc.2.1 x, hlc.2.2]
  simp only [ts, List.map_map, Function.comp_def]
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hm' : (refs.map (SLPArena.valAt ar1 x))[j.1]'(by simp [hrefLen]) =
      (yBase.map fun P => P.eval x)[j.1]'(by simp) := by
    congr 1
    exact hf.2.2
  rw [List.getElem_map] at hm'
  rw [List.getD_eq_getElem _ 0 (by omega)]
  have hval : SLPArena.valAt ar1 x refs[j.1] = (yBase.get j).eval x := by simpa using hm'
  rw [hval]
  simp [vdmCoeff]

private theorem bitLen_vdmCoeff_le (u w t : ℤ) (j : ℕ) :
    bitLen (vdmCoeff u w t j) ≤ j * (bitLen u + bitLen w) + bitLen t + 3 := by
  have hu := natAbs_le_two_pow_bitLen u
  have hw := natAbs_le_two_pow_bitLen w
  have ht := natAbs_le_two_pow_bitLen t
  have hna : (vdmCoeff u w t j).natAbs ≤ 2 ^ (j * (bitLen u + bitLen w) + bitLen t + 1) := by
    unfold vdmCoeff
    have h1 : (u ^ j).natAbs ≤ 2 ^ (j * bitLen u) := by
      rw [Int.natAbs_pow]
      calc u.natAbs ^ j ≤ (2 ^ bitLen u) ^ j := Nat.pow_le_pow_left hu j
        _ = 2 ^ (j * bitLen u) := by rw [← pow_mul, mul_comm j _]
    have h2 : (t * w ^ j).natAbs ≤ 2 ^ (bitLen t + j * bitLen w) := by
      rw [Int.natAbs_mul, Int.natAbs_pow, pow_add]
      refine Nat.mul_le_mul ht ?_
      calc w.natAbs ^ j ≤ (2 ^ bitLen w) ^ j := Nat.pow_le_pow_left hw j
        _ = 2 ^ (j * bitLen w) := by rw [← pow_mul, mul_comm j _]
    have h3 : 2 ^ (j * bitLen u) ≤ 2 ^ (j * (bitLen u + bitLen w) + bitLen t) :=
      Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have h4 : 2 ^ (bitLen t + j * bitLen w) ≤ 2 ^ (j * (bitLen u + bitLen w) + bitLen t) :=
      Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    calc (u ^ j + t * w ^ j).natAbs
        ≤ (u ^ j).natAbs + (t * w ^ j).natAbs := Int.natAbs_add_le _ _
      _ ≤ 2 ^ (j * (bitLen u + bitLen w) + bitLen t) +
            2 ^ (j * (bitLen u + bitLen w) + bitLen t) := add_le_add (h1.trans h3) (h2.trans h4)
      _ = 2 ^ (j * (bitLen u + bitLen w) + bitLen t + 1) := by rw [pow_succ]; ring
  exact bitLen_le_of_natAbs_le _ hna

theorem vdmCurveAt_size_deg_le {n : ℕ} (yBase : List (SLP n)) (u w t : ℤ) :
    (vdmCurveAt yBase u w t).size ≤
      (yBase.map SLP.size).sum +
        yBase.length * (8 + yBase.length * (bitLen u + bitLen w) + bitLen t) + 6 ∧
    (vdmCurveAt yBase u w t).deg ≤ (yBase.map SLP.deg).foldr max 0 + yBase.length + 4 := by
  unfold vdmCurveAt
  set ar0 := SLPArena.empty n
  have hfFold : ∀ (l : List (SLP n)) (st : SLPArena n × List ℕ) (D0 : ℕ),
      st.1.DegOK → (∀ h ∈ st.2, h < st.1.gates.length) →
      (∀ d ∈ st.1.degs, d ≤ D0) →
      let res := l.foldl (fun (st : SLPArena n × List ℕ) P =>
        let (a', h) := st.1.embedSLP P
        (a', st.2 ++ [h])) st
      res.1.DegOK ∧ (∀ h ∈ res.2, h < res.1.gates.length) ∧
      res.1.size ≤ st.1.size + (l.map SLP.size).sum + 2 * l.length ∧
      res.2.length = st.2.length + l.length ∧
      ∀ d ∈ res.1.degs, d ≤ max D0 ((l.map SLP.deg).foldr max 0 + 1) := by
    intro l
    induction l with
    | nil =>
      intro st D0 hd hlt hD0
      exact ⟨hd, hlt, by simp, by simp, fun d hd' => (hD0 d hd').trans (le_max_left _ _)⟩
    | cons P l ihl =>
      intro st D0 hd hlt hD0
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons, List.foldr_cons]
      have he := st.1.embedSLP_bounds hd P
      have hlt' : ∀ h ∈ st.2 ++ [(st.1.embedSLP P).2], h < (st.1.embedSLP P).1.gates.length := by
        intro h hh
        rcases List.mem_append.1 hh with hh | hh
        · exact lt_of_lt_of_le (hlt h hh) he.2.2.1.length_le
        · rw [List.mem_singleton.1 hh]; exact he.2.2.2.1
      have hD1 : ∀ d ∈ (st.1.embedSLP P).1.degs, d ≤ max D0 (P.deg + 1) := fun d hd' =>
        (he.2.2.2.2.2.2 d hd').trans (max_le (foldr_max_le fun d0 hd0 => (hD0 d0 hd0).trans (le_max_left _ _)) (le_max_right _ _))
      have ihr := ihl ((st.1.embedSLP P).1, st.2 ++ [(st.1.embedSLP P).2]) (max D0 (P.deg + 1)) he.1 hlt' hD1
      have hsz1 := he.2.2.2.2.1
      have hsz2 := ihr.2.2.1
      dsimp only at hsz2
      refine ⟨ihr.1, ihr.2.1, hsz2.trans (by omega), by rw [ihr.2.2.2.1]; simp; omega, fun d hd' => ?_⟩
      refine (ihr.2.2.2.2 d hd').trans ?_
      have : max (P.deg + 1) ((l.map SLP.deg).foldr max 0 + 1) =
          max P.deg ((l.map SLP.deg).foldr max 0) + 1 := by omega
      rw [max_assoc, this]
  set fFold := yBase.foldl _ (ar0, ([] : List ℕ))
  have hf := hfFold yBase (ar0, []) 0 SLPArena.empty_degOK (by simp) (fun d hd => by simp [ar0, SLPArena.empty] at hd)
  set ar1 := fFold.1
  set refs := fFold.2
  have hrefLen : refs.length = yBase.length := by
    have h := hf.2.2.2.1; simpa [refs, fFold] using h
  set D := (yBase.map SLP.deg).foldr max 0 + 1
  have hD1 : ∀ d ∈ ar1.degs, d ≤ D := fun d hd => by
    have h := hf.2.2.2.2 d hd
    exact h.trans (max_le (by omega) le_rfl)
  set ts : List (ℤ × ℕ) := (List.finRange yBase.length).map fun j =>
    (vdmCoeff u w t j.1, refs.getD j.1 0)
  set B_c := yBase.length * (bitLen u + bitLen w) + bitLen t + 3
  have hts1 : ∀ p ∈ ts, p.2 < ar1.gates.length ∧ ar1.degs.getD p.2 0 ≤ D := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hp
    have hlt : refs.getD j.1 0 < ar1.gates.length := by
      apply hf.2.1; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
    refine ⟨hlt, hD1 _ ?_⟩
    rw [List.getD_eq_getElem _ _ (by rw [SLPArena.degOK_length hf.1]; exact hlt)]
    exact List.getElem_mem _
  have hts2 : ∀ p ∈ ts, bitLen p.1 ≤ B_c := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hp
    exact (bitLen_vdmCoeff_le u w t j.1).trans
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ j.2.le) _) 3)
  have hlc := SLPArena.emitLinComb_bounds hf.1 ts D B_c hts1 hts2
  set ar2 := (ar1.emitLinComb ts).1
  set hOut := (ar1.emitLinComb ts).2
  have hts_len : ts.length = yBase.length := by simp [ts]
  have hto_sz := ar2.toSLPAt_size_le hOut
  have hto_deg := ar2.toSLPAt_deg_le hlc.1 hOut (D + ts.length + 1) (fun d hd =>
    (hlc.2.2.2.2.2.2 d hd).trans (max_le (foldr_max_le hD1 |>.trans (by omega)) le_rfl))
  have hsz2 := hlc.2.2.2.2.1
  rw [hts_len] at hsz2
  have hsz1 : ar1.size ≤ ar0.size + (yBase.map SLP.size).sum + 2 * yBase.length := hf.2.2.1
  have har0_sz : ar0.size = 0 := SLPArena.empty_size
  dsimp only at hsz2 hsz1
  refine ⟨?_, ?_⟩
  · calc (vdmCurveAt yBase u w t).size
        = (ar2.toSLPAt hOut).size := rfl
      _ ≤ ar2.size + 4 := hto_sz
      _ ≤ ar1.size + 2 + yBase.length * (3 + B_c) + 4 := by
          have := Nat.add_le_add_right hsz2 4
          omega
      _ ≤ (yBase.map SLP.size).sum + 2 * yBase.length + 2 + yBase.length * (3 + B_c) + 4 := by
          have := hsz1; rw [har0_sz] at this; omega
      _ = (yBase.map SLP.size).sum +
            yBase.length * (8 + yBase.length * (bitLen u + bitLen w) + bitLen t) + 6 := by
          simp only [B_c]; ring
  · rw [hts_len] at hto_deg; simp only [D] at hto_deg
    exact hto_deg.trans (by omega)

theorem slpMeasure_vdmCurveAt_le {n : ℕ} (yBase : List (SLP n)) (u w t : ℤ) :
    slpMeasure (vdmCurveAt yBase u w t) ≤
      (yBase.map SLP.size).sum +
        yBase.length * (8 + yBase.length * (bitLen u + bitLen w) + bitLen t) + 6 +
        ((yBase.map SLP.deg).foldr max 0 + yBase.length + 4) := by
  unfold slpMeasure
  exact Nat.add_le_add (vdmCurveAt_size_deg_le yBase u w t).1 (vdmCurveAt_size_deg_le yBase u w t).2

/-- A nonzero multivariate polynomial `P : MvPolynomial (Fin k) ℂ` with `degreeOf i ≤ D`
is nonzero at some integer point `c ∈ {0 .. D}^k`. -/
theorem poly_ne_zero_of_box :
    ∀ (k D : ℕ) (P : MvPolynomial (Fin k) ℂ),
      P ≠ 0 → (∀ i : Fin k, P.degreeOf i ≤ D) →
      ∃ c : Fin k → ℤ, (∀ i, 0 ≤ c i ∧ c i ≤ D) ∧
        MvPolynomial.eval (fun i => (c i : ℂ)) P ≠ 0
  | 0, _, P, hP, _ => by
    have h0 : P = MvPolynomial.C (P.coeff 0) := by
      ext m
      obtain rfl : m = 0 := Subsingleton.elim m 0
      simp
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    intro hev
    rw [h0, MvPolynomial.eval_C] at hev
    rw [h0, hev, map_zero] at hP
    exact hP rfl
  | k + 1, D, P, hP, hdeg => by
    let e := MvPolynomial.finSuccEquiv ℂ k
    set Q : (MvPolynomial (Fin k) ℂ)[X] := e P
    have hQ0 : Q ≠ 0 := by intro h; apply hP; exact e.injective (by simpa [Q] using h)
    have hQ_deg : Q.natDegree ≤ D := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm
      ext s
      rw [MvPolynomial.finSuccEquiv_coeff_coeff]
      change P.coeff (Finsupp.cons m s) = 0
      by_contra hc
      have hmem : Finsupp.cons m s ∈ P.support := MvPolynomial.mem_support_iff.2 hc
      have hle : (Finsupp.cons m s) 0 ≤ P.degreeOf 0 := MvPolynomial.monomial_le_degreeOf _ hmem
      simp only [Finsupp.cons_zero] at hle
      have := hdeg 0
      omega
    have hlead : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hQ0
    have hlead_deg : ∀ i : Fin k, Q.leadingCoeff.degreeOf i ≤ D := fun i => by
      rw [MvPolynomial.degreeOf_eq_sup]
      refine Finset.sup_le fun s hs => ?_
      have hsc : P.coeff (Finsupp.cons Q.natDegree s) ≠ 0 := by
        have := MvPolynomial.mem_support_iff.1 hs
        rwa [Polynomial.leadingCoeff, MvPolynomial.finSuccEquiv_coeff_coeff] at this
      have hmem : Finsupp.cons Q.natDegree s ∈ P.support := MvPolynomial.mem_support_iff.2 hsc
      have hle := MvPolynomial.monomial_le_degreeOf i.succ hmem
      simp only [Finsupp.cons_succ] at hle
      exact hle.trans (hdeg i.succ)
    obtain ⟨c', hc'B, hc'ne⟩ := poly_ne_zero_of_box k D Q.leadingCoeff hlead hlead_deg
    let evalTail : (MvPolynomial (Fin k) ℂ)[X] →+* ℂ[X] :=
      Polynomial.mapRingHom (MvPolynomial.eval (fun i => (c' i : ℂ)))
    set U : ℂ[X] := evalTail Q
    have hU0 : U ≠ 0 := by
      intro hU
      apply hc'ne
      have hcoeff : U.coeff Q.natDegree = MvPolynomial.eval (fun i => (c' i : ℂ)) Q.leadingCoeff := by
        simp only [U, evalTail, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.leadingCoeff]
      rw [hU, Polynomial.coeff_zero] at hcoeff
      exact hcoeff.symm
    have hU_deg : U.natDegree ≤ D := (Polynomial.natDegree_map_le).trans hQ_deg
    have hex_z : ∃ c₀ : ℤ, (0 ≤ c₀ ∧ c₀ ≤ D) ∧ U.eval (c₀ : ℂ) ≠ 0 := by
      by_contra hall
      push Not at hall
      let S : Finset ℂ := (Finset.range (D + 1)).image (fun z : ℕ => (z : ℂ))
      have hcard : S.card = D + 1 := by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      have hroots : ∀ z ∈ S, Polynomial.IsRoot U z := by
        intro z hz
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hz
        rw [Finset.mem_range] at hn
        exact hall (n : ℤ) ⟨by positivity, by exact_mod_cast (by omega : n ≤ D)⟩
      have hle := Polynomial.card_le_degree_of_subset_roots (p := U) (Z := S)
        (Multiset.subset_iff.2 fun z hz => (Polynomial.mem_roots hU0).2 (hroots z hz))
      rw [hcard] at hle
      omega
    obtain ⟨c₀, hc₀B, hc₀ne⟩ := hex_z
    refine ⟨Fin.cons (α := fun _ => ℤ) c₀ c', Fin.cases hc₀B hc'B, ?_⟩
    intro hev
    apply hc₀ne
    have hev_eq : U.eval (c₀ : ℂ) =
        MvPolynomial.eval (Fin.cons (α := fun _ => ℂ) (c₀ : ℂ) (fun i => (c' i : ℂ))) P := by
      let Φ₁ : MvPolynomial (Fin (k + 1)) ℂ →+* ℂ :=
        (Polynomial.evalRingHom (c₀ : ℂ)).comp
          ((Polynomial.mapRingHom (MvPolynomial.eval fun i => (c' i : ℂ))).comp e.toRingHom)
      let Φ₂ : MvPolynomial (Fin (k + 1)) ℂ →+* ℂ :=
        MvPolynomial.eval (Fin.cons (α := fun _ => ℂ) (c₀ : ℂ) (fun i => (c' i : ℂ)))
      have hhom : Φ₁ = Φ₂ := by
        apply MvPolynomial.ringHom_ext
        · intro a
          change (Polynomial.eval (c₀ : ℂ)) (Polynomial.map (MvPolynomial.eval fun i => (c' i : ℂ))
            (e (MvPolynomial.C a))) = MvPolynomial.eval (Fin.cons (α := fun _ => ℂ) (c₀ : ℂ) (fun i => (c' i : ℂ))) (MvPolynomial.C a)
          have hC' : e (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) :=
            e.commutes a
          rw [hC']
          simp
        · intro i
          cases i using Fin.cases with
          | zero =>
            change (Polynomial.eval (c₀ : ℂ)) (Polynomial.map (MvPolynomial.eval fun i => (c' i : ℂ))
              (e (MvPolynomial.X 0))) =
              MvPolynomial.eval (Fin.cons (α := fun _ => ℂ) (c₀ : ℂ) (fun i => (c' i : ℂ))) (MvPolynomial.X 0)
            rw [show e (MvPolynomial.X 0) = Polynomial.X from MvPolynomial.finSuccEquiv_X_zero]
            simp [MvPolynomial.eval_X]
          | succ i' =>
            change (Polynomial.eval (c₀ : ℂ)) (Polynomial.map (MvPolynomial.eval fun i => (c' i : ℂ))
              (e (MvPolynomial.X i'.succ))) =
              MvPolynomial.eval (Fin.cons (α := fun _ => ℂ) (c₀ : ℂ) (fun i => (c' i : ℂ))) (MvPolynomial.X i'.succ)
            rw [show e (MvPolynomial.X i'.succ) = Polynomial.C (MvPolynomial.X i') from MvPolynomial.finSuccEquiv_X_succ]
            simp [MvPolynomial.eval_X]
      exact congrArg (fun φ : MvPolynomial (Fin (k + 1)) ℂ →+* ℂ => φ P) hhom
    rw [hev_eq]
    have hev' : MvPolynomial.eval (Fin.cons (α := fun _ => ℂ) (c₀ : ℂ) (fun i => (c' i : ℂ))) P = 0 := by
      have harg : (Fin.cons (α := fun _ => ℂ) (c₀ : ℂ) (fun i => (c' i : ℂ))) =
          (fun j => ((Fin.cons (α := fun _ => ℤ) c₀ c' j : ℤ) : ℂ)) := by
        funext j
        cases j using Fin.cases with
        | zero => rfl
        | succ j' => rfl
      rw [harg]
      exact hev
    exact hev'

/-- Simultaneous non-vanishing on `M` nonzero linear forms along the 1D Vandermonde curve `u ↦ (u^j)`. -/
theorem linForm_vdm_ne_zero (M k : ℕ) (α : Fin M → Fin k → ℂ)
    (hα : ∀ i : Fin M, ∃ j : Fin k, α i j ≠ 0) :
    ∃ u : ℕ, u ≤ M * k ∧ ∀ i : Fin M, ∑ j : Fin k, (u : ℂ) ^ j.1 * α i j ≠ 0 := by
  let L : Fin M → ℂ[X] := fun i => ∑ j : Fin k, Polynomial.C (α i j) * Polynomial.X ^ j.1
  have hL0 : ∀ i : Fin M, L i ≠ 0 := fun i => by
    obtain ⟨j, hj⟩ := hα i
    intro h0
    apply hj
    have hc := congrArg (fun p : ℂ[X] => p.coeff j.1) h0
    dsimp only [L] at hc
    have hcoeff : (∑ b : Fin k, Polynomial.C (α i b) * Polynomial.X ^ b.1).coeff j.1 =
        ∑ b : Fin k, (Polynomial.C (α i b) * Polynomial.X ^ b.1).coeff j.1 := by
      rw [← Polynomial.lcoeff_apply, map_sum]; rfl
    rw [hcoeff, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single j] at hc
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl] at hc; exact hc
    · intro b _ hb
      have hne : j.1 ≠ b.1 := fun h => hb (Fin.ext h.symm)
      simp [Polynomial.coeff_C_mul_X_pow, hne]
    · intro hm; exact absurd (Finset.mem_univ j) hm
  let P : ℂ[X] := ∏ i : Fin M, L i
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hL0 i
  have hL_deg : ∀ i : Fin M, (L i).natDegree ≤ k := fun i => by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun j _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hP_deg : P.natDegree ≤ M * k := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ i : Fin M, (L i).natDegree ≤ ∑ _i : Fin M, k := Finset.sum_le_sum fun i _ => hL_deg i
      _ = M * k := by simp
  have hex : ∃ u : ℕ, u ≤ M * k ∧ P.eval (u : ℂ) ≠ 0 := by
    by_contra hall
    push Not at hall
    let S : Finset ℂ := (Finset.range (M * k + 1)).image (fun u : ℕ => (u : ℂ))
    have hcard : S.card = M * k + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hroots : ∀ z ∈ S, Polynomial.IsRoot P z := by
      intro z hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hz
      rw [Finset.mem_range] at hu
      exact hall u (by omega)
    have hle := Polynomial.card_le_degree_of_subset_roots (p := P) (Z := S)
      (Multiset.subset_iff.2 fun z hz => (Polynomial.mem_roots hP0).2 (hroots z hz))
    rw [hcard] at hle
    omega
  obtain ⟨u, hu, huP⟩ := hex
  refine ⟨u, hu, fun i hi => ?_⟩
  apply huP
  simp only [P, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  have hLi : (L i).eval (u : ℂ) = ∑ j : Fin k, (u : ℂ) ^ j.1 * α i j := by
    dsimp only [L]
    have hevalL : (∑ j : Fin k, Polynomial.C (α i j) * Polynomial.X ^ j.1).eval (u : ℂ) =
        ∑ j : Fin k, (Polynomial.C (α i j) * Polynomial.X ^ j.1).eval (u : ℂ) := by
      change Polynomial.aeval (u : ℂ) _ = _
      rw [map_sum]; rfl
    rw [hevalL]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  rw [hLi, hi]

/-- Simultaneous non-vanishing on `M` nonzero affine forms along the 3-parameter Vandermonde curve. -/
theorem vdm_curve_hits_box (M k : ℕ) (a₀ : Fin M → ℂ) (α : Fin M → Fin k → ℂ)
    (h : ∀ i : Fin M, a₀ i ≠ 0 ∨ ∃ j : Fin k, α i j ≠ 0) :
    ∃ u w t : ℕ, u = 0 ∧ w ≤ M * k ∧ t ≤ M ∧
      ∀ i : Fin M, a₀ i + ∑ j : Fin k, ((u : ℂ) ^ j.1 + (t : ℂ) * (w : ℂ) ^ j.1) * α i j ≠ 0 := by
  classical
  let idxSub : Type := {i : Fin M // ∃ j : Fin k, α i j ≠ 0}
  have hcard : Fintype.card idxSub ≤ M := by
    calc Fintype.card idxSub ≤ Fintype.card (Fin M) := Fintype.card_subtype_le _
      _ = M := Fintype.card_fin M
  let e := Fintype.equivFin idxSub
  let α' : Fin (Fintype.card idxSub) → Fin k → ℂ := fun r => α (e.symm r).1
  have hα' : ∀ r, ∃ j : Fin k, α' r j ≠ 0 := fun r => (e.symm r).2
  obtain ⟨w, hw, hwne⟩ := linForm_vdm_ne_zero (Fintype.card idxSub) k α' hα'
  have hw' : w ≤ M * k := hw.trans (Nat.mul_le_mul_right k hcard)
  let F : Fin M → ℂ[X] := fun i =>
    Polynomial.C (a₀ i + ∑ j : Fin k, (0 : ℂ) ^ j.1 * α i j) +
      Polynomial.C (∑ j : Fin k, (w : ℂ) ^ j.1 * α i j) * Polynomial.X
  have hF0 : ∀ i : Fin M, F i ≠ 0 := fun i => by
    by_cases hlin : ∃ j : Fin k, α i j ≠ 0
    · intro h0
      have hc := congrArg (fun p : ℂ[X] => p.coeff 1) h0
      simp only [F, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        one_ne_zero, ↓reduceIte, zero_add, Polynomial.coeff_zero] at hc
      exact hwne (e ⟨i, hlin⟩) (by simpa [α'] using hc)
    · have ha0 : a₀ i ≠ 0 := (h i).resolve_right hlin
      have hα0 : ∀ j, α i j = 0 := by push Not at hlin; exact hlin
      intro h0
      have hc := congrArg (fun p : ℂ[X] => p.coeff 0) h0
      simp only [F, hα0, mul_zero, Finset.sum_const_zero, add_zero, Polynomial.coeff_add,
        Polynomial.coeff_C_zero, Polynomial.coeff_C_mul_X, zero_ne_one, ↓reduceIte,
        Polynomial.coeff_zero] at hc
      exact ha0 hc
  let P : ℂ[X] := ∏ i : Fin M, F i
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hF0 i
  have hP_deg : P.natDegree ≤ M := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ i : Fin M, (F i).natDegree
        ≤ ∑ _i : Fin M, 1 := Finset.sum_le_sum fun i _ => by
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · rw [Polynomial.natDegree_C]; omega
          · simpa only [pow_one] using (Polynomial.natDegree_C_mul_X_pow_le _ 1).trans (by omega)
      _ = M := by simp
  have hex : ∃ t : ℕ, t ≤ M ∧ P.eval (t : ℂ) ≠ 0 := by
    by_contra hall
    push Not at hall
    let S : Finset ℂ := (Finset.range (M + 1)).image (fun t : ℕ => (t : ℂ))
    have hcardS : S.card = M + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hroots : ∀ z ∈ S, Polynomial.IsRoot P z := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
      rw [Finset.mem_range] at ht
      exact hall t (by omega)
    have hle := Polynomial.card_le_degree_of_subset_roots (p := P) (Z := S)
      (Multiset.subset_iff.2 fun z hz => (Polynomial.mem_roots hP0).2 (hroots z hz))
    rw [hcardS] at hle
    omega
  obtain ⟨t, ht, htP⟩ := hex
  refine ⟨0, w, t, rfl, hw', ht, fun i hi => ?_⟩
  apply htP
  simp only [P, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp only [F, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
  convert hi using 1
  simp_rw [Nat.cast_zero, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end VandermondeCurve

/-! ### Resolvent pairwise separation check, Vandermonde scanners, and `p1OuterP` -/

section OuterAndScanners

open GaloisGroups

/-- Check whether the `N` SLPs `E` take pairwise distinct values at the roots approximated by `a`,
via `Core.labResP`. Uncharged local steps: `Option.isSome`. -/
def pairCheckResP (f : ℤ[X]) (a : List (ℚ × ℚ)) (N : ℕ) (E : Fin N → SLP f.natDegree) :
    GProg Bool := do
  let res ← labResP f a N E
  pure res.isSome

theorem pairCheckResP_spec {O : GOracle} (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {ℓ : Labelling f} (hg : GoodInput f a ℓ) (N : ℕ) (E : Fin N → SLP f.natDegree)
    (hstab : ∀ π ∈ GalLab f ℓ,
      Multiset.map (fun j => slpVal ℓ ((E j).relabel ⇑π)) Finset.univ.val =
        Multiset.map (fun j => slpVal ℓ (E j)) Finset.univ.val) :
    (pairCheckResP f a N E).run O = true ↔ Function.Injective (fun j => slpVal ℓ (E j)) := by
  simp only [pairCheckResP, Prog.run_bind, Prog.run_pure']
  have hspec := (labRes_spec hO hg N E hstab).1
  cases hres : (labResP f a N E).run O with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact hspec.1 hres
  | some p =>
    simp only [Option.isSome_some, true_iff]
    by_contra hninj
    have hnone := hspec.2 hninj
    rw [hres] at hnone
    cases hnone

theorem pairCheckResP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (N : ℕ) (E : Fin N → SLP f.natDegree),
      (pairCheckResP f a N E).cost O ≤
        K * (f.natDegree + inSize f a + N + ∑ j, slpMeasure (E j) + 2) ^ K := by
  obtain ⟨K, hK⟩ := labRes_cost hO hA
  refine ⟨K, fun f a N E => ?_⟩
  simp only [pairCheckResP, Prog.cost_bind, Prog.cost_pure', add_zero]
  exact (hK f a N E).2

/-- `GalLab`-stability on `cosets` when `S, A : Subgroup (Perm (Fin f.natDegree))`. -/
theorem slp_cosets_stable {f : ℤ[X]} (ℓ : Labelling f)
    (S A : Subgroup (Perm (Fin f.natDegree))) (hGA : GalLab f ℓ ≤ A)
    (cosets : List (Perm (Fin f.natDegree)))
    (hcos : ∀ a ∈ A, ∀ j : Fin cosets.length,
      ∃ j' : Fin cosets.length, ∃ s ∈ S, a * cosets.get j = cosets.get j' * s)
    (hcos_uniq : ∀ j₁ j₂ : Fin cosets.length, ∀ s ∈ S,
      cosets.get j₁ = cosets.get j₂ * s → j₁ = j₂)
    (theta : SLP f.natDegree)
    (htheta_inv : ∀ s ∈ S, ∀ x : Fin f.natDegree → ℂ, (theta.relabel s).eval x = theta.eval x) :
    ∀ π ∈ GalLab f ℓ,
      Multiset.map (fun j => slpVal ℓ ((theta.relabel (cosets.get j)).relabel ⇑π)) Finset.univ.val =
        Multiset.map (fun j => slpVal ℓ (theta.relabel (cosets.get j))) Finset.univ.val := by
  classical
  intro π hπ
  have hπA : π ∈ A := hGA hπ
  let step : Perm (Fin f.natDegree) → Fin cosets.length → Fin cosets.length := fun a j =>
    if ha : a ∈ A then Classical.choose (hcos a ha j) else j
  have hstep_spec : ∀ a (ha : a ∈ A) j,
      ∃ s ∈ S, a * cosets.get j = cosets.get (step a j) * s := fun a ha j => by
    simp only [step, dif_pos ha]
    exact Classical.choose_spec (hcos a ha j)
  have hinv : Function.LeftInverse (step π⁻¹) (step π) ∧ Function.RightInverse (step π⁻¹) (step π) := by
    constructor <;> intro j
    · obtain ⟨s₁, hs₁, h1⟩ := hstep_spec π hπA j
      obtain ⟨s₂, hs₂, h2⟩ := hstep_spec π⁻¹ (A.inv_mem hπA) (step π j)
      have heq' : cosets.get j = cosets.get (step π⁻¹ (step π j)) * (s₂ * s₁) := by
        calc cosets.get j = π⁻¹ * (π * cosets.get j) := by simp
          _ = (π⁻¹ * cosets.get (step π j)) * s₁ := by rw [h1]; group
          _ = cosets.get (step π⁻¹ (step π j)) * (s₂ * s₁) := by rw [h2]; group
      exact (hcos_uniq j (step π⁻¹ (step π j)) (s₂ * s₁) (S.mul_mem hs₂ hs₁) heq').symm
    · obtain ⟨s₁, hs₁, h1⟩ := hstep_spec π⁻¹ (A.inv_mem hπA) j
      obtain ⟨s₂, hs₂, h2⟩ := hstep_spec π hπA (step π⁻¹ j)
      have heq' : cosets.get j = cosets.get (step π (step π⁻¹ j)) * (s₂ * s₁) := by
        calc cosets.get j = π * (π⁻¹ * cosets.get j) := by simp
          _ = (π * cosets.get (step π⁻¹ j)) * s₁ := by rw [h1]; group
          _ = cosets.get (step π (step π⁻¹ j)) * (s₂ * s₁) := by rw [h2]; group
      exact (hcos_uniq j (step π (step π⁻¹ j)) (s₂ * s₁) (S.mul_mem hs₂ hs₁) heq').symm
  let eπ : Perm (Fin cosets.length) := ⟨step π, step π⁻¹, hinv.1, hinv.2⟩
  have hval : ∀ j : Fin cosets.length,
      slpVal ℓ ((theta.relabel (cosets.get j)).relabel ⇑π) =
        slpVal ℓ (theta.relabel (cosets.get (eπ j))) := fun j => by
    obtain ⟨s, hs, heq⟩ := hstep_spec π hπA j
    have heval : ∀ (P : SLP f.natDegree) (p q : Perm (Fin f.natDegree)),
        (P.relabel p).relabel q = P.relabel (q * p) := fun P p q => by
      simp only [SLP.relabel, List.map_map]
      congr 1
      exact List.map_congr_left fun g _ => by cases g <;> rfl
    simp only [slpVal]
    rw [heval theta (cosets.get j) π, heq,
      show cosets.get (step π j) = cosets.get (eπ j) from rfl,
      ← heval theta s (cosets.get (eπ j))]
    rw [SLP.eval_relabel (theta.relabel s) (cosets.get (eπ j)), htheta_inv s hs,
      ← SLP.eval_relabel theta (cosets.get (eπ j))]
  simp_rw [hval]
  have heqU : Finset.univ.val.map (fun j => eπ j) = Finset.univ.val :=
    congrArg Finset.val (Finset.map_univ_equiv eπ)
  calc Multiset.map (fun j => slpVal ℓ (theta.relabel ⇑(cosets.get (eπ j)))) Finset.univ.val
      = Multiset.map (fun j => slpVal ℓ (theta.relabel ⇑(cosets.get j)))
          (Finset.univ.val.map (fun j => eπ j)) := by rw [Multiset.map_map]; rfl
    _ = Multiset.map (fun j => slpVal ℓ (theta.relabel ⇑(cosets.get j))) Finset.univ.val := by
        rw [heqU]

/-- Grid of `(u, w, t)` triples with `0 ≤ u ≤ Bu`, `0 ≤ w ≤ Bw`, `0 ≤ t ≤ Bt`. -/
def vdmBoxTriples (Bu Bw Bt : ℕ) : List (ℤ × ℤ × ℤ) :=
  (List.range (Bu + 1)).flatMap fun (u : ℕ) =>
    (List.range (Bw + 1)).flatMap fun (w : ℕ) =>
      (List.range (Bt + 1)).map fun (t : ℕ) => ((u : ℤ), (w : ℤ), (t : ℤ))

theorem mem_vdmBoxTriples {Bu Bw Bt : ℕ} {u w t : ℤ} :
    (u, w, t) ∈ vdmBoxTriples Bu Bw Bt ↔
      (0 ≤ u ∧ u ≤ Bu) ∧ (0 ≤ w ∧ w ≤ Bw) ∧ (0 ≤ t ∧ t ≤ Bt) := by
  simp only [vdmBoxTriples, List.mem_flatMap, List.mem_map, Prod.mk.injEq, List.mem_range]
  constructor
  · rintro ⟨un, hun, wn, hwn, tn, htn, hmk⟩
    obtain ⟨rfl, rfl, rfl⟩ := hmk
    exact ⟨⟨Int.natCast_nonneg _, Int.ofNat_le.2 (by omega)⟩,
      ⟨Int.natCast_nonneg _, Int.ofNat_le.2 (by omega)⟩,
      ⟨Int.natCast_nonneg _, Int.ofNat_le.2 (by omega)⟩⟩
  · rintro ⟨⟨hu0, huB⟩, ⟨hw0, hwB⟩, ⟨ht0, htB⟩⟩
    lift u to ℕ using hu0 with un
    lift w to ℕ using hw0 with wn
    lift t to ℕ using ht0 with tn
    exact ⟨un, Nat.lt_succ_of_le (Int.ofNat_le.1 huB),
      wn, Nat.lt_succ_of_le (Int.ofNat_le.1 hwB),
      tn, Nat.lt_succ_of_le (Int.ofNat_le.1 htB), rfl, rfl, rfl⟩

private theorem len_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hk : ∀ a ∈ l, (f a).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, hk a List.mem_cons_self,
      ih (fun x hx => hk x (List.mem_cons_of_mem _ hx)), List.length_cons]
    ring

theorem length_vdmBoxTriples (Bu Bw Bt : ℕ) :
    (vdmBoxTriples Bu Bw Bt).length = (Bu + 1) * (Bw + 1) * (Bt + 1) := by
  have h2 : ∀ (u : ℕ) (_ : u ∈ List.range (Bu + 1)),
      ((List.range (Bw + 1)).flatMap fun (w : ℕ) => (List.range (Bt + 1)).map fun (t : ℕ) =>
        ((u : ℤ), (w : ℤ), (t : ℤ))).length = (Bw + 1) * (Bt + 1) := by
    intro u _
    have hinner : ∀ (w : ℕ) (_ : w ∈ List.range (Bw + 1)),
        ((List.range (Bt + 1)).map fun (t : ℕ) => ((u : ℤ), (w : ℤ), (t : ℤ))).length = Bt + 1 :=
      fun w _ => by rw [List.length_map, List.length_range]
    rw [len_flatMap_const _ _ (Bt + 1) hinner, List.length_range]
  simpa [vdmBoxTriples, List.length_range] using
    (len_flatMap_const (List.range (Bu + 1)) _ ((Bw + 1) * (Bt + 1)) h2).trans (by
      rw [List.length_range]; ring)

private def scanCurveAux (f : ℤ[X]) (a : List (ℚ × ℚ))
    (cosets : List (Perm (Fin f.natDegree))) (build : ℤ → ℤ → ℤ → SLP f.natDegree) :
    List (ℤ × ℤ × ℤ) → GProg (Option (SLP f.natDegree))
  | [] => pure none
  | (u, w, t) :: rest => do
    let y := build u w t
    let ok ← pairCheckResP f a cosets.length (fun i => y.relabel (cosets.get i))
    if ok then pure (some y) else scanCurveAux f a cosets build rest

/-- Scan the 3-parameter Vandermonde box `[0..Bu] × [0..Bw] × [0..Bt]` for a separator over
`cosets`. Uncharged local steps: `build` SLP evaluation and `vdmBoxTriples` iteration. -/
def vdmBoxScanP (f : ℤ[X]) (a : List (ℚ × ℚ)) (cosets : List (Perm (Fin f.natDegree)))
    (build : ℤ → ℤ → ℤ → SLP f.natDegree) (Bu Bw Bt : ℕ) :
    GProg (Option (SLP f.natDegree)) := do
  stepsP ((Bu + 1) * (Bw + 1) * (Bt + 1) + 1)
  scanCurveAux f a cosets build (vdmBoxTriples Bu Bw Bt)

private theorem scanCurveAux_sound {O : GOracle} (hO : Level0Spec O) {f : ℤ[X]}
    {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (cosets : List (Perm (Fin f.natDegree))) (build : ℤ → ℤ → ℤ → SLP f.natDegree)
    (hstab : ∀ tr : ℤ × ℤ × ℤ,
      ∀ π ∈ GalLab f ℓ,
        Multiset.map (fun j => slpVal ℓ (((build tr.1 tr.2.1 tr.2.2).relabel (cosets.get j)).relabel ⇑π))
          Finset.univ.val =
          Multiset.map (fun j => slpVal ℓ ((build tr.1 tr.2.1 tr.2.2).relabel (cosets.get j)))
            Finset.univ.val)
    (triples : List (ℤ × ℤ × ℤ)) (theta : SLP f.natDegree)
    (hrun : (scanCurveAux f a cosets build triples).run O = some theta) :
    ∃ tr ∈ triples, theta = build tr.1 tr.2.1 tr.2.2 ∧
      Function.Injective (fun j => slpVal ℓ (theta.relabel (cosets.get j))) := by
  induction triples with
  | nil => simp [scanCurveAux] at hrun
  | cons tr rest ih =>
    simp only [scanCurveAux, Prog.run_bind] at hrun
    split_ifs at hrun with hok
    · simp only [Prog.run_pure', Option.some.injEq] at hrun
      subst hrun
      refine ⟨tr, List.mem_cons.2 (Or.inl rfl), rfl, ?_⟩
      exact (pairCheckResP_spec hO hg cosets.length _ (hstab tr)).1 hok
    · obtain ⟨tr', hmem, hθ, hinj⟩ := ih hrun
      exact ⟨tr', List.mem_cons_of_mem _ hmem, hθ, hinj⟩

private theorem scanCurveAux_complete {O : GOracle} (hO : Level0Spec O) {f : ℤ[X]}
    {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (cosets : List (Perm (Fin f.natDegree))) (build : ℤ → ℤ → ℤ → SLP f.natDegree)
    (triples : List (ℤ × ℤ × ℤ))
    (hstab : ∀ tr ∈ triples,
      ∀ π ∈ GalLab f ℓ,
        Multiset.map (fun j => slpVal ℓ (((build tr.1 tr.2.1 tr.2.2).relabel (cosets.get j)).relabel ⇑π))
          Finset.univ.val =
          Multiset.map (fun j => slpVal ℓ ((build tr.1 tr.2.1 tr.2.2).relabel (cosets.get j)))
            Finset.univ.val)
    (hex : ∃ tr ∈ triples,
      Function.Injective (fun j => slpVal ℓ ((build tr.1 tr.2.1 tr.2.2).relabel (cosets.get j)))) :
    ∃ theta, (scanCurveAux f a cosets build triples).run O = some theta := by
  induction triples with
  | nil => rcases hex with ⟨tr, hmem, _⟩; simp at hmem
  | cons tr rest ih =>
    simp only [scanCurveAux, Prog.run_bind, Prog.run_pure']
    split_ifs with hok
    · exact ⟨build tr.1 tr.2.1 tr.2.2, rfl⟩
    · have hninj : ¬ Function.Injective (fun j => slpVal ℓ ((build tr.1 tr.2.1 tr.2.2).relabel (cosets.get j))) := by
        intro hinj
        have := (pairCheckResP_spec hO hg cosets.length _
          (hstab tr (List.mem_cons.2 (Or.inl rfl)))).2 hinj
        exact hok this
      rcases hex with ⟨tr₀, hmem₀, hinj₀⟩
      rcases List.mem_cons.1 hmem₀ with rfl | hmem₀
      · exact absurd hinj₀ hninj
      · exact ih (fun tr' htr' => hstab tr' (List.mem_cons_of_mem _ htr')) ⟨tr₀, hmem₀, hinj₀⟩

theorem vdmBoxScanP_sound {O : GOracle} (hO : Level0Spec O) {f : ℤ[X]}
    {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (S A : Subgroup (Perm (Fin f.natDegree))) (hGA : GalLab f ℓ ≤ A)
    (cosets : List (Perm (Fin f.natDegree)))
    (hcos : ∀ a ∈ A, ∀ j : Fin cosets.length,
      ∃ j' : Fin cosets.length, ∃ s ∈ S, a * cosets.get j = cosets.get j' * s)
    (hcos_uniq : ∀ j₁ j₂ : Fin cosets.length, ∀ s ∈ S,
      cosets.get j₁ = cosets.get j₂ * s → j₁ = j₂)
    (build : ℤ → ℤ → ℤ → SLP f.natDegree)
    (hinv : ∀ tr : ℤ × ℤ × ℤ, ∀ s ∈ S, ∀ x : Fin f.natDegree → ℂ,
      ((build tr.1 tr.2.1 tr.2.2).relabel s).eval x = (build tr.1 tr.2.1 tr.2.2).eval x)
    (Bu Bw Bt : ℕ) (theta : SLP f.natDegree)
    (hrun : (vdmBoxScanP f a cosets build Bu Bw Bt).run O = some theta) :
    ∃ (u w t : ℕ), u ≤ Bu ∧ w ≤ Bw ∧ t ≤ Bt ∧ theta = build u w t ∧
      Function.Injective (fun j => slpVal ℓ (theta.relabel (cosets.get j))) := by
  simp only [vdmBoxScanP, Prog.run_bind] at hrun
  have hstab : ∀ tr : ℤ × ℤ × ℤ, ∀ π ∈ GalLab f ℓ,
      Multiset.map (fun j => slpVal ℓ (((build tr.1 tr.2.1 tr.2.2).relabel (cosets.get j)).relabel ⇑π))
        Finset.univ.val =
        Multiset.map (fun j => slpVal ℓ ((build tr.1 tr.2.1 tr.2.2).relabel (cosets.get j)))
          Finset.univ.val :=
    fun tr => slp_cosets_stable ℓ S A hGA cosets hcos hcos_uniq (build tr.1 tr.2.1 tr.2.2) (hinv tr)
  obtain ⟨tr, hmem, rfl, hinj⟩ := scanCurveAux_sound hO hg cosets build hstab _ theta hrun
  obtain ⟨⟨hu0, huB⟩, ⟨hw0, hwB⟩, ⟨ht0, htB⟩⟩ := mem_vdmBoxTriples.1 hmem
  lift tr.1 to ℕ using hu0 with un
  lift tr.2.1 to ℕ using hw0 with wn
  lift tr.2.2 to ℕ using ht0 with tn
  exact ⟨un, wn, tn, by omega, by omega, by omega, rfl, hinj⟩

theorem vdmBoxScanP_complete {O : GOracle} (hO : Level0Spec O) {f : ℤ[X]}
    {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (S A : Subgroup (Perm (Fin f.natDegree))) (hGA : GalLab f ℓ ≤ A)
    (cosets : List (Perm (Fin f.natDegree)))
    (hcos : ∀ a ∈ A, ∀ j : Fin cosets.length,
      ∃ j' : Fin cosets.length, ∃ s ∈ S, a * cosets.get j = cosets.get j' * s)
    (hcos_uniq : ∀ j₁ j₂ : Fin cosets.length, ∀ s ∈ S,
      cosets.get j₁ = cosets.get j₂ * s → j₁ = j₂)
    (build : ℤ → ℤ → ℤ → SLP f.natDegree)
    (hinv : ∀ tr : ℤ × ℤ × ℤ, ∀ s ∈ S, ∀ x : Fin f.natDegree → ℂ,
      ((build tr.1 tr.2.1 tr.2.2).relabel s).eval x = (build tr.1 tr.2.1 tr.2.2).eval x)
    (Bu Bw Bt : ℕ)
    (hex : ∃ u w t : ℕ, u ≤ Bu ∧ w ≤ Bw ∧ t ≤ Bt ∧
      Function.Injective (fun j => slpVal ℓ ((build u w t).relabel (cosets.get j)))) :
    ∃ theta, (vdmBoxScanP f a cosets build Bu Bw Bt).run O = some theta := by
  simp only [vdmBoxScanP, Prog.run_bind]
  have hstab : ∀ tr ∈ vdmBoxTriples Bu Bw Bt, ∀ π ∈ GalLab f ℓ,
      Multiset.map (fun j => slpVal ℓ (((build tr.1 tr.2.1 tr.2.2).relabel (cosets.get j)).relabel ⇑π))
        Finset.univ.val =
        Multiset.map (fun j => slpVal ℓ ((build tr.1 tr.2.1 tr.2.2).relabel (cosets.get j)))
          Finset.univ.val :=
    fun tr _ => slp_cosets_stable ℓ S A hGA cosets hcos hcos_uniq (build tr.1 tr.2.1 tr.2.2) (hinv tr)
  obtain ⟨u, w, t, hu, hw, ht, hinj⟩ := hex
  refine scanCurveAux_complete hO hg cosets build _ hstab ⟨((u : ℤ), (w : ℤ), (t : ℤ)), ?_, hinj⟩
  exact mem_vdmBoxTriples.2 ⟨⟨by positivity, by exact_mod_cast hu⟩,
    ⟨by positivity, by exact_mod_cast hw⟩, ⟨by positivity, by exact_mod_cast ht⟩⟩

theorem vdmBoxScanP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (cosets : List (Perm (Fin f.natDegree)))
      (build : ℤ → ℤ → ℤ → SLP f.natDegree) (Bu Bw Bt M : ℕ),
      (∀ tr ∈ vdmBoxTriples Bu Bw Bt, slpMeasure (build tr.1 tr.2.1 tr.2.2) ≤ M) →
      (vdmBoxScanP f a cosets build Bu Bw Bt).cost O ≤
        K * ((Bu + 1) * (Bw + 1) * (Bt + 1) + f.natDegree + inSize f a + cosets.length + M + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨Kr, hKr⟩ := pairCheckResP_cost hO hA
  let Bfn : ℕ → ℕ := fun Y => (Y + 1) * (K₀ * 3 ^ K₀) + Y * (Kr * (Y + Y * Y + 2) ^ Kr)
  have hB : PolyB Bfn := polyB_add
    (polyB_mul (polyB_add polyB_id (polyB_const 1)) (polyB_const (K₀ * 3 ^ K₀)))
    (polyB_mul polyB_id (polyB_mul (polyB_const Kr)
      (polyB_pow (polyB_add (polyB_add polyB_id (polyB_mul polyB_id polyB_id)) (polyB_const 2)) Kr)))
  obtain ⟨K, hK⟩ := hB
  refine ⟨K, fun f a cosets build Bu Bw Bt M hM => le_trans ?_ (hK _)⟩
  set Y := (Bu + 1) * (Bw + 1) * (Bt + 1) + f.natDegree + inSize f a + cosets.length + M
  have haux : ∀ triples : List (ℤ × ℤ × ℤ),
      (∀ tr ∈ triples, slpMeasure (build tr.1 tr.2.1 tr.2.2) ≤ M) →
      (scanCurveAux f a cosets build triples).cost O ≤
        triples.length * (Kr * (Y + Y * Y + 2) ^ Kr) := by
    intro triples htM
    induction triples with
    | nil => simp [scanCurveAux]
    | cons tr rest ih =>
      simp only [scanCurveAux, Prog.cost_bind, List.length_cons]
      have h1 : (pairCheckResP f a cosets.length (fun i => (build tr.1 tr.2.1 tr.2.2).relabel (cosets.get i))).cost O ≤
          Kr * (Y + Y * Y + 2) ^ Kr := by
        refine (hKr f a cosets.length _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ Kr))
        have hsum : ∑ i : Fin cosets.length,
            slpMeasure ((build tr.1 tr.2.1 tr.2.2).relabel (cosets.get i)) ≤ Y * Y := by
          calc ∑ i : Fin cosets.length, slpMeasure ((build tr.1 tr.2.1 tr.2.2).relabel (cosets.get i))
              = ∑ _i : Fin cosets.length, slpMeasure (build tr.1 tr.2.1 tr.2.2) := by
                  refine Finset.sum_congr rfl fun i _ => slpMeasure_relabel _ _
            _ ≤ ∑ _i : Fin cosets.length, M :=
                Finset.sum_le_sum fun _ _ => htM tr (List.mem_cons.2 (Or.inl rfl))
            _ = cosets.length * M := by simp
            _ ≤ Y * Y := Nat.mul_le_mul (by omega) (by omega)
        omega
      have h2 := ih (fun tr' htr' => htM tr' (List.mem_cons_of_mem _ htr'))
      have hite : (if (pairCheckResP f a cosets.length
            (fun i => (build tr.1 tr.2.1 tr.2.2).relabel (cosets.get i))).run O = true then
            (pure (some (build tr.1 tr.2.1 tr.2.2)) : GProg (Option (SLP f.natDegree)))
          else scanCurveAux f a cosets build rest).cost O ≤
            rest.length * (Kr * (Y + Y * Y + 2) ^ Kr) := by
        split_ifs
        · simp [Nat.zero_le]
        · exact h2
      calc _ ≤ Kr * (Y + Y * Y + 2) ^ Kr + rest.length * (Kr * (Y + Y * Y + 2) ^ Kr) := add_le_add h1 hite
        _ = (rest.length + 1) * (Kr * (Y + Y * Y + 2) ^ Kr) := by ring
  simp only [vdmBoxScanP, Prog.cost_bind]
  have hc1 : (stepsP ((Bu + 1) * (Bw + 1) * (Bt + 1) + 1) : GProg Unit).cost O ≤
      (Y + 1) * (K₀ * 3 ^ K₀) :=
    (cost_stepsP hK₀ _).trans (Nat.mul_le_mul_right _ (by omega))
  have hc2 : (scanCurveAux f a cosets build (vdmBoxTriples Bu Bw Bt)).cost O ≤
      Y * (Kr * (Y + Y * Y + 2) ^ Kr) :=
    (haux _ hM).trans (Nat.mul_le_mul_right _ (by rw [length_vdmBoxTriples]; omega))
  exact add_le_add hc1 hc2

/-- 1-parameter Vandermonde linear-form separator on `yBase` over `cosets`.
Uncharged local steps: `vdmCurveAt` construction and `vdmBoxScanP` scanning. -/
def p1VandermondeSepP (f : ℤ[X]) (a : List (ℚ × ℚ)) (yBase : List (SLP f.natDegree))
    (cosets : List (Perm (Fin f.natDegree))) (B : ℕ) : GProg (Option (SLP f.natDegree)) :=
  vdmBoxScanP f a cosets (vdmCurveAt yBase) B 0 0

theorem p1VandermondeSepP_sound {O : GOracle} (hO : Level0Spec O) {f : ℤ[X]}
    {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (S A : Subgroup (Perm (Fin f.natDegree))) (hGA : GalLab f ℓ ≤ A)
    (cosets : List (Perm (Fin f.natDegree)))
    (hcos : ∀ a ∈ A, ∀ j : Fin cosets.length,
      ∃ j' : Fin cosets.length, ∃ s ∈ S, a * cosets.get j = cosets.get j' * s)
    (hcos_uniq : ∀ j₁ j₂ : Fin cosets.length, ∀ s ∈ S,
      cosets.get j₁ = cosets.get j₂ * s → j₁ = j₂)
    (yBase : List (SLP f.natDegree))
    (hyInv : ∀ P ∈ yBase, ∀ s ∈ S, ∀ x : Fin f.natDegree → ℂ, (P.relabel s).eval x = P.eval x)
    (B : ℕ) (theta : SLP f.natDegree)
    (hrun : (p1VandermondeSepP f a yBase cosets B).run O = some theta) :
    ∃ u : ℕ, u ≤ B ∧ theta = vdmCurveAt yBase u 0 0 ∧
      Function.Injective (fun j => slpVal ℓ (theta.relabel (cosets.get j))) ∧
      ∀ s ∈ S, ∀ x : Fin f.natDegree → ℂ, (theta.relabel s).eval x = theta.eval x := by
  have hinv : ∀ tr : ℤ × ℤ × ℤ, ∀ s ∈ S, ∀ x : Fin f.natDegree → ℂ,
      ((vdmCurveAt yBase tr.1 tr.2.1 tr.2.2).relabel s).eval x =
        (vdmCurveAt yBase tr.1 tr.2.1 tr.2.2).eval x := fun tr s hs x => by
    rw [SLP.eval_relabel, eval_vdmCurveAt, eval_vdmCurveAt]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [← SLP.eval_relabel]
    exact hyInv _ (List.get_mem yBase j) s hs _
  obtain ⟨u, w, t, hu, hw, ht, hθ, hinj⟩ :=
    vdmBoxScanP_sound hO hg S A hGA cosets hcos hcos_uniq (vdmCurveAt yBase) hinv B 0 0 theta hrun
  have hw0 : w = 0 := by omega
  have ht0 : t = 0 := by omega
  subst hw0; subst ht0
  refine ⟨u, hu, hθ, hinj, fun s hs x => ?_⟩
  rw [hθ]
  exact hinv (u, 0, 0) s hs x

theorem p1VandermondeSepP_complete {O : GOracle} (hO : Level0Spec O) {f : ℤ[X]}
    {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (S A : Subgroup (Perm (Fin f.natDegree))) (hGA : GalLab f ℓ ≤ A)
    (cosets : List (Perm (Fin f.natDegree)))
    (hcos : ∀ a ∈ A, ∀ j : Fin cosets.length,
      ∃ j' : Fin cosets.length, ∃ s ∈ S, a * cosets.get j = cosets.get j' * s)
    (hcos_uniq : ∀ j₁ j₂ : Fin cosets.length, ∀ s ∈ S,
      cosets.get j₁ = cosets.get j₂ * s → j₁ = j₂)
    (yBase : List (SLP f.natDegree))
    (hyInv : ∀ P ∈ yBase, ∀ s ∈ S, ∀ x : Fin f.natDegree → ℂ, (P.relabel s).eval x = P.eval x)
    (hsep : ∀ i j : Fin cosets.length, i ≠ j →
      ∃ k : Fin yBase.length,
        slpVal ℓ ((yBase.get k).relabel (cosets.get i)) ≠
          slpVal ℓ ((yBase.get k).relabel (cosets.get j)))
    {B : ℕ} (hB : cosets.length ^ 2 * yBase.length ≤ B) :
    ∃ theta, (p1VandermondeSepP f a yBase cosets B).run O = some theta := by
  classical
  have hinv : ∀ tr : ℤ × ℤ × ℤ, ∀ s ∈ S, ∀ x : Fin f.natDegree → ℂ,
      ((vdmCurveAt yBase tr.1 tr.2.1 tr.2.2).relabel s).eval x =
        (vdmCurveAt yBase tr.1 tr.2.1 tr.2.2).eval x := fun tr s hs x => by
    rw [SLP.eval_relabel, eval_vdmCurveAt, eval_vdmCurveAt]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [← SLP.eval_relabel]
    exact hyInv _ (List.get_mem yBase j) s hs _
  let PairT := {p : Fin cosets.length × Fin cosets.length // p.1 ≠ p.2}
  have hcard : Fintype.card PairT ≤ cosets.length ^ 2 := by
    calc Fintype.card PairT ≤ Fintype.card (Fin cosets.length × Fin cosets.length) :=
          Fintype.card_subtype_le _
      _ = cosets.length ^ 2 := by simp [sq]
  let e := Fintype.equivFin PairT
  let α : Fin (Fintype.card PairT) → Fin yBase.length → ℂ := fun idx k =>
    slpVal ℓ ((yBase.get k).relabel (cosets.get (e.symm idx).1.1)) -
      slpVal ℓ ((yBase.get k).relabel (cosets.get (e.symm idx).1.2))
  have hα : ∀ idx, ∃ k : Fin yBase.length, α idx k ≠ 0 := fun idx => by
    obtain ⟨k, hk⟩ := hsep _ _ (e.symm idx).2
    exact ⟨k, sub_ne_zero.2 hk⟩
  obtain ⟨u, hu, hune⟩ := linForm_vdm_ne_zero (Fintype.card PairT) yBase.length α hα
  have huB : u ≤ B := hu.trans ((Nat.mul_le_mul_right _ hcard).trans hB)
  refine vdmBoxScanP_complete hO hg S A hGA cosets hcos hcos_uniq (vdmCurveAt yBase) hinv B 0 0
    ⟨u, 0, 0, huB, le_rfl, le_rfl, fun i j heq => by
      by_contra hij
      have hdiff : ∑ k : Fin yBase.length, ((u : ℂ) ^ k.1) * α (e ⟨(i, j), hij⟩) k ≠ 0 :=
        hune (e ⟨(i, j), hij⟩)
      apply hdiff
      have hev : ∀ idx : Fin cosets.length,
          slpVal ℓ ((vdmCurveAt yBase (u : ℤ) ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ)).relabel (cosets.get idx)) =
            ∑ k : Fin yBase.length, (u : ℂ) ^ k.1 * slpVal ℓ ((yBase.get k).relabel (cosets.get idx)) := by
        intro idx
        simp only [slpVal, SLP.eval_relabel, eval_vdmCurveAt]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [zero_pow_eq]
      dsimp only at heq
      rw [hev i, hev j] at heq
      have hsub0 : ∑ k : Fin yBase.length, (u : ℂ) ^ k.1 *
          (slpVal ℓ ((yBase.get k).relabel (cosets.get i)) -
            slpVal ℓ ((yBase.get k).relabel (cosets.get j))) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
        exact heq
      simpa [α] using hsub0⟩

theorem p1VandermondeSepP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (yBase : List (SLP f.natDegree))
      (cosets : List (Perm (Fin f.natDegree))) (B : ℕ),
      (p1VandermondeSepP f a yBase cosets B).cost O ≤
        K * (B + f.natDegree + inSize f a + cosets.length +
          (yBase.map SLP.size).sum + (yBase.map SLP.deg).foldr max 0 + yBase.length + 2) ^ K := by
  obtain ⟨Kv, hKv⟩ := vdmBoxScanP_cost hO hA
  let Mfn : ℕ → ℕ := fun Y => Y + Y * (8 + Y * (2 * (Y + 3)) + (Y + 3)) + 6 + (Y + Y + 4)
  have hMfn : PolyB Mfn := polyB_add (polyB_add (polyB_add polyB_id
    (polyB_mul polyB_id (polyB_add (polyB_add (polyB_const 8)
      (polyB_mul polyB_id (polyB_mul (polyB_const 2) (polyB_add polyB_id (polyB_const 3)))))
      (polyB_add polyB_id (polyB_const 3))))) (polyB_const 6))
    (polyB_add (polyB_add polyB_id polyB_id) (polyB_const 4))
  have hB : PolyB fun Y => Kv * (Y + 1 + Y + Mfn Y + 2) ^ Kv :=
    polyB_mul (polyB_const Kv) (polyB_pow (polyB_add (polyB_add (polyB_add
      (polyB_add polyB_id (polyB_const 1)) polyB_id) hMfn) (polyB_const 2)) Kv)
  obtain ⟨K, hK⟩ := hB
  refine ⟨K, fun f a yBase cosets B => le_trans ?_ (hK _)⟩
  set Y := B + f.natDegree + inSize f a + cosets.length +
    (yBase.map SLP.size).sum + (yBase.map SLP.deg).foldr max 0 + yBase.length
  have hm : ∀ tr ∈ vdmBoxTriples B 0 0, slpMeasure (vdmCurveAt yBase tr.1 tr.2.1 tr.2.2) ≤ Mfn Y := by
    intro tr htr
    obtain ⟨⟨hu0, huB⟩, ⟨hw0, hwB⟩, ⟨ht0, htB⟩⟩ := mem_vdmBoxTriples.1 htr
    have hbit : ∀ z : ℤ, 0 ≤ z → z ≤ B → bitLen z ≤ Y + 3 := fun z hz0 hzB => by
      lift z to ℕ using hz0
      have hna : (z : ℤ).natAbs ≤ 2 ^ (Y + 1) := by
        calc z ≤ B := by omega
          _ ≤ Y + 1 := by omega
          _ ≤ 2 ^ (Y + 1) := (Nat.lt_pow_self (by norm_num : 1 < 2)).le
      exact bitLen_le_of_natAbs_le z hna
    have hu_b : bitLen tr.1 ≤ Y + 3 := hbit tr.1 hu0 huB
    have hw_b : bitLen tr.2.1 ≤ Y + 3 :=
      hbit tr.2.1 hw0 (hwB.trans (by simpa using (Int.natCast_nonneg B : (0 : ℤ) ≤ B)))
    have ht_b : bitLen tr.2.2 ≤ Y + 3 :=
      hbit tr.2.2 ht0 (htB.trans (by simpa using (Int.natCast_nonneg B : (0 : ℤ) ≤ B)))
    have hsum_le : (yBase.map SLP.size).sum ≤ Y := by omega
    have hlen_le : yBase.length ≤ Y := by omega
    have hdeg_le : (yBase.map SLP.deg).foldr max 0 ≤ Y := by omega
    refine (slpMeasure_vdmCurveAt_le yBase tr.1 tr.2.1 tr.2.2).trans ?_
    simp only [Mfn]
    refine Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hsum_le
      (Nat.mul_le_mul hlen_le (Nat.add_le_add (Nat.add_le_add_left
        (Nat.mul_le_mul hlen_le (show bitLen tr.1 + bitLen tr.2.1 ≤ 2 * (Y + 3) by omega)) 8) ht_b))) 6) ?_
    exact Nat.add_le_add_right (Nat.add_le_add hdeg_le hlen_le) 4
  refine (hKv f a cosets (vdmCurveAt yBase) B 0 0 (Mfn Y) hm).trans ?_
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ Kv)
  simp only [Nat.zero_add, mul_one]
  omega

/-- Solve the outer quotient `G / S` via `labResP` + `landauLabP` on an `S`-invariant separator
`theta` over a coset transversal `cosets` of `S` in `A`.
Uncharged local steps: `cosets` index lookup (`find?`) and permutation multiplication. -/
def p1OuterP (f : ℤ[X]) (a : List (ℚ × ℚ)) (sGens cosets : List (Perm (Fin f.natDegree)))
    (theta : SLP f.natDegree) : GProg (Option (List (Perm (Fin f.natDegree)))) := do
  if hne : 0 < cosets.length then
    let res ← labResP f a cosets.length (fun i => theta.relabel (cosets.get i))
    match res with
    | none => pure none
    | some (H, b) =>
      if hdeg : H.natDegree = cosets.length then
        let qEls? ← landauLabP H b cosets.length
        match qEls? with
        | none => pure none
        | some qEls =>
          let i0 : Fin cosets.length :=
            ((List.finRange cosets.length).find? fun i => decide (cosets.get i = 1)).getD ⟨0, hne⟩
          let c0inv := (cosets.get i0)⁻¹
          let qReps := qEls.map fun τ =>
            cosets.get ((Equiv.permCongr (finCongr hdeg) τ) i0) * c0inv
          stepsP (sGens.length + cosets.length + 1)
          pure (some (sGens ++ qReps))
      else pure none
  else pure none

theorem p1OuterP_spec {O : GOracle} (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (S A : Subgroup (Perm (Fin f.natDegree)))
    {sGens : List (Perm (Fin f.natDegree))} (hsGens : genGroup sGens = S)
    (hSG : S ≤ GalLab f ℓ) (hGA : GalLab f ℓ ≤ A)
    (hSNorm : ∀ a ∈ A, ∀ s ∈ S, a * s * a⁻¹ ∈ S)
    (cosets : List (Perm (Fin f.natDegree)))
    (hcosA : ∀ j : Fin cosets.length, cosets.get j ∈ A)
    (hc1 : (1 : Perm (Fin f.natDegree)) ∈ cosets)
    (hcos : ∀ a ∈ A, ∀ j : Fin cosets.length,
      ∃ j' : Fin cosets.length, ∃ s ∈ S, a * cosets.get j = cosets.get j' * s)
    (hcos_uniq : ∀ j₁ j₂ : Fin cosets.length, ∀ s ∈ S,
      cosets.get j₁ = cosets.get j₂ * s → j₁ = j₂)
    (theta : SLP f.natDegree)
    (htheta_inv : ∀ s ∈ S, ∀ x : Fin f.natDegree → ℂ, (theta.relabel s).eval x = theta.eval x)
    (htheta_inj : Function.Injective (fun j => slpVal ℓ (theta.relabel (cosets.get j)))) :
    ∃ gens, (p1OuterP f a sGens cosets theta).run O = some gens ∧
      genGroup gens = GalLab f ℓ ∧ gens.length ≤ sGens.length + cosets.length := by
  classical
  have hne : 0 < cosets.length := List.length_pos_of_mem hc1
  have hstab := slp_cosets_stable ℓ S A hGA cosets hcos hcos_uniq theta htheta_inv
  have hlab := labRes_spec hO hg cosets.length (fun i => theta.relabel (cosets.get i)) hstab
  have hne_none : (labResP f a cosets.length (fun i => theta.relabel (cosets.get i))).run O ≠ none := by
    intro h0; exact (hlab.1.1 h0) htheta_inj
  obtain ⟨⟨H, b⟩, hres⟩ := Option.ne_none_iff_exists'.1 hne_none
  obtain ⟨hH_prod, hb_app⟩ := hlab.2 H b hres
  have hdeg : H.natDegree = cosets.length := natDegree_of_prod hH_prod
  have hH_monic : H.Monic := monic_of_prod hH_prod
  have hH_sep : (fQ H).Separable := separable_of_prod htheta_inj hH_prod
  let ℓ_H : Labelling H := labelOfProd htheta_inj hH_prod
  have hH_lab : LabelledBy (fQ H) b ℓ_H := labelledBy_of_approx htheta_inj hH_prod hb_app
  have hsH : SepInput H b ℓ_H := ⟨hH_monic, hH_sep, hH_lab⟩
  -- Build Galois transport between `GalLab f ℓ` and `GalLab H ℓ_H` over `SF = (fQ f).SplittingField`
  let SF := (fQ f).SplittingField
  letI : Fact (((fQ f).map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  letI : Fact (((fQ H).map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  letI : Fact (((fQ f).map (algebraMap ℚ SF)).Splits) := ⟨Polynomial.SplittingField.splits (fQ f)⟩
  haveI : IsGalois ℚ SF := IsGalois.of_separable_splitting_field
    (irreducible_map_rat hg.1.isPrimitive hg.2.1).separable
  let jEmb : SF →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ SF ℂ
  have hjEmb_inj : Function.Injective jEmb := jEmb.toRingHom.injective
  let yEquiv : Fin f.natDegree ≃ (fQ f).rootSet SF :=
    ℓ.trans (Gal.rootsEquivRootsAux (fQ f) ℂ).symm
  let y : Fin f.natDegree → SF := fun i => (yEquiv i : SF)
  have hjy : ∀ i, jEmb (y i) = (ℓ i : ℂ) := fun i => by
    have h := rootsEquivRootsAux_val (E := ℂ) (fQ f) (yEquiv i)
    simp only [yEquiv, Equiv.trans_apply, Equiv.apply_symm_apply] at h
    exact h.symm
  let act_f : (fQ f).Gal →* Perm (Fin f.natDegree) :=
    { toFun := fun σ => yEquiv.trans ((MulAction.toPerm σ).trans yEquiv.symm)
      map_one' := Equiv.ext fun i => by simp
      map_mul' := fun σ τ => Equiv.ext fun i => by simp [mul_smul] }
  have hact_f_val : ∀ (σ : (fQ f).Gal) i, σ (y i) = y (act_f σ i) := fun σ i => by
    simp only [act_f, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.trans_apply, y,
      Equiv.apply_symm_apply, MulAction.toPerm_apply]
    rfl
  have hact_f_mem : ∀ σ : (fQ f).Gal, act_f σ ∈ GalLab f ℓ := fun σ => by
    rw [GalLab, mem_galPermGroup_iff]
    refine ⟨σ, fun i => Subtype.ext ?_⟩
    rw [Gal.smul_def]
    change jEmb (σ (y i)) = (ℓ (act_f σ i) : ℂ)
    rw [hact_f_val σ i, hjy]
  have hact_f_surj : ∀ π ∈ GalLab f ℓ, ∃ σ : (fQ f).Gal, act_f σ = π := fun π hπ => by
    rw [GalLab, mem_galPermGroup_iff] at hπ
    obtain ⟨σ, hσ⟩ := hπ
    refine ⟨σ, Equiv.ext fun i => ℓ.injective (Subtype.ext ?_)⟩
    have h := congrArg Subtype.val (hσ i)
    rw [Gal.smul_def] at h
    change jEmb (σ (y i)) = (ℓ (π i) : ℂ) at h
    rw [← hjy (act_f σ i), ← hact_f_val σ i]
    exact h
  let stepA : Perm (Fin f.natDegree) → Fin cosets.length → Fin cosets.length := fun a idx =>
    if ha : a ∈ A then Classical.choose (hcos a ha idx) else idx
  have hstep_spec : ∀ a (ha : a ∈ A) idx,
      ∃ s ∈ S, a * cosets.get idx = cosets.get (stepA a idx) * s := fun a ha idx => by
    simp only [stepA, dif_pos ha]; exact Classical.choose_spec (hcos a ha idx)
  have hstep_mul : ∀ a b, a ∈ A → b ∈ A → ∀ idx, stepA (a * b) idx = stepA a (stepA b idx) := by
    intro a b ha hb idx
    obtain ⟨s₁, hs₁, h1⟩ := hstep_spec b hb idx
    obtain ⟨s₂, hs₂, h2⟩ := hstep_spec a ha (stepA b idx)
    obtain ⟨s₃, hs₃, h3⟩ := hstep_spec (a * b) (A.mul_mem ha hb) idx
    have heq : cosets.get (stepA (a * b) idx) = cosets.get (stepA a (stepA b idx)) * ((s₂ * s₁) * s₃⁻¹) := by
      calc cosets.get (stepA (a * b) idx)
          = (a * b * cosets.get idx) * s₃⁻¹ := by rw [h3]; group
        _ = (a * (b * cosets.get idx)) * s₃⁻¹ := by group
        _ = (a * (cosets.get (stepA b idx) * s₁)) * s₃⁻¹ := by rw [h1]
        _ = ((a * cosets.get (stepA b idx)) * s₁) * s₃⁻¹ := by group
        _ = ((cosets.get (stepA a (stepA b idx)) * s₂) * s₁) * s₃⁻¹ := by rw [h2]
        _ = cosets.get (stepA a (stepA b idx)) * ((s₂ * s₁) * s₃⁻¹) := by group
    exact hcos_uniq _ _ _ (S.mul_mem (S.mul_mem hs₂ hs₁) (S.inv_mem hs₃)) heq
  have hstep_one : ∀ idx, stepA 1 idx = idx := fun idx => by
    obtain ⟨s, hs, h1⟩ := hstep_spec 1 A.one_mem idx
    have h1' : cosets.get idx = cosets.get (stepA 1 idx) * s := by simpa using h1
    exact (hcos_uniq idx (stepA 1 idx) s hs h1').symm
  let cosetPerm : A →* Perm (Fin cosets.length) :=
    { toFun := fun a =>
        ⟨stepA a.1, stepA a.1⁻¹,
          fun idx => by rw [← hstep_mul a.1⁻¹ a.1 (A.inv_mem a.2) a.2, inv_mul_cancel, hstep_one],
          fun idx => by rw [← hstep_mul a.1 a.1⁻¹ a.2 (A.inv_mem a.2), mul_inv_cancel, hstep_one]⟩
      map_one' := Equiv.ext fun idx => hstep_one idx
      map_mul' := fun a b => Equiv.ext fun idx => hstep_mul a.1 b.1 a.2 b.2 idx }
  let toA : (fQ f).Gal →* A :=
    { toFun := fun σ => ⟨act_f σ, hGA (hact_f_mem σ)⟩
      map_one' := Subtype.ext act_f.map_one
      map_mul' := fun σ τ => Subtype.ext (act_f.map_mul σ τ) }
  let act_H : (fQ f).Gal →* Perm (Fin cosets.length) := cosetPerm.comp toA
  let v : Fin cosets.length → SF := fun idx => (theta.relabel (cosets.get idx)).eval y
  have hv_j : ∀ idx, jEmb (v idx) = slpVal ℓ (theta.relabel (cosets.get idx)) := fun idx => by
    simp only [v, slpVal]
    rw [show jEmb ((theta.relabel (cosets.get idx)).eval y) =
      jEmb.toRingHom ((theta.relabel (cosets.get idx)).eval y) from rfl, SLP.eval_map]
    exact congrArg (fun z => (theta.relabel (cosets.get idx)).eval z) (funext hjy)
  have hv_inj : Function.Injective v := fun a b h =>
    htheta_inj (by dsimp only; rw [← hv_j a, ← hv_j b, h])
  have hrelabel_comp : ∀ (P : SLP f.natDegree) (p q : Perm (Fin f.natDegree)),
      (P.relabel q).relabel p = P.relabel (p * q) := fun P p q => by
    cases P
    simp only [SLP.relabel, List.map_map]
    congr 1
    exact List.map_congr_left fun gate _ => by cases gate <;> rfl
  have hveq : ∀ (σ : (fQ f).Gal) (idx : Fin cosets.length), v (act_H σ idx) = σ (v idx) := by
    intro σ idx
    apply hjEmb_inj
    obtain ⟨s, hs, heq⟩ := hstep_spec (act_f σ) (hGA (hact_f_mem σ)) idx
    have hr1 : jEmb (σ (v idx)) = jEmb ((theta.relabel (cosets.get idx)).eval (fun i => σ (y i))) := by
      rw [show v idx = (theta.relabel (cosets.get idx)).eval y from rfl,
        show σ ((theta.relabel (cosets.get idx)).eval y) =
          σ.toRingHom ((theta.relabel (cosets.get idx)).eval y) from rfl, SLP.eval_map]; rfl
    rw [hr1]
    have h2 : (theta.relabel (cosets.get idx)).eval (fun i => σ (y i)) =
        (theta.relabel (act_f σ * cosets.get idx)).eval y := by
      simp_rw [hact_f_val σ]
      change (theta.relabel (cosets.get idx)).eval (y ∘ act_f σ) = _
      rw [← SLP.eval_relabel (theta.relabel (cosets.get idx)) (act_f σ) y, hrelabel_comp]
    rw [h2, heq]
    have hact_eq : act_H σ idx = stepA (act_f σ) idx := rfl
    have h3 : (theta.relabel (cosets.get (stepA (act_f σ) idx) * s)).eval y =
        ((theta.relabel s).relabel (cosets.get (act_H σ idx))).eval y := by
      rw [hact_eq, hrelabel_comp]
    rw [h3]
    have h4 : jEmb (((theta.relabel s).relabel (cosets.get (act_H σ idx))).eval y) =
        ((theta.relabel s).relabel (cosets.get (act_H σ idx))).eval (fun i => (ℓ i : ℂ)) := by
      rw [show jEmb (((theta.relabel s).relabel (cosets.get (act_H σ idx))).eval y) =
        jEmb.toRingHom (((theta.relabel s).relabel (cosets.get (act_H σ idx))).eval y) from rfl,
        SLP.eval_map]
      exact congrArg (fun z => ((theta.relabel s).relabel (cosets.get (act_H σ idx))).eval z)
        (funext hjy)
    rw [h4, SLP.eval_relabel, htheta_inv s hs, ← SLP.eval_relabel]
    exact hv_j (act_H σ idx)
  have hH_SF : (fQ H).map (algebraMap ℚ SF) = ∏ idx : Fin cosets.length, (X - C (v idx)) := by
    apply Polynomial.map_injective jEmb.toRingHom hjEmb_inj
    rw [Polynomial.map_map, show jEmb.toRingHom.comp (algebraMap ℚ SF) = algebraMap ℚ ℂ from by
      ext x; simp [jEmb], map_fQ_of_prod hH_prod, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun idx _ => ?_
    simp [hv_j idx]
  have hmem_H : ∀ τ : Perm (Fin H.natDegree),
      τ ∈ GalLab H ℓ_H ↔ ∃ σ : (fQ f).Gal, ∀ idx : Fin H.natDegree,
        act_H σ (finCongr hdeg idx) = finCongr hdeg (τ idx) := fun τ => by
    rw [GalLab]
    exact mem_galPermGroup_resolvent_of_tower act_H v hv_inj hveq (fQ H) hH_SF
      (finCongr hdeg) ℓ_H (fun idx => by rw [labelOfProd_apply, ← hv_j]; rfl) τ
  let i0 : Fin cosets.length :=
    ((List.finRange cosets.length).find? fun i => decide (cosets.get i = 1)).getD ⟨0, hne⟩
  have hi0_eq : cosets.get i0 = 1 := by
    have hex1 : ∃ i : Fin cosets.length, cosets.get i = 1 := by
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.1 hc1
      exact ⟨⟨k, hk⟩, hget⟩
    obtain ⟨i_hit, hi_hit⟩ := hex1
    cases hf : (List.finRange cosets.length).find? (fun i => decide (cosets.get i = 1)) with
    | none =>
      exfalso
      have hff := List.find?_eq_none.1 hf i_hit (List.mem_finRange i_hit)
      simp only [decide_eq_true_eq] at hff
      exact hff hi_hit
    | some j0 =>
      have hj0 := List.find?_some hf
      simp only [decide_eq_true_eq] at hj0
      dsimp only [i0]
      rw [hf]
      exact hj0
  -- Show `τ ↦ finCongr hdeg (τ (finCongr hdeg.symm i0))` is injective on `GalLab H ℓ_H`, hence `|GalLab H ℓ_H| ≤ cosets.length`
  have hinj_eval : Function.Injective (fun τ : GalLab H ℓ_H =>
      finCongr hdeg (τ.1 ((finCongr hdeg).symm i0))) := by
    intro ⟨τ₁, hτ₁⟩ ⟨τ₂, hτ₂⟩ heq
    obtain ⟨σ₁, hσ₁⟩ := (hmem_H τ₁).1 hτ₁
    obtain ⟨σ₂, hσ₂⟩ := (hmem_H τ₂).1 hτ₂
    have hj_eq : act_H σ₁ i0 = act_H σ₂ i0 := by
      have ha := hσ₁ ((finCongr hdeg).symm i0)
      have hb := hσ₂ ((finCongr hdeg).symm i0)
      simp only [Equiv.apply_symm_apply] at ha hb
      dsimp only at heq
      rw [ha, hb, heq]
    obtain ⟨s₁, hs₁, h1⟩ := hstep_spec (act_f σ₁) (hGA (hact_f_mem σ₁)) i0
    obtain ⟨s₂, hs₂, h2⟩ := hstep_spec (act_f σ₂) (hGA (hact_f_mem σ₂)) i0
    have hact_eq : act_f σ₂ = act_f σ₁ * (s₁⁻¹ * s₂) := by
      have ha1 : act_f σ₁ = cosets.get (act_H σ₁ i0) * s₁ := by
        have := h1; rwa [hi0_eq, mul_one] at this
      have ha2 : act_f σ₂ = cosets.get (act_H σ₂ i0) * s₂ := by
        have := h2; rwa [hi0_eq, mul_one] at this
      rw [ha1, ha2, hj_eq]; group
    have hper_eq : act_H σ₁ = act_H σ₂ := by
      refine Equiv.ext fun idx => ?_
      obtain ⟨t₁, ht₁, ht1⟩ := hstep_spec (act_f σ₁) (hGA (hact_f_mem σ₁)) idx
      obtain ⟨t₂, ht₂, ht2⟩ := hstep_spec (act_f σ₂) (hGA (hact_f_mem σ₂)) idx
      have hs_conj : (cosets.get idx)⁻¹ * (s₁⁻¹ * s₂) * cosets.get idx ∈ S := by
        simpa [inv_inv] using hSNorm (cosets.get idx)⁻¹ (A.inv_mem (hcosA idx))
          (s₁⁻¹ * s₂) (S.mul_mem (S.inv_mem hs₁) hs₂)
      have ht1' : act_f σ₁ * cosets.get idx = cosets.get (act_H σ₁ idx) * t₁ := ht1
      have ht2' : act_f σ₂ * cosets.get idx = cosets.get (act_H σ₂ idx) * t₂ := ht2
      have heq_cos : cosets.get (act_H σ₂ idx) =
          cosets.get (act_H σ₁ idx) * (t₁ * ((cosets.get idx)⁻¹ * (s₁⁻¹ * s₂) * cosets.get idx) * t₂⁻¹) := by
        calc cosets.get (act_H σ₂ idx)
            = act_f σ₂ * cosets.get idx * t₂⁻¹ := by rw [ht2']; group
          _ = (act_f σ₁ * (s₁⁻¹ * s₂)) * cosets.get idx * t₂⁻¹ := by rw [hact_eq]
          _ = (act_f σ₁ * cosets.get idx) * ((cosets.get idx)⁻¹ * (s₁⁻¹ * s₂) * cosets.get idx) * t₂⁻¹ := by
                group
          _ = (cosets.get (act_H σ₁ idx) * t₁) *
                ((cosets.get idx)⁻¹ * (s₁⁻¹ * s₂) * cosets.get idx) * t₂⁻¹ := by rw [ht1']
          _ = cosets.get (act_H σ₁ idx) *
                (t₁ * ((cosets.get idx)⁻¹ * (s₁⁻¹ * s₂) * cosets.get idx) * t₂⁻¹) := by group
      exact (hcos_uniq _ _ _ (S.mul_mem (S.mul_mem ht₁ hs_conj) (S.inv_mem ht₂)) heq_cos).symm
    apply Subtype.ext
    refine Equiv.ext fun idx => ?_
    apply (finCongr hdeg).injective
    have ha := hσ₁ idx
    have hb := hσ₂ idx
    rw [← ha, ← hb, hper_eq]
  have hcard_H : Nat.card (GalLab H ℓ_H) ≤ cosets.length := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_le_of_injective _ hinj_eval).trans (by simp)
  obtain ⟨qEls, hqEls_run, hqEls_nd, hqEls_mem⟩ := (landauLab_spec hO hsH hne).1 hcard_H
  have hqEls_len : qEls.length ≤ cosets.length := landauLab_length hqEls_run
  have hqEls_gen : genGroup qEls = GalLab H ℓ_H :=
    (genGroup_eq_and_card_of_elements hqEls_nd hqEls_mem).1
  let c0inv := (cosets.get i0)⁻¹
  have hc0inv : c0inv = 1 := by change (cosets.get i0)⁻¹ = 1; rw [hi0_eq, inv_one]
  let qReps := qEls.map fun τ =>
    cosets.get ((Equiv.permCongr (finCongr hdeg) τ) i0) * c0inv
  let φ : A →* Perm (Fin H.natDegree) :=
    (Equiv.permCongrHom (finCongr hdeg).symm).toMonoidHom.comp cosetPerm
  have hker_S : ∀ s (hs : s ∈ S), cosetPerm ⟨s, hGA (hSG hs)⟩ = 1 := fun s hs => by
    refine Equiv.ext fun idx => ?_
    obtain ⟨t, ht, hst⟩ := hstep_spec s (hGA (hSG hs)) idx
    have hs_conj : (cosets.get idx)⁻¹ * s * cosets.get idx ∈ S := by
      simpa [inv_inv] using hSNorm (cosets.get idx)⁻¹ (A.inv_mem (hcosA idx)) s hs
    have heq : cosets.get (stepA s idx) =
        cosets.get idx * (((cosets.get idx)⁻¹ * s * cosets.get idx) * t⁻¹) := by
      have hst' : cosets.get (stepA s idx) = s * cosets.get idx * t⁻¹ := by
        rw [hst]; group
      rw [hst']; group
    exact hcos_uniq _ _ _ (S.mul_mem hs_conj (S.inv_mem ht)) heq
  have hφ_S : ∀ s (hs : s ∈ S), φ ⟨s, hGA (hSG hs)⟩ = 1 := fun s hs => by
    change Equiv.permCongrHom (finCongr hdeg).symm (cosetPerm ⟨s, hGA (hSG hs)⟩) = 1
    rw [hker_S s hs, map_one]
  have hφ_act : ∀ σ : (fQ f).Gal,
      φ ⟨act_f σ, hGA (hact_f_mem σ)⟩ = (Equiv.permCongr (finCongr hdeg).symm) (act_H σ) :=
    fun σ => rfl
  have hrep_prop : ∀ τ ∈ qEls,
      cosets.get ((Equiv.permCongr (finCongr hdeg) τ) i0) * c0inv ∈ GalLab f ℓ ∧
      ∀ hmem : cosets.get ((Equiv.permCongr (finCongr hdeg) τ) i0) * c0inv ∈ GalLab f ℓ,
        φ ⟨cosets.get ((Equiv.permCongr (finCongr hdeg) τ) i0) * c0inv, hGA hmem⟩ = τ := by
    intro τ hτ
    have hτ_H : τ ∈ GalLab H ℓ_H := (hqEls_mem τ).1 hτ
    obtain ⟨σ, hσ⟩ := (hmem_H τ).1 hτ_H
    have hτ_i0 : (Equiv.permCongr (finCongr hdeg) τ) i0 = act_H σ i0 := by
      have ha := hσ ((finCongr hdeg).symm i0)
      simpa [Equiv.permCongr_apply] using ha.symm
    obtain ⟨s, hs, hstep⟩ := hstep_spec (act_f σ) (hGA (hact_f_mem σ)) i0
    have hstep' : act_f σ = cosets.get (act_H σ i0) * s := by
      have h1 : cosets.get i0 = 1 := hi0_eq
      change act_f σ * cosets.get i0 = cosets.get (act_H σ i0) * s at hstep
      rwa [h1, mul_one] at hstep
    have hreq : cosets.get ((Equiv.permCongr (finCongr hdeg) τ) i0) * c0inv = act_f σ * s⁻¹ := by
      rw [hc0inv, mul_one, hτ_i0, hstep']; group
    have hmem : cosets.get ((Equiv.permCongr (finCongr hdeg) τ) i0) * c0inv ∈ GalLab f ℓ := by
      rw [hreq]; exact (GalLab f ℓ).mul_mem (hact_f_mem σ) ((GalLab f ℓ).inv_mem (hSG hs))
    refine ⟨hmem, fun hmem' => ?_⟩
    have heq_sub : (⟨cosets.get ((Equiv.permCongr (finCongr hdeg) τ) i0) * c0inv, hGA hmem'⟩ : A) =
        ⟨act_f σ, hGA (hact_f_mem σ)⟩ * (⟨s, hGA (hSG hs)⟩)⁻¹ :=
      Subtype.ext hreq
    rw [heq_sub, map_mul, map_inv, hφ_S s hs, inv_one, mul_one, hφ_act]
    refine Equiv.ext fun idx => ?_
    simp only [Equiv.permCongr_apply, Equiv.symm_symm]
    rw [Equiv.symm_apply_eq]
    exact hσ idx
  have hgen_le : genGroup (sGens ++ qReps) ≤ GalLab f ℓ := by
    refine (Subgroup.closure_le (GalLab f ℓ)).2 fun g hg => ?_
    rcases List.mem_append.1 hg with hg | hg
    · exact hSG (hsGens ▸ Subgroup.subset_closure hg)
    · obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hg
      exact (hrep_prop τ hτ).1
  have hgen_eq : genGroup (sGens ++ qReps) = GalLab f ℓ := by
    refine le_antisymm hgen_le fun π hπ => ?_
    obtain ⟨σ, rfl⟩ := hact_f_surj π hπ
    let τ_σ : Perm (Fin H.natDegree) := φ ⟨act_f σ, hGA (hact_f_mem σ)⟩
    have hτ_H : τ_σ ∈ GalLab H ℓ_H := (hmem_H τ_σ).2 ⟨σ, fun idx => by
      simp [τ_σ, hφ_act, Equiv.permCongr_apply]⟩
    have hτ_gen : τ_σ ∈ genGroup qEls := hqEls_gen ▸ hτ_H
    have hlift_gen : ∀ x ∈ genGroup qEls,
        ∃ g ∈ genGroup qReps, ∃ hg : g ∈ GalLab f ℓ, φ ⟨g, hGA hg⟩ = x := by
      intro x hx
      unfold genGroup at hx
      induction hx using Subgroup.closure_induction with
      | mem τ hτ =>
        have hr := hrep_prop τ hτ
        exact ⟨cosets.get ((Equiv.permCongr (finCongr hdeg) τ) i0) * c0inv,
          Subgroup.subset_closure (List.mem_map.2 ⟨τ, hτ, rfl⟩), hr.1, hr.2 hr.1⟩
      | one =>
        exact ⟨1, (genGroup qReps).one_mem, (GalLab f ℓ).one_mem, map_one φ⟩
      | mul _ _ _ _ ih₁ ih₂ =>
        obtain ⟨g₁, hg₁, hg₁G, hφ₁⟩ := ih₁
        obtain ⟨g₂, hg₂, hg₂G, hφ₂⟩ := ih₂
        exact ⟨g₁ * g₂, (genGroup qReps).mul_mem hg₁ hg₂, (GalLab f ℓ).mul_mem hg₁G hg₂G, by
          rw [show (⟨g₁ * g₂, hGA ((GalLab f ℓ).mul_mem hg₁G hg₂G)⟩ : A) =
            ⟨g₁, hGA hg₁G⟩ * ⟨g₂, hGA hg₂G⟩ from rfl, map_mul, hφ₁, hφ₂]⟩
      | inv _ _ ih =>
        obtain ⟨g, hg, hgG, hφg⟩ := ih
        exact ⟨g⁻¹, (genGroup qReps).inv_mem hg, (GalLab f ℓ).inv_mem hgG, by
          rw [show (⟨g⁻¹, hGA ((GalLab f ℓ).inv_mem hgG)⟩ : A) =
            (⟨g, hGA hgG⟩)⁻¹ from rfl, map_inv, hφg]⟩
    obtain ⟨g, hg_reps, hgG, hφg⟩ := hlift_gen τ_σ hτ_gen
    have hker_gp : cosetPerm ⟨g⁻¹ * act_f σ, hGA ((GalLab f ℓ).mul_mem ((GalLab f ℓ).inv_mem hgG)
        (hact_f_mem σ))⟩ = 1 := by
      have hφ0 : φ ⟨g⁻¹ * act_f σ, hGA ((GalLab f ℓ).mul_mem ((GalLab f ℓ).inv_mem hgG)
          (hact_f_mem σ))⟩ = 1 := by
        rw [show (⟨g⁻¹ * act_f σ, _⟩ : A) = (⟨g, hGA hgG⟩)⁻¹ * ⟨act_f σ, hGA (hact_f_mem σ)⟩ from rfl,
          map_mul, map_inv, hφg]
        exact inv_mul_cancel τ_σ
      refine Equiv.ext fun idx => ?_
      have h := congrArg (fun p : Perm (Fin H.natDegree) => p ((finCongr hdeg).symm idx)) hφ0
      simpa [φ] using h
    have hstep_i0 : stepA (g⁻¹ * act_f σ) i0 = i0 := by
      have := congrArg (fun p : Perm (Fin cosets.length) => p i0) hker_gp
      simpa [cosetPerm] using this
    obtain ⟨s, hs, hst⟩ := hstep_spec (g⁻¹ * act_f σ)
      (hGA ((GalLab f ℓ).mul_mem ((GalLab f ℓ).inv_mem hgG) (hact_f_mem σ))) i0
    have hga_eq : g⁻¹ * act_f σ = s := by
      rw [hstep_i0, hi0_eq, mul_one, one_mul] at hst
      exact hst
    have hs_mem : s ∈ genGroup (sGens ++ qReps) := by
      have : s ∈ genGroup sGens := hsGens ▸ hs
      exact Subgroup.closure_mono (List.subset_append_left sGens qReps) this
    have hg_mem : g ∈ genGroup (sGens ++ qReps) :=
      Subgroup.closure_mono (List.subset_append_right sGens qReps) hg_reps
    have hpi_eq : act_f σ = g * s := by rw [← hga_eq]; group
    rw [hpi_eq]
    exact (genGroup (sGens ++ qReps)).mul_mem hg_mem hs_mem
  refine ⟨sGens ++ qReps, ?_, hgen_eq, ?_⟩
  · simp only [p1OuterP, hne, ↓reduceDIte, Prog.run_bind, hres, hdeg, hqEls_run, Prog.run_pure']
    rfl
  · simp only [List.length_append, qReps, List.length_map]
    omega

private theorem size_relabel_eq {n m : ℕ} (P : SLP n) (π : Fin n → Fin m) :
    (P.relabel π).size = P.size :=
  slp_size_relabel π P

private theorem deg_relabel_eq {n m : ℕ} (P : SLP n) (π : Fin n → Fin m) :
    (P.relabel π).deg = P.deg :=
  slp_deg_relabel π P

private theorem slpMeasure_relabel_eq {n m : ℕ} (P : SLP n) (π : Fin n → Fin m) :
    slpMeasure (P.relabel π) = slpMeasure P := by
  simp only [slpMeasure, size_relabel_eq, deg_relabel_eq]

/-- Cost bound for `p1OuterP`: polynomial in `deg f`, `inSize f a`, `|sGens|`, `|cosets|`, and `slpMeasure theta`. -/
theorem p1OuterP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (sGens cosets : List (Perm (Fin f.natDegree)))
      (theta : SLP f.natDegree),
      (p1OuterP f a sGens cosets theta).cost O ≤
        K * (f.natDegree + inSize f a + sGens.length + cosets.length + slpMeasure theta + 2) ^ K := by
  obtain ⟨Kl, hKl⟩ := labRes_cost hO hA
  obtain ⟨Kd, hKd⟩ := landauLab_cost hO hA
  obtain ⟨K₀, hK₀⟩ := hO.cost
  let Xfn : ℕ → ℕ := fun Y => Y + Y * Y
  let G : ℕ → ℕ := fun Y =>
    Kl * (Xfn Y + 2) ^ Kl + Kd * (Y + Kl * (Xfn Y + 2) ^ Kl + 2) ^ Kd +
      (Y + 1) * (K₀ * 3 ^ K₀)
  have hXfn : PolyB Xfn := polyB_add polyB_id (polyB_mul polyB_id polyB_id)
  have hResB : PolyB fun Y => Kl * (Xfn Y + 2) ^ Kl :=
    polyB_mul (polyB_const Kl) (polyB_pow (polyB_add hXfn (polyB_const 2)) Kl)
  have hG : PolyB G := polyB_add (polyB_add hResB (polyB_mul (polyB_const Kd)
    (polyB_pow (polyB_add (polyB_add polyB_id hResB) (polyB_const 2)) Kd)))
    (polyB_mul (polyB_add polyB_id (polyB_const 1)) (polyB_const _))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a sGens cosets theta => le_trans ?_ (hK _)⟩
  set Y := f.natDegree + inSize f a + sGens.length + cosets.length + slpMeasure theta
  unfold p1OuterP
  split_ifs with hne
  · rw [Prog.cost_bind]
    set E := fun i : Fin cosets.length => theta.relabel (cosets.get i)
    have hsumE : ∑ j : Fin cosets.length, slpMeasure (E j) = cosets.length * slpMeasure theta := by
      simp only [E, slpMeasure_relabel_eq, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    have hXbd : f.natDegree + inSize f a + cosets.length + ∑ j, slpMeasure (E j) ≤ Xfn Y := by
      rw [hsumE]
      have hmul : cosets.length * slpMeasure theta ≤ Y * Y := Nat.mul_le_mul (by omega) (by omega)
      simp only [Xfn]; omega
    obtain ⟨hsz, hc1⟩ := hKl f a cosets.length E
    have hc1' : (labResP f a cosets.length E).cost O ≤ Kl * (Xfn Y + 2) ^ Kl :=
      hc1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    cases hres : (labResP f a cosets.length E).run O with
    | none =>
      simp only [Prog.cost_pure', add_zero]
      exact hc1'.trans (by simp only [G]; omega)
    | some p =>
      rcases p with ⟨H, b⟩
      dsimp only
      split_ifs with hdeg
      · rw [Prog.cost_bind]
        have hin : inSize H b ≤ Kl * (Xfn Y + 2) ^ Kl := by
          have := hsz H b hres
          have : inSize H b = polySize H + approxListSize b := rfl
          calc inSize H b ≤ Kl * (f.natDegree + inSize f a + cosets.length + ∑ j, slpMeasure (E j) + 2) ^ Kl :=
                hsz H b hres
            _ ≤ Kl * (Xfn Y + 2) ^ Kl := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        have hc2 : (landauLabP H b cosets.length).cost O ≤
            Kd * (Y + Kl * (Xfn Y + 2) ^ Kl + 2) ^ Kd :=
          (hKd H b cosets.length).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        cases hq : (landauLabP H b cosets.length).run O with
        | none =>
          simp only [Prog.cost_pure', add_zero]
          refine (Nat.add_le_add hc1' hc2).trans ?_
          simp only [G]; omega
        | some qEls =>
          simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
          have hc3 : (stepsP (sGens.length + cosets.length + 1)).cost O ≤ (Y + 1) * (K₀ * 3 ^ K₀) :=
            (cost_stepsP hK₀ _).trans (Nat.mul_le_mul_right _ (by omega))
          have htot := Nat.add_le_add hc1' (Nat.add_le_add hc2 hc3)
          refine htot.trans ?_
          simp only [G]; omega
      · simp only [Prog.cost_pure', add_zero]
        exact hc1'.trans (by simp only [G]; omega)
  · simp only [Prog.cost_pure']
    exact Nat.zero_le _

end OuterAndScanners

#assert_computable p1ResSLP vdmCurveAt pairCheckResP vdmBoxScanP p1VandermondeSepP p1OuterP

end GaloisGroups.E2E.Primitive.ComplexA4Bridge

