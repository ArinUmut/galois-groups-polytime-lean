import Mathlib
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs

/-!
# Soundness of `ZMod p` and `𝔽_Q` Linear Algebra and the Trace–Frobenius Field Test

Provides generic field Gaussian-elimination invariants (`fieldRref`, `fieldDet`) instantiated to:
1. `c2RrefZMod`, `c2NullspaceZMod`, `c2DetZMod`, `c2CoordsInBasisZMod` over `ZMod p`;
2. `c2FQCheckField_sound` (Trace–Frobenius finite-field isomorphism to `GaloisField p dQ`);
3. `c2FQSubBasis_sound` (fixed-subfield `𝔽_{p^{f₀}}` algebra and membership test);
4. `c2FQRref`, `c2FQNullspace`, `c2FQDet` over `GaloisField p dQ` via `eF` (including
   1-dimensional nullspace spanning `c2FQNullspace_singleton_span` and `c2FQDet_zero_of_orth`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial IntermediateField Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

/-! ### Section 1: Generic field Gaussian elimination and determinant lemmas -/

lemma c2MemMapIdx {α : Type*} {l : List α} {i : ℕ} {x : α}
    (h : (i, x) ∈ l.mapIdx fun j a => (j, a)) : ∃ hi : i < l.length, l[i]'hi = x := by
  obtain ⟨j, hj, hjeq⟩ := List.mem_mapIdx.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hjeq
  exact ⟨hj, rfl⟩

lemma c2ZModInv_mul_cancel {p : ℕ} [hp : Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    a * c2ZModInv p a = 1 := by
  have hlt : 2 ≤ p := hp.out.two_le
  have hpow : a * a ^ (p - 2) = a ^ (p - 1) := by
    rw [← pow_succ', show (p - 2) + 1 = p - 1 by omega]
  rw [c2ZModInv, hpow]
  exact ZMod.pow_card_sub_one_eq_one ha

lemma c2ZModInv_eq_inv {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    c2ZModInv p a = a⁻¹ :=
  mul_left_cancel₀ ha ((c2ZModInv_mul_cancel ha).trans (mul_inv_cancel₀ ha).symm)

section FieldLinAlg

variable {K : Type*} [Field K] [DecidableEq K]

/-- Generic column elimination step over a field `K`. -/
def c2FieldRrefStep (d : ℕ) (st : ℕ × List (Fin d) × List (Fin d → K)) (col : Fin d) :
    ℕ × List (Fin d) × List (Fin d → K) :=
  let indexed := st.2.2.mapIdx fun i row => (i, row)
  match indexed.find? fun pr => decide (st.1 ≤ pr.1) && decide (pr.2 col ≠ 0) with
  | none => st
  | some (pivIdx, pivRow) =>
    let inv := (pivRow col)⁻¹
    let normRow : Fin d → K := fun c => pivRow c * inv
    let swapped := st.2.2.mapIdx fun i row =>
      if i == st.1 then normRow
      else if i == pivIdx then st.2.2.getD st.1 (fun _ => 0)
      else row
    let cleared := swapped.mapIdx fun i row =>
      if i == st.1 then row
      else if row col = 0 then row
      else fun c => row c - row col * normRow c
    (st.1 + 1, st.2.1 ++ [col], cleared)

def c2FieldRref (d : ℕ) (rows : List (Fin d → K)) :
    ℕ × List (Fin d) × List (Fin d → K) :=
  (List.finRange d).foldl (c2FieldRrefStep d) (0, [], rows)

def c2FieldDetStep (d : ℕ) : List (Fin d) → List (Fin d → K) → K → K
  | [], _, acc => acc
  | col :: cols, mat0, acc =>
    let indexed := mat0.mapIdx fun i row => (i, row)
    match indexed.find? fun pr => decide (pr.2 col ≠ 0) with
    | none => 0
    | some (pivIdx, pivRow) =>
      let acc1 := if pivIdx == 0 then acc else -acc
      let pivVal := pivRow col
      let acc2 := acc1 * pivVal
      let inv := pivVal⁻¹
      let rest := (mat0.mapIdx fun i row => (i, row)).filterMap fun (i, row) =>
        if i == pivIdx then none
        else
          let fac := row col * inv
          some (fun c => row c - fac * pivRow c)
      c2FieldDetStep d cols rest acc2

structure C2FieldRrefInv {d : ℕ} (seen : List (Fin d))
    (st : ℕ × List (Fin d) × List (Fin d → K)) : Prop where
  hlen : st.2.1.length = st.1
  hnodup : st.2.1.Nodup
  hpiv : ∀ (idx : ℕ) (hidx : idx < st.1),
    ∃ hmat : idx < st.2.2.length,
      (st.2.2[idx]'hmat) (st.2.1[idx]'(hlen ▸ hidx)) = 1 ∧
      ∀ (idx' : ℕ) (hidx' : idx' < st.2.2.length), idx' ≠ idx →
        (st.2.2[idx']'hidx') (st.2.1[idx]'(hlen ▸ hidx)) = 0
  htail : ∀ (idx : ℕ) (_hge : st.1 ≤ idx) (hidx : idx < st.2.2.length) (c : Fin d),
    c ∈ seen → c ∉ st.2.1 → (st.2.2[idx]'hidx) c = 0

lemma c2FieldDetStep_zero_of_orth {d : ℕ} :
    ∀ (cols : List (Fin d)) (mat0 : List (Fin d → K)) (acc : K),
      cols.Nodup →
      (∀ row ∈ mat0, ∀ j, j ∉ cols → row j = 0) →
      (∃ v : Fin d → K, (∃ j ∈ cols, v j ≠ 0) ∧ ∀ row ∈ mat0, ∑ j : Fin d, row j * v j = 0) →
      c2FieldDetStep d cols mat0 acc = 0
  | [], _, _, _, _, ⟨_, ⟨_, hj, _⟩, _⟩ => by simp at hj
  | col :: cols, mat0, acc, hnd, hzero, ⟨v, ⟨j0, hj0, hvj0⟩, horth⟩ => by
    unfold c2FieldDetStep; dsimp only
    cases hfind : (mat0.mapIdx fun i row => (i, row)).find? fun pr => decide (pr.2 col ≠ 0) with
    | none => simp
    | some pr =>
      rcases pr with ⟨pivIdx, pivRow⟩; dsimp only
      have hpiv_nz : pivRow col ≠ 0 := by simpa using List.find?_some hfind
      obtain ⟨hpiv_lt, hpiv_eq⟩ := c2MemMapIdx (List.mem_of_find?_eq_some hfind)
      have hpiv_in : pivRow ∈ mat0 := hpiv_eq ▸ List.getElem_mem hpiv_lt
      have hv_cols : ∃ j ∈ cols, v j ≠ 0 := by
        by_contra hnone; push Not at hnone
        have hvcol : v col ≠ 0 := ((List.mem_cons.1 hj0).resolve_right fun h => hvj0 (hnone j0 h)) ▸ hvj0
        have hsum := horth pivRow hpiv_in
        have honly : ∑ j : Fin d, pivRow j * v j = pivRow col * v col :=
          Finset.sum_eq_single col (fun b _ hbc => by
            by_cases hbin : b ∈ col :: cols
            · rw [hnone b ((List.mem_cons.1 hbin).resolve_left hbc), mul_zero]
            · rw [hzero pivRow hpiv_in b hbin, zero_mul]) (fun hc => absurd (Finset.mem_univ _) hc)
        rw [honly, mul_eq_zero] at hsum; exact hsum.elim hpiv_nz hvcol
      refine c2FieldDetStep_zero_of_orth cols _ _ (List.nodup_cons.1 hnd).2 ?_ ⟨v, hv_cols, ?_⟩
      · intro row' hrow' j hj'
        rcases List.mem_filterMap.1 hrow' with ⟨⟨i, row⟩, hmem_idx, hsome⟩
        by_cases hieq : i = pivIdx
        · simp [hieq] at hsome
        · simp only [beq_iff_eq, hieq, ↓reduceIte, Option.some.injEq] at hsome; subst hsome
          obtain ⟨hi_lt, hi_eq⟩ := c2MemMapIdx hmem_idx; have hrow_in := hi_eq ▸ List.getElem_mem hi_lt; dsimp only
          by_cases hjcol : j = col
          · rw [hjcol, mul_assoc, inv_mul_cancel₀ hpiv_nz, mul_one, sub_self]
          · have hj_nmem : j ∉ col :: cols := by simp [hjcol, hj']
            rw [hzero row hrow_in j hj_nmem, hzero pivRow hpiv_in j hj_nmem, mul_zero, sub_zero]
      · intro row' hrow'
        rcases List.mem_filterMap.1 hrow' with ⟨⟨i, row⟩, hmem_idx, hsome⟩
        by_cases hieq : i = pivIdx
        · simp [hieq] at hsome
        · simp only [beq_iff_eq, hieq, ↓reduceIte, Option.some.injEq] at hsome; subst hsome
          obtain ⟨hi_lt, hi_eq⟩ := c2MemMapIdx hmem_idx
          have h1 := horth row (hi_eq ▸ List.getElem_mem hi_lt); have h2 := horth pivRow hpiv_in
          calc ∑ j : Fin d, (row j - row col * (pivRow col)⁻¹ * pivRow j) * v j
              = (∑ j : Fin d, row j * v j) - row col * (pivRow col)⁻¹ * ∑ j : Fin d, pivRow j * v j := by
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
            _ = 0 := by rw [h1, h2, mul_zero, sub_zero]

lemma c2FieldRrefStep_orth {d : ℕ} (v : Fin d → K)
    (st : ℕ × List (Fin d) × List (Fin d → K)) (col : Fin d)
    (horth : ∀ row ∈ st.2.2, ∑ j : Fin d, row j * v j = 0) :
    ∀ row ∈ (c2FieldRrefStep d st col).2.2, ∑ j : Fin d, row j * v j = 0 := by
  unfold c2FieldRrefStep; dsimp only
  cases hfind : (st.2.2.mapIdx fun i row => (i, row)).find? fun pr => decide (st.1 ≤ pr.1) && decide (pr.2 col ≠ 0) with
  | none => exact horth
  | some pr =>
    rcases pr with ⟨pivIdx, pivRow⟩; dsimp only
    have hpiv_pred := List.find?_some hfind
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpiv_pred
    obtain ⟨hpiv_lt, hpiv_eq⟩ := c2MemMapIdx (List.mem_of_find?_eq_some hfind)
    have hr_lt : st.1 < st.2.2.length := lt_of_le_of_lt hpiv_pred.1 hpiv_lt
    let normRow : Fin d → K := fun c => pivRow c * (pivRow col)⁻¹
    have hnorm_orth : ∑ j : Fin d, normRow j * v j = 0 := by
      calc ∑ j : Fin d, (pivRow j * (pivRow col)⁻¹) * v j
          = (∑ j : Fin d, pivRow j * v j) * (pivRow col)⁻¹ := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by rw [horth pivRow (hpiv_eq ▸ List.getElem_mem hpiv_lt), zero_mul]
    let swapped := st.2.2.mapIdx fun i row =>
      if i == st.1 then normRow else if i == pivIdx then st.2.2.getD st.1 (fun _ => 0) else row
    have hsw_orth : ∀ row ∈ swapped, ∑ j : Fin d, row j * v j = 0 := by
      intro row hrow; obtain ⟨i, hi_lt, rfl⟩ := List.mem_mapIdx.1 hrow
      by_cases hi1 : i = st.1
      · simp [hi1, hnorm_orth]
      · by_cases hi2 : i = pivIdx
        · rw [ite_eq_right (by simpa [beq_iff_eq] using hi1), ite_eq_left (by simpa [beq_iff_eq] using hi2),
            List.getD_eq_getElem _ _ hr_lt]
          exact horth _ (List.getElem_mem hr_lt)
        · simp only [beq_iff_eq, hi1, ↓reduceIte, hi2]; exact horth _ (List.getElem_mem hi_lt)
    intro row hrow; obtain ⟨k, hk_lt, rfl⟩ := List.mem_mapIdx.1 hrow
    have hsk_in : swapped[k]'hk_lt ∈ swapped := List.getElem_mem hk_lt
    split_ifs
    · exact hsw_orth _ hsk_in
    · exact hsw_orth _ hsk_in
    · calc ∑ j : Fin d, ((swapped[k]'hk_lt) j - (swapped[k]'hk_lt) col * normRow j) * v j
          = (∑ j : Fin d, (swapped[k]'hk_lt) j * v j) - (swapped[k]'hk_lt) col * ∑ j : Fin d, normRow j * v j := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by rw [hsw_orth _ hsk_in, hnorm_orth, mul_zero, sub_zero]

lemma c2FieldRref_foldl_orth {d : ℕ} (cols : List (Fin d))
    (st : ℕ × List (Fin d) × List (Fin d → K)) (v : Fin d → K)
    (horth : ∀ row ∈ st.2.2, ∑ j : Fin d, row j * v j = 0) :
    ∀ row ∈ (cols.foldl (c2FieldRrefStep d) st).2.2, ∑ j : Fin d, row j * v j = 0 := by
  induction cols generalizing st with
  | nil => exact horth
  | cons col cols ih => exact ih _ (c2FieldRrefStep_orth v st col horth)

lemma c2FieldRrefStep_back {d : ℕ}
    (st : ℕ × List (Fin d) × List (Fin d → K)) (col : Fin d) (w : Fin d → K)
    (hback : ∀ row ∈ (c2FieldRrefStep d st col).2.2, ∑ j : Fin d, row j * w j = 0) :
    ∀ row ∈ st.2.2, ∑ j : Fin d, row j * w j = 0 := by
  unfold c2FieldRrefStep at hback; dsimp only at hback
  cases hfind : (st.2.2.mapIdx fun i row => (i, row)).find? fun pr => decide (st.1 ≤ pr.1) && decide (pr.2 col ≠ 0) with
  | none => rw [hfind] at hback; exact hback
  | some pr =>
    rcases pr with ⟨pivIdx, pivRow⟩; rw [hfind] at hback; dsimp only at hback
    have hpiv_pred := List.find?_some hfind
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpiv_pred
    obtain ⟨hpiv_lt, hpiv_eq⟩ := c2MemMapIdx (List.mem_of_find?_eq_some hfind)
    have hinv_cancel : pivRow col * (pivRow col)⁻¹ = 1 := mul_inv_cancel₀ hpiv_pred.2
    let normRow : Fin d → K := fun c => pivRow c * (pivRow col)⁻¹
    let swapped := st.2.2.mapIdx fun i row =>
      if i == st.1 then normRow else if i == pivIdx then st.2.2.getD st.1 (fun _ => 0) else row
    let cleared := swapped.mapIdx fun i row =>
      if i == st.1 then row else if row col = 0 then row else fun c => row c - row col * normRow c
    have hsw_len : swapped.length = st.2.2.length := by simp [swapped]
    have hcl_sw : cleared.length = swapped.length := by simp [cleared]
    have hr_lt : st.1 < st.2.2.length := lt_of_le_of_lt hpiv_pred.1 hpiv_lt
    have hr_cl : st.1 < cleared.length := hcl_sw.symm ▸ hsw_len.symm ▸ hr_lt
    have hnorm : ∑ j : Fin d, normRow j * w j = 0 := by
      have hm := hback _ (List.getElem_mem hr_cl)
      rwa [show cleared[st.1]'hr_cl = normRow by simp [cleared, swapped, List.getElem_mapIdx]] at hm
    have hpiv_sum : ∑ j : Fin d, pivRow j * w j = 0 := by
      calc ∑ j : Fin d, pivRow j * w j
          = pivRow col * ∑ j : Fin d, normRow j * w j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [← one_mul (pivRow j * w j), ← hinv_cancel]; simp only [normRow]; ring
        _ = 0 := by rw [hnorm, mul_zero]
    have hsw : ∀ k (hk : k < swapped.length), ∑ j : Fin d, (swapped[k]'hk) j * w j = 0 := by
      intro k hk
      have hcm := hback _ (List.getElem_mem (hcl_sw.symm ▸ hk))
      have hcl_k : cleared[k]'(hcl_sw.symm ▸ hk) =
          if k = st.1 then swapped[k]'hk
          else if (swapped[k]'hk) col = 0 then swapped[k]'hk
          else fun c => (swapped[k]'hk) c - (swapped[k]'hk) col * normRow c := by
        simp only [cleared, List.getElem_mapIdx, beq_iff_eq]
      rw [hcl_k] at hcm
      split_ifs at hcm with hk1 hfac
      · exact hcm
      · exact hcm
      · calc ∑ j : Fin d, (swapped[k]'hk) j * w j
            = (∑ j : Fin d, ((swapped[k]'hk) j - (swapped[k]'hk) col * normRow j) * w j) +
                (swapped[k]'hk) col * ∑ j : Fin d, normRow j * w j := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
          _ = 0 := by rw [hcm, hnorm, mul_zero, add_zero]
    intro row hrow; obtain ⟨i, hi_lt, rfl⟩ := List.mem_iff_getElem.1 hrow
    by_cases hi1 : i = st.1
    · by_cases hip : pivIdx = st.1
      · subst hi1; subst hip; rw [hpiv_eq]; exact hpiv_sum
      · have hgot : swapped[pivIdx]'(hsw_len.symm ▸ hpiv_lt) = st.2.2[st.1]'hr_lt := by
          simp only [swapped, List.getElem_mapIdx, beq_iff_eq, hip, ↓reduceIte, List.getD_eq_getElem _ _ hr_lt]
        subst hi1; rw [← hgot]; exact hsw pivIdx (hsw_len.symm ▸ hpiv_lt)
    · by_cases hi2 : i = pivIdx
      · subst hi2; rw [hpiv_eq]; exact hpiv_sum
      · have hgot : swapped[i]'(hsw_len.symm ▸ hi_lt) = st.2.2[i]'hi_lt := by
          simp only [swapped, List.getElem_mapIdx, beq_iff_eq, hi1, ↓reduceIte, hi2]
        rw [← hgot]; exact hsw i (hsw_len.symm ▸ hi_lt)

lemma c2FieldRref_foldl_back {d : ℕ} (cols : List (Fin d))
    (st : ℕ × List (Fin d) × List (Fin d → K)) (w : Fin d → K)
    (hback : ∀ row ∈ (cols.foldl (c2FieldRrefStep d) st).2.2, ∑ j : Fin d, row j * w j = 0) :
    ∀ row ∈ st.2.2, ∑ j : Fin d, row j * w j = 0 := by
  induction cols generalizing st with
  | nil => exact hback
  | cons col cols ih => exact c2FieldRrefStep_back st col w (ih _ hback)

lemma c2FieldRref_foldl_inv {d : ℕ} (cols seen : List (Fin d))
    (st : ℕ × List (Fin d) × List (Fin d → K))
    (hnd : cols.Nodup) (hdisj : ∀ c ∈ cols, c ∉ st.2.1) (hst : C2FieldRrefInv seen st) :
    C2FieldRrefInv (cols.reverse ++ seen) (cols.foldl (c2FieldRrefStep d) st) := by
  have hstep : ∀ (seen : List (Fin d)) (st : ℕ × List (Fin d) × List (Fin d → K)) (col : Fin d),
      col ∉ st.2.1 → C2FieldRrefInv seen st → C2FieldRrefInv (col :: seen) (c2FieldRrefStep d st col) := by
    intro seen st col hcol hinv
    unfold c2FieldRrefStep; dsimp only
    cases hfind : (st.2.2.mapIdx fun i row => (i, row)).find? fun pr => decide (st.1 ≤ pr.1) && decide (pr.2 col ≠ 0) with
    | none =>
      refine ⟨hinv.hlen, hinv.hnodup, hinv.hpiv, fun idx hge hidx c hc hnc => ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc'
      · have hnone := List.find?_eq_none.1 hfind (idx, st.2.2[idx]'hidx) (List.mem_mapIdx.2 ⟨idx, hidx, rfl⟩)
        simpa [hge] using hnone
      · exact hinv.htail idx hge hidx c hc' hnc
    | some pr =>
      rcases pr with ⟨pivIdx, pivRow⟩; dsimp only
      have hpiv_pred := List.find?_some hfind
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpiv_pred
      obtain ⟨hpiv_lt, hpiv_eq⟩ := c2MemMapIdx (List.mem_of_find?_eq_some hfind)
      have hinv_cancel : pivRow col * (pivRow col)⁻¹ = 1 := mul_inv_cancel₀ hpiv_pred.2
      let normRow : Fin d → K := fun c => pivRow c * (pivRow col)⁻¹
      let swapped := st.2.2.mapIdx fun i row =>
        if i == st.1 then normRow else if i == pivIdx then st.2.2.getD st.1 (fun _ => 0) else row
      let cleared := swapped.mapIdx fun i row =>
        if i == st.1 then row else if row col = 0 then row else fun c => row c - row col * normRow c
      have hsw_len : swapped.length = st.2.2.length := by simp [swapped]
      have hcl_sw : cleared.length = swapped.length := by simp [cleared]
      have hcl_len : cleared.length = st.2.2.length := hcl_sw.trans hsw_len
      have hr_lt : st.1 < st.2.2.length := lt_of_le_of_lt hpiv_pred.1 hpiv_lt
      have hsw_piv : ∀ (idx : ℕ) (hidx : idx < st.1), ∃ hmat : idx < swapped.length,
          (swapped[idx]'hmat) (st.2.1[idx]'(hinv.hlen ▸ hidx)) = 1 ∧
          ∀ (idx' : ℕ) (hidx' : idx' < swapped.length), idx' ≠ idx →
            (swapped[idx']'hidx') (st.2.1[idx]'(hinv.hlen ▸ hidx)) = 0 := by
        intro idx hidx; obtain ⟨hmat, h1, h0⟩ := hinv.hpiv idx hidx
        refine ⟨hsw_len.symm ▸ hmat, by simp [swapped, Nat.ne_of_lt hidx, Nat.ne_of_lt (lt_of_lt_of_le hidx hpiv_pred.1), h1],
          fun idx' hidx' hne => ?_⟩
        have hidx'_lt : idx' < st.2.2.length := hsw_len ▸ hidx'
        simp only [swapped, List.getElem_mapIdx]
        by_cases h1' : idx' = st.1
        · simp only [beq_iff_eq, h1', ↓reduceIte, normRow]
          rw [← hpiv_eq, h0 pivIdx hpiv_lt (Nat.ne_of_gt (lt_of_lt_of_le hidx hpiv_pred.1)), zero_mul]
        · by_cases h2' : idx' = pivIdx
          · have hpiv_ne_st : pivIdx ≠ st.1 := fun h => h1' (h2'.trans h)
            simp only [beq_iff_eq, hpiv_ne_st, ↓reduceIte, h2', List.getD_eq_getElem _ _ hr_lt]
            exact h0 st.1 hr_lt (Nat.ne_of_gt hidx)
          · simp only [beq_iff_eq, h1', ↓reduceIte, h2']; exact h0 idx' hidx'_lt hne
      have hcl_get : ∀ (k : ℕ) (hk : k < swapped.length) (c : Fin d),
          (cleared[k]'(hcl_sw ▸ hk)) c =
            if k = st.1 then swapped[k] c else if swapped[k] col = 0 then swapped[k] c
            else swapped[k] c - swapped[k] col * normRow c := fun k hk c => by
        simp only [cleared, List.getElem_mapIdx, beq_iff_eq]; split_ifs <;> rfl
      refine ⟨by simp [hinv.hlen], List.nodup_append.2 ⟨hinv.hnodup, List.nodup_singleton col,
        fun a ha b hb hab => hcol (by rcases List.mem_singleton.1 hb with rfl; exact hab ▸ ha)⟩, ?_, ?_⟩
      · intro idx hidx
        rcases Nat.lt_succ_iff_lt_or_eq.1 hidx with hlt | rfl
        · obtain ⟨hmat, h1, h0⟩ := hsw_piv idx hlt
          have hpiv_idx : (st.2.1 ++ [col])[idx]'(by rw [List.length_append, List.length_singleton, hinv.hlen]; exact Nat.lt_succ_of_lt hlt) =
              st.2.1[idx]'(hinv.hlen ▸ hlt) := List.getElem_append_left (hinv.hlen.symm ▸ hlt)
          have hsw_st : normRow (st.2.1[idx]'(hinv.hlen ▸ hlt)) = 0 := by
            simpa [swapped] using h0 st.1 (hsw_len.symm ▸ hr_lt) (Nat.ne_of_gt hlt)
          refine ⟨hcl_len.symm ▸ (hsw_len ▸ hmat), by rw [hpiv_idx, hcl_get idx hmat]; split_ifs <;> simp [h1, hsw_st],
            fun idx' hidx' hne' => ?_⟩
          rw [hpiv_idx]; have hidx'_sw : idx' < swapped.length := hsw_len ▸ (hcl_len ▸ hidx')
          rw [hcl_get idx' hidx'_sw]; have h0' := h0 idx' hidx'_sw hne'
          split_ifs <;> simp [h0', hsw_st]
        · have hpiv_col : (st.2.1 ++ [col])[st.1]'(by simp [hinv.hlen]) = col := by
            simp [List.getElem_append_right, hinv.hlen]
          refine ⟨hcl_len.symm ▸ hr_lt, by rw [hpiv_col, hcl_get st.1 (hsw_len.symm ▸ hr_lt)]; simp [swapped, normRow, hinv_cancel],
            fun idx' hidx' hne' => ?_⟩
          rw [hpiv_col]; have hidx'_sw : idx' < swapped.length := hsw_len ▸ (hcl_len ▸ hidx')
          rw [hcl_get idx' hidx'_sw]; split_ifs with h1 hfac
          · exact absurd h1 hne'
          · exact hfac
          · rw [show normRow col = 1 from by simp [normRow, hinv_cancel], mul_one, sub_self]
      · intro idx hge hidx c hc hnc
        have hc' : c ∈ seen := (List.mem_cons.1 hc).resolve_left fun heq => hnc (by subst heq; simp)
        have hnc' : c ∉ st.2.1 := fun h => hnc (List.mem_append_left _ h)
        have hidx_sw : idx < swapped.length := hcl_sw ▸ hidx
        have hsw_tail : ∀ k, st.1 ≤ k → (hk : k < swapped.length) → (swapped[k]'hk) c = 0 := fun k hge_k hk => by
          have hk_lt : k < st.2.2.length := hsw_len ▸ hk
          simp only [swapped, List.getElem_mapIdx, beq_iff_eq]; split_ifs
          · simp only [normRow, ← hpiv_eq, hinv.htail pivIdx hpiv_pred.1 hpiv_lt c hc' hnc', zero_mul]
          · rw [List.getD_eq_getElem _ _ hr_lt]; exact hinv.htail st.1 le_rfl hr_lt c hc' hnc'
          · exact hinv.htail k hge_k hk_lt c hc' hnc'
        have hnorm_c : normRow c = 0 := by
          simp only [normRow, ← hpiv_eq, hinv.htail pivIdx hpiv_pred.1 hpiv_lt c hc' hnc', zero_mul]
        rw [hcl_get idx hidx_sw]
        split_ifs <;> simp [hsw_tail idx (Nat.le_of_lt hge) hidx_sw, hnorm_c]
  induction cols generalizing seen st with
  | nil => simpa using hst
  | cons col cols ih =>
    rw [List.foldl_cons, List.reverse_cons, List.append_assoc]
    refine ih (col :: seen) _ (List.nodup_cons.1 hnd).2 (fun c hc => ?_)
      (hstep seen st col (hdisj col List.mem_cons_self) hst)
    unfold c2FieldRrefStep; dsimp only
    cases (st.2.2.mapIdx fun i row => (i, row)).find? fun pr => decide (st.1 ≤ pr.1) && decide (pr.2 col ≠ 0)
    · exact hdisj c (List.mem_cons_of_mem col hc)
    · dsimp only; rw [List.mem_append, List.mem_singleton]
      rintro (h1 | rfl); exact hdisj c (List.mem_cons_of_mem col hc) h1; exact (List.nodup_cons.1 hnd).1 hc

lemma c2FieldRref_inv {d : ℕ} (rows : List (Fin d → K)) :
    C2FieldRrefInv (List.finRange d) (c2FieldRref d rows) := by
  have hres := c2FieldRref_foldl_inv (List.finRange d) [] (0, [], rows) (List.nodup_finRange d)
    (fun _ _ => by simp)
    ⟨rfl, List.nodup_nil, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ hc => by simp at hc⟩
  exact ⟨hres.hlen, hres.hnodup, hres.hpiv, fun idx hge hidx c hc hnc => hres.htail idx hge hidx c (by simp) hnc⟩

lemma c2FieldRref_orth_of_free_zero {d : ℕ} (rows : List (Fin d → K))
    (v : Fin d → K) (horth : ∀ row ∈ rows, ∑ j : Fin d, row j * v j = 0)
    (hfree : ∀ c : Fin d, c ∉ (c2FieldRref d rows).2.1 → v c = 0) : v = 0 := by
  have hinv := c2FieldRref_inv rows
  have hro := c2FieldRref_foldl_orth (List.finRange d) (0, [], rows) v horth
  funext c
  by_cases hcp : c ∈ (c2FieldRref d rows).2.1
  · obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.1 hcp
    obtain ⟨hmat, h1, _⟩ := hinv.hpiv idx (hinv.hlen ▸ hidx_lt)
    have hrow_orth := hro _ (List.getElem_mem hmat)
    have hsum : ∑ j : Fin d, ((c2FieldRref d rows).2.2[idx]'hmat) j * v j =
        ((c2FieldRref d rows).2.2[idx]'hmat) ((c2FieldRref d rows).2.1[idx]'hidx_lt) *
          v ((c2FieldRref d rows).2.1[idx]'hidx_lt) := by
      refine Finset.sum_eq_single ((c2FieldRref d rows).2.1[idx]'hidx_lt) (fun j _ hj => ?_)
        (fun hc => absurd (Finset.mem_univ _) hc)
      by_cases hjp : j ∈ (c2FieldRref d rows).2.1
      · obtain ⟨idx', hidx'_lt, rfl⟩ := List.mem_iff_getElem.1 hjp
        obtain ⟨_, _, h0'⟩ := hinv.hpiv idx' (hinv.hlen ▸ hidx'_lt)
        rw [h0' idx hmat (fun h => hj (by subst h; rfl)), zero_mul]
      · rw [hfree j hjp, mul_zero]
    rwa [hsum, h1, one_mul] at hrow_orth
  · exact hfree c hcp

omit [DecidableEq K] in
lemma c2FieldNullVec_orth_of_inv {d : ℕ}
    (seen : List (Fin d)) (res : ℕ × List (Fin d) × List (Fin d → K))
    (hinv : C2FieldRrefInv seen res) {fc : Fin d} (hfc_seen : fc ∈ seen) (hfc_nmem : fc ∉ res.2.1)
    (_hpiv_seen : ∀ x ∈ res.2.1, x ∈ seen) :
    ∀ row ∈ res.2.2, ∑ j : Fin d, row j *
      (if j == fc then (1 : K) else match (List.range res.1).find? fun i =>
          res.2.1.getD i ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt⟩ == j with
        | none => 0 | some rowIdx => -(res.2.2.getD rowIdx (fun _ => 0) fc)) = 0 := by
  intro row hrow
  obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.1 hrow
  by_cases hkr : k < res.1
  · obtain ⟨_, h1k, _⟩ := hinv.hpiv k hkr
    set pk := res.2.1[k]'(hinv.hlen ▸ hkr)
    have hpk_ne : pk ≠ fc := fun h => hfc_nmem (h ▸ List.getElem_mem (hinv.hlen ▸ hkr))
    have hterm : ∀ j : Fin d, (res.2.2[k]'hk_lt) j *
        (if j == fc then (1 : K) else match (List.range res.1).find? fun i =>
            res.2.1.getD i ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt⟩ == j with
          | none => 0 | some rowIdx => -(res.2.2.getD rowIdx (fun _ => 0) fc)) =
        if j = fc then (res.2.2[k]'hk_lt) fc else if j = pk then -((res.2.2[k]'hk_lt) fc) else 0 := by
      intro j
      by_cases hjf : j = fc
      · subst hjf; simp
      · simp only [beq_iff_eq, hjf, ↓reduceIte]
        by_cases hjpk : j = pk
        · have hfk : ((List.range res.1).find? fun i =>
              res.2.1.getD i ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt⟩ == j) = some k := by
            cases hf : (List.range res.1).find? fun i =>
                res.2.1.getD i ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt⟩ == j with
            | none =>
              have hm := List.find?_eq_none.1 hf k (List.mem_range.2 hkr)
              simp only [List.getD_eq_getElem _ _ (hinv.hlen ▸ hkr), beq_iff_eq] at hm
              exact absurd hjpk.symm hm
            | some i₀ =>
              have hi₀ := List.mem_range.1 (List.mem_of_find?_eq_some hf)
              have hfs := List.find?_some hf
              rw [List.getD_eq_getElem _ _ (hinv.hlen ▸ hi₀), beq_iff_eq] at hfs
              exact congrArg some (hinv.hnodup.getElem_inj_iff.1 (hfs.trans hjpk))
          rw [ite_eq_left hjpk, hfk]; dsimp only
          rw [List.getD_eq_getElem _ _ hk_lt, hjpk, h1k, one_mul]
        · rw [ite_eq_right hjpk]
          by_cases hjp : j ∈ res.2.1
          · obtain ⟨idx', hidx'_lt, rfl⟩ := List.mem_iff_getElem.1 hjp
            obtain ⟨_, _, h0'⟩ := hinv.hpiv idx' (hinv.hlen ▸ hidx'_lt)
            rw [h0' k hk_lt (fun h => hjpk (by subst h; rfl)), zero_mul]
          · cases hf : (List.range res.1).find? fun i =>
                res.2.1.getD i ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt⟩ == j with
            | none => simp
            | some idx' =>
              have hi' := List.mem_range.1 (List.mem_of_find?_eq_some hf)
              have hfs := List.find?_some hf
              rw [List.getD_eq_getElem _ _ (hinv.hlen ▸ hi'), beq_iff_eq] at hfs
              exact absurd (hfs ▸ List.getElem_mem (hinv.hlen ▸ hi')) hjp
    have hsum1 : ∑ j : Fin d, (if j = fc then (res.2.2[k]'hk_lt) fc
        else if j = pk then -((res.2.2[k]'hk_lt) fc) else 0) =
        (res.2.2[k]'hk_lt) fc + -((res.2.2[k]'hk_lt) fc) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fc), ite_eq_left (rfl : fc = fc)]
      congr 1
      have hcon : ∑ j ∈ Finset.univ.erase fc, (if j = fc then (res.2.2[k]'hk_lt) fc
            else if j = pk then -((res.2.2[k]'hk_lt) fc) else 0) =
          ∑ j ∈ Finset.univ.erase fc, (if j = pk then -((res.2.2[k]'hk_lt) fc) else 0) :=
        Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.mem_erase.1 hj).1]
      rw [hcon]
      exact (Finset.sum_eq_single pk (fun j _ hjpk => by simp [hjpk])
        (fun h => absurd (Finset.mem_erase.2 ⟨hpk_ne, Finset.mem_univ pk⟩) h)).trans (by simp)
    rw [Finset.sum_congr rfl fun j _ => hterm j, hsum1, add_neg_cancel]
  · have hge : res.1 ≤ k := Nat.le_of_not_lt hkr
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hjf : j = fc
    · subst hjf; rw [hinv.htail k hge hk_lt j hfc_seen hfc_nmem, zero_mul]
    · by_cases hjp : j ∈ res.2.1
      · obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.1 hjp
        obtain ⟨_, _, h0⟩ := hinv.hpiv idx (hinv.hlen ▸ hidx_lt)
        rw [h0 k hk_lt (Nat.ne_of_gt (lt_of_lt_of_le (hinv.hlen ▸ hidx_lt) hge)), zero_mul]
      · cases hf : (List.range res.1).find? fun i =>
            res.2.1.getD i ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt⟩ == j with
        | none => simp [hjf]
        | some idx' =>
          have hi' := List.mem_range.1 (List.mem_of_find?_eq_some hf)
          have hfs := List.find?_some hf
          rw [List.getD_eq_getElem _ _ (hinv.hlen ▸ hi'), beq_iff_eq] at hfs
          exact absurd (hfs ▸ List.getElem_mem (hinv.hlen ▸ hi')) hjp

lemma c2FieldRref_pivs_sublist {d : ℕ} (cols : List (Fin d)) (rows : List (Fin d → K)) :
    ∃ s : List (Fin d), s.Sublist cols ∧ (cols.foldl (c2FieldRrefStep d) (0, [], rows)).2.1 = s := by
  suffices h : ∀ (cols : List (Fin d)) (st : ℕ × List (Fin d) × List (Fin d → K)),
      ∃ s : List (Fin d), s.Sublist cols ∧ (cols.foldl (c2FieldRrefStep d) st).2.1 = st.2.1 ++ s by
    simpa using h cols (0, [], rows)
  intro cols; induction cols with
  | nil => exact fun st => ⟨[], List.Sublist.refl _, by simp⟩
  | cons c cs ih =>
    intro st; rw [List.foldl_cons]
    cases hfind : (st.2.2.mapIdx fun i row => (i, row)).find? fun pr => decide (st.1 ≤ pr.1) && decide (pr.2 c ≠ 0) with
    | none =>
      obtain ⟨s, hs, hEq⟩ := ih st
      refine ⟨s, List.Sublist.cons _ hs, ?_⟩
      unfold c2FieldRrefStep; dsimp only; rw [hfind]; exact hEq
    | some pr =>
      obtain ⟨rows', hrows'⟩ : ∃ rows', c2FieldRrefStep d st c = (st.1 + 1, st.2.1 ++ [c], rows') :=
        ⟨_, by unfold c2FieldRrefStep; dsimp only; rw [hfind]⟩
      obtain ⟨s, hs, hEq⟩ := ih (st.1 + 1, st.2.1 ++ [c], rows')
      refine ⟨c :: s, List.Sublist.cons_cons _ hs, ?_⟩
      rw [hrows', hEq, List.append_assoc]; rfl

end FieldLinAlg

/-! ### Section 2: Instantiation to `ZMod p` and `c2CoordsInBasisZMod_spec` -/

lemma c2RrefZModStep_eq_field {p d : ℕ} [Fact p.Prime]
    (st : ℕ × List (Fin d) × List (Fin d → ZMod p)) (col : Fin d) :
    c2RrefZModStep p d st col = c2FieldRrefStep d st col := by
  unfold c2RrefZModStep c2FieldRrefStep
  have hpred : (fun pr : ℕ × (Fin d → ZMod p) => (decide (st.1 ≤ pr.1) && (pr.2 col != 0))) =
      (fun pr : ℕ × (Fin d → ZMod p) => (decide (st.1 ≤ pr.1) && decide (pr.2 col ≠ 0))) := by
    funext pr; by_cases h : pr.2 col = 0 <;> simp [h]
  dsimp only; rw [hpred]
  cases hfind : (st.2.2.mapIdx fun i row => (i, row)).find? fun pr => decide (st.1 ≤ pr.1) && decide (pr.2 col ≠ 0) with
  | none => rfl
  | some pr =>
    rcases pr with ⟨pivIdx, pivRow⟩
    have hpiv : pivRow col ≠ 0 := by
      have := List.find?_some hfind
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.2
    dsimp only
    rw [c2ZModInv_eq_inv hpiv]
    congr 2
    exact congrArg₂ List.mapIdx (funext fun i => funext fun row => by by_cases h0 : row col = 0 <;> simp [h0]) rfl

lemma c2RrefZMod_eq_field {p d : ℕ} [Fact p.Prime] (rows : List (Fin d → ZMod p)) :
    c2RrefZMod p d rows = c2FieldRref d rows := by
  unfold c2RrefZMod c2FieldRref
  have h : c2RrefZModStep p d = c2FieldRrefStep d := funext fun st => funext fun col => c2RrefZModStep_eq_field st col
  rw [h]

lemma c2DetZModStep_eq_field {p d : ℕ} [Fact p.Prime] :
    ∀ (cols : List (Fin d)) (mat0 : List (Fin d → ZMod p)) (acc : ZMod p),
      c2DetZModStep p d cols mat0 acc = c2FieldDetStep d cols mat0 acc
  | [], _, _ => rfl
  | col :: cols, mat0, acc => by
    unfold c2DetZModStep c2FieldDetStep; dsimp only
    have hpred : (fun pr : ℕ × (Fin d → ZMod p) => (pr.2 col != 0)) =
        (fun pr : ℕ × (Fin d → ZMod p) => decide (pr.2 col ≠ 0)) :=
      funext fun pr => by by_cases h : pr.2 col = 0 <;> simp [h]
    rw [hpred]
    cases hfind : (mat0.mapIdx fun i row => (i, row)).find? fun pr => decide (pr.2 col ≠ 0) with
    | none => rfl
    | some pr =>
      rcases pr with ⟨pivIdx, pivRow⟩
      have hpiv : pivRow col ≠ 0 := by simpa using List.find?_some hfind
      dsimp only
      rw [c2ZModInv_eq_inv hpiv]
      exact c2DetZModStep_eq_field cols _ _

lemma c2DetZMod_zero_of_orth {p d : ℕ} [Fact p.Prime] {mat : Fin d → Fin d → ZMod p}
    {v : Fin d → ZMod p} (hv : v ≠ 0) (horth : ∀ i : Fin d, ∑ j : Fin d, mat i j * v j = 0) :
    c2DetZMod p d mat = 0 := by
  rw [c2DetZMod, c2DetZModStep_eq_field]
  obtain ⟨j0, hj0⟩ := Function.ne_iff.1 hv
  exact c2FieldDetStep_zero_of_orth (List.finRange d) ((List.finRange d).map mat) 1
    (List.nodup_finRange d) (fun _ _ j hj => absurd (List.mem_finRange j) hj)
    ⟨v, ⟨j0, List.mem_finRange j0, hj0⟩, fun row hr => by rcases List.mem_map.1 hr with ⟨i, -, rfl⟩; exact horth i⟩

lemma c2NullspaceZMod_mem_orth {p d : ℕ} [Fact p.Prime] (rows : List (Fin d → ZMod p))
    {v : Fin d → ZMod p} (hv : v ∈ c2NullspaceZMod p d rows) :
    ∀ row ∈ rows, ∑ j : Fin d, row j * v j = 0 := by
  simp only [c2NullspaceZMod, c2RrefZMod_eq_field, List.mem_map, List.mem_filter, Bool.not_eq_true'] at hv
  rcases hv with ⟨fc, ⟨_, hfc⟩, rfl⟩
  have hfc_nmem : fc ∉ (c2FieldRref d rows).2.1 := fun h => by
    have h1 := List.any_eq_true.2 ⟨fc, h, beq_self_eq_true fc⟩
    simp_all; exact absurd rfl (hfc fc h)
  exact c2FieldRref_foldl_back (List.finRange d) (0, [], rows) _
    (c2FieldNullVec_orth_of_inv (List.finRange d) (c2FieldRref d rows)
      (c2FieldRref_inv rows) (List.mem_finRange fc) hfc_nmem fun x _ => List.mem_finRange x)

lemma c2NullspaceZMod_span_ker {p d : ℕ} [Fact p.Prime] (rows : List (Fin d → ZMod p))
    (v : Fin d → ZMod p) (horth : ∀ row ∈ rows, ∑ j : Fin d, row j * v j = 0) :
    ∃ cs : Fin (c2NullspaceZMod p d rows).length → ZMod p,
      v = fun j => ∑ i : Fin (c2NullspaceZMod p d rows).length,
        cs i * ((c2NullspaceZMod p d rows)[i.1]'i.2) j := by
  set res := c2FieldRref d rows
  set freeCols := (List.finRange d).filter fun c => !(res.2.1.any (· == c))
  have hns_eq : c2NullspaceZMod p d rows = freeCols.map fun fc c =>
      if c == fc then (1 : ZMod p) else match (List.range res.1).find? fun i =>
        res.2.1.getD i ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt⟩ == c with
      | none => 0 | some rowIdx => -(res.2.2.getD rowIdx (fun _ => 0) fc) := by
    unfold c2NullspaceZMod; simp only [c2RrefZMod_eq_field]; rfl
  have hlen : (c2NullspaceZMod p d rows).length = freeCols.length := by rw [hns_eq, List.length_map]
  have hfc_nd : freeCols.Nodup := (List.nodup_finRange d).filter _
  refine ⟨fun i => v (freeCols[i.1]'(hlen ▸ i.2)), ?_⟩
  let w : Fin d → ZMod p := fun j =>
    v j - ∑ i : Fin (c2NullspaceZMod p d rows).length,
      v (freeCols[i.1]'(hlen ▸ i.2)) * ((c2NullspaceZMod p d rows)[i.1]'i.2) j
  have hw_orth : ∀ row ∈ rows, ∑ j : Fin d, row j * w j = 0 := fun row hrow => by
    have hns_o : ∀ i : Fin (c2NullspaceZMod p d rows).length,
        ∑ j : Fin d, row j * ((c2NullspaceZMod p d rows)[i.1]'i.2) j = 0 := fun i =>
      c2NullspaceZMod_mem_orth rows (List.getElem_mem i.2) row hrow
    calc ∑ j : Fin d, row j * w j
        = (∑ j : Fin d, row j * v j) -
            ∑ i : Fin (c2NullspaceZMod p d rows).length, v (freeCols[i.1]'(hlen ▸ i.2)) *
              ∑ j : Fin d, row j * ((c2NullspaceZMod p d rows)[i.1]'i.2) j := by
          simp_rw [w, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by simp [horth row hrow, hns_o]
  have hw_free : ∀ c : Fin d, c ∉ res.2.1 → w c = 0 := fun c hc => by
    have hcmem : c ∈ freeCols := List.mem_filter.2 ⟨List.mem_finRange c, by
      simp only [Bool.not_eq_true']; exact Bool.eq_false_iff.2 fun h => by
        obtain ⟨x, hx, hxe⟩ := List.any_eq_true.1 h; exact hc (beq_iff_eq.1 hxe ▸ hx)⟩
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hcmem
    have hfk_none : ((List.range res.1).find? fun t =>
        res.2.1.getD t ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) (freeCols[idx]'hidx).isLt⟩ == freeCols[idx]'hidx) = none := by
      rw [List.find?_eq_none]; intro t ht
      have ht' : t < res.2.1.length := (c2FieldRref_inv rows).hlen.symm ▸ (List.mem_range.1 ht)
      rw [List.getD_eq_getElem _ _ ht', beq_iff_eq]; exact fun h => hc (h ▸ List.getElem_mem ht')
    have hsum : ∑ i : Fin (c2NullspaceZMod p d rows).length,
        v (freeCols[i.1]'(hlen ▸ i.2)) * ((c2NullspaceZMod p d rows)[i.1]'i.2) (freeCols[idx]'hidx) =
        v (freeCols[idx]'hidx) := by
      refine (Finset.sum_eq_single ⟨idx, hlen.symm ▸ hidx⟩ (fun i _ hi => ?_)
        (fun h => absurd (Finset.mem_univ _) h)).trans ?_
      · have hne : freeCols[idx]'hidx ≠ freeCols[i.1]'(hlen ▸ i.2) := fun h =>
          hi (Fin.ext (hfc_nd.getElem_inj_iff.1 h).symm)
        have hget : ((c2NullspaceZMod p d rows)[i.1]'i.2) (freeCols[idx]'hidx) = 0 := by
          have hc1 : (c2NullspaceZMod p d rows)[i.1]'i.2 =
              (fun fc c =>
                if c == fc then (1 : ZMod p) else match (List.range res.1).find? fun i =>
                  res.2.1.getD i ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt⟩ == c with
                | none => 0 | some rowIdx => -(res.2.2.getD rowIdx (fun _ => 0) fc)) (freeCols[i.1]'(hlen ▸ i.2)) :=
            Option.some.inj ((List.getElem?_eq_getElem i.2).symm.trans (by
              rw [congrArg (·[i.1]?) hns_eq, List.getElem?_map, List.getElem?_eq_getElem (hlen ▸ i.2)]; rfl))
          rw [hc1]; simp only [beq_iff_eq, hne, ↓reduceIte, hfk_none]
        rw [hget, mul_zero]
      · have hget : ((c2NullspaceZMod p d rows)[idx]'(hlen.symm ▸ hidx)) (freeCols[idx]'hidx) = 1 := by
          have hc1 : (c2NullspaceZMod p d rows)[idx]'(hlen.symm ▸ hidx) =
              (fun fc c =>
                if c == fc then (1 : ZMod p) else match (List.range res.1).find? fun i =>
                  res.2.1.getD i ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt⟩ == c with
                | none => 0 | some rowIdx => -(res.2.2.getD rowIdx (fun _ => 0) fc)) (freeCols[idx]'hidx) :=
            Option.some.inj ((List.getElem?_eq_getElem (hlen.symm ▸ hidx)).symm.trans (by
              rw [congrArg (·[idx]?) hns_eq, List.getElem?_map, List.getElem?_eq_getElem hidx]; rfl))
          rw [hc1]; simp
        rw [hget, mul_one]
    simp only [w, hsum, sub_self]
  have hw0 := c2FieldRref_orth_of_free_zero rows w hw_orth hw_free
  funext j; exact sub_eq_zero.1 (congrFun hw0 j)

lemma c2CoordsInBasisZMod_spec {p d : ℕ} [Fact p.Prime] (basis : List (Fin d → ZMod p))
    (hlin : ∀ cs : Fin basis.length → ZMod p,
      (fun col => ∑ i : Fin basis.length, cs i * (basis.getD i.1 (fun _ => 0)) col) = 0 → cs = 0)
    (v : Fin d → ZMod p) :
    (∀ cs, c2CoordsInBasisZMod p d basis v = some cs →
      cs.length = basis.length ∧
      v = fun col => ∑ i : Fin basis.length, cs.getD i.1 0 * (basis.getD i.1 (fun _ => 0)) col) ∧
    ((∃ cs : Fin basis.length → ZMod p,
      v = fun col => ∑ i : Fin basis.length, cs i * (basis.getD i.1 (fun _ => 0)) col) →
      (c2CoordsInBasisZMod p d basis v).isSome = true) := by
  set k := basis.length
  let augRows : List (Fin (k + 1) → ZMod p) :=
    (List.finRange d).map fun col j => if j.1 < k then basis.getD j.1 (fun _ => 0) col else v col
  set res := c2FieldRref (k + 1) augRows
  have hrref_eq : c2RrefZMod p (k + 1) augRows = res := c2RrefZMod_eq_field augRows
  have hinv := c2FieldRref_inv augRows
  obtain ⟨s, hs_sub, hs_eq⟩ := c2FieldRref_pivs_sublist (List.finRange (k + 1)) augRows
  have hsub : res.2.1.Sublist (List.finRange (k + 1)) := hs_eq.symm ▸ hs_sub
  let lastCol : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  constructor
  · intro cs hcs
    have hcoords_def : c2CoordsInBasisZMod p d basis v =
        if res.1 != k || res.2.1.any (fun c => c.1 == k) then none
        else some ((List.range k).map fun i => res.2.2.getD i (fun _ => 0) lastCol) := by
      unfold c2CoordsInBasisZMod; dsimp only; rw [show c2RrefZMod p (basis.length + 1) _ = res from hrref_eq]
    rw [hcoords_def] at hcs
    split_ifs at hcs with hbad
    simp only [Option.some.injEq] at hcs
    have hbad' : (res.1 != k || res.2.1.any fun c => c.1 == k) = false := Bool.eq_false_iff.2 hbad
    rw [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hbad'
    rcases hbad' with ⟨hrk, hnk⟩
    have hk_nmem : lastCol ∉ res.2.1 := fun h => by
      have h1 : (res.2.1.any fun c => c.1 == k) = true := List.any_eq_true.2 ⟨lastCol, h, beq_self_eq_true k⟩
      rw [hnk] at h1; exact Bool.false_ne_true h1
    have hpiv_pw : List.Pairwise (· < ·) res.2.1 :=
      List.Pairwise.sublist hsub (List.pairwise_iff_getElem.2 fun i j hi hj hij => by simp [hij])
    have hpiv_mono : ∀ {a b} (ha : a < res.2.1.length) (hb : b < res.2.1.length),
        a < b → (res.2.1[a]'ha).1 < (res.2.1[b]'hb).1 := fun ha hb hab =>
      List.pairwise_iff_getElem.1 hpiv_pw _ _ ha hb hab
    have hlen_k : res.2.1.length = k := hinv.hlen.trans hrk
    have hpiv_lt_k : ∀ {i} (hi : i < res.2.1.length), (res.2.1[i]'hi).1 < k := fun {i} hi =>
      Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 (res.2.1[i]'hi).2) fun h =>
        hk_nmem (by rw [← Fin.ext (show (res.2.1[i]'hi).1 = lastCol.1 from h)]; exact List.getElem_mem hi)
    have hge_i : ∀ i (hi : i < k), i ≤ (res.2.1[i]'(hlen_k.symm ▸ hi)).1 := by
      intro i; induction i with
      | zero => intro _; exact Nat.zero_le _
      | succ i ih =>
        intro hi
        have hlt := hpiv_mono (hlen_k.symm ▸ Nat.lt_of_succ_lt hi) (hlen_k.symm ▸ hi) (Nat.lt_succ_self i)
        have hih := ih (Nat.lt_of_succ_lt hi)
        change i + 1 ≤ (res.2.1[i + 1]'(hlen_k.symm ▸ hi)).1
        exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hih hlt)
    have hgap : ∀ d i (hid : i + d < k),
        (res.2.1[i]'(hlen_k.symm ▸ (by omega))).1 + d ≤ (res.2.1[i + d]'(hlen_k.symm ▸ hid)).1 := by
      intro d; induction d with
      | zero => intro i _; simp
      | succ d ih =>
        intro i hid; have h1 := ih i (by omega)
        have h2 := hpiv_mono (hlen_k.symm ▸ (by omega : i + d < k)) (hlen_k.symm ▸ hid) (by omega)
        exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt h1 h2)
    refine ⟨by rw [← hcs, List.length_map, List.length_range], ?_⟩
    funext col
    let w : Fin (k + 1) → ZMod p := fun c =>
      if c == lastCol then 1 else match (List.range res.1).find? fun i => res.2.1.getD i ⟨0, Nat.zero_lt_succ k⟩ == c with
        | none => 0 | some rowIdx => -(res.2.2.getD rowIdx (fun _ => 0) lastCol)
    have hw_mem : w ∈ c2NullspaceZMod p (k + 1) augRows := by
      simp only [c2NullspaceZMod, hrref_eq]
      exact List.mem_map.2 ⟨lastCol, List.mem_filter.2 ⟨List.mem_finRange lastCol, by
        simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
        intro x hx h; exact hk_nmem (h ▸ hx)⟩, rfl⟩
    have hw_orth := c2NullspaceZMod_mem_orth augRows hw_mem _ (List.mem_map.2 ⟨col, List.mem_finRange col, rfl⟩)
    rw [Fin.sum_univ_castSucc] at hw_orth
    have hlast_w : w lastCol = 1 := by simp [w]
    have hlast_eq : Fin.last k = lastCol := rfl
    have hlast_nlt : ¬ lastCol.1 < k := Nat.lt_irrefl k
    simp only [hlast_eq, hlast_nlt, ↓reduceIte, hlast_w, mul_one, Fin.val_castSucc, Fin.is_lt] at hw_orth
    have hsum_eq : ∑ i : Fin k, basis.getD i.1 (fun _ => 0) col * w i.castSucc =
        -(∑ i : Fin k, cs.getD i.1 0 * basis.getD i.1 (fun _ => 0) col) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfk : ((List.range res.1).find? fun t => res.2.1.getD t ⟨0, Nat.zero_lt_succ k⟩ == i.castSucc) = some i.1 := by
        have hi_r : i.1 < res.1 := hrk.symm ▸ i.2
        have hpi : res.2.1[i.1]'(hlen_k.symm ▸ i.2) = i.castSucc := by
          apply Fin.ext
          have h1 := hge_i i.1 i.2
          have h2 := hgap (k - 1 - i.1) i.1 (by omega)
          have hlast_lt : i.1 + (k - 1 - i.1) < res.2.1.length := by omega
          have h3 := hpiv_lt_k hlast_lt
          simp only [Fin.val_castSucc]; omega
        cases hf : (List.range res.1).find? fun t => res.2.1.getD t ⟨0, Nat.zero_lt_succ k⟩ == i.castSucc with
        | none =>
          have hm := List.find?_eq_none.1 hf i.1 (List.mem_range.2 hi_r)
          have hilen : i.1 < res.2.1.length := hlen_k.symm ▸ i.2
          rw [List.getD_eq_getElem _ _ hilen, hpi] at hm; simp at hm
        | some t =>
          have ht := List.mem_range.1 (List.mem_of_find?_eq_some hf)
          have hs := List.find?_some hf; rw [List.getD_eq_getElem _ _ (hinv.hlen.symm ▸ ht), beq_iff_eq] at hs
          exact congrArg some (hinv.hnodup.getElem_inj_iff.1 (hs.trans hpi.symm))
      have hne : i.castSucc ≠ lastCol := Fin.ext_iff.not.2 (Nat.ne_of_lt i.2)
      have hcs_i : cs.getD i.1 0 = res.2.2.getD i.1 (fun _ => 0) lastCol := by
        rw [← hcs, List.getD_eq_getElem _ _ (by simp [i.2]), List.getElem_map, List.getElem_range]
      simp only [w, beq_iff_eq, hne, ↓reduceIte, hfk, hcs_i]; ring
    rw [hsum_eq] at hw_orth; exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact hw_orth)
  · rintro ⟨cs, hveq⟩
    let colsK : List (Fin (k + 1)) := (List.finRange (k + 1)).take k
    have hcols_eq : List.finRange (k + 1) = colsK ++ [lastCol] := List.ext_getElem
      (by simp [colsK]) fun i hi1 _ => by
      by_cases hik : i < k
      · rw [List.getElem_append_left (by simp [colsK, hik])]; simp [colsK]
      · have hieq : i = k := by simp at hi1; omega
        subst hieq; rw [List.getElem_append_right (by simp [colsK])]; simp [colsK, lastCol]
    have hres_eq : res = c2FieldRrefStep (k + 1) (colsK.foldl (c2FieldRrefStep (k + 1)) (0, [], augRows)) lastCol := by
      change (List.finRange (k + 1)).foldl _ _ = _
      rw [hcols_eq, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set resK := colsK.foldl (c2FieldRrefStep (k + 1)) (0, [], augRows)
    have hndK : colsK.Nodup := (List.nodup_finRange (k + 1)).take
    have hinvK := c2FieldRref_foldl_inv colsK [] (0, [], augRows) hndK (fun _ _ => by simp)
      ⟨rfl, List.nodup_nil, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ hc => by simp at hc⟩
    have hinvK' : C2FieldRrefInv colsK resK :=
      ⟨hinvK.hlen, hinvK.hnodup, hinvK.hpiv, fun idx hge hidx c hc hnc =>
        hinvK.htail idx hge hidx c (by simpa [List.mem_append] using List.mem_reverse.2 hc) hnc⟩
    obtain ⟨sK, hsK_sub, hsK_eq⟩ := c2FieldRref_pivs_sublist colsK augRows
    have hpivK_mem : ∀ c ∈ resK.2.1, c ∈ colsK := fun c hc => hsK_sub.subset (hsK_eq ▸ hc)
    have hk_nmemK : lastCol ∉ resK.2.1 := fun h => by
      have hm := List.mem_take_iff_getElem.1 (hpivK_mem lastCol h)
      rcases hm with ⟨i, hi, heq⟩; simp at hi; have := congrArg Fin.val heq; simp [lastCol] at this; omega
    have hrkK : resK.1 = k := by
      by_contra hne
      have hleK : resK.1 ≤ k := by rw [← hinvK'.hlen, hsK_eq]; exact hsK_sub.length_le.trans (by simp [colsK])
      have hltK : resK.1 < k := lt_of_le_of_ne hleK hne
      have hex : ∃ fc : Fin k, fc.castSucc ∉ resK.2.1 := by
        by_contra hall; push Not at hall
        have hsub : (Finset.univ : Finset (Fin k)).image Fin.castSucc ⊆ resK.2.1.toFinset := fun c hc => by
          rcases Finset.mem_image.1 hc with ⟨fc, _, rfl⟩; exact List.mem_toFinset.2 (hall fc)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ (Fin.castSucc_injective k), Finset.card_univ, Fintype.card_fin,
          List.toFinset_card_of_nodup hinvK'.hnodup, hinvK'.hlen] at hle; omega
      obtain ⟨fc, hfc_nmem⟩ := hex
      have hfc_colsK : fc.castSucc ∈ colsK := List.mem_take_iff_getElem.2 ⟨fc.1, by simp [fc.2], Fin.ext (by simp)⟩
      let u : Fin (k + 1) → ZMod p := fun c =>
        if c == fc.castSucc then 1 else match (List.range resK.1).find? fun i =>
            resK.2.1.getD i ⟨0, Nat.zero_lt_succ k⟩ == c with
          | none => 0 | some rowIdx => -(resK.2.2.getD rowIdx (fun _ => 0) fc.castSucc)
      have hu_orthK := c2FieldNullVec_orth_of_inv colsK resK hinvK' hfc_colsK hfc_nmem hpivK_mem
      have hu_orth := c2FieldRref_foldl_back colsK (0, [], augRows) u hu_orthK
      have hu_last : u lastCol = 0 := by
        have hne_f : lastCol ≠ fc.castSucc := Fin.ext_iff.not.2 (Nat.ne_of_gt fc.2)
        cases hf : (List.range resK.1).find? fun i => resK.2.1.getD i ⟨0, Nat.zero_lt_succ k⟩ == lastCol with
        | none => simp only [u, beq_iff_eq, hne_f, ↓reduceIte]; rw [hf]
        | some i0 =>
          have hi0 := List.mem_range.1 (List.mem_of_find?_eq_some hf)
          have hfs := List.find?_some hf
          rw [List.getD_eq_getElem _ _ (hinvK'.hlen ▸ hi0), beq_iff_eq] at hfs
          exact absurd (hfs ▸ List.getElem_mem (hinvK'.hlen ▸ hi0)) hk_nmemK
      have hsum0 : (fun col => ∑ i : Fin k, u i.castSucc * (basis.getD i.1 (fun _ => 0)) col) = 0 := funext fun col => by
        have hr := hu_orth _ (List.mem_map.2 ⟨col, List.mem_finRange col, rfl⟩)
        rw [Fin.sum_univ_castSucc] at hr
        simp only [show Fin.last k = lastCol from rfl, hu_last, mul_zero, add_zero] at hr
        simpa [mul_comm, Fin.is_lt] using hr
      have hu0 := hlin (fun i => u i.castSucc) hsum0
      have hu_fc := congrFun hu0 fc; simp [u] at hu_fc
    have hstep_none : res = resK := by
      rw [hres_eq]; unfold c2FieldRrefStep; dsimp only
      by_contra hne_step
      cases hfind : (resK.2.2.mapIdx fun i row => (i, row)).find? fun pr => decide (resK.1 ≤ pr.1) && decide (pr.2 lastCol ≠ 0) with
      | none => rw [hfind] at hne_step; exact hne_step rfl
      | some pr =>
        have hr_step : res.1 = k + 1 := by
          rw [hres_eq]; unfold c2FieldRrefStep; dsimp only; rw [hfind]; dsimp only; omega
        have hlen_res : res.2.1.length = k + 1 := hinv.hlen.trans hr_step
        have hall_res : ∀ c : Fin (k + 1), c ∈ res.2.1 := fun c => by
          by_contra hnc
          have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
            ⟨Finset.subset_univ res.2.1.toFinset, fun h => hnc (List.mem_toFinset.1 (by rw [h]; exact Finset.mem_univ c))⟩)
          rw [List.toFinset_card_of_nodup hinv.hnodup, hlen_res, Finset.card_univ, Fintype.card_fin] at hlt; omega
        let w0 : Fin (k + 1) → ZMod p := fun j => if hj : j.1 < k then -cs ⟨j.1, hj⟩ else 1
        have hw0_orth : ∀ row ∈ augRows, ∑ j : Fin (k + 1), row j * w0 j = 0 := by
          intro row hrow; rcases List.mem_map.1 hrow with ⟨col, -, rfl⟩
          rw [Fin.sum_univ_castSucc]
          have hlast_val : (if (Fin.last k : Fin (k + 1)).1 < k then basis.getD (Fin.last k).1 (fun _ => 0) col else v col) =
              v col := by simp
          dsimp only; rw [hlast_val]
          have hlast : w0 (Fin.last k) = 1 := by dsimp only [w0]; rw [dite_eq_right (by simp)]
          simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceIte, hlast, mul_one, hveq]
          have hsub : ∑ i : Fin k, basis.getD i.1 (fun _ => 0) col * w0 i.castSucc =
              -(∑ i : Fin k, cs i * basis.getD i.1 (fun _ => 0) col) := by
            rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by simp [w0, i.2, mul_comm]
          rw [hsub, neg_add_cancel]
        have hw0_zero := c2FieldRref_orth_of_free_zero augRows w0 hw0_orth fun c hc => absurd (hall_res c) hc
        have hw0_last := congrFun hw0_zero lastCol; simp [w0, lastCol] at hw0_last
    have hcoords_def : c2CoordsInBasisZMod p d basis v =
        if res.1 != k || res.2.1.any (fun c => c.1 == k) then none
        else some ((List.range k).map fun i => res.2.2.getD i (fun _ => 0) lastCol) := by
      unfold c2CoordsInBasisZMod; dsimp only; rw [show c2RrefZMod p (basis.length + 1) _ = res from hrref_eq]
    rw [hcoords_def]
    have hnone_bad : (res.1 != k || res.2.1.any (fun c => c.1 == k)) = false := by
      rw [hstep_none, Bool.or_eq_false_iff, bne_eq_false_iff_eq]
      refine ⟨hrkK, Bool.eq_false_iff.2 fun h => ?_⟩
      obtain ⟨c, hc, hce⟩ := List.any_eq_true.1 h
      have hce' : c.1 = lastCol.1 := beq_iff_eq.1 hce
      exact hk_nmemK ((Fin.ext hce') ▸ hc)
    rw [hnone_bad]; simp


end

end GaloisGroups.E2E.Primitive.PhaseC_HA
