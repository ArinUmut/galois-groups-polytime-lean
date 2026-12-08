import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.Defs

/-!
# Shared Even-Characteristic Orthogonal `K_{SN}` Bridge: Computable RREF and Row Selection
(`OuterShared.Orth2fKSN.RREF`)

This module implements computable Gauss–Jordan row-echelon selection (`rrefSelect`) parameterized by
computable field operations `EffFieldOps K`, together with concrete instantiations over:

1. `ℚ` (`selectIndepRowsQ`, `selectIndepRowsInt`, `matRankQ`, `detQ`), and
2. the cyclotomic quotient `ℚ[T]/(ψ(T))` (`polyDivModQ`, `polyExtGcdQ`, `polyModInvQ`,
   `selectIndepRowsCyc`, `matRankCyc`).

The main soundness theorem (`rrefSelect_sound`) proves that for any sound embedding
`embed : K → F` into a field `F`, the selected rows are `F`-linearly independent and span the same
subspace of `Fin n → F` as the full input list.
-/

set_option autoImplicit false

open scoped BigOperators
open Polynomial

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

/-! ## 1. Generic Computable RREF over Effective Field Operations -/

section GenericRREF

/-- Computable field arithmetic over an explicit representation type `K`. -/
structure EffFieldOps (K : Type*) where
  zero : K
  one : K
  add : K → K → K
  sub : K → K → K
  mul : K → K → K
  inv : K → K
  isZero : K → Bool

/-- Soundness of `EffFieldOps K` with respect to an embedding `embed : K → F` into a field `F`. -/
structure EffFieldSound {K F : Type*} [Field F] (ops : EffFieldOps K) (embed : K → F) : Prop where
  embed_zero : embed ops.zero = 0
  embed_one : embed ops.one = 1
  embed_add : ∀ x y, embed (ops.add x y) = embed x + embed y
  embed_sub : ∀ x y, embed (ops.sub x y) = embed x - embed y
  embed_mul : ∀ x y, embed (ops.mul x y) = embed x * embed y
  isZero_iff : ∀ x, ops.isZero x = true ↔ embed x = 0
  embed_inv : ∀ x, ops.isZero x = false → embed (ops.inv x) = (embed x)⁻¹

variable {K : Type*}

/-- Pad or truncate a row to exact length `n`. -/
def normRowLen (ops : EffFieldOps K) (n : ℕ) (r : List K) : List K :=
  (List.range n).map fun j => r.getD j ops.zero

@[simp] theorem normRowLen_length (ops : EffFieldOps K) (n : ℕ) (r : List K) :
    (normRowLen ops n r).length = n := by
  simp [normRowLen]

theorem normRowLen_getD (ops : EffFieldOps K) (n : ℕ) (r : List K) {j : ℕ} (hj : j < n) :
    (normRowLen ops n r).getD j ops.zero = r.getD j ops.zero := by
  simp [normRowLen, hj]

/-- Subtract `c * e` from `v` componentwise. -/
def rowSubMul (ops : EffFieldOps K) (c : K) (v e : List K) : List K :=
  if ops.isZero c then v else List.zipWith (fun a b => ops.sub a (ops.mul c b)) v e

theorem rowSubMul_length (ops : EffFieldOps K) (c : K) {v e : List K} (hv : v.length = e.length) :
    (rowSubMul ops c v e).length = v.length := by
  unfold rowSubMul
  split_ifs
  · rfl
  · simp [hv]

theorem rowSubMul_getD (ops : EffFieldOps K) (c : K) {v e : List K} (hv : v.length = e.length)
    {j : ℕ} (hj : j < v.length) :
    (rowSubMul ops c v e).getD j ops.zero =
      if ops.isZero c then v.getD j ops.zero
      else ops.sub (v.getD j ops.zero) (ops.mul c (e.getD j ops.zero)) := by
  unfold rowSubMul
  split_ifs with hz
  · rfl
  · have hje : j < e.length := hv ▸ hj
    simp [hj, hje]

/-- Scale a row by `c` componentwise. -/
def rowScale (ops : EffFieldOps K) (c : K) (v : List K) : List K :=
  v.map fun x => ops.mul c x

@[simp] theorem rowScale_length (ops : EffFieldOps K) (c : K) (v : List K) :
    (rowScale ops c v).length = v.length := by
  simp [rowScale]

theorem rowScale_getD (ops : EffFieldOps K) (c : K) (v : List K) {j : ℕ} (hj : j < v.length) :
    (rowScale ops c v).getD j ops.zero = ops.mul c (v.getD j ops.zero) := by
  simp [rowScale, hj]

/-- Eliminate existing pivot columns from a candidate row `v`. -/
def reduceVec (ops : EffFieldOps K) (v : List K) : List ℕ → List (List K) → List K
  | [], _ => v
  | _, [] => v
  | p :: ps, e :: es =>
    let c := v.getD p ops.zero
    reduceVec ops (rowSubMul ops c v e) ps es

theorem reduceVec_length (ops : EffFieldOps K) (n : ℕ) (v : List K) (hv : v.length = n)
    (ps : List ℕ) (es : List (List K)) (hes : ∀ e ∈ es, e.length = n) :
    (reduceVec ops v ps es).length = n := by
  induction ps generalizing v es with
  | nil => simpa [reduceVec] using hv
  | cons p ps ih =>
    cases es with
    | nil => simpa [reduceVec] using hv
    | cons e es =>
      simp only [reduceVec]
      apply ih
      · rw [rowSubMul_length ops _ (hv.trans (hes e (by simp)).symm), hv]
      · intro e' he'; exact hes e' (by simp [he'])

/-- Internal state of Gauss–Jordan row selection. -/
structure RREFState (K : Type*) where
  selected : List ℕ
  pivots : List ℕ
  echelon : List (List K)

/-- One step of Gauss–Jordan row selection on `(idx, row)`. -/
def rrefStep (ops : EffFieldOps K) (n : ℕ) (st : RREFState K) (idx : ℕ) (row : List K) :
    RREFState K :=
  let v0 := normRowLen ops n row
  let v' := reduceVec ops v0 st.pivots st.echelon
  match (List.range n).find? (fun j => !(ops.isZero (v'.getD j ops.zero))) with
  | none => st
  | some jNew =>
    let invP := ops.inv (v'.getD jNew ops.zero)
    let eNew := rowScale ops invP v'
    let echelon' := st.echelon.map fun e =>
      let c := e.getD jNew ops.zero
      rowSubMul ops c e eNew
    { selected := st.selected ++ [idx]
      pivots := st.pivots ++ [jNew]
      echelon := echelon' ++ [eNew] }

/-- Fold `rrefStep` across `rows` starting at index `idx`. -/
def rrefSelectAux (ops : EffFieldOps K) (n : ℕ) :
    ℕ → List (List K) → RREFState K → RREFState K
  | _, [], st => st
  | idx, r :: rs, st => rrefSelectAux ops n (idx + 1) rs (rrefStep ops n st idx r)

/-- Select indices of linearly independent rows spanning the row space of `rows` (over `n`
columns). -/
def rrefSelect (ops : EffFieldOps K) (n : ℕ) (rows : List (List K)) : List ℕ :=
  (rrefSelectAux ops n 0 rows ⟨[], [], []⟩).selected

/-- Return the selected independent rows directly. -/
def rrefSelectRows (ops : EffFieldOps K) (n : ℕ) (rows : List (List K)) : List (List K) :=
  (rrefSelect ops n rows).map fun i => normRowLen ops n (rows.getD i [])

end GenericRREF

/-! ## 2. Soundness Proofs for `rrefSelect` -/

section GenericRREFSound

variable {K F : Type*} [Field F]

/-- Embed a `List K` row into `Fin n → F`. -/
def rowVec (ops : EffFieldOps K) (embed : K → F) (n : ℕ) (r : List K) : Fin n → F :=
  fun j => embed (r.getD j.1 ops.zero)

omit [Field F] in
theorem rowVec_normRowLen (ops : EffFieldOps K) (embed : K → F) (n : ℕ) (r : List K) :
    rowVec ops embed n (normRowLen ops n r) = rowVec ops embed n r := by
  ext j
  simp [rowVec, normRowLen, j.2]

theorem rowVec_rowSubMul (ops : EffFieldOps K) (embed : K → F)
    (hs : EffFieldSound ops embed) (n : ℕ) (c : K) {v e : List K}
    (hv : v.length = n) (he : e.length = n) :
    rowVec ops embed n (rowSubMul ops c v e) =
      rowVec ops embed n v - embed c • rowVec ops embed n e := by
  ext j
  simp only [rowVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [rowSubMul_getD ops c (hv.trans he.symm) (hv ▸ j.2)]
  split_ifs with hcz
  · have hc0 : embed c = 0 := (hs.isZero_iff c).1 hcz
    simp [hc0]
  · rw [hs.embed_sub, hs.embed_mul]

theorem rowVec_rowScale (ops : EffFieldOps K) (embed : K → F)
    (hs : EffFieldSound ops embed) (n : ℕ) (c : K) {v : List K} (hv : v.length = n) :
    rowVec ops embed n (rowScale ops c v) = embed c • rowVec ops embed n v := by
  ext j
  simp only [rowVec, Pi.smul_apply, smul_eq_mul]
  rw [rowScale_getD ops c v (hv ▸ j.2), hs.embed_mul]

/-- The span of a list of rows in `Fin n → F`. -/
def rowSpan (ops : EffFieldOps K) (embed : K → F) (n : ℕ) (es : List (List K)) :
    Submodule F (Fin n → F) :=
  Submodule.span F (Set.range fun i : Fin es.length => rowVec ops embed n es[i])

theorem rowVec_mem_rowSpan {ops : EffFieldOps K} {embed : K → F} {n : ℕ}
    {es : List (List K)} {e : List K} (he : e ∈ es) :
    rowVec ops embed n e ∈ rowSpan ops embed n es := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
  exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

theorem rowSpan_mono {ops : EffFieldOps K} {embed : K → F} {n : ℕ}
    {es₁ es₂ : List (List K)} (hsub : ∀ e ∈ es₁, rowVec ops embed n e ∈ rowSpan ops embed n es₂) :
    rowSpan ops embed n es₁ ≤ rowSpan ops embed n es₂ := by
  rw [rowSpan, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact hsub _ (List.getElem_mem _)

theorem rowSpan_append_singleton (ops : EffFieldOps K) (embed : K → F) (n : ℕ)
    (es : List (List K)) (e : List K) :
    rowSpan ops embed n (es ++ [e]) =
      Submodule.span F (insert (rowVec ops embed n e)
        (Set.range fun i : Fin es.length => rowVec ops embed n es[i])) := by
  simp only [rowSpan]
  congr 1
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff]
  constructor
  · rintro ⟨⟨i, hi⟩, rfl⟩
    have hi' : i < es.length + 1 := by simpa using hi
    by_cases hlt : i < es.length
    · right; exact ⟨⟨i, hlt⟩, by simp [List.getElem_append_left hlt]⟩
    · have heq : i = es.length := by omega
      left; subst heq; simp
  · rintro (rfl | ⟨⟨i, hi⟩, rfl⟩)
    · exact ⟨⟨es.length, by simp⟩, by simp⟩
    · exact ⟨⟨i, by simp; omega⟩, by simp [List.getElem_append_left hi]⟩

/-- Elimination via `reduceVec` preserves any column in which all echelon rows vanish, kills all
pivot columns, and stays within `rowSpan`. -/
theorem reduceVec_spec (ops : EffFieldOps K) (embed : K → F) (hs : EffFieldSound ops embed)
    (n : ℕ) :
    ∀ (ps : List ℕ) (es : List (List K)) (v : List K),
      v.length = n → ps.length = es.length →
      (∀ e ∈ es, e.length = n) → (∀ p ∈ ps, p < n) →
      (∀ (r s : Fin ps.length),
        embed ((es.getD r.1 []).getD (ps.getD s.1 0) ops.zero) = if r.1 = s.1 then 1 else 0) →
      (rowVec ops embed n v - rowVec ops embed n (reduceVec ops v ps es) ∈
        rowSpan ops embed n es) ∧
      (∀ (q : ℕ) (hq : q < n), (∀ e ∈ es, embed (e.getD q ops.zero) = 0) →
        rowVec ops embed n (reduceVec ops v ps es) ⟨q, hq⟩ = rowVec ops embed n v ⟨q, hq⟩) ∧
      (∀ s : ℕ, s < ps.length →
        embed ((reduceVec ops v ps es).getD (ps.getD s 0) ops.zero) = 0) := by
  intro ps
  induction ps with
  | nil =>
    intro es v _ hlen _ _ _
    cases es with
    | nil => refine ⟨by simp [reduceVec], fun q hq _ => by simp [reduceVec], fun s hsp => by simp at hsp⟩
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    intro es v hv hlen hes hps hrref
    cases es with
    | nil => simp at hlen
    | cons e es =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have he_len : e.length = n := hes e (by simp)
      have hes' : ∀ e' ∈ es, e'.length = n := fun e' he' => hes e' (by simp [he'])
      have hp_lt : p < n := hps p (by simp)
      have hps' : ∀ p' ∈ ps, p' < n := fun p' hp' => hps p' (by simp [hp'])
      have hrref' : ∀ (r s : Fin ps.length),
          embed ((es.getD r.1 []).getD (ps.getD s.1 0) ops.zero) =
            if r.1 = s.1 then 1 else 0 := fun r s => by
        simpa using hrref ⟨r.1 + 1, by simp [r.2]⟩ ⟨s.1 + 1, by simp [s.2]⟩
      let c := v.getD p ops.zero
      let v1 := rowSubMul ops c v e
      have hv1_len : v1.length = n := by rw [rowSubMul_length ops c (hv.trans he_len.symm), hv]
      have hv1_diff : rowVec ops embed n v - rowVec ops embed n v1 ∈
          rowSpan ops embed n (e :: es) := by
        rw [rowVec_rowSubMul ops embed hs n c hv he_len, sub_sub_cancel]
        exact Submodule.smul_mem _ _ (rowVec_mem_rowSpan (by simp))
      have h_es_at_p : ∀ e' ∈ es, embed (e'.getD p ops.zero) = 0 := by
        intro e' he'
        obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 he'
        simpa [List.getD_eq_getElem, hr] using hrref ⟨r + 1, by simp [hlen, hr]⟩ ⟨0, by simp⟩
      have hv1_at_p : embed (v1.getD p ops.zero) = 0 := by
        have h := congrFun (rowVec_rowSubMul ops embed hs n c hv he_len) ⟨p, hp_lt⟩
        have hep : embed (e.getD p ops.zero) = 1 := by simpa using hrref ⟨0, by simp⟩ ⟨0, by simp⟩
        change embed (v1.getD p ops.zero) = embed (v.getD p ops.zero) - embed c * embed (e.getD p ops.zero) at h
        rw [h, hep, mul_one, sub_self]
      obtain ⟨ih_span, ih_zero, ih_piv⟩ := ih es v1 hv1_len hlen hes' hps' hrref'
      refine ⟨?_, ?_, ?_⟩
      · have hspan_mono : rowSpan ops embed n es ≤ rowSpan ops embed n (e :: es) :=
          rowSpan_mono fun e' he' => rowVec_mem_rowSpan (by simp [he'])
        have htot : rowVec ops embed n v - rowVec ops embed n (reduceVec ops v1 ps es) =
            (rowVec ops embed n v - rowVec ops embed n v1) +
            (rowVec ops embed n v1 - rowVec ops embed n (reduceVec ops v1 ps es)) := by ring
        simpa [reduceVec, c, v1, htot] using Submodule.add_mem _ hv1_diff (hspan_mono ih_span)
      · intro q hq hq0
        have heq0 : embed (e.getD q ops.zero) = 0 := hq0 e (by simp)
        have hq0' : ∀ e' ∈ es, embed (e'.getD q ops.zero) = 0 := fun e' he' => hq0 e' (by simp [he'])
        have hstep := congrFun (rowVec_rowSubMul ops embed hs n c hv he_len) ⟨q, hq⟩
        change rowVec ops embed n v1 ⟨q, hq⟩ =
          rowVec ops embed n v ⟨q, hq⟩ - embed c * embed (e.getD q ops.zero) at hstep
        rw [heq0, mul_zero, sub_zero] at hstep
        dsimp only [reduceVec, c]
        rw [ih_zero q hq hq0', hstep]
      · intro s hsp; dsimp only [reduceVec, c]
        cases s with
        | zero => exact (ih_zero p hp_lt h_es_at_p).trans hv1_at_p
        | succ s' => exact ih_piv s' (Nat.succ_lt_succ_iff.1 hsp)

/-- Invariant maintained by `rrefSelectAux` across a prefix of `rows`. -/
structure RREFInv (ops : EffFieldOps K) (embed : K → F) (n : ℕ)
    (rows : List (List K)) (pref : List (List K)) (st : RREFState K) : Prop where
  len_sel : st.selected.length = st.pivots.length
  len_ech : st.echelon.length = st.pivots.length
  sel_lt : ∀ i ∈ st.selected, i < pref.length
  sel_nodup : st.selected.Nodup
  piv_lt : ∀ p ∈ st.pivots, p < n
  piv_nodup : st.pivots.Nodup
  ech_len : ∀ e ∈ st.echelon, e.length = n
  ech_rref : ∀ (r s : Fin st.pivots.length),
    embed ((st.echelon.getD r.1 []).getD (st.pivots.getD s.1 0) ops.zero) =
      if r.1 = s.1 then 1 else 0
  span_eq : rowSpan ops embed n st.echelon =
    Submodule.span F (Set.range fun i : Fin st.selected.length =>
      rowVec ops embed n (rows.getD (st.selected[i]) []))
  covered : ∀ r ∈ pref, rowVec ops embed n r ∈ rowSpan ops embed n st.echelon
  linIndep : LinearIndependent F fun i : Fin st.selected.length =>
    rowVec ops embed n (rows.getD (st.selected[i]) [])

theorem rrefInv_empty (ops : EffFieldOps K) (embed : K → F) (n : ℕ) (rows : List (List K)) :
    RREFInv ops embed n rows [] ⟨[], [], []⟩ where
  len_sel := rfl
  len_ech := rfl
  sel_lt := by simp
  sel_nodup := List.nodup_nil
  piv_lt := by simp
  piv_nodup := List.nodup_nil
  ech_len := by simp
  ech_rref := fun ⟨r, hr⟩ => False.elim (Nat.not_lt_zero r hr)
  span_eq := by simp only [rowSpan, List.length_nil]; congr 1; ext x; simp
  covered := by simp
  linIndep := by
    have : IsEmpty (Fin ([] : List ℕ).length) := Fin.isEmpty
    exact linearIndependent_empty_type

theorem rowSpan_echelon_eval_pivot (ops : EffFieldOps K) (embed : K → F) (n : ℕ)
    (ps : List ℕ) (es : List (List K)) (hlen : ps.length = es.length)
    (hps : ∀ p ∈ ps, p < n)
    (hrref : ∀ (r s : Fin ps.length),
      embed ((es.getD r.1 []).getD (ps.getD s.1 0) ops.zero) = if r.1 = s.1 then 1 else 0)
    {u : Fin n → F} (hu : u ∈ rowSpan ops embed n es)
    (h0 : ∀ s : Fin ps.length, u ⟨ps[s], hps _ (List.getElem_mem _)⟩ = 0) :
    u = 0 := by
  rw [rowSpan, Submodule.mem_span_range_iff_exists_fun] at hu
  obtain ⟨c, rfl⟩ := hu
  have hc0 : ∀ r : Fin es.length, c r = 0 := fun r => by
    have hrp : r.1 < ps.length := by omega
    let s : Fin ps.length := ⟨r.1, hrp⟩
    have hs := h0 s
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rowVec] at hs
    have hsum : (∑ i : Fin es.length, c i * embed (es[i].getD ps[s] ops.zero)) = c r := by
      rw [Finset.sum_eq_single r]
      · have hr1 : embed (es[r.1].getD ps[s.1] ops.zero) = 1 := by
          have h := hrref ⟨r.1, hrp⟩ s
          simp only [List.getD_eq_getElem, r.2, s.2] at h
          dsimp only [s] at h
          simpa using h
        change c r * embed (es[r.1].getD ps[s.1] ops.zero) = c r
        rw [hr1, mul_one]
      · intro i _ hne
        have hip : i.1 < ps.length := by omega
        have hne' : i.1 ≠ s.1 := fun h => hne (Fin.ext h)
        have hri : embed (es[i.1].getD ps[s.1] ops.zero) = 0 := by
          have h := hrref ⟨i.1, hip⟩ s
          simp only [List.getD_eq_getElem, i.2, s.2, hne', ↓reduceIte] at h
          exact h
        change c i * embed (es[i.1].getD ps[s.1] ops.zero) = 0
        rw [hri, mul_zero]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [hs] at hsum
    exact hsum.symm
  simp [hc0]

theorem rrefStep_inv (ops : EffFieldOps K) (embed : K → F) (hs : EffFieldSound ops embed)
    (n : ℕ) (rows pref : List (List K)) (row : List K) (st : RREFState K)
    (hrow : rows.getD pref.length [] = row)
    (hinv : RREFInv ops embed n rows pref st) :
    RREFInv ops embed n rows (pref ++ [row]) (rrefStep ops n st pref.length row) := by
  let v0 := normRowLen ops n row
  let v' := reduceVec ops v0 st.pivots st.echelon
  have hv0_len : v0.length = n := normRowLen_length ops n row
  have hv'_len : v'.length = n :=
    reduceVec_length ops n v0 hv0_len st.pivots st.echelon hinv.ech_len
  obtain ⟨hv_diff, _, hv_piv⟩ :=
    reduceVec_spec ops embed hs n st.pivots st.echelon v0 hv0_len hinv.len_ech.symm
      hinv.ech_len hinv.piv_lt hinv.ech_rref
  have hv0_vec : rowVec ops embed n v0 = rowVec ops embed n row := rowVec_normRowLen ops embed n row
  unfold rrefStep
  dsimp only
  cases hfind : (List.range n).find? (fun j => !(ops.isZero (v'.getD j ops.zero))) with
  | none =>
    have hv'_zero : rowVec ops embed n v' = 0 := by
      ext j
      have hnone := List.find?_eq_none.1 hfind j.1 (List.mem_range.2 j.2)
      exact (hs.isZero_iff _).1 (by cases hz : ops.isZero (v'.getD j.1 ops.zero) <;> simp_all)
    have hrow_cov : rowVec ops embed n row ∈ rowSpan ops embed n st.echelon := by
      rw [← hv0_vec]
      simpa [v', v0, hv'_zero] using hv_diff
    refine
      { len_sel := hinv.len_sel, len_ech := hinv.len_ech
        sel_lt := fun i hi => by have := hinv.sel_lt i hi; simp; omega
        sel_nodup := hinv.sel_nodup, piv_lt := hinv.piv_lt, piv_nodup := hinv.piv_nodup
        ech_len := hinv.ech_len, ech_rref := hinv.ech_rref, span_eq := hinv.span_eq
        covered := fun r hr => by
          rcases List.mem_append.1 hr with hr | hr
          · exact hinv.covered r hr
          · rw [List.mem_singleton.1 hr]; exact hrow_cov
        linIndep := hinv.linIndep }
  | some jNew =>
    have hj_lt : jNew < n := List.mem_range.1 (List.mem_of_find?_eq_some hfind)
    have hp_nz_b : ops.isZero (v'.getD jNew ops.zero) = false := by
      simpa using List.find?_some hfind
    have hp_nz : embed (v'.getD jNew ops.zero) ≠ 0 := fun h0 => by
      have := (hs.isZero_iff _).2 h0; rw [hp_nz_b] at this; exact Bool.false_ne_true this
    have hj_fresh : jNew ∉ st.pivots := by
      intro hmem
      obtain ⟨s, hs_lt, rfl⟩ := List.mem_iff_getElem.1 hmem
      have h0 := hv_piv s hs_lt
      simp only [List.getD_eq_getElem, hs_lt] at h0
      exact hp_nz h0
    have hrow_notin : rowVec ops embed n row ∉ rowSpan ops embed n st.echelon := by
      intro hmem
      have hv'_in : rowVec ops embed n v' ∈ rowSpan ops embed n st.echelon := by
        have h1 : rowVec ops embed n v0 ∈ rowSpan ops embed n st.echelon := hv0_vec ▸ hmem
        have h2 := Submodule.sub_mem _ h1 hv_diff
        have h3 : rowVec ops embed n v0 - (rowVec ops embed n v0 - rowVec ops embed n v') =
            rowVec ops embed n v' := by ring
        rwa [h3] at h2
      have hv'_0 := rowSpan_echelon_eval_pivot ops embed n st.pivots st.echelon hinv.len_ech.symm
        hinv.piv_lt hinv.ech_rref hv'_in fun s => by
          simpa [rowVec, v', v0, List.getD_eq_getElem, s.2] using hv_piv s.1 s.2
      exact hp_nz (congrFun hv'_0 ⟨jNew, hj_lt⟩)
    let invP := ops.inv (v'.getD jNew ops.zero)
    let eNew := rowScale ops invP v'
    let echelon' := st.echelon.map fun e => rowSubMul ops (e.getD jNew ops.zero) e eNew
    have heNew_len : eNew.length = n := by simp [eNew, hv'_len]
    have heNew_vec : rowVec ops embed n eNew = embed invP • rowVec ops embed n v' :=
      rowVec_rowScale ops embed hs n invP hv'_len
    have heNew_piv : embed invP * embed (v'.getD jNew ops.zero) = 1 := by
      rw [hs.embed_inv _ hp_nz_b, inv_mul_cancel₀ hp_nz]
    have heNew_at_new : embed (eNew.getD jNew ops.zero) = 1 := by
      have h := congrFun heNew_vec ⟨jNew, hj_lt⟩
      change embed (eNew.getD jNew ops.zero) = embed invP * embed (v'.getD jNew ops.zero) at h
      exact h.trans heNew_piv
    have heNew_at_old : ∀ s : Fin st.pivots.length,
        embed (eNew.getD (st.pivots.getD s.1 0) ops.zero) = 0 := fun s => by
      have hp_lt := hinv.piv_lt _ (List.getElem_mem s.2)
      have h := congrFun heNew_vec ⟨st.pivots[s.1], hp_lt⟩
      have h0 := hv_piv s.1 s.2
      simp only [List.getD_eq_getElem, s.2] at h0 ⊢
      change embed (eNew.getD st.pivots[s.1] ops.zero) = embed invP * embed (v'.getD st.pivots[s.1] ops.zero) at h
      rw [h, h0, mul_zero]
    have hech'_len_eq : echelon'.length = st.pivots.length := by simp [echelon', hinv.len_ech]
    have hech_len_tot : ∀ e ∈ echelon' ++ [eNew], e.length = n := by
      intro e he
      rcases List.mem_append.1 he with he | he
      · obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        rw [rowSubMul_length ops _ ((hinv.ech_len e0 he0).trans heNew_len.symm)]
        exact hinv.ech_len e0 he0
      · rw [List.mem_singleton.1 he]; exact heNew_len
    have h_rref_new : ∀ (r s : Fin (st.pivots ++ [jNew]).length),
        embed (((echelon' ++ [eNew]).getD r.1 []).getD ((st.pivots ++ [jNew]).getD s.1 0) ops.zero) =
          if r.1 = s.1 then 1 else 0 := by
      intro r s
      have hr_lt : r.1 < st.pivots.length + 1 := by simpa using r.2
      have hs_lt : s.1 < st.pivots.length + 1 := by simpa using s.2
      have get_ech_lt : ∀ {k} (hk : k < st.pivots.length),
          (echelon' ++ [eNew]).getD k [] =
            rowSubMul ops (st.echelon[k]'(hinv.len_ech ▸ hk) |>.getD jNew ops.zero)
              (st.echelon[k]'(hinv.len_ech ▸ hk)) eNew := fun {k} hk => by
        have hk1 : k < (echelon' ++ [eNew]).length := by simp [hech'_len_eq]; omega
        have hk2 : k < echelon'.length := hech'_len_eq ▸ hk
        rw [List.getD_eq_getElem _ _ hk1, List.getElem_append_left hk2]
        simp [echelon']
      have get_ech_end : (echelon' ++ [eNew]).getD st.pivots.length [] = eNew := by
        have hk1 : st.pivots.length < (echelon' ++ [eNew]).length := by simp [hech'_len_eq]
        rw [List.getD_eq_getElem _ _ hk1, List.getElem_append_right (by omega)]
        simp [hech'_len_eq]
      have get_piv_lt : ∀ {k} (hk : k < st.pivots.length),
          (st.pivots ++ [jNew]).getD k 0 = st.pivots.getD k 0 := fun {k} hk => by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hk,
          List.getD_eq_getElem _ _ hk]
      have get_piv_end : (st.pivots ++ [jNew]).getD st.pivots.length 0 = jNew := by
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by omega)]
        simp
      by_cases hrl : r.1 < st.pivots.length <;> by_cases hsl : s.1 < st.pivots.length
      · rw [get_ech_lt hrl, get_piv_lt hsl]
        have hr_ech : r.1 < st.echelon.length := hinv.len_ech ▸ hrl
        have hp_s_lt : st.pivots.getD s.1 0 < n := by
          simpa [List.getD_eq_getElem, hsl] using hinv.piv_lt _ (List.getElem_mem hsl)
        have hvec := congrFun (rowVec_rowSubMul ops embed hs n
          (st.echelon[r.1].getD jNew ops.zero)
          (hinv.ech_len _ (List.getElem_mem hr_ech)) heNew_len) ⟨st.pivots.getD s.1 0, hp_s_lt⟩
        have h_old := hinv.ech_rref ⟨r.1, hrl⟩ ⟨s.1, hsl⟩
        have h_en := heNew_at_old ⟨s.1, hsl⟩
        change embed ((rowSubMul ops (st.echelon[r.1].getD jNew ops.zero) st.echelon[r.1] eNew).getD
          (st.pivots.getD s.1 0) ops.zero) =
          embed (st.echelon[r.1].getD (st.pivots.getD s.1 0) ops.zero) -
            embed (st.echelon[r.1].getD jNew ops.zero) *
              embed (eNew.getD (st.pivots.getD s.1 0) ops.zero) at hvec
        rw [h_en, mul_zero, sub_zero] at hvec
        rw [hvec]; simpa [List.getD_eq_getElem, hr_ech] using h_old
      · have hseq : s.1 = st.pivots.length := by omega
        rw [get_ech_lt hrl, hseq, get_piv_end]
        have hr_ech : r.1 < st.echelon.length := hinv.len_ech ▸ hrl
        have hvec := congrFun (rowVec_rowSubMul ops embed hs n
          (st.echelon[r.1].getD jNew ops.zero)
          (hinv.ech_len _ (List.getElem_mem hr_ech)) heNew_len) ⟨jNew, hj_lt⟩
        change embed ((rowSubMul ops (st.echelon[r.1].getD jNew ops.zero) st.echelon[r.1] eNew).getD
          jNew ops.zero) = embed (st.echelon[r.1].getD jNew ops.zero) -
            embed (st.echelon[r.1].getD jNew ops.zero) * embed (eNew.getD jNew ops.zero) at hvec
        rw [heNew_at_new, mul_one, sub_self] at hvec
        have hne : r.1 ≠ st.pivots.length := by omega
        simp only [hne, ↓reduceIte]
        exact hvec
      · have hreq : r.1 = st.pivots.length := by omega
        rw [hreq, get_ech_end, get_piv_lt hsl]
        have hne : st.pivots.length ≠ s.1 := by omega
        simp only [hne, ↓reduceIte]
        exact heNew_at_old ⟨s.1, hsl⟩
      · have hreq : r.1 = st.pivots.length := by omega
        have hseq : s.1 = st.pivots.length := by omega
        rw [hreq, get_ech_end, hseq, get_piv_end]
        simp only [↓reduceIte]
        exact heNew_at_new
    have hspan_ech : rowSpan ops embed n (echelon' ++ [eNew]) =
        rowSpan ops embed n (st.echelon ++ [row]) := by
      have hv'_in_new : rowVec ops embed n v' ∈ rowSpan ops embed n (st.echelon ++ [row]) := by
        rw [rowSpan_append_singleton]
        have hdiff_in : rowVec ops embed n v0 - rowVec ops embed n v' ∈
            Submodule.span F (insert (rowVec ops embed n row)
              (Set.range fun i : Fin st.echelon.length => rowVec ops embed n st.echelon[i])) :=
          Submodule.span_mono (Set.subset_insert _ _) hv_diff
        have h0 : rowVec ops embed n v0 - (rowVec ops embed n v0 - rowVec ops embed n v') =
            rowVec ops embed n v' := by ring
        rw [← h0]
        exact Submodule.sub_mem _ (hv0_vec ▸ Submodule.subset_span (Set.mem_insert _ _)) hdiff_in
      have heNew_in_new : rowVec ops embed n eNew ∈ rowSpan ops embed n (st.echelon ++ [row]) := by
        rw [heNew_vec]; exact Submodule.smul_mem _ _ hv'_in_new
      have hrow_in_ech' : rowVec ops embed n row ∈ rowSpan ops embed n (st.echelon ++ [eNew]) := by
        have hinv_inv : embed invP ≠ 0 := fun h0 =>
          one_ne_zero (by have := heNew_piv; rw [h0, zero_mul] at this; exact this.symm)
        have hv'_in : rowVec ops embed n v' ∈ rowSpan ops embed n (st.echelon ++ [eNew]) := by
          have h1 : (embed invP)⁻¹ • rowVec ops embed n eNew = rowVec ops embed n v' := by
            rw [heNew_vec, smul_smul, inv_mul_cancel₀ hinv_inv, one_smul]
          rw [← h1]
          exact Submodule.smul_mem _ _ (rowVec_mem_rowSpan (by simp))
        have hv_diff_in : rowVec ops embed n v0 - rowVec ops embed n v' ∈
            rowSpan ops embed n (st.echelon ++ [eNew]) :=
          rowSpan_mono (fun e he => rowVec_mem_rowSpan (by simp [he])) hv_diff
        simpa [hv0_vec] using Submodule.add_mem _ hv_diff_in hv'_in
      have h1 : rowSpan ops embed n (st.echelon ++ [eNew]) =
          rowSpan ops embed n (st.echelon ++ [row]) := by
        apply le_antisymm
        · rw [rowSpan_append_singleton, Submodule.span_le]
          rintro x (rfl | ⟨i, rfl⟩); exact heNew_in_new; exact rowVec_mem_rowSpan (by simp)
        · rw [rowSpan_append_singleton, Submodule.span_le]
          rintro x (rfl | ⟨i, rfl⟩); exact hrow_in_ech'; exact rowVec_mem_rowSpan (by simp)
      rw [← h1]
      apply le_antisymm
      · rw [rowSpan_append_singleton, Submodule.span_le]
        rintro x (rfl | ⟨i, rfl⟩)
        · exact rowVec_mem_rowSpan (by simp)
        · have hi_ech : i.1 < st.echelon.length := by
            have := i.2; simp only [echelon', List.length_map] at this; exact this
          change rowVec ops embed n (echelon'[i.1]) ∈ _
          simp only [echelon', List.getElem_map]
          rw [rowVec_rowSubMul ops embed hs n _ (hinv.ech_len _ (List.getElem_mem hi_ech)) heNew_len]
          exact Submodule.sub_mem _ (rowVec_mem_rowSpan (by simp))
            (Submodule.smul_mem _ _ (rowVec_mem_rowSpan (by simp)))
      · rw [rowSpan_append_singleton, Submodule.span_le]
        rintro x (rfl | ⟨i, rfl⟩)
        · exact rowVec_mem_rowSpan (by simp)
        · have hsub := rowVec_rowSubMul ops embed hs n
            (st.echelon[i.1].getD jNew ops.zero) (v := st.echelon[i.1])
            (hinv.ech_len _ (List.getElem_mem i.2)) heNew_len
          have hmem_ech' : rowVec ops embed n (rowSubMul ops
              (st.echelon[i.1].getD jNew ops.zero) st.echelon[i.1] eNew) ∈
              rowSpan ops embed n (echelon' ++ [eNew]) :=
            rowVec_mem_rowSpan (List.mem_append_left _
              (List.mem_map.2 ⟨st.echelon[i.1], List.getElem_mem _, rfl⟩))
          rw [hsub] at hmem_ech'
          simpa using Submodule.add_mem _ hmem_ech'
            (Submodule.smul_mem _ (embed (st.echelon[i.1].getD jNew ops.zero))
              (rowVec_mem_rowSpan (e := eNew) (List.mem_append_right _ (List.mem_singleton_self _))))
    have hspan_sel : Submodule.span F (Set.range fun i : Fin (st.selected ++ [pref.length]).length =>
        rowVec ops embed n (rows.getD ((st.selected ++ [pref.length])[i]) [])) =
        rowSpan ops embed n (st.echelon ++ [row]) := by
      have hset : (Set.range fun i : Fin (st.selected ++ [pref.length]).length =>
          rowVec ops embed n (rows.getD ((st.selected ++ [pref.length])[i]) [])) =
          insert (rowVec ops embed n row) (Set.range fun i : Fin st.selected.length =>
            rowVec ops embed n (rows.getD (st.selected[i]) [])) := by
        ext x
        simp only [Set.mem_range, Set.mem_insert_iff]
        constructor
        · rintro ⟨⟨i, hi⟩, rfl⟩
          have hi' : i < st.selected.length + 1 := by simpa using hi
          by_cases hlt : i < st.selected.length
          · right; exact ⟨⟨i, hlt⟩, by simp [List.getElem_append_left hlt]⟩
          · have heq : i = st.selected.length := by omega
            left; subst heq
            have hlast : (st.selected ++ [pref.length])[st.selected.length] = pref.length := by
              rw [List.getElem_append_right (le_refl _)]; simp
            erw [hlast, hrow]
        · rintro (rfl | ⟨⟨i, hi⟩, rfl⟩)
          · exact ⟨⟨st.selected.length, by simp⟩, by
              have hlast : (st.selected ++ [pref.length])[st.selected.length] = pref.length := by
                rw [List.getElem_append_right (le_refl _)]; simp
              erw [hlast, hrow]⟩
          · exact ⟨⟨i, by simp; omega⟩, by simp [List.getElem_append_left hi]⟩
      rw [hset, rowSpan_append_singleton, Set.insert_eq, Set.insert_eq,
        Submodule.span_union, Submodule.span_union, ← rowSpan, hinv.span_eq]
    have hlin : LinearIndependent F fun i : Fin (st.selected ++ [pref.length]).length =>
        rowVec ops embed n (rows.getD ((st.selected ++ [pref.length])[i]) []) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hlen_s : (st.selected ++ [pref.length]).length = st.selected.length + 1 := by simp
      let g' : Fin (st.selected.length + 1) → F := fun i => g ⟨i.1, hlen_s.symm ▸ i.2⟩
      have hg_split : (∑ i : Fin st.selected.length,
          g' i.castSucc • rowVec ops embed n (rows.getD (st.selected[i]) [])) +
          g' (Fin.last st.selected.length) • rowVec ops embed n row = 0 := by
        have hsum_eq : (∑ i : Fin (st.selected ++ [pref.length]).length,
            g i • rowVec ops embed n (rows.getD ((st.selected ++ [pref.length])[i]) [])) =
            ∑ i : Fin (st.selected.length + 1), g' i •
              rowVec ops embed n (rows.getD ((st.selected ++ [pref.length])[i.1]'(hlen_s.symm ▸ i.2)) []) :=
          Finset.sum_bij (fun i _ => ⟨i.1, hlen_s ▸ i.2⟩) (fun _ _ => Finset.mem_univ _)
            (fun i j _ _ hij => Fin.ext (Fin.mk.inj hij))
            (fun j _ => ⟨⟨j.1, hlen_s.symm ▸ j.2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
        rw [hsum_eq, Fin.sum_univ_castSucc] at hg
        have h1 : ∀ i : Fin st.selected.length,
            (st.selected ++ [pref.length])[i.castSucc.1]'(hlen_s.symm ▸ i.castSucc.2) =
              st.selected[i] := fun i => List.getElem_append_left i.2
        have h2 : (st.selected ++ [pref.length])[(Fin.last st.selected.length).1]'(hlen_s.symm ▸
            (Fin.last st.selected.length).2) = pref.length := by
          simp [List.getElem_append_right (le_refl _)]
        simp only [h1, h2, hrow] at hg
        exact hg
      have hlast0 : g' (Fin.last st.selected.length) = 0 := by
        by_contra hnz
        have h1 : rowVec ops embed n row = (-(g' (Fin.last st.selected.length))⁻¹) •
            ∑ i : Fin st.selected.length,
              g' i.castSucc • rowVec ops embed n (rows.getD (st.selected[i]) []) := by
          calc rowVec ops embed n row
              = (g' (Fin.last st.selected.length))⁻¹ •
                  (g' (Fin.last st.selected.length) • rowVec ops embed n row) := by
                rw [smul_smul, inv_mul_cancel₀ hnz, one_smul]
            _ = (g' (Fin.last st.selected.length))⁻¹ •
                  (-∑ i : Fin st.selected.length,
                    g' i.castSucc • rowVec ops embed n (rows.getD (st.selected[i]) [])) := by
                rw [eq_neg_of_add_eq_zero_right hg_split]
            _ = (-(g' (Fin.last st.selected.length))⁻¹) •
                  ∑ i : Fin st.selected.length,
                    g' i.castSucc • rowVec ops embed n (rows.getD (st.selected[i]) []) := by
                rw [smul_neg, neg_smul]
        have hmem : rowVec ops embed n row ∈
            Submodule.span F (Set.range fun i : Fin st.selected.length =>
              rowVec ops embed n (rows.getD (st.selected[i]) [])) := by
          rw [h1]
          exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
        rw [← hinv.span_eq] at hmem
        exact hrow_notin hmem
      have hrest0 : ∑ i : Fin st.selected.length,
          g' i.castSucc • rowVec ops embed n (rows.getD (st.selected[i]) []) = 0 := by
        simpa [hlast0] using hg_split
      have hg_old := (Fintype.linearIndependent_iff.1 hinv.linIndep) (fun i => g' i.castSucc) hrest0
      intro i
      by_cases hilt : i.1 < st.selected.length
      · exact hg_old ⟨i.1, hilt⟩
      · have hieq : i = ⟨st.selected.length, hlen_s.symm ▸ Nat.lt_succ_self _⟩ := by
          apply Fin.ext
          change i.1 = st.selected.length
          have : i.1 < st.selected.length + 1 := hlen_s ▸ i.2
          omega
        rw [hieq]; exact hlast0
    refine
      { len_sel := by simp [hinv.len_sel]
        len_ech := by simp [hinv.len_ech]
        sel_lt := fun i hi => by
          simp only [List.mem_append, List.mem_singleton, List.length_append, List.length_singleton] at hi ⊢
          rcases hi with hi | rfl
          · have := hinv.sel_lt i hi; omega
          · omega
        sel_nodup := by
          rw [List.nodup_append]
          refine ⟨hinv.sel_nodup, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
          rw [List.mem_singleton.1 hb] at heq; subst heq
          exact absurd (hinv.sel_lt _ ha) (Nat.lt_irrefl _)
        piv_lt := fun p hp => by
          rcases List.mem_append.1 hp with hp | hp
          · exact hinv.piv_lt p hp
          · rw [List.mem_singleton.1 hp]; exact hj_lt
        piv_nodup := by
          rw [List.nodup_append]
          refine ⟨hinv.piv_nodup, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
          rw [List.mem_singleton.1 hb] at heq; subst heq; exact hj_fresh ha
        ech_len := hech_len_tot, ech_rref := h_rref_new
        span_eq := hspan_ech.trans hspan_sel.symm
        covered := fun r hr => by
          rw [hspan_ech]
          rcases List.mem_append.1 hr with hr | hr
          · exact rowSpan_mono (fun e he => rowVec_mem_rowSpan (by simp [he])) (hinv.covered r hr)
          · rw [List.mem_singleton.1 hr]; exact rowVec_mem_rowSpan (by simp)
        linIndep := hlin }

theorem rrefSelectAux_inv (ops : EffFieldOps K) (embed : K → F) (hs : EffFieldSound ops embed)
    (n : ℕ) (rows : List (List K)) :
    ∀ (rs pref : List (List K)) (st : RREFState K),
      rows = pref ++ rs →
      RREFInv ops embed n rows pref st →
      RREFInv ops embed n rows (pref ++ rs) (rrefSelectAux ops n pref.length rs st) := by
  intro rs
  induction rs with
  | nil => intro pref st _ hinv; simpa [rrefSelectAux] using hinv
  | cons r rs ih =>
    intro pref st hsplit hinv
    have hrow : rows.getD pref.length [] = r := by rw [hsplit]; simp
    have hstep := rrefStep_inv ops embed hs n rows pref r st hrow hinv
    have hsplit' : rows = (pref ++ [r]) ++ rs := by simpa [List.append_assoc] using hsplit
    simpa [rrefSelectAux, List.length_append, List.append_assoc] using
      ih (pref ++ [r]) (rrefStep ops n st pref.length r) hsplit' hstep

/-- Main soundness theorem for `rrefSelect`: under `EffFieldSound`, the selected row indices
are distinct indices `< rows.length` (at most `n`), their `F`-embedded rows are linearly
independent, and every input row lies in their `F`-span. -/
theorem rrefSelect_sound (ops : EffFieldOps K) (embed : K → F) (hs : EffFieldSound ops embed)
    (n : ℕ) (rows : List (List K)) :
    let sel := rrefSelect ops n rows
    sel.Nodup ∧ (∀ i ∈ sel, i < rows.length) ∧ sel.length ≤ n ∧
      LinearIndependent F (fun i : Fin sel.length => rowVec ops embed n (rows.getD sel[i] [])) ∧
      (∀ r ∈ rows, rowVec ops embed n r ∈
        Submodule.span F (Set.range fun i : Fin sel.length =>
          rowVec ops embed n (rows.getD sel[i] []))) := by
  have hinv := rrefSelectAux_inv ops embed hs n rows rows [] ⟨[], [], []⟩ rfl
    (rrefInv_empty ops embed n rows)
  simp only [List.nil_append, List.length_nil] at hinv
  refine ⟨hinv.sel_nodup, hinv.sel_lt, ?_, hinv.linIndep, ?_⟩
  · change (rrefSelectAux ops n 0 rows ⟨[], [], []⟩).selected.length ≤ n
    rw [hinv.len_sel, ← List.toFinset_card_of_nodup hinv.piv_nodup]
    refine (Finset.card_le_card (Finset.subset_iff.2 fun p hp => ?_)).trans (Finset.card_range n).le
    exact Finset.mem_range.2 (hinv.piv_lt p (List.mem_toFinset.1 hp))
  · intro r hr
    change rowVec ops embed n r ∈ Submodule.span F (Set.range fun i :
      Fin (rrefSelectAux ops n 0 rows ⟨[], [], []⟩).selected.length =>
        rowVec ops embed n (rows.getD (rrefSelectAux ops n 0 rows ⟨[], [], []⟩).selected[i] []))
    rw [← hinv.span_eq]
    exact hinv.covered r hr

end GenericRREFSound

/-! ## 3. Rational RREF, Rank, and Determinant -/

section RatRREF

/-- Computable `EffFieldOps` on `ℚ`. -/
def ratEffOps : EffFieldOps ℚ where
  zero := 0
  one := 1
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  inv := (·⁻¹)
  isZero := fun x => decide (x = 0)

theorem ratEffSound {F : Type*} [Field F] [CharZero F] :
    EffFieldSound ratEffOps (Rat.cast : ℚ → F) where
  embed_zero := Rat.cast_zero
  embed_one := Rat.cast_one
  embed_add := Rat.cast_add
  embed_sub := Rat.cast_sub
  embed_mul := Rat.cast_mul
  isZero_iff := fun x => by simp [ratEffOps]
  embed_inv := fun x _ => Rat.cast_inv x

def selectIndepRowsQ (n : ℕ) (rows : List (List ℚ)) : List ℕ := rrefSelect ratEffOps n rows
def selectIndepRowDataQ (n : ℕ) (rows : List (List ℚ)) : List (List ℚ) := rrefSelectRows ratEffOps n rows
def selectIndepRowsInt (n : ℕ) (rows : List (List ℤ)) : List ℕ :=
  selectIndepRowsQ n (rows.map (List.map (fun z : ℤ => (z : ℚ))))
def selectIndepRowDataInt (n : ℕ) (rows : List (List ℤ)) : List (List ℤ) :=
  (selectIndepRowsInt n rows).map fun i => rows.getD i []
def matRankQ (n : ℕ) (rows : List (List ℚ)) : ℕ := (selectIndepRowsQ n rows).length

def detQAux : ℕ → List (List ℚ) → ℚ
  | 0, _ => 1
  | _ + 1, [] => 1
  | k + 1, rows =>
    let n := k + 1
    let r0 := normRowLen ratEffOps n (rows.getD 0 [])
    match (List.finRange rows.length).find? (fun i =>
        !(ratEffOps.isZero ((rows.getD i.1 []).getD 0 0))) with
    | none => 0
    | some pivIdx =>
      let pivRow := normRowLen ratEffOps n (rows.getD pivIdx.1 [])
      let piv := pivRow.getD 0 0
      let sign : ℚ := if pivIdx.1 = 0 then 1 else -1
      let swapped := (List.range rows.length).map fun i =>
        if i = 0 then pivRow else if i = pivIdx.1 then r0
        else normRowLen ratEffOps n (rows.getD i [])
      let subRows := (swapped.drop 1).map fun r =>
        let c := (r.getD 0 0) / piv
        (List.range k).map fun j => r.getD (j + 1) 0 - c * pivRow.getD (j + 1) 0
      sign * piv * detQAux k subRows

def detQ (n : ℕ) (rows : List (List ℚ)) : ℚ :=
  if rows.length = n then detQAux n rows else 0

theorem selectIndepRowsQ_sound {F : Type*} [Field F] [CharZero F]
    (n : ℕ) (rows : List (List ℚ)) :
    let sel := selectIndepRowsQ n rows
    sel.Nodup ∧ (∀ i ∈ sel, i < rows.length) ∧ sel.length ≤ n ∧
      LinearIndependent F (fun i : Fin sel.length =>
        rowVec ratEffOps (Rat.cast : ℚ → F) n (rows.getD sel[i] [])) ∧
      (∀ r ∈ rows, rowVec ratEffOps (Rat.cast : ℚ → F) n r ∈
        Submodule.span F (Set.range fun i : Fin sel.length =>
          rowVec ratEffOps (Rat.cast : ℚ → F) n (rows.getD sel[i] []))) :=
  rrefSelect_sound ratEffOps (Rat.cast : ℚ → F) ratEffSound n rows

end RatRREF

/-! ## 4. Polynomial Arithmetic over `ℚ` and Cyclotomic RREF -/

section CycRREF

/-- Strip trailing zeros from a polynomial over `ℚ`. -/
def polyNormQ : List ℚ → List ℚ
  | [] => []
  | c :: p =>
    let p' := polyNormQ p
    if c = 0 ∧ p'.isEmpty then [] else c :: p'

/-- Evaluate a `List ℚ` polynomial at `ζ : ℂ` via Horner's rule. -/
def polyEvalC (p : List ℚ) (ζ : ℂ) : ℂ :=
  p.foldr (fun c acc => (c : ℂ) + ζ * acc) 0

/-- Convert a `List ℚ` polynomial to Mathlib's `Polynomial ℚ`. -/
noncomputable def toPolyQ (p : List ℚ) : Polynomial ℚ :=
  p.foldr (fun c acc => Polynomial.C c + Polynomial.X * acc) 0

@[simp] theorem polyEvalC_nil (ζ : ℂ) : polyEvalC [] ζ = 0 := rfl
@[simp] theorem polyEvalC_cons (c : ℚ) (p : List ℚ) (ζ : ℂ) :
    polyEvalC (c :: p) ζ = (c : ℂ) + ζ * polyEvalC p ζ := rfl
@[simp] theorem toPolyQ_nil : toPolyQ [] = 0 := rfl
@[simp] theorem toPolyQ_cons (c : ℚ) (p : List ℚ) :
    toPolyQ (c :: p) = Polynomial.C c + Polynomial.X * toPolyQ p := rfl

theorem aeval_toPolyQ (p : List ℚ) (ζ : ℂ) :
    Polynomial.aeval ζ (toPolyQ p) = polyEvalC p ζ := by
  induction p with
  | nil => simp
  | cons c p ih => simp [ih]

theorem toPolyQ_polyNormQ (p : List ℚ) : toPolyQ (polyNormQ p) = toPolyQ p := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    dsimp only [polyNormQ]
    split_ifs with h
    · have hp0 : toPolyQ p = 0 := by rw [← ih, List.isEmpty_iff.1 h.2]; simp
      simp [h.1, hp0]
    · simp [ih]

theorem polyNormQ_eq_nil_iff (p : List ℚ) : polyNormQ p = [] ↔ toPolyQ p = 0 := by
  constructor
  · intro h; rw [← toPolyQ_polyNormQ p, h]; simp
  · intro h
    induction p with
    | nil => rfl
    | cons c p ih =>
      simp only [toPolyQ_cons] at h
      have h0 : Polynomial.eval 0 (Polynomial.C c + Polynomial.X * toPolyQ p) = 0 := by
        rw [h, Polynomial.eval_zero]
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
        zero_mul, add_zero] at h0
      subst h0
      simp only [Polynomial.C_0, zero_add] at h
      have hp0 : toPolyQ p = 0 := mul_left_cancel₀ Polynomial.X_ne_zero (by simpa using h)
      simp [polyNormQ, ih hp0]

theorem toPolyQ_natDegree_lt (p : List ℚ) (hp : p ≠ []) :
    (toPolyQ p).natDegree < p.length := by
  induction p with
  | nil => contradiction
  | cons c p ih =>
    simp only [toPolyQ_cons, List.length_cons]
    cases p with
    | nil => simp
    | cons d q =>
      have hlt := ih (by simp)
      by_cases h0 : toPolyQ (d :: q) = 0
      · simp [h0]
      · have hdegX : (Polynomial.X * toPolyQ (d :: q)).natDegree = 1 + (toPolyQ (d :: q)).natDegree := by
          rw [Polynomial.natDegree_X_mul h0]; omega
        calc (Polynomial.C c + Polynomial.X * toPolyQ (d :: q)).natDegree
            ≤ max (Polynomial.C c).natDegree (Polynomial.X * toPolyQ (d :: q)).natDegree :=
              Polynomial.natDegree_add_le _ _
          _ ≤ max 0 (1 + (toPolyQ (d :: q)).natDegree) := by simp only [Polynomial.natDegree_C, hdegX, le_rfl]
          _ < (d :: q).length + 1 := by omega

def polyAddRawQ : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAddRawQ p q

def polyAddQ (p q : List ℚ) : List ℚ := polyNormQ (polyAddRawQ p q)

def polySubRawQ : List ℚ → List ℚ → List ℚ
  | [], q => q.map (-·)
  | p, [] => p
  | a :: p, b :: q => (a - b) :: polySubRawQ p q

def polySubQ (p q : List ℚ) : List ℚ := polyNormQ (polySubRawQ p q)
def polyScaleQ (c : ℚ) (p : List ℚ) : List ℚ := if c = 0 then [] else polyNormQ (p.map (c * ·))

def polyMulRawQ : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, q => polyAddRawQ (q.map (a * ·)) (0 :: polyMulRawQ p q)

def polyMulQ (p q : List ℚ) : List ℚ := polyNormQ (polyMulRawQ p q)

theorem toPolyQ_polyAddRawQ (p q : List ℚ) : toPolyQ (polyAddRawQ p q) = toPolyQ p + toPolyQ q := by
  induction p generalizing q with
  | nil => simp [polyAddRawQ]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAddRawQ]
    | cons b q => simp only [polyAddRawQ, toPolyQ_cons, ih, Polynomial.C_add, mul_add]; ring

theorem toPolyQ_polyAddQ (p q : List ℚ) : toPolyQ (polyAddQ p q) = toPolyQ p + toPolyQ q := by
  rw [polyAddQ, toPolyQ_polyNormQ, toPolyQ_polyAddRawQ]

theorem toPolyQ_polySubRawQ (p q : List ℚ) : toPolyQ (polySubRawQ p q) = toPolyQ p - toPolyQ q := by
  induction p generalizing q with
  | nil =>
    simp only [polySubRawQ, toPolyQ_nil, zero_sub]
    induction q with
    | nil => simp
    | cons b q ihq => simp [ihq]; ring
  | cons a p ih =>
    cases q with
    | nil => simp [polySubRawQ]
    | cons b q => simp only [polySubRawQ, toPolyQ_cons, ih, Polynomial.C_sub]; ring

theorem toPolyQ_polySubQ (p q : List ℚ) : toPolyQ (polySubQ p q) = toPolyQ p - toPolyQ q := by
  rw [polySubQ, toPolyQ_polyNormQ, toPolyQ_polySubRawQ]

theorem toPolyQ_polyScaleQ (c : ℚ) (p : List ℚ) :
    toPolyQ (polyScaleQ c p) = Polynomial.C c * toPolyQ p := by
  unfold polyScaleQ
  split_ifs with hc
  · simp [hc]
  · rw [toPolyQ_polyNormQ]
    induction p with
    | nil => simp
    | cons a p ih => simp only [List.map_cons, toPolyQ_cons, ih, Polynomial.C_mul]; ring

theorem toPolyQ_polyMulRawQ (p q : List ℚ) : toPolyQ (polyMulRawQ p q) = toPolyQ p * toPolyQ q := by
  induction p generalizing q with
  | nil => simp [polyMulRawQ]
  | cons a p ih =>
    have hmap : toPolyQ (q.map (a * ·)) = Polynomial.C a * toPolyQ q := by
      induction q with
      | nil => simp
      | cons b q ihq => simp only [List.map_cons, toPolyQ_cons, ihq, Polynomial.C_mul]; ring
    simp only [polyMulRawQ, toPolyQ_polyAddRawQ, toPolyQ_cons, ih, hmap, Polynomial.C_0, zero_add]
    ring

theorem toPolyQ_polyMulQ (p q : List ℚ) : toPolyQ (polyMulQ p q) = toPolyQ p * toPolyQ q := by
  rw [polyMulQ, toPolyQ_polyNormQ, toPolyQ_polyMulRawQ]

def polyLeadQ (p : List ℚ) : ℚ := p.getLastD 0
def polyShiftScaleQ (c : ℚ) (shift : ℕ) (p : List ℚ) : List ℚ :=
  List.replicate shift 0 ++ polyScaleQ c p

theorem toPolyQ_polyShiftScaleQ (c : ℚ) (shift : ℕ) (p : List ℚ) :
    toPolyQ (polyShiftScaleQ c shift p) = Polynomial.C c * Polynomial.X ^ shift * toPolyQ p := by
  unfold polyShiftScaleQ
  induction shift with
  | zero => simp [toPolyQ_polyScaleQ]
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, toPolyQ_cons, Polynomial.C_0, zero_add, ih, pow_succ']
    ring

def polyDivModAuxQ (b : List ℚ) : ℕ → List ℚ → List ℚ → List ℚ × List ℚ
  | 0, q, r => (polyNormQ q, polyNormQ r)
  | fuel + 1, q, r =>
    let r' := polyNormQ r
    if r'.length < b.length ∨ b.isEmpty then (polyNormQ q, r')
    else
      let shift := r'.length - b.length
      let c := polyLeadQ r' / polyLeadQ b
      let q' := polyAddQ q (polyShiftScaleQ c shift [1])
      let r'' := polySubQ r' (polyShiftScaleQ c shift b)
      polyDivModAuxQ b fuel q' r''

def polyDivModQ (a b : List ℚ) : List ℚ × List ℚ :=
  polyDivModAuxQ (polyNormQ b) (a.length + 1) [] (polyNormQ a)

def polyModQ (a b : List ℚ) : List ℚ := (polyDivModQ a b).2

theorem polyDivModAuxQ_eq (b : List ℚ) :
    ∀ (fuel : ℕ) (q r : List ℚ),
      let res := polyDivModAuxQ b fuel q r
      toPolyQ q * toPolyQ b + toPolyQ r = toPolyQ res.1 * toPolyQ b + toPolyQ res.2 := by
  intro fuel
  induction fuel with
  | zero => intro q r; simp [polyDivModAuxQ, toPolyQ_polyNormQ]
  | succ fuel ih =>
    intro q r
    simp only [polyDivModAuxQ]
    split_ifs with hc
    · simp [toPolyQ_polyNormQ]
    · have ih_step := ih (polyAddQ q (polyShiftScaleQ (polyLeadQ (polyNormQ r) / polyLeadQ b)
        ((polyNormQ r).length - b.length) [1]))
        (polySubQ (polyNormQ r) (polyShiftScaleQ (polyLeadQ (polyNormQ r) / polyLeadQ b)
        ((polyNormQ r).length - b.length) b))
      simp only at ih_step
      rw [← ih_step, toPolyQ_polyAddQ, toPolyQ_polySubQ, toPolyQ_polyNormQ,
        toPolyQ_polyShiftScaleQ, toPolyQ_polyShiftScaleQ]
      have h1 : toPolyQ [1] = 1 := by simp
      rw [h1]; ring

theorem polyDivModQ_spec (a b : List ℚ) :
    toPolyQ a = toPolyQ (polyDivModQ a b).1 * toPolyQ b + toPolyQ (polyModQ a b) := by
  have h := polyDivModAuxQ_eq (polyNormQ b) (a.length + 1) [] (polyNormQ a)
  simpa [polyDivModQ, polyModQ, toPolyQ_polyNormQ] using h

theorem polyNormQ_last_ne_zero (p : List ℚ) (hp : polyNormQ p ≠ []) :
    polyLeadQ (polyNormQ p) ≠ 0 := by
  induction p with
  | nil => simp [polyNormQ] at hp
  | cons c p ih =>
    dsimp only [polyNormQ] at ih hp ⊢
    split_ifs at hp ⊢ with h
    · contradiction
    · cases hnorm : polyNormQ p with
      | nil =>
        have hc0 : c ≠ 0 := fun hc => h ⟨hc, List.isEmpty_iff.2 hnorm⟩
        simpa [hnorm, polyLeadQ] using hc0
      | cons d q =>
        have ih' := ih (by simp [hnorm])
        simpa [hnorm, polyLeadQ, List.getLastD_cons] using ih'

theorem polyNormQ_idempotent (p : List ℚ) : polyNormQ (polyNormQ p) = polyNormQ p := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    dsimp only [polyNormQ] at ih ⊢
    split_ifs with h
    · rfl
    · dsimp only [polyNormQ]
      rw [ih]
      have h' : ¬(c = 0 ∧ (polyNormQ p).isEmpty = true) := h
      simp only [h', ↓reduceIte]

theorem polyNormQ_length_le (p : List ℚ) : (polyNormQ p).length ≤ p.length := by
  induction p with
  | nil => simp [polyNormQ]
  | cons c p ih =>
    dsimp only [polyNormQ]
    split_ifs
    · simp
    · simp; omega

theorem toPolyQ_coeff_last (p : List ℚ) (hp : p = polyNormQ p) (hne : p ≠ []) :
    (toPolyQ p).coeff (p.length - 1) = polyLeadQ p := by
  induction p with
  | nil => contradiction
  | cons a p' ih =>
    cases p' with
    | nil => simp [polyLeadQ]
    | cons d q' =>
      have hnorm' : d :: q' = polyNormQ (d :: q') := by
        have this' := hp
        rw [polyNormQ] at this'
        by_cases h : a = 0 ∧ (polyNormQ (d :: q')).isEmpty = true
        · simp only [h] at this'; exact absurd this' (List.cons_ne_nil _ _)
        · simp only [h] at this'; exact (List.cons.inj this').2
      have ih' := ih hnorm' (by simp)
      simp only [toPolyQ_cons, List.length_cons, Nat.add_sub_cancel, Polynomial.coeff_add,
        Polynomial.coeff_X_mul]
      have hc0 : (Polynomial.C a).coeff (q'.length + 1) = 0 := by simp
      rw [hc0, zero_add]
      have ih'' : (Polynomial.C d).coeff q'.length + (Polynomial.X * toPolyQ q').coeff q'.length =
          polyLeadQ (d :: q') := by simpa [toPolyQ_cons, Polynomial.coeff_add] using ih'
      rw [ih'']
      rfl

theorem toPolyQ_natDegree_eq_pred (p : List ℚ) (hp : p = polyNormQ p) (hne : p ≠ []) :
    (toPolyQ p).natDegree = p.length - 1 := by
  have hlt := toPolyQ_natDegree_lt p hne
  have hcoeff := toPolyQ_coeff_last p hp hne
  have hlead : polyLeadQ p ≠ 0 := by rw [hp]; exact polyNormQ_last_ne_zero _ (hp ▸ hne)
  have hge := Polynomial.le_natDegree_of_ne_zero (hcoeff ▸ hlead)
  omega

theorem polySubQ_shiftScale_length_lt (r b : List ℚ)
    (hr : r = polyNormQ r) (hb : b = polyNormQ b) (hbne : b ≠ []) (hle : b.length ≤ r.length) :
    (polySubQ r (polyShiftScaleQ (polyLeadQ r / polyLeadQ b) (r.length - b.length) b)).length <
      r.length := by
  have hrne : r ≠ [] := fun h0 => by
    subst h0
    have hb0 : b.length = 0 := by simpa using hle
    exact hbne (List.eq_nil_of_length_eq_zero hb0)
  have hblead : polyLeadQ b ≠ 0 := by rw [hb]; exact polyNormQ_last_ne_zero _ (hb ▸ hbne)
  let c := polyLeadQ r / polyLeadQ b
  let sh := r.length - b.length
  let q := polyShiftScaleQ c sh b
  let hrem := polySubQ r q
  have hdeg_r : (toPolyQ r).natDegree = r.length - 1 := toPolyQ_natDegree_eq_pred r hr hrne
  have hcoeff_r : (toPolyQ r).coeff (r.length - 1) = polyLeadQ r := toPolyQ_coeff_last r hr hrne
  have hcoeff_b : (toPolyQ b).coeff (b.length - 1) = polyLeadQ b := toPolyQ_coeff_last b hb hbne
  have htot : toPolyQ hrem = toPolyQ r - Polynomial.C c * Polynomial.X ^ sh * toPolyQ b := by
    simp [hrem, toPolyQ_polySubQ, q, toPolyQ_polyShiftScaleQ]
  have hdiff_deg : (toPolyQ hrem).natDegree < r.length - 1 ∨ toPolyQ hrem = 0 := by
    have hqb_len : q.length ≤ r.length := by
      have hsc : (polyScaleQ c b).length ≤ b.length := by
        unfold polyScaleQ; split_ifs; simp; exact (polyNormQ_length_le _).trans (by simp)
      simp only [q, polyShiftScaleQ, List.length_append, List.length_replicate]; omega
    have hdeg_q : (toPolyQ q).natDegree ≤ r.length - 1 := by
      by_cases hq0 : q = []
      · simp [hq0]
      · have := toPolyQ_natDegree_lt q hq0; omega
    have hcoeff_diff : (toPolyQ hrem).coeff (r.length - 1) = 0 := by
      rw [htot, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      have hb_pos : 0 < b.length := List.length_pos_of_ne_nil hbne
      have hsh_le : sh ≤ r.length - 1 := by omega
      have hidx : r.length - 1 - sh = b.length - 1 := by omega
      simp only [hsh_le, ↓reduceIte, hidx, hcoeff_b, hcoeff_r, c]
      rw [div_mul_cancel₀ _ hblead, sub_self]
    by_cases hz : toPolyQ hrem = 0
    · exact Or.inr hz
    · left
      have hmax : (toPolyQ hrem).natDegree ≤ max (toPolyQ r).natDegree (toPolyQ q).natDegree := by
        rw [htot, ← toPolyQ_polyShiftScaleQ c sh b]; exact Polynomial.natDegree_sub_le _ _
      have hle_m : (toPolyQ hrem).natDegree ≤ r.length - 1 := max_le (hdeg_r ▸ le_rfl) hdeg_q |>.trans' hmax
      exact lt_of_le_of_ne hle_m fun heq => by
        have hnz := Polynomial.leadingCoeff_ne_zero.2 hz
        rw [Polynomial.leadingCoeff, heq, hcoeff_diff] at hnz; exact hnz rfl
  rcases hdiff_deg with hlt | hz
  · by_cases hrem_nil : hrem = []
    · change hrem.length < r.length
      rw [hrem_nil]
      exact List.length_pos_of_ne_nil hrne
    · have hrem_norm : hrem = polyNormQ hrem := (polyNormQ_idempotent _).symm
      have hr_pos : 0 < r.length := List.length_pos_of_ne_nil hrne
      have hrem_deg := toPolyQ_natDegree_eq_pred hrem hrem_norm hrem_nil
      have hrem_pos : 0 < hrem.length := List.length_pos_of_ne_nil hrem_nil
      change hrem.length < r.length
      omega
  · have hnil : hrem = [] := by
      dsimp only [hrem, polySubQ]
      rw [← polyNormQ_idempotent (polySubRawQ r q)]
      exact (polyNormQ_eq_nil_iff _).2 (by simpa [hrem, polySubQ] using hz)
    change hrem.length < r.length
    rw [hnil]
    exact List.length_pos_of_ne_nil hrne

theorem polyDivModAuxQ_rem_lt (b : List ℚ) (hb : b = polyNormQ b) (hbne : b ≠ []) :
    ∀ (fuel : ℕ) (q r : List ℚ),
      (polyNormQ r).length ≤ fuel →
      (polyDivModAuxQ b fuel q r).2.length < b.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro q r hlen
    have hr0 : polyNormQ r = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hlen)
    simp [polyDivModAuxQ, hr0, List.length_pos_of_ne_nil hbne]
  | succ fuel ih =>
    intro q r hlen
    simp only [polyDivModAuxQ]
    split_ifs with hc
    · rcases hc with hlt | hbe
      · exact hlt
      · exact absurd (List.isEmpty_iff.1 hbe) hbne
    · have hnotlt : b.length ≤ (polyNormQ r).length := by
        simp only [not_or, not_lt, Bool.not_eq_true] at hc; exact hc.1
      have hstep := polySubQ_shiftScale_length_lt (polyNormQ r) b (polyNormQ_idempotent r).symm hb hbne hnotlt
      have hlen' : (polyNormQ (polySubQ (polyNormQ r)
          (polyShiftScaleQ (polyLeadQ (polyNormQ r) / polyLeadQ b)
            ((polyNormQ r).length - b.length) b))).length ≤ fuel := by
        have := polyNormQ_length_le (polySubQ (polyNormQ r)
          (polyShiftScaleQ (polyLeadQ (polyNormQ r) / polyLeadQ b)
            ((polyNormQ r).length - b.length) b))
        omega
      exact ih _ _ hlen'

theorem polyModQ_length_lt (a b : List ℚ) (hb : polyNormQ b ≠ []) :
    (polyModQ a b).length < (polyNormQ b).length := by
  have hle : (polyNormQ (polyNormQ a)).length ≤ a.length + 1 := by
    rw [polyNormQ_idempotent]; exact (polyNormQ_length_le a).trans (Nat.le_succ _)
  exact polyDivModAuxQ_rem_lt (polyNormQ b) (polyNormQ_idempotent b).symm hb (a.length + 1)
    [] (polyNormQ a) hle

def polyExtGcdAuxQ :
    ℕ → List ℚ → List ℚ → List ℚ → List ℚ → List ℚ → List ℚ → List ℚ × List ℚ × List ℚ
  | 0, g0, _, u0, _, v0, _ => (g0, u0, v0)
  | fuel + 1, g0, g1, u0, u1, v0, v1 =>
    let g1' := polyNormQ g1
    if g1'.isEmpty then (g0, u0, v0)
    else
      let (q, r) := polyDivModQ g0 g1'
      let u2 := polySubQ u0 (polyMulQ q u1)
      let v2 := polySubQ v0 (polyMulQ q v1)
      polyExtGcdAuxQ fuel g1' r u1 u2 v1 v2

def polyExtGcdQ (a b : List ℚ) : List ℚ × List ℚ × List ℚ :=
  let a' := polyNormQ a
  let b' := polyNormQ b
  polyExtGcdAuxQ (a'.length + b'.length + 2) a' b' [1] [] [] [1]

def polyModInvQ (ψ a : List ℚ) : List ℚ :=
  let a' := polyModQ a ψ
  if (polyNormQ a').isEmpty then []
  else
    let (g, u, _) := polyExtGcdQ a' ψ
    let c := polyLeadQ (polyNormQ g)
    if c = 0 then [] else polyModQ (polyScaleQ c⁻¹ u) ψ

theorem polyExtGcdAuxQ_spec (a b : List ℚ) :
    ∀ (fuel : ℕ) (g0 g1 u0 u1 v0 v1 : List ℚ),
      toPolyQ u0 * toPolyQ a + toPolyQ v0 * toPolyQ b = toPolyQ g0 →
      toPolyQ u1 * toPolyQ a + toPolyQ v1 * toPolyQ b = toPolyQ g1 →
      g1.length < fuel ∧ g0.length ≤ fuel →
      let res := polyExtGcdAuxQ fuel g0 g1 u0 u1 v0 v1
      toPolyQ res.2.1 * toPolyQ a + toPolyQ res.2.2 * toPolyQ b = toPolyQ res.1 ∧
      toPolyQ res.1 ∣ toPolyQ g0 ∧ toPolyQ res.1 ∣ toPolyQ g1 := by
  intro fuel
  induction fuel with
  | zero => intro g0 g1 _ _ _ _ _ _ hfuel; omega
  | succ fuel ih =>
    intro g0 g1 u0 u1 v0 v1 h0 h1 hfuel
    simp only [polyExtGcdAuxQ]
    split_ifs with he
    · have hg1 : toPolyQ g1 = 0 := by rw [← toPolyQ_polyNormQ, List.isEmpty_iff.1 he]; simp
      exact ⟨h0, dvd_refl _, hg1 ▸ dvd_zero _⟩
    · have hg1ne : polyNormQ g1 ≠ [] := fun h => he (List.isEmpty_iff.2 h)
      have hrem_lt : (polyModQ g0 (polyNormQ g1)).length < (polyNormQ g1).length := by
        simpa [polyNormQ_idempotent] using
          polyModQ_length_lt g0 (polyNormQ g1) (by rwa [polyNormQ_idempotent])
      have hg1_le := polyNormQ_length_le g1
      have hfuel' : (polyModQ g0 (polyNormQ g1)).length < fuel ∧
          (polyNormQ g1).length ≤ fuel := by
        constructor <;> omega
      have hdiv := polyDivModQ_spec g0 (polyNormQ g1)
      have h1' : toPolyQ u1 * toPolyQ a + toPolyQ v1 * toPolyQ b = toPolyQ (polyNormQ g1) := by
        rw [toPolyQ_polyNormQ]; exact h1
      have hu2 : toPolyQ (polySubQ u0 (polyMulQ (polyDivModQ g0 (polyNormQ g1)).1 u1)) * toPolyQ a +
          toPolyQ (polySubQ v0 (polyMulQ (polyDivModQ g0 (polyNormQ g1)).1 v1)) * toPolyQ b =
          toPolyQ (polyModQ g0 (polyNormQ g1)) := by
        rw [toPolyQ_polySubQ, toPolyQ_polyMulQ, toPolyQ_polySubQ, toPolyQ_polyMulQ]
        calc (toPolyQ u0 - toPolyQ (polyDivModQ g0 (polyNormQ g1)).1 * toPolyQ u1) * toPolyQ a +
              (toPolyQ v0 - toPolyQ (polyDivModQ g0 (polyNormQ g1)).1 * toPolyQ v1) * toPolyQ b
            = (toPolyQ u0 * toPolyQ a + toPolyQ v0 * toPolyQ b) -
                toPolyQ (polyDivModQ g0 (polyNormQ g1)).1 * (toPolyQ u1 * toPolyQ a + toPolyQ v1 * toPolyQ b) := by ring
          _ = toPolyQ g0 - toPolyQ (polyDivModQ g0 (polyNormQ g1)).1 * toPolyQ (polyNormQ g1) := by rw [h0, h1']
          _ = toPolyQ (polyModQ g0 (polyNormQ g1)) := by rw [hdiv]; ring
      obtain ⟨hbez, hd1, hd2⟩ := ih (polyNormQ g1) (polyModQ g0 (polyNormQ g1)) u1
        (polySubQ u0 (polyMulQ (polyDivModQ g0 (polyNormQ g1)).1 u1)) v1
        (polySubQ v0 (polyMulQ (polyDivModQ g0 (polyNormQ g1)).1 v1)) h1' hu2 hfuel'
      refine ⟨hbez, ?_, ?_⟩
      · rw [hdiv]; exact dvd_add (dvd_mul_of_dvd_right hd1 _) hd2
      · rw [← toPolyQ_polyNormQ g1]; exact hd1

theorem polyExtGcdQ_spec (a b : List ℚ) :
    let res := polyExtGcdQ a b
    toPolyQ res.2.1 * toPolyQ a + toPolyQ res.2.2 * toPolyQ b = toPolyQ res.1 ∧
    toPolyQ res.1 ∣ toPolyQ a ∧ toPolyQ res.1 ∣ toPolyQ b := by
  have h := polyExtGcdAuxQ_spec (polyNormQ a) (polyNormQ b)
    ((polyNormQ a).length + (polyNormQ b).length + 2) (polyNormQ a) (polyNormQ b) [1] [] [] [1]
    (by simp) (by simp) ⟨by omega, by omega⟩
  simpa [polyExtGcdQ, toPolyQ_polyNormQ] using h

def cycEffOps (ψ : List ℚ) : EffFieldOps (List ℚ) where
  zero := []
  one := [1]
  add := fun x y => polyModQ (polyAddQ x y) ψ
  sub := fun x y => polyModQ (polySubQ x y) ψ
  mul := fun x y => polyModQ (polyMulQ x y) ψ
  inv := fun x => polyModInvQ ψ x
  isZero := fun x => (polyNormQ (polyModQ x ψ)).isEmpty

theorem cycEffSound {ψ : List ℚ} (hirr : Irreducible (toPolyQ ψ)) {ζ : ℂ}
    (hroot : polyEvalC ψ ζ = 0) :
    EffFieldSound (cycEffOps ψ) (fun p => polyEvalC p ζ) := by
  have hψ_eval : Polynomial.aeval ζ (toPolyQ ψ) = 0 := by rw [aeval_toPolyQ, hroot]
  have hψ_norm_ne : polyNormQ ψ ≠ [] := fun h => hirr.ne_zero (by rw [← toPolyQ_polyNormQ ψ, h]; simp)
  have hψ_deg : (toPolyQ ψ).natDegree = (polyNormQ ψ).length - 1 := by
    rw [← toPolyQ_polyNormQ ψ]
    exact toPolyQ_natDegree_eq_pred (polyNormQ ψ) (polyNormQ_idempotent ψ).symm hψ_norm_ne
  have hmod_eval : ∀ x : List ℚ, polyEvalC (polyModQ x ψ) ζ = polyEvalC x ζ := fun x => by
    have h := congrArg (Polynomial.aeval ζ) (polyDivModQ_spec x ψ)
    simp only [map_add, map_mul, aeval_toPolyQ, hroot, mul_zero, zero_add] at h
    exact h.symm
  have h_gcd_unit : ∀ x : List ℚ, polyNormQ (polyModQ x ψ) ≠ [] →
      IsUnit (toPolyQ (polyExtGcdQ (polyModQ x ψ) ψ).1) := fun x hne => by
    obtain ⟨_, hd1, hd2⟩ := polyExtGcdQ_spec (polyModQ x ψ) ψ
    rcases (hirr.dvd_iff).1 hd2 with hunit | hassoc
    · exact hunit
    · exfalso
      have h1 : toPolyQ ψ ∣ toPolyQ (polyExtGcdQ (polyModQ x ψ) ψ).1 := hassoc.dvd
      have hψ_dvd : toPolyQ ψ ∣ toPolyQ (polyModQ x ψ) := h1.trans hd1
      have hrem_ne : polyModQ x ψ ≠ [] := fun h0 => hne (by simp [h0, polyNormQ])
      have hrem_p_ne : toPolyQ (polyModQ x ψ) ≠ 0 := fun h0 => hne ((polyNormQ_eq_nil_iff _).2 h0)
      have hdeg_le := Polynomial.natDegree_le_of_dvd hψ_dvd hrem_p_ne
      have hdeg_lt := toPolyQ_natDegree_lt _ hrem_ne
      have hlen_lt := polyModQ_length_lt x ψ hψ_norm_ne
      omega
  have h_isZero : ∀ x : List ℚ, (cycEffOps ψ).isZero x = true ↔ polyEvalC x ζ = 0 := fun x => by
    simp only [cycEffOps, List.isEmpty_iff, polyNormQ_eq_nil_iff]
    constructor
    · intro h0; rw [← hmod_eval x, ← aeval_toPolyQ, h0, map_zero]
    · intro hx
      by_contra hnz
      have hne : polyNormQ (polyModQ x ψ) ≠ [] := fun h0 => hnz ((polyNormQ_eq_nil_iff _).1 h0)
      obtain ⟨u, hu⟩ := h_gcd_unit x hne
      obtain ⟨hbez, _, _⟩ := polyExtGcdQ_spec (polyModQ x ψ) ψ
      have hbez_eval := congrArg (Polynomial.aeval ζ) hbez
      have hx_rem : Polynomial.aeval ζ (toPolyQ (polyModQ x ψ)) = 0 := by rw [aeval_toPolyQ, hmod_eval, hx]
      simp only [map_add, map_mul, hx_rem, hψ_eval, mul_zero, add_zero] at hbez_eval
      have hu_mul := congrArg (Polynomial.aeval ζ) u.mul_inv
      rw [map_mul, hu, ← hbez_eval, zero_mul, map_one] at hu_mul
      exact zero_ne_one hu_mul
  refine
    { embed_zero := rfl
      embed_one := by simp [cycEffOps]
      embed_add := fun x y => by simp only [cycEffOps]; rw [hmod_eval, ← aeval_toPolyQ, toPolyQ_polyAddQ, map_add, aeval_toPolyQ, aeval_toPolyQ]
      embed_sub := fun x y => by simp only [cycEffOps]; rw [hmod_eval, ← aeval_toPolyQ, toPolyQ_polySubQ, map_sub, aeval_toPolyQ, aeval_toPolyQ]
      embed_mul := fun x y => by simp only [cycEffOps]; rw [hmod_eval, ← aeval_toPolyQ, toPolyQ_polyMulQ, map_mul, aeval_toPolyQ, aeval_toPolyQ]
      isZero_iff := h_isZero
      embed_inv := fun x hnz => by
        have hnz_rem : polyNormQ (polyModQ x ψ) ≠ [] := fun h0 => by
          have : (cycEffOps ψ).isZero x = true := by simp [cycEffOps, h0]
          rw [hnz] at this; exact Bool.false_ne_true this
        have hunit := h_gcd_unit x hnz_rem
        obtain ⟨hbez, _, _⟩ := polyExtGcdQ_spec (polyModQ x ψ) ψ
        let g := (polyExtGcdQ (polyModQ x ψ) ψ).1
        let u := (polyExtGcdQ (polyModQ x ψ) ψ).2.1
        have hg_deg : (toPolyQ g).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
        have hg_norm_ne : polyNormQ g ≠ [] := fun h0 => hunit.ne_zero (by rw [← toPolyQ_polyNormQ g, h0]; simp)
        have hnorm_deg : (polyNormQ g).length - 1 = 0 := by
          rw [← toPolyQ_natDegree_eq_pred (polyNormQ g) (polyNormQ_idempotent g).symm hg_norm_ne,
            toPolyQ_polyNormQ, hg_deg]
        let c := polyLeadQ (polyNormQ g)
        have hc0 : c ≠ 0 := polyNormQ_last_ne_zero g hg_norm_ne
        have hg_eq_C : toPolyQ g = Polynomial.C c := by
          have hC := Polynomial.eq_C_of_natDegree_eq_zero hg_deg
          have hlen1 : (polyNormQ g).length = 1 := by have := List.length_pos_of_ne_nil hg_norm_ne; omega
          have hcoeff := toPolyQ_coeff_last (polyNormQ g) (polyNormQ_idempotent g).symm hg_norm_ne
          rw [toPolyQ_polyNormQ, hlen1, Nat.sub_self, hC, Polynomial.coeff_C_zero] at hcoeff
          rw [hC, hcoeff]
        have hbez_eval := congrArg (Polynomial.aeval ζ) hbez
        simp only [map_add, map_mul, hψ_eval, mul_zero, add_zero] at hbez_eval
        have hinv_def : polyModInvQ ψ x = polyModQ (polyScaleQ c⁻¹ u) ψ := by
          dsimp only [polyModInvQ]
          have hne_b : (polyNormQ (polyModQ x ψ)).isEmpty = false := by
            cases h0 : (polyNormQ (polyModQ x ψ)).isEmpty
            · rfl
            · exact absurd (List.isEmpty_iff.1 h0) hnz_rem
          simp only [hne_b, c, g, u, hc0, ↓reduceIte, Bool.false_eq_true]
        change polyEvalC (polyModInvQ ψ x) ζ = (polyEvalC x ζ)⁻¹
        rw [hinv_def, hmod_eval, ← aeval_toPolyQ, toPolyQ_polyScaleQ, map_mul,
          Polynomial.aeval_C, eq_ratCast, aeval_toPolyQ]
        have hrem_eq : Polynomial.aeval ζ (toPolyQ (polyModQ x ψ)) = polyEvalC x ζ := by
          rw [aeval_toPolyQ, hmod_eval]
        rw [hrem_eq] at hbez_eval
        apply eq_inv_of_mul_eq_one_left
        calc ((c⁻¹ : ℚ) : ℂ) * polyEvalC u ζ * polyEvalC x ζ
            = (c : ℂ)⁻¹ * (polyEvalC u ζ * polyEvalC x ζ) := by push_cast; ring
          _ = (c : ℂ)⁻¹ * Polynomial.aeval ζ (toPolyQ g) := by rw [← aeval_toPolyQ, hbez_eval]
          _ = (c : ℂ)⁻¹ * (c : ℂ) := by rw [hg_eq_C, Polynomial.aeval_C, eq_ratCast]
          _ = 1 := inv_mul_cancel₀ (by exact_mod_cast hc0) }

def selectIndepRowsCyc (ψ : List ℤ) (n : ℕ) (rows : List (List (List ℤ))) : List ℕ :=
  rrefSelect (cycEffOps (ψ.map fun z : ℤ => (z : ℚ))) n
    (rows.map (List.map (List.map fun z : ℤ => (z : ℚ))))

def selectIndepRowDataCyc (ψ : List ℤ) (n : ℕ) (rows : List (List (List ℤ))) :
    List (List (List ℤ)) :=
  (selectIndepRowsCyc ψ n rows).map fun i => rows.getD i []

def matRankCyc (ψ : List ℤ) (n : ℕ) (rows : List (List (List ℤ))) : ℕ :=
  (selectIndepRowsCyc ψ n rows).length

end CycRREF

/-! ## 5. Computability Audit -/

section RREFChecks

#assert_computable normRowLen rowSubMul rowScale reduceVec rrefStep rrefSelectAux rrefSelect
  rrefSelectRows ratEffOps selectIndepRowsQ selectIndepRowDataQ selectIndepRowsInt
  selectIndepRowDataInt matRankQ detQAux detQ polyNormQ polyAddRawQ polyAddQ polySubRawQ polySubQ
  polyScaleQ polyMulRawQ polyMulQ polyLeadQ polyShiftScaleQ polyDivModAuxQ polyDivModQ polyModQ
  polyExtGcdAuxQ polyExtGcdQ polyModInvQ cycEffOps selectIndepRowsCyc selectIndepRowDataCyc
  matRankCyc

end RREFChecks

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN
