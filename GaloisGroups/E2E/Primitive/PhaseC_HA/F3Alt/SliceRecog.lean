import Mathlib
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.Rigidity
import GaloisGroups.E2E.CameronGalois.JohnsonComp

set_option autoImplicit false

/-!
# `F3.alt` Slice Recognition (`GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.SliceRecog`)

Computable symmetry helpers, basis pairs, 3-hop heavy-component extractor (`heavyCompOf`),
and deterministic slice recognition (`reconSliceCore`, unifying `p = 2` via
`JohnsonComp.johnsonIsoC` and `p ≥ 3` via `reconRookSlice`).
-/

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Equiv GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

/-! ### Section 1: Computable symmetry helpers, basis pairs, and 3-hop slice extractor -/

/-- `gAdj` is symmetric. -/
lemma gAdj_symm (Γ : GraphData) (u v : Fin Γ.N) : gAdj Γ u v = gAdj Γ v u := by
  unfold gAdj
  have hne : (u != v) = (v != u) := by
    apply Bool.eq_iff_iff.2; rw [bne_iff_ne, bne_iff_ne]; exact ne_comm
  rw [hne, Bool.or_comm]

/-- `gAdj` is irreflexive. -/
lemma gAdj_irrefl (Γ : GraphData) (u : Fin Γ.N) : gAdj Γ u u = false := by
  simp [gAdj]

/-- `heavyAdj` is symmetric. -/
lemma heavyAdj_symm (Γ : GraphData) (base : Fin Γ.N) (c : ℕ) (u v : Fin Γ.N) :
    heavyAdj Γ base c u v = heavyAdj Γ base c v u := by
  unfold heavyAdj
  have hcn : commonNbrs Γ u v = commonNbrs Γ v u := by
    unfold commonNbrs; congr 1; funext w; rw [Bool.and_comm]
  rw [hcn, gAdj_symm Γ u v]
  cases gAdj Γ base u <;> cases gAdj Γ base v <;> rfl

/-- `heavyAdj` is irreflexive. -/
lemma heavyAdj_irrefl (Γ : GraphData) (base : Fin Γ.N) (c : ℕ) (u : Fin Γ.N) :
    heavyAdj Γ base c u u = false := by
  simp [heavyAdj, gAdj_irrefl]

/-- Canonical root pair `(i_k, j_k)` with `rootVecA p c i_k j_k = Pi.single k 1`. -/
def basisPair (p c : ℕ) (hc : 3 ≤ c) (k : Fin (altDim p c)) : Fin c × Fin c :=
  if hdiv : p ∣ c then
    (⟨k.1 + 1, by have := k.isLt; simp [altDim, hdiv] at this; omega⟩, ⟨c - 1, by omega⟩)
  else
    (⟨k.1, by have := k.isLt; simp [altDim, hdiv] at this; omega⟩, ⟨c - 1, by omega⟩)

/-- 3-hop heavy-adjacency ball of a seed vertex `u` inside `verts`. -/
def heavyCompOf (Γ : GraphData) (base : Fin Γ.N) (c : ℕ)
    (verts : List (Fin Γ.N)) (u : Fin Γ.N) : List (Fin Γ.N) :=
  let step (cur : List (Fin Γ.N)) : List (Fin Γ.N) :=
    verts.filter fun w => (w ∈ cur) || cur.any fun z => heavyAdj Γ base c z w
  step (step (step [u]))

/-! ### Section 2: Computable slice recognizers (`reconRookSlice`, `reconJ2Slice`, `reconSliceCore`) -/

/-- Verify that `tbl : Fin c → Fin c → Fin Γ.N` gives an isomorphism from `Rook(c)` onto
`(S, heavyAdj Γ base c)`. -/
def checkRookTable (Γ : GraphData) (base : Fin Γ.N) (c : ℕ) (S : List (Fin Γ.N))
    (tbl : Fin c → Fin c → Fin Γ.N) : Bool :=
  let memOk := (List.finRange c).all fun i => (List.finRange c).all fun j =>
    if i = j then true else decide (tbl i j ∈ S)
  let adjOk := (List.finRange c).all fun i => (List.finRange c).all fun j =>
    (List.finRange c).all fun k => (List.finRange c).all fun l =>
      if i = j ∨ k = l then true
      else
        decide (tbl i j = tbl k l ↔ (i = k ∧ j = l)) &&
        decide (heavyAdj Γ base c (tbl i j) (tbl k l) =
          decide ((i = k ∧ j ≠ l) ∨ (j = l ∧ i ≠ k)))
  memOk && adjOk

/-- Deterministic `Rook(c)` slice recognizer (`p ≥ 3`, `5 ≤ c`). -/
def reconRookSlice (Γ : GraphData) (base : Fin Γ.N) (c : ℕ) (S : List (Fin Γ.N)) :
    Option (Fin c → Fin c → Fin Γ.N) :=
  if hc : 5 ≤ c then
    if S.length = c * (c - 1) then
      match S with
      | [] => none
      | v0 :: _ =>
        let N0 := S.filter fun u => heavyAdj Γ base c v0 u
        match N0 with
        | [] => none
        | w0 :: _ =>
          let C1 := w0 :: N0.filter fun u => heavyAdj Γ base c w0 u
          let C2 := N0.filter fun u => u != w0 && !heavyAdj Γ base c w0 u
          if C1.length = c - 2 ∧ C2.length = c - 2 then
            let row0 (j : Fin c) : Fin Γ.N :=
              if j.1 = 0 then base else if j.1 = 1 then v0 else C1.getD (j.1 - 2) base
            let col1 (i : Fin c) : Fin Γ.N :=
              if i.1 = 0 then v0 else if i.1 = 1 then base
              else (C2.find? fun v =>
                (S.filter fun z => heavyAdj Γ base c (row0 i) z && heavyAdj Γ base c v z).length == 1).getD base
            let mid (i j : Fin c) : Fin Γ.N :=
              (S.find? fun z =>
                z != v0 && heavyAdj Γ base c (col1 i) z && heavyAdj Γ base c (row0 j) z).getD base
            let row1 (j : Fin c) : Fin Γ.N :=
              let t : Fin c := if j.1 = 2 then ⟨3, by omega⟩ else ⟨2, by omega⟩
              let known := row0 j ::
                ((List.finRange c).filter fun i => 2 ≤ i.1 && i != j).map fun i => mid i j
              (S.find? fun z =>
                heavyAdj Γ base c (row0 j) z && heavyAdj Γ base c (mid t j) z && !(z ∈ known)).getD base
            let col0 (i : Fin c) : Fin Γ.N :=
              let t : Fin c := if i.1 = 2 then ⟨3, by omega⟩ else ⟨2, by omega⟩
              let known := col1 i ::
                ((List.finRange c).filter fun j => 2 ≤ j.1 && j != i).map fun j => mid i j
              (S.find? fun z =>
                heavyAdj Γ base c (col1 i) z && heavyAdj Γ base c (mid i t) z && !(z ∈ known)).getD base
            let v10 : Fin Γ.N :=
              (S.find? fun z =>
                heavyAdj Γ base c (row1 ⟨2, by omega⟩) z && heavyAdj Γ base c (col0 ⟨2, by omega⟩) z).getD base
            let tbl (i j : Fin c) : Fin Γ.N :=
              if i = j then base
              else if i.1 = 0 then row0 j
              else if j.1 = 1 then col1 i
              else if i.1 = 1 ∧ j.1 = 0 then v10
              else if i.1 = 1 then row1 j
              else if j.1 = 0 then col0 i
              else mid i j
            if checkRookTable Γ base c S tbl then some tbl else none
          else none
    else none
  else none

/-- Deterministic `J(c, 2)` slice recognizer (`p = 2`, `5 ≤ c`) via `JohnsonComp.johnsonIsoC`. -/
def reconJ2Slice (Γ : GraphData) (base : Fin Γ.N) (c : ℕ) (S : List (Fin Γ.N)) :
    Option (Fin c → Fin c → Fin Γ.N) :=
  if hc : 5 ≤ c then
    if hnd : S.Nodup then
      if hlen : S.length = c * (c - 1) / 2 then
        let G : SimpleGraph (Fin S.length) :=
          { Adj := fun u v => u ≠ v ∧ heavyAdj Γ base c (S.get u) (S.get v) = true
            symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [heavyAdj_symm]; exact h.2⟩⟩
            loopless := ⟨fun _ h => h.1 rfl⟩ }
        letI : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (u ≠ v ∧ _))
        match johnsonRecognize (fGraphOf G) with
        | some (k, fam) =>
          if hk : k = 2 then
            if hcard : fam.card = c then
              if hchk : (fGraphOf G).Check 2 fam then
                let iso := johnsonIsoC hchk
                let tbl (i j : Fin c) : Fin Γ.N :=
                  if hij : i = j then base
                  else
                    let pair : {T : Finset (Fin fam.card) // T.card = 2} :=
                      ⟨{finCongr hcard.symm i, finCongr hcard.symm j},
                        Finset.card_pair ((finCongr hcard.symm).injective.ne hij)⟩
                    S.get (iso.symm pair)
                some tbl
              else none
            else none
          else none
        | none => none
      else none
    else none
  else none

/-- Unified computable slice recognizer (`p = 2` via `reconJ2Slice`, `p ≥ 3` via `reconRookSlice`). -/
def reconSliceCore (Γ : GraphData) (base : Fin Γ.N) (p c : ℕ) (S : List (Fin Γ.N)) :
    Option (Fin c → Fin c → Fin Γ.N) :=
  if p = 2 then reconJ2Slice Γ base c S else reconRookSlice Γ base c S


/-- First two distinct indices in `Fin c` outside `{u, v, w}` (`5 ≤ c`). -/
def twoOther (c : ℕ) (hc : 5 ≤ c) (u v w : Fin c) : Fin c × Fin c :=
  let rem := (List.finRange c).filter fun k => k != u && k != v && k != w
  (rem.getD 0 ⟨0, by omega⟩, rem.getD 1 ⟨1, by omega⟩)

/-- First index in `Fin c` outside `{u, v}` (`3 ≤ c`). -/
def oneOther (c : ℕ) (hc : 3 ≤ c) (u v : Fin c) : Fin c :=
  ((List.finRange c).filter fun k => k != u && k != v).getD 0 ⟨0, by omega⟩

section SliceComputabilityChecks
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.basisPair
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.heavyCompOf
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.checkRookTable
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.reconRookSlice
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.reconJ2Slice
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.reconSliceCore
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.twoOther
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.oneOther
end SliceComputabilityChecks

/-! ### Section 3: Algebraic & slice-recognition specifications -/

noncomputable section SliceRecogProofs

lemma basisPair_ne {p c : ℕ} (hc : 3 ≤ c) (k : Fin (altDim p c)) :
    (basisPair p c hc k).1 ≠ (basisPair p c hc k).2 := by
  unfold basisPair
  split_ifs with hdiv
  · intro h; have hv := congrArg Fin.val h; dsimp at hv
    have := k.isLt; simp [altDim, hdiv] at this; omega
  · intro h; have hv := congrArg Fin.val h; dsimp at hv
    have := k.isLt; simp [altDim, hdiv] at this; omega

lemma rootVecA_basisPair {p c : ℕ} (hc : 3 ≤ c) (k : Fin (altDim p c)) :
    rootVecA p c (basisPair p c hc k).1 (basisPair p c hc k).2 = Pi.single k (1 : ZMod p) := by
  funext j
  unfold basisPair rootVecA projAltVec
  split_ifs with hdiv
  · dsimp only
    have hlt := k.isLt; have hltj := j.isLt; simp [altDim, hdiv] at hlt hltj
    have h1 : (⟨j.1 + 1, by omega⟩ : Fin c) = ⟨k.1 + 1, by omega⟩ ↔ j = k := by
      simp [Fin.ext_iff]
    have h2 : (⟨j.1 + 1, by omega⟩ : Fin c) ≠ ⟨c - 1, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    have h3 : (⟨0, by omega⟩ : Fin c) ≠ ⟨k.1 + 1, by omega⟩ := by
      simp [Fin.ext_iff]
    have h4 : (⟨0, by omega⟩ : Fin c) ≠ ⟨c - 1, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    simp [h1, h2, h3, h4, Pi.single_apply]
  · dsimp only
    have hlt := k.isLt; have hltj := j.isLt; simp [altDim, hdiv] at hlt hltj
    have h1 : (⟨j.1, by omega⟩ : Fin c) = ⟨k.1, by omega⟩ ↔ j = k := by
      simp [Fin.ext_iff]
    have h2 : (⟨j.1, by omega⟩ : Fin c) ≠ ⟨c - 1, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    simp [h1, h2, Pi.single_apply]

lemma digitsToNat_snoc (p : ℕ) : ∀ (k : ℕ) (v : Fin (k + 1) → ℕ),
    digitsToNat p (k + 1) v =
      digitsToNat p k (fun i => v i.castSucc) + p ^ k * v ⟨k, Nat.lt_succ_self k⟩
  | 0, v => by simp [digitsToNat]
  | k + 1, v => by
    change v 0 + p * digitsToNat p (k + 1) (fun i => v i.succ) =
      (v 0 + p * digitsToNat p k (fun i => v i.castSucc.succ)) + p ^ (k + 1) * v ⟨k + 1, Nat.lt_succ_self _⟩
    rw [digitsToNat_snoc p k (fun i => v i.succ)]
    change v 0 + p * (digitsToNat p k (fun i => v i.castSucc.succ) + p ^ k * v ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) = _
    rw [pow_succ]; ring

lemma twoOther_spec {c : ℕ} (hc : 5 ≤ c) (u v w : Fin c) :
    let (k1, k2) := twoOther c hc u v w
    k1 ≠ k2 ∧ k1 ≠ u ∧ k1 ≠ v ∧ k1 ≠ w ∧ k2 ≠ u ∧ k2 ≠ v ∧ k2 ≠ w := by
  dsimp only [twoOther]
  let rem := (List.finRange c).filter fun k => k != u && k != v && k != w
  have hnd : rem.Nodup := (List.nodup_finRange c).filter _
  have hcard : 2 ≤ rem.length := by
    rw [← List.toFinset_card_of_nodup hnd]
    have hsub : ({u, v, w}ᶜ : Finset (Fin c)) ⊆ rem.toFinset := by
      intro k hk
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp only [rem, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        Bool.and_eq_true, bne_iff_ne]
      exact ⟨⟨hk.1, hk.2.1⟩, hk.2.2⟩
    have hc_le := Finset.card_le_card hsub
    rw [Finset.card_compl, Fintype.card_fin] at hc_le
    have h3 : ({u, v, w} : Finset (Fin c)).card ≤ 3 :=
      (Finset.card_insert_le u {v, w}).trans (Nat.add_le_add_right (Finset.card_le_two) 1)
    omega
  have h0 : rem.getD 0 ⟨0, by omega⟩ = rem[0]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have h1 : rem.getD 1 ⟨1, by omega⟩ = rem[1]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  rw [h0, h1]
  have hm0 := List.mem_filter.1 (List.getElem_mem (by omega : 0 < rem.length))
  have hm1 := List.mem_filter.1 (List.getElem_mem (by omega : 1 < rem.length))
  simp only [Bool.and_eq_true, bne_iff_ne] at hm0 hm1
  have hne : rem[0]'(by omega) ≠ rem[1]'(by omega) := by
    intro heq
    have := (List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) heq
    simp at this
  exact ⟨hne, hm0.2.1.1, hm0.2.1.2, hm0.2.2, hm1.2.1.1, hm1.2.1.2, hm1.2.2⟩

lemma oneOther_spec {c : ℕ} (hc : 3 ≤ c) (u v : Fin c) :
    oneOther c hc u v ≠ u ∧ oneOther c hc u v ≠ v := by
  dsimp only [oneOther]
  let rem := (List.finRange c).filter fun k => k != u && k != v
  have hnd : rem.Nodup := (List.nodup_finRange c).filter _
  have hcard : 1 ≤ rem.length := by
    rw [← List.toFinset_card_of_nodup hnd]
    have hsub : ({u, v}ᶜ : Finset (Fin c)) ⊆ rem.toFinset := by
      intro k hk
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp only [rem, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        Bool.and_eq_true, bne_iff_ne]
      exact hk
    have hc_le := Finset.card_le_card hsub
    rw [Finset.card_compl, Fintype.card_fin] at hc_le
    have h2 : ({u, v} : Finset (Fin c)).card ≤ 2 := Finset.card_le_two
    omega
  have hget : rem.getD 0 ⟨0, by omega⟩ = rem[0]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  rw [hget]
  have hm := List.mem_filter.1 (List.getElem_mem (by omega : 0 < rem.length))
  simp only [Bool.and_eq_true, bne_iff_ne] at hm
  exact hm.2

/-- Helper: graph isomorphism transports `heavyAdj` identically. -/
lemma heavyAdj_iso {Γ₁ Γ₂ : GraphData} (ψ : Fin Γ₁.N ≃ Fin Γ₂.N)
    (hψ : ∀ u v, gAdj Γ₁ u v = gAdj Γ₂ (ψ u) (ψ v))
    (base u v : Fin Γ₁.N) (c : ℕ) :
    heavyAdj Γ₁ base c u v = heavyAdj Γ₂ (ψ base) c (ψ u) (ψ v) := by
  unfold heavyAdj
  rw [hψ base u, hψ base v, hψ u v]
  have hlen : ((commonNbrs Γ₁ u v).filter fun w => gAdj Γ₁ base w).length =
      ((commonNbrs Γ₂ (ψ u) (ψ v)).filter fun w => gAdj Γ₂ (ψ base) w).length := by
    have h1 : ((commonNbrs Γ₁ u v).filter fun w => gAdj Γ₁ base w).toFinset.card =
        ((commonNbrs Γ₁ u v).filter fun w => gAdj Γ₁ base w).length :=
      List.toFinset_card_of_nodup (((List.nodup_finRange Γ₁.N).filter _).filter _)
    have h2 : ((commonNbrs Γ₂ (ψ u) (ψ v)).filter fun w => gAdj Γ₂ (ψ base) w).toFinset.card =
        ((commonNbrs Γ₂ (ψ u) (ψ v)).filter fun w => gAdj Γ₂ (ψ base) w).length :=
      List.toFinset_card_of_nodup (((List.nodup_finRange Γ₂.N).filter _).filter _)
    rw [← h1, ← h2]
    refine Finset.card_bij (fun w _ => ψ w) ?_ (fun _ _ _ _ h => ψ.injective h) ?_
    · intro w hw
      simp only [List.mem_toFinset, List.mem_filter, commonNbrs, List.mem_finRange, true_and,
        Bool.and_eq_true] at hw ⊢
      rw [← hψ, ← hψ, ← hψ]; exact hw
    · intro w hw
      refine ⟨ψ.symm w, ?_, ψ.apply_symm_apply w⟩
      simp only [List.mem_toFinset, List.mem_filter, commonNbrs, List.mem_finRange, true_and,
        Bool.and_eq_true] at hw ⊢
      rw [hψ, hψ, hψ, ψ.apply_symm_apply]; exact hw
  rw [hlen]

/-- On any graph isomorphic to `Γ_model` (`p ≥ 2`, `10 ≤ c`, `p^b + 3 < c`), the 3-hop heavy ball
`heavyCompOf` of `ψ.symm (e (x₀ + r_{i₀ j₀} ⊗ w₀))` around `ψ.symm (e x₀)` is the exact `±w₀`-slice! -/
lemma heavyCompOf_model_eq {Γ : GraphData} {p c b : ℕ} [Fact p.Prime]
    (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b) (hpb : p ^ b + 3 < c)
    {OB : List (Fin b → ZMod p)} (hOB0 : ∀ w ∈ OB, w ≠ 0)
    (ψ : Fin Γ.N ≃ Fin (p ^ (altDim p c * b)))
    (hψ : ∀ u v, gAdj Γ u v =
      gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB)) (ψ u) (ψ v))
    (x₀ : Fin (altDim p c * b) → ZMod p)
    {w₀ : Fin b → ZMod p} (hw₀ : w₀ ∈ OB) {i₀ j₀ : Fin c} (h0 : i₀ ≠ j₀) :
    let e := zvecEquivFin p (altDim p c * b) hp
    let base := ψ.symm (e x₀)
    let u₀ := ψ.symm (e (x₀ + tensorVec p (altDim p c) b (rootVecA p c i₀ j₀) w₀))
    let S := heavyCompOf Γ base c (nbrList Γ base) u₀
    S.Nodup ∧
      ∀ v : Fin Γ.N, v ∈ S ↔
        ∃ i j : Fin c, i ≠ j ∧
          v = ψ.symm (e (x₀ + tensorVec p (altDim p c) b (rootVecA p c i j) w₀)) := by
  classical
  intro e base u₀ S
  let m := altDim p c * b
  let Γm := modelGraphOfGenList p c b hp (genW2Tensor p c b OB)
  have hmem_W : ∀ z : Fin m → ZMod p,
      z ∈ genW2Tensor p c b OB ↔
      ∃ w ∈ OB, ∃ a₁ a₂ : Fin c, a₁ ≠ a₂ ∧ z = tensorVec p (altDim p c) b (rootVecA p c a₁ a₂) w := by
    intro z; simp only [genW2Tensor, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨w, hw, a₁, a₂, h⟩; split_ifs at h with h12
      · exact ⟨w, hw, a₁, a₂, h12, (Option.some.inj h).symm⟩
    · rintro ⟨w, hw, a₁, a₂, h12, rfl⟩; exact ⟨w, hw, a₁, a₂, by simp [h12]⟩
  have htr_adj : ∀ a d : Fin m → ZMod p,
      gAdj Γ (ψ.symm (e (x₀ + a))) (ψ.symm (e (x₀ + d))) = gAdj Γm (e a) (e d) := fun a d => by
    rw [hψ, ψ.apply_symm_apply, ψ.apply_symm_apply]
    apply Bool.eq_iff_iff.2
    rw [modelGraphOfGenList_adj_iff, modelGraphOfGenList_adj_iff]
    simp only [e, Equiv.symm_apply_apply, ne_eq, Equiv.apply_eq_iff_eq, add_right_inj, add_sub_add_left_eq_sub]
  have htr_hv : ∀ a d : Fin m → ZMod p,
      heavyAdj Γ base c (ψ.symm (e (x₀ + a))) (ψ.symm (e (x₀ + d))) =
        heavyAdj Γm (e 0) c (e a) (e d) := fun a d => by
    let ψt : Fin Γ.N ≃ Fin Γm.N :=
      ψ.trans ((zvecEquivFin p m hp).symm.trans ((Equiv.addLeft (-x₀)).trans (zvecEquivFin p m hp)))
    have hψt_eq : ∀ y : Fin m → ZMod p, ψt (ψ.symm (e (x₀ + y))) = e y := fun y => by
      simp only [ψt, e, m, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      change zvecEquivFin p (altDim p c * b) hp (-x₀ + (x₀ + y)) = _
      rw [neg_add_cancel_left]
    have hψt_base : ψt base = e 0 := by simpa [base] using hψt_eq 0
    have hψt_adj : ∀ u v : Fin Γ.N, gAdj Γ u v = gAdj Γm (ψt u) (ψt v) := fun u v => by
      obtain ⟨yu, rfl⟩ : ∃ yu, u = ψ.symm (e (x₀ + yu)) := ⟨e.symm (ψ u) - x₀, by simp [e]⟩
      obtain ⟨yv, rfl⟩ : ∃ yv, v = ψ.symm (e (x₀ + yv)) := ⟨e.symm (ψ v) - x₀, by simp [e]⟩
      rw [hψt_eq, hψt_eq, htr_adj]
    rw [heavyAdj_iso ψt hψt_adj, hψt_base, hψt_eq, hψt_eq]
  have hhv_slice : ∀ {i j k l : Fin c} (_ : i ≠ j) (_ : k ≠ l) {w : Fin b → ZMod p} (_ : w ∈ OB),
      heavyAdj Γ base c (ψ.symm (e (x₀ + tensorVec p (altDim p c) b (rootVecA p c i j) w₀)))
        (ψ.symm (e (x₀ + tensorVec p (altDim p c) b (rootVecA p c k l) w))) = true ↔
        ∃ t : Fin c, t ≠ i ∧ t ≠ j ∧
          (tensorVec p (altDim p c) b (rootVecA p c k l) w =
            tensorVec p (altDim p c) b (rootVecA p c i t) w₀ ∨
           tensorVec p (altDim p c) b (rootVecA p c k l) w =
            tensorVec p (altDim p c) b (rootVecA p c t j) w₀) := by
    intro i j k l hij hkl w hw
    rw [htr_hv]
    have h := heavyAdj_model_iff hp hc hb hpb hOB0 hij hkl hw₀ hw
    dsimp only at h; exact h
  have hnb_iff : ∀ v : Fin Γ.N, v ∈ nbrList Γ base ↔
      ∃ w ∈ OB, ∃ i j : Fin c, i ≠ j ∧
        v = ψ.symm (e (x₀ + tensorVec p (altDim p c) b (rootVecA p c i j) w)) := by
    intro v
    obtain ⟨y, rfl⟩ : ∃ y, v = ψ.symm (e (x₀ + y)) :=
      ⟨e.symm (ψ v) - x₀, by simp [e]⟩
    simp only [nbrList, List.mem_filter, List.mem_finRange, true_and]
    have hbase0 : base = ψ.symm (e (x₀ + 0)) := by simp [base]
    rw [hbase0, htr_adj, modelGraphOfGenList_adj_iff]
    simp only [e, Equiv.symm_apply_apply, sub_zero, zero_sub, ne_eq, Equiv.apply_eq_iff_eq]
    constructor
    · rintro ⟨_, h1 | h2⟩
      · obtain ⟨w, hw, i, j, hij, rfl⟩ := (hmem_W y).1 h1
        exact ⟨w, hw, i, j, hij, rfl⟩
      · obtain ⟨w, hw, i, j, hij, heq⟩ := (hmem_W (-y)).1 h2
        refine ⟨w, hw, j, i, hij.symm, ?_⟩
        have hy : y = tensorVec p (altDim p c) b (rootVecA p c j i) w := by
          rw [tensorVec_rootVecA_neg i j w, ← heq, neg_neg]
        rw [hy]
    · rintro ⟨w, hw, i, j, hij, heq⟩
      have hy : y = tensorVec p (altDim p c) b (rootVecA p c i j) w :=
        add_left_cancel heq
      subst hy
      exact ⟨(tensorVec_rootVecA_ne_zero (by omega) hb hij (hOB0 w hw)).symm,
        Or.inl ((hmem_W _).2 ⟨w, hw, i, j, hij, rfl⟩)⟩
  let InSlice (v : Fin Γ.N) : Prop :=
    ∃ i j : Fin c, i ≠ j ∧ v = ψ.symm (e (x₀ + tensorVec p (altDim p c) b (rootVecA p c i j) w₀))
  let step (cur : List (Fin Γ.N)) : List (Fin Γ.N) :=
    (nbrList Γ base).filter fun w => (w ∈ cur) || cur.any fun z => heavyAdj Γ base c z w
  have hstep_closed : ∀ cur : List (Fin Γ.N), (∀ z ∈ cur, InSlice z) →
      ∀ v ∈ step cur, InSlice v := by
    intro cur hcur v hv
    simp only [step, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hv
    rcases hv.2 with hmem | ⟨z, hz, hhv⟩
    · exact hcur v hmem
    · obtain ⟨i, j, hij, rfl⟩ := hcur z hz
      obtain ⟨w, hw, k, l, hkl, rfl⟩ := (hnb_iff v).1 hv.1
      obtain ⟨t, hti, htj, hL | hR⟩ := (hhv_slice hij hkl hw).1 hhv
      · exact ⟨i, t, hti.symm, by rw [hL]⟩
      · exact ⟨t, j, htj, by rw [hR]⟩
  have hstep_mono : ∀ (cur : List (Fin Γ.N)) (v : Fin Γ.N), InSlice v →
      (v ∈ cur ∨ ∃ z ∈ cur, heavyAdj Γ base c z v = true) → v ∈ step cur := by
    intro cur v hv hor
    simp only [step, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
    obtain ⟨i, j, hij, rfl⟩ := hv
    exact ⟨(hnb_iff _).2 ⟨w₀, hw₀, i, j, hij, rfl⟩, hor⟩
  have hhv_row : ∀ (a d t : Fin c), a ≠ d → a ≠ t → d ≠ t →
      heavyAdj Γ base c (ψ.symm (e (x₀ + tensorVec p (altDim p c) b (rootVecA p c a d) w₀)))
        (ψ.symm (e (x₀ + tensorVec p (altDim p c) b (rootVecA p c a t) w₀))) = true :=
    fun a d t had hat hdt => (hhv_slice had hat hw₀).2 ⟨t, hat.symm, hdt.symm, Or.inl rfl⟩
  have hhv_col : ∀ (a d t : Fin c), a ≠ d → t ≠ d → a ≠ t →
      heavyAdj Γ base c (ψ.symm (e (x₀ + tensorVec p (altDim p c) b (rootVecA p c a d) w₀)))
        (ψ.symm (e (x₀ + tensorVec p (altDim p c) b (rootVecA p c t d) w₀))) = true :=
    fun a d t had htd hat => (hhv_slice had htd hw₀).2 ⟨t, hat.symm, htd, Or.inr rfl⟩
  have hS_nd : S.Nodup := ((List.nodup_finRange Γ.N).filter _).filter _
  refine ⟨hS_nd, fun v => ⟨?_, ?_⟩⟩
  · exact hstep_closed _ (hstep_closed _ (hstep_closed _ (fun z hz => by
      simp only [List.mem_singleton] at hz; subst hz; exact ⟨i₀, j₀, h0, rfl⟩))) v
  · rintro ⟨i, j, hij, rfl⟩
    let mk (a d : Fin c) : Fin Γ.N := ψ.symm (e (x₀ + tensorVec p (altDim p c) b (rootVecA p c a d) w₀))
    change mk i j ∈ step (step (step [mk i₀ j₀]))
    have h0_s1 : mk i₀ j₀ ∈ step [mk i₀ j₀] :=
      hstep_mono _ _ ⟨i₀, j₀, h0, rfl⟩ (Or.inl (by simp))
    by_cases hi : i = i₀
    · subst i
      by_cases hj : j = j₀
      · subst j; exact hstep_mono _ _ ⟨i₀, j₀, h0, rfl⟩
          (Or.inl (hstep_mono _ _ ⟨i₀, j₀, h0, rfl⟩ (Or.inl h0_s1)))
      · have h1 : mk i₀ j ∈ step [mk i₀ j₀] :=
          hstep_mono _ _ ⟨i₀, j, hij, rfl⟩ (Or.inr ⟨mk i₀ j₀, by simp, hhv_row i₀ j₀ j h0 hij (Ne.symm hj)⟩)
        exact hstep_mono _ _ ⟨i₀, j, hij, rfl⟩ (Or.inl (hstep_mono _ _ ⟨i₀, j, hij, rfl⟩ (Or.inl h1)))
    · by_cases hj : j = j₀
      · subst j
        have h1 : mk i j₀ ∈ step [mk i₀ j₀] :=
          hstep_mono _ _ ⟨i, j₀, hij, rfl⟩ (Or.inr ⟨mk i₀ j₀, by simp, hhv_col i₀ j₀ i h0 hij (Ne.symm hi)⟩)
        exact hstep_mono _ _ ⟨i, j₀, hij, rfl⟩ (Or.inl (hstep_mono _ _ ⟨i, j₀, hij, rfl⟩ (Or.inl h1)))
      · by_cases hji0 : j = i₀
        · subst j
          by_cases hij0 : i = j₀
          · subst i
            -- 3 hops: `(i₀, j₀) → (i₀, t) → (j₀, t) → (j₀, i₀)`!
            let t := oneOther c (by omega) i₀ j₀
            have ht := oneOther_spec (by omega) i₀ j₀
            have h1 : mk i₀ t ∈ step [mk i₀ j₀] :=
              hstep_mono _ _ ⟨i₀, t, ht.1.symm, rfl⟩
                (Or.inr ⟨mk i₀ j₀, by simp, hhv_row i₀ j₀ t h0 ht.1.symm ht.2.symm⟩)
            have h2 : mk j₀ t ∈ step (step [mk i₀ j₀]) :=
              hstep_mono _ _ ⟨j₀, t, ht.2.symm, rfl⟩
                (Or.inr ⟨mk i₀ t, h1, hhv_col i₀ t j₀ ht.1.symm ht.2.symm h0⟩)
            exact hstep_mono _ _ ⟨j₀, i₀, h0.symm, rfl⟩
              (Or.inr ⟨mk j₀ t, h2, hhv_row j₀ t i₀ ht.2.symm h0.symm ht.1⟩)
          · -- 2 hops: `(i₀, j₀) → (i, j₀) → (i, i₀)`!
            have h1 : mk i j₀ ∈ step [mk i₀ j₀] :=
              hstep_mono _ _ ⟨i, j₀, hij0, rfl⟩
                (Or.inr ⟨mk i₀ j₀, by simp, hhv_col i₀ j₀ i h0 hij0 (Ne.symm hi)⟩)
            have h2 : mk i i₀ ∈ step (step [mk i₀ j₀]) :=
              hstep_mono _ _ ⟨i, i₀, hij, rfl⟩
                (Or.inr ⟨mk i j₀, h1, hhv_row i j₀ i₀ hij0 hij h0.symm⟩)
            exact hstep_mono _ _ ⟨i, i₀, hij, rfl⟩ (Or.inl h2)
        · -- 2 hops: `(i₀, j₀) → (i₀, j) → (i, j)`!
          have h1 : mk i₀ j ∈ step [mk i₀ j₀] :=
            hstep_mono _ _ ⟨i₀, j, Ne.symm hji0, rfl⟩
              (Or.inr ⟨mk i₀ j₀, by simp, hhv_row i₀ j₀ j h0 (Ne.symm hji0) (Ne.symm hj)⟩)
          have h2 : mk i j ∈ step (step [mk i₀ j₀]) :=
            hstep_mono _ _ ⟨i, j, hij, rfl⟩
              (Or.inr ⟨mk i₀ j, h1, hhv_col i₀ j i (Ne.symm hji0) hij (Ne.symm hi)⟩)
          exact hstep_mono _ _ ⟨i, j, hij, rfl⟩ (Or.inl h2)

/-- Abstract completeness of `reconRookSlice`: on ANY `Nodup` list `S` in bijection with `OffDiag c`
whose `heavyAdj` is `rookAdj`, `reconRookSlice` succeeds and recovers `f ∘ (σ × σ)` or `f^T ∘ (σ × σ)`! -/
lemma reconRookSlice_complete_abstract {Γ : GraphData} {base : Fin Γ.N} {c : ℕ} (hc : 5 ≤ c)
    {S : List (Fin Γ.N)} (hS_nd : S.Nodup) (f : Fin c → Fin c → Fin Γ.N)
    (hS_mem : ∀ v, v ∈ S ↔ ∃ i j : Fin c, i ≠ j ∧ v = f i j)
    (hf_inj : ∀ i j k l : Fin c, i ≠ j → k ≠ l → f i j = f k l → i = k ∧ j = l)
    (hf_adj : ∀ i j k l : Fin c, i ≠ j → k ≠ l →
      heavyAdj Γ base c (f i j) (f k l) = decide ((i = k ∧ j ≠ l) ∨ (j = l ∧ i ≠ k))) :
    ∃ (tbl : Fin c → Fin c → Fin Γ.N) (σ : Perm (Fin c)),
      reconRookSlice Γ base c S = some tbl ∧
      ((∀ i j : Fin c, i ≠ j → tbl i j = f (σ i) (σ j)) ∨
       (∀ i j : Fin c, i ≠ j → tbl i j = f (σ j) (σ i))) := by
  classical
  have hS_len : S.length = c * (c - 1) := by
    rw [← List.toFinset_card_of_nodup hS_nd]
    let emb : OffDiag c → Fin Γ.N := fun x => f x.1.1 x.1.2
    have hEq : S.toFinset = Finset.univ.image emb := by
      ext v; simp only [List.mem_toFinset, hS_mem, Finset.mem_image, Finset.mem_univ, true_and, emb]
      exact ⟨fun ⟨i, j, hij, h⟩ => ⟨⟨(i, j), hij⟩, h.symm⟩, fun ⟨⟨⟨i, j⟩, hij⟩, h⟩ => ⟨i, j, hij, h.symm⟩⟩
    have hinj : Function.Injective emb := fun ⟨⟨i, j⟩, hij⟩ ⟨⟨k, l⟩, hkl⟩ h => by
      obtain ⟨rfl, rfl⟩ := hf_inj i j k l hij hkl h; rfl
    rw [hEq, Finset.card_image_of_injective _ hinj, Finset.card_univ]
    have hcard_od : Fintype.card (OffDiag c) = c * (c - 1) := by
      have hsub : (Finset.univ.filter fun p : Fin c × Fin c => p.1 ≠ p.2).card = c * (c - 1) := by
        have hdiag : (Finset.univ.filter fun p : Fin c × Fin c => p.1 = p.2).card = c := by
          have : (Finset.univ.filter fun p : Fin c × Fin c => p.1 = p.2) =
              Finset.univ.image fun i : Fin c => (i, i) := by
            ext ⟨a, b⟩; simp [eq_comm]
          rw [this, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_fin]
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin c × Fin c)))
          (p := fun p : Fin c × Fin c => p.1 = p.2)
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdiag] at htot
        have hmul_sub : c * c - c = c * (c - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
        have hne_card : (Finset.univ.filter fun p : Fin c × Fin c => p.1 ≠ p.2).card = c * c - c :=
          Nat.eq_sub_of_add_eq' htot
        rw [hne_card, hmul_sub]
      rw [← hsub, Fintype.card_subtype]
    exact hcard_od
  have hS_ne : S ≠ [] := fun h => by
    rw [h, List.length_nil] at hS_len
    have : 0 < c * (c - 1) := Nat.mul_pos (by omega) (by omega)
    omega
  cases hS_eq : S with
  | nil => exact absurd hS_eq hS_ne
  | cons v0 rest =>
    rw [← hS_eq]
    have hv0_mem : v0 ∈ S := by rw [hS_eq]; exact List.mem_cons_self
    obtain ⟨r0, c0, hrc0, hv0_eq⟩ := (hS_mem v0).1 hv0_mem
    let N0 := S.filter fun u => heavyAdj Γ base c v0 u
    have hN0_mem : ∀ u, u ∈ N0 ↔
        (∃ j : Fin c, j ≠ r0 ∧ j ≠ c0 ∧ u = f r0 j) ∨ (∃ i : Fin c, i ≠ r0 ∧ i ≠ c0 ∧ u = f i c0) := by
      intro u; simp only [N0, List.mem_filter, hS_mem]
      constructor
      · rintro ⟨⟨i, j, hij, rfl⟩, hhv⟩
        rw [hv0_eq, hf_adj r0 c0 i j hrc0 hij, decide_eq_true_eq] at hhv
        rcases hhv with ⟨rfl, hne⟩ | ⟨rfl, hne⟩
        · exact Or.inl ⟨j, hij.symm, hne.symm, rfl⟩
        · exact Or.inr ⟨i, hne.symm, hij, rfl⟩
      · rintro (⟨j, hjr, hjc, rfl⟩ | ⟨i, hir, hic, rfl⟩)
        · exact ⟨⟨r0, j, hjr.symm, rfl⟩, by rw [hv0_eq, hf_adj r0 c0 r0 j hrc0 hjr.symm]; simp [hjc.symm]⟩
        · exact ⟨⟨i, c0, hic, rfl⟩, by rw [hv0_eq, hf_adj r0 c0 i c0 hrc0 hic]; simp [hir.symm]⟩
    have hN0_ne : N0 ≠ [] := by
      intro h0
      let j := oneOther c (by omega) r0 c0
      have hj := oneOther_spec (by omega) r0 c0
      have : f r0 j ∈ N0 := (hN0_mem _).2 (Or.inl ⟨j, hj.1, hj.2, rfl⟩)
      rw [h0] at this; cases this
    cases hN0_eq : N0 with
    | nil => exact absurd hN0_eq hN0_ne
    | cons w0 restN =>
      have hw0_mem : w0 ∈ N0 := by rw [hN0_eq]; exact List.mem_cons_self
      -- Core orientation lemma: given ANY `g` with the same properties AND `w0 = g a0 j0` (row clique!),
      -- `reconRookSlice` recovers `g ∘ (σ × σ)`!
      have hcore : ∀ (g : Fin c → Fin c → Fin Γ.N) (a0 b0 : Fin c) (hab0 : a0 ≠ b0),
          (∀ v, v ∈ S ↔ ∃ i j : Fin c, i ≠ j ∧ v = g i j) →
          (∀ i j k l : Fin c, i ≠ j → k ≠ l → g i j = g k l → i = k ∧ j = l) →
          (∀ i j k l : Fin c, i ≠ j → k ≠ l →
            heavyAdj Γ base c (g i j) (g k l) = decide ((i = k ∧ j ≠ l) ∨ (j = l ∧ i ≠ k))) →
          v0 = g a0 b0 →
          (∃ j0 : Fin c, j0 ≠ a0 ∧ j0 ≠ b0 ∧ w0 = g a0 j0) →
          ∃ (tbl : Fin c → Fin c → Fin Γ.N) (σ : Perm (Fin c)),
            reconRookSlice Γ base c S = some tbl ∧
            ∀ i j : Fin c, i ≠ j → tbl i j = g (σ i) (σ j) := by
        intro g a0 b0 hab0 hg_mem hg_inj hg_adj hv0_g ⟨j0, hj0a, hj0b, hw0_g⟩
        let C1 := w0 :: N0.filter fun u => heavyAdj Γ base c w0 u
        let C2 := N0.filter fun u => u != w0 && !heavyAdj Γ base c w0 u
        have hN0_g : ∀ u, u ∈ N0 ↔
            (∃ j : Fin c, j ≠ a0 ∧ j ≠ b0 ∧ u = g a0 j) ∨ (∃ i : Fin c, i ≠ a0 ∧ i ≠ b0 ∧ u = g i b0) := by
          intro u; simp only [N0, List.mem_filter, hg_mem]
          constructor
          · rintro ⟨⟨i, j, hij, rfl⟩, hhv⟩
            rw [hv0_g, hg_adj a0 b0 i j hab0 hij, decide_eq_true_eq] at hhv
            rcases hhv with ⟨rfl, hne⟩ | ⟨rfl, hne⟩
            · exact Or.inl ⟨j, hij.symm, hne.symm, rfl⟩
            · exact Or.inr ⟨i, hne.symm, hij, rfl⟩
          · rintro (⟨j, hja, hjb, rfl⟩ | ⟨i, hia, hib, rfl⟩)
            · exact ⟨⟨a0, j, hja.symm, rfl⟩, by rw [hv0_g, hg_adj a0 b0 a0 j hab0 hja.symm]; simp [hjb.symm]⟩
            · exact ⟨⟨i, b0, hib, rfl⟩, by rw [hv0_g, hg_adj a0 b0 i b0 hab0 hib]; simp [hia.symm]⟩
        have hC1_mem : ∀ u, u ∈ C1 ↔ ∃ j : Fin c, j ≠ a0 ∧ j ≠ b0 ∧ u = g a0 j := by
          intro u; simp only [C1, List.mem_cons, List.mem_filter, hN0_g]
          constructor
          · rintro (rfl | ⟨⟨j, hja, hjb, rfl⟩ | ⟨i, hia, hib, rfl⟩, hhv⟩)
            · exact ⟨j0, hj0a, hj0b, hw0_g⟩
            · exact ⟨j, hja, hjb, rfl⟩
            · rw [hw0_g, hg_adj a0 j0 i b0 hj0a.symm hib, decide_eq_true_eq] at hhv
              rcases hhv with ⟨h1, _⟩ | ⟨h2, _⟩
              · exact absurd h1.symm hia
              · exact absurd h2 hj0b
          · rintro ⟨j, hja, hjb, rfl⟩
            by_cases hjj0 : j = j0
            · exact Or.inl (by rw [hjj0, hw0_g])
            · exact Or.inr ⟨Or.inl ⟨j, hja, hjb, rfl⟩, by
                rw [hw0_g, hg_adj a0 j0 a0 j hj0a.symm hja.symm]; simp [Ne.symm hjj0]⟩
        have hC2_mem : ∀ u, u ∈ C2 ↔ ∃ i : Fin c, i ≠ a0 ∧ i ≠ b0 ∧ u = g i b0 := by
          intro u; simp only [C2, List.mem_filter, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', hN0_g]
          constructor
          · rintro ⟨⟨j, hja, hjb, rfl⟩ | ⟨i, hia, hib, rfl⟩, hne, hnhv⟩
            · exfalso
              have hjj0 : j ≠ j0 := fun h => hne (by rw [h, hw0_g])
              rw [hw0_g, hg_adj a0 j0 a0 j hj0a.symm hja.symm] at hnhv
              simp [hjj0.symm] at hnhv
            · exact ⟨i, hia, hib, rfl⟩
          · rintro ⟨i, hia, hib, rfl⟩
            refine ⟨Or.inr ⟨i, hia, hib, rfl⟩, fun h => ?_, ?_⟩
            · rw [hw0_g] at h; exact hia (hg_inj i b0 a0 j0 hib hj0a.symm h).1
            · rw [hw0_g, hg_adj a0 j0 i b0 hj0a.symm hib]; simp [hia.symm, hj0b, hj0b.symm, hia]
        have hC1_nd : C1.Nodup := by
          refine List.nodup_cons.2 ⟨?_, (hS_nd.filter _).filter _⟩
          simp [heavyAdj_irrefl]
        have hC2_nd : C2.Nodup := (hS_nd.filter _).filter _
        have hC1_len : C1.length = c - 2 := by
          rw [← List.toFinset_card_of_nodup hC1_nd]
          have hEq : C1.toFinset = (({a0, b0}ᶜ : Finset (Fin c))).image (fun j => g a0 j) := by
            ext u; simp only [List.mem_toFinset, hC1_mem, Finset.mem_image, Finset.mem_compl,
              Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun ⟨j, h1, h2, h3⟩ => ⟨j, ⟨h1, h2⟩, h3.symm⟩, fun ⟨j, ⟨h1, h2⟩, h3⟩ => ⟨j, h1, h2, h3.symm⟩⟩
          rw [hEq, Finset.card_image_of_injOn (fun x hx y hy hxy => by
            simp only [Finset.mem_coe, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hx hy
            exact (hg_inj a0 x a0 y (Ne.symm hx.1) (Ne.symm hy.1) hxy).2),
            Finset.card_compl, Finset.card_pair hab0, Fintype.card_fin]
        have hC2_len : C2.length = c - 2 := by
          rw [← List.toFinset_card_of_nodup hC2_nd]
          have hEq : C2.toFinset = (({a0, b0}ᶜ : Finset (Fin c))).image (fun i => g i b0) := by
            ext u; simp only [List.mem_toFinset, hC2_mem, Finset.mem_image, Finset.mem_compl,
              Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun ⟨i, h1, h2, h3⟩ => ⟨i, ⟨h1, h2⟩, h3.symm⟩, fun ⟨i, ⟨h1, h2⟩, h3⟩ => ⟨i, h1, h2, h3.symm⟩⟩
          rw [hEq, Finset.card_image_of_injOn (fun x hx y hy hxy => by
            simp only [Finset.mem_coe, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hx hy
            exact (hg_inj x b0 y b0 hx.2 hy.2 hxy).1),
            Finset.card_compl, Finset.card_pair hab0, Fintype.card_fin]
        -- Build `σ : Perm (Fin c)` sending `0 ↦ a0`, `1 ↦ b0`, and `k ≥ 2 ↦ j` with `C1[k-2] = g a0 j`!
        have hC1_ex : ∀ k : Fin c, 2 ≤ k.1 → ∃ j : Fin c, j ≠ a0 ∧ j ≠ b0 ∧ C1.getD (k.1 - 2) base = g a0 j := by
          intro k hk
          have hlt : k.1 - 2 < C1.length := by have := k.isLt; omega
          rw [List.getD_eq_getElem _ _ hlt]
          exact (hC1_mem _).1 (List.getElem_mem hlt)
        let σFun : Fin c → Fin c := fun k =>
          if h0 : k.1 = 0 then a0
          else if h1 : k.1 = 1 then b0
          else (hC1_ex k (by omega)).choose
        have hσFun_spec : ∀ k : Fin c, 2 ≤ k.1 →
            σFun k ≠ a0 ∧ σFun k ≠ b0 ∧ C1.getD (k.1 - 2) base = g a0 (σFun k) := by
          intro k hk
          have h0 : k.1 ≠ 0 := by omega
          have h1 : k.1 ≠ 1 := by omega
          simp only [σFun, h0, h1, ↓reduceIte]
          exact (hC1_ex k hk).choose_spec
        have hσFun_inj : Function.Injective σFun := by
          intro k₁ k₂ h12
          by_cases h10 : k₁.1 = 0 <;> by_cases h20 : k₂.1 = 0
          · exact Fin.ext (h10.trans h20.symm)
          · by_cases h21 : k₂.1 = 1
            · simp only [σFun, h10, h20, h21, ↓reduceIte] at h12; exact absurd h12 hab0
            · have hs := (hσFun_spec k₂ (by omega)).1; simp only [σFun, h10, ↓reduceIte] at h12; exact absurd h12.symm hs
          · by_cases h11 : k₁.1 = 1
            · simp only [σFun, h10, h11, h20, ↓reduceIte] at h12; exact absurd h12.symm hab0
            · have hs := (hσFun_spec k₁ (by omega)).1; simp only [σFun, h20, ↓reduceIte] at h12; exact absurd h12 hs
          · by_cases h11 : k₁.1 = 1 <;> by_cases h21 : k₂.1 = 1
            · exact Fin.ext (h11.trans h21.symm)
            · have hs := (hσFun_spec k₂ (by omega)).2.1; simp only [σFun, h10, h11, ↓reduceIte] at h12; exact absurd h12.symm hs
            · have hs := (hσFun_spec k₁ (by omega)).2.1; simp only [σFun, h20, h21, ↓reduceIte] at h12; exact absurd h12 hs
            · have hs1 := (hσFun_spec k₁ (by omega)).2.2
              have hs2 := (hσFun_spec k₂ (by omega)).2.2
              rw [h12, ← hs2] at hs1
              have hlt1 : k₁.1 - 2 < C1.length := by have := k₁.isLt; omega
              have hlt2 : k₂.1 - 2 < C1.length := by have := k₂.isLt; omega
              rw [List.getD_eq_getElem _ _ hlt1, List.getD_eq_getElem _ _ hlt2] at hs1
              have hidx := (List.nodup_iff_injective_getElem.1 hC1_nd) (a₁ := ⟨k₁.1 - 2, hlt1⟩) (a₂ := ⟨k₂.1 - 2, hlt2⟩) hs1
              exact Fin.ext (by have := congrArg Fin.val hidx; dsimp at this; omega)
        let σ : Perm (Fin c) := Equiv.ofBijective σFun (Finite.injective_iff_bijective.1 hσFun_inj)
        have hσ0 : σ ⟨0, by omega⟩ = a0 := by simp [σ, σFun]
        have hσ1 : σ ⟨1, by omega⟩ = b0 := by simp [σ, σFun]
        have hσ_eq_0 : ∀ k : Fin c, k.1 = 0 → σ k = a0 := fun k hk => by rw [show k = ⟨0, by omega⟩ from Fin.ext hk, hσ0]
        have hσ_eq_1 : ∀ k : Fin c, k.1 = 1 → σ k = b0 := fun k hk => by rw [show k = ⟨1, by omega⟩ from Fin.ext hk, hσ1]
        have hσ_spec : ∀ k : Fin c, 2 ≤ k.1 →
            σ k ≠ a0 ∧ σ k ≠ b0 ∧ C1.getD (k.1 - 2) base = g a0 (σ k) := hσFun_spec
        -- Helper: `List.find?` finds the unique matching element `x₀` in a list!
        have hfind_uniq : ∀ (L : List (Fin Γ.N)) (P : Fin Γ.N → Bool) (x₀ : Fin Γ.N),
            x₀ ∈ L → P x₀ = true → (∀ y ∈ L, P y = true → y = x₀) → (L.find? P).getD base = x₀ := by
          intro L P x₀ hx hP huniq
          cases hf : L.find? P with
          | none => exact absurd hP (by simpa using List.find?_eq_none.1 hf x₀ hx)
          | some y =>
            simp only [Option.getD_some]
            exact huniq y (List.mem_of_find?_eq_some hf) (List.find?_some hf)
        -- Now evaluate every table entry of `reconRookSlice`!
        let row0 (j : Fin c) : Fin Γ.N :=
          if j.1 = 0 then base else if j.1 = 1 then v0 else C1.getD (j.1 - 2) base
        let col1 (i : Fin c) : Fin Γ.N :=
          if i.1 = 0 then v0 else if i.1 = 1 then base
          else (C2.find? fun v =>
            (S.filter fun z => heavyAdj Γ base c (row0 i) z && heavyAdj Γ base c v z).length == 1).getD base
        let mid (i j : Fin c) : Fin Γ.N :=
          (S.find? fun z =>
            z != v0 && heavyAdj Γ base c (col1 i) z && heavyAdj Γ base c (row0 j) z).getD base
        let row1 (j : Fin c) : Fin Γ.N :=
          let t : Fin c := if j.1 = 2 then ⟨3, by omega⟩ else ⟨2, by omega⟩
          let known := row0 j ::
            ((List.finRange c).filter fun i => 2 ≤ i.1 && i != j).map fun i => mid i j
          (S.find? fun z =>
            heavyAdj Γ base c (row0 j) z && heavyAdj Γ base c (mid t j) z && !(z ∈ known)).getD base
        let col0 (i : Fin c) : Fin Γ.N :=
          let t : Fin c := if i.1 = 2 then ⟨3, by omega⟩ else ⟨2, by omega⟩
          let known := col1 i ::
            ((List.finRange c).filter fun j => 2 ≤ j.1 && j != i).map fun j => mid i j
          (S.find? fun z =>
            heavyAdj Γ base c (col1 i) z && heavyAdj Γ base c (mid i t) z && !(z ∈ known)).getD base
        let v10 : Fin Γ.N :=
          (S.find? fun z =>
            heavyAdj Γ base c (row1 ⟨2, by omega⟩) z && heavyAdj Γ base c (col0 ⟨2, by omega⟩) z).getD base
        let tbl (i j : Fin c) : Fin Γ.N :=
          if i = j then base
          else if i.1 = 0 then row0 j
          else if j.1 = 1 then col1 i
          else if i.1 = 1 ∧ j.1 = 0 then v10
          else if i.1 = 1 then row1 j
          else if j.1 = 0 then col0 i
          else mid i j
        have hrow0 : ∀ j : Fin c, j.1 ≠ 0 → row0 j = g a0 (σ j) := by
          intro j hj0; dsimp only [row0]; rw [if_neg hj0]
          by_cases hj1 : j.1 = 1
          · rw [if_pos hj1, hσ_eq_1 j hj1, hv0_g]
          · rw [if_neg hj1]; exact (hσFun_spec j (by omega)).2.2
        have hcol1 : ∀ i : Fin c, i.1 ≠ 1 → col1 i = g (σ i) b0 := by
          intro i hi1; dsimp only [col1]
          by_cases hi0 : i.1 = 0
          · rw [if_pos hi0, hσ_eq_0 i hi0, hv0_g]
          · rw [if_neg hi0, if_neg hi1]
            have hi2 : 2 ≤ i.1 := by omega
            have hσi := hσ_spec i hi2
            have hrow0i : row0 i = g a0 (σ i) := hrow0 i hi0
            have hcn_card : ∀ m : Fin c, m ≠ a0 → m ≠ b0 →
                (S.filter fun z => heavyAdj Γ base c (g a0 (σ i)) z && heavyAdj Γ base c (g m b0) z).length =
                  if m = σ i then 1 else 2 := by
              intro m hma hmb
              rw [← List.toFinset_card_of_nodup (hS_nd.filter _)]
              by_cases hmeq : m = σ i
              · subst m; rw [if_pos rfl]
                have hEq : (S.filter fun z => heavyAdj Γ base c (g a0 (σ i)) z && heavyAdj Γ base c (g (σ i) b0) z).toFinset = {g a0 b0} := by
                  ext z; simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, hg_mem, Finset.mem_singleton]
                  constructor
                  · rintro ⟨⟨x, y, hxy, rfl⟩, h1, h2⟩
                    rw [hg_adj a0 (σ i) x y hma.symm hxy, decide_eq_true_eq] at h1
                    rw [hg_adj (σ i) b0 x y hmb hxy, decide_eq_true_eq] at h2
                    rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases h2 with ⟨h3, _⟩ | ⟨h3, _⟩
                    · exact absurd h3 hma
                    · subst h3; rfl
                    · exact absurd h3 hxy.symm
                    · exact absurd h3.symm hmb
                  · rintro rfl
                    exact ⟨⟨a0, b0, hab0, rfl⟩,
                      by rw [hg_adj a0 (σ i) a0 b0 hma.symm hab0]; simp [hmb, hmb.symm],
                      by rw [hg_adj (σ i) b0 a0 b0 hmb hab0]; simp [hma, hma.symm]⟩
                rw [hEq, Finset.card_singleton]
              · rw [if_neg hmeq]
                have hEq : (S.filter fun z => heavyAdj Γ base c (g a0 (σ i)) z && heavyAdj Γ base c (g m b0) z).toFinset =
                    {g a0 b0, g m (σ i)} := by
                  ext z; simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, hg_mem,
                    Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨⟨x, y, hxy, rfl⟩, h1, h2⟩
                    rw [hg_adj a0 (σ i) x y hσi.1.symm hxy, decide_eq_true_eq] at h1
                    rw [hg_adj m b0 x y hmb hxy, decide_eq_true_eq] at h2
                    rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases h2 with ⟨h3, _⟩ | ⟨h3, _⟩
                    · exact absurd h3 hma
                    · subst h3; exact Or.inl rfl
                    · subst h3; exact Or.inr rfl
                    · exact absurd h3 hσi.2.1.symm
                  · rintro (rfl | rfl)
                    · exact ⟨⟨a0, b0, hab0, rfl⟩,
                        by rw [hg_adj a0 (σ i) a0 b0 hσi.1.symm hab0]; simp [hσi.2.1, hσi.2.1.symm],
                        by rw [hg_adj m b0 a0 b0 hmb hab0]; simp [hma, hma.symm]⟩
                    · exact ⟨⟨m, σ i, hmeq, rfl⟩,
                        by rw [hg_adj a0 (σ i) m (σ i) hσi.1.symm hmeq]; simp [hma, hma.symm],
                        by rw [hg_adj m b0 m (σ i) hmb hmeq]; simp [hσi.2.1, hσi.2.1.symm]⟩
                rw [hEq, Finset.card_pair (fun h => hma (hg_inj a0 b0 m (σ i) hab0 hmeq h).1.symm)]
            refine hfind_uniq C2 _ (g (σ i) b0) ((hC2_mem _).2 ⟨σ i, hσi.1, hσi.2.1, rfl⟩) ?_ ?_
            · rw [hrow0i, hcn_card (σ i) hσi.1 hσi.2.1]; simp
            · intro y hy hp
              obtain ⟨m, hma, hmb, rfl⟩ := (hC2_mem y).1 hy
              rw [hrow0i, hcn_card m hma hmb, beq_iff_eq] at hp
              by_cases hmeq : m = σ i
              · rw [hmeq]
              · rw [if_neg hmeq] at hp; omega
        have hmid : ∀ i j : Fin c, 2 ≤ i.1 → 2 ≤ j.1 → i ≠ j → mid i j = g (σ i) (σ j) := by
          intro i j hi hj hij
          have hσi := hσ_spec i hi; have hσj := hσ_spec j hj
          have hσij : σ i ≠ σ j := σ.injective.ne hij
          dsimp only [mid]
          rw [hcol1 i (by omega), hrow0 j (by omega)]
          refine hfind_uniq S _ (g (σ i) (σ j)) ((hg_mem _).2 ⟨σ i, σ j, hσij, rfl⟩) ?_ ?_
          · simp only [Bool.and_eq_true, bne_iff_ne]
            refine ⟨⟨fun h => hσi.1 (hg_inj (σ i) (σ j) a0 b0 hσij hab0 (h.trans hv0_g)).1, ?_⟩, ?_⟩
            · rw [hg_adj (σ i) b0 (σ i) (σ j) hσi.2.1 hσij]; simp [hσj.2.1, hσj.2.1.symm]
            · rw [hg_adj a0 (σ j) (σ i) (σ j) hσj.1.symm hσij]; simp [hσi.1, hσi.1.symm]
          · intro z hz hp
            obtain ⟨x, y, hxy, rfl⟩ := (hg_mem z).1 hz
            simp only [Bool.and_eq_true, bne_iff_ne] at hp
            rw [hg_adj (σ i) b0 x y hσi.2.1 hxy, decide_eq_true_eq] at hp
            rw [hg_adj a0 (σ j) x y hσj.1.symm hxy, decide_eq_true_eq] at hp
            rcases hp.1.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hp.2 with ⟨h3, _⟩ | ⟨h3, _⟩
            · exact absurd h3.symm hσi.1
            · subst h3; rfl
            · subst h3; exact absurd hv0_g.symm hp.1.1
            · exact absurd h3 hσj.2.1
        have hrow1 : ∀ j : Fin c, 2 ≤ j.1 → row1 j = g b0 (σ j) := by
          intro j hj
          have hσj := hσ_spec j hj
          dsimp only [row1]
          set t : Fin c := if j.1 = 2 then ⟨3, by omega⟩ else ⟨2, by omega⟩
          have ht2 : 2 ≤ t.1 := by dsimp only [t]; split_ifs <;> simp
          have htj : t ≠ j := by dsimp only [t]; split_ifs with h <;> intro heq <;>
            (have := congrArg Fin.val heq; simp at this; omega)
          have hσt := hσ_spec t ht2
          have hσtj : σ t ≠ σ j := σ.injective.ne htj
          have hrt : mid t j = g (σ t) (σ j) := hmid t j ht2 hj htj
          have hr0 : row0 j = g a0 (σ j) := hrow0 j (by omega)
          let known := row0 j :: ((List.finRange c).filter fun i => 2 ≤ i.1 && i != j).map fun i => mid i j
          have hknown_mem : ∀ z, z ∈ known ↔ z = g a0 (σ j) ∨ ∃ i : Fin c, 2 ≤ i.1 ∧ i ≠ j ∧ z = g (σ i) (σ j) := by
            intro z; simp only [known, List.mem_cons, List.mem_map, List.mem_filter, List.mem_finRange,
              true_and, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, hr0]
            constructor
            · rintro (rfl | ⟨i, ⟨hi2, hij⟩, rfl⟩); · exact Or.inl rfl
              · exact Or.inr ⟨i, hi2, hij, hmid i j hi2 hj hij⟩
            · rintro (rfl | ⟨i, hi2, hij, rfl⟩); · exact Or.inl rfl
              · exact Or.inr ⟨i, ⟨hi2, hij⟩, hmid i j hi2 hj hij⟩
          refine hfind_uniq S _ (g b0 (σ j)) ((hg_mem _).2 ⟨b0, σ j, hσj.2.1.symm, rfl⟩) ?_ ?_
          · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
            refine ⟨⟨?_, ?_⟩, fun hm => ?_⟩
            · rw [hr0, hg_adj a0 (σ j) b0 (σ j) hσj.1.symm hσj.2.1.symm]; simp [hab0, hab0.symm]
            · rw [hrt, hg_adj (σ t) (σ j) b0 (σ j) hσtj hσj.2.1.symm]; simp [hσt.2.1, hσt.2.1.symm]
            · rcases (hknown_mem _).1 hm with h1 | ⟨i, hi2, hij, h1⟩
              · exact hab0 (hg_inj b0 (σ j) a0 (σ j) hσj.2.1.symm hσj.1.symm h1).1.symm
              · exact (hσ_spec i hi2).2.1 (hg_inj b0 (σ j) (σ i) (σ j) hσj.2.1.symm (σ.injective.ne hij) h1).1.symm
          · intro z hz hp
            obtain ⟨x, y, hxy, rfl⟩ := (hg_mem z).1 hz
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp
            obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp
            rw [hr0, hg_adj a0 (σ j) x y hσj.1.symm hxy, decide_eq_true_eq] at hp1
            rw [hrt, hg_adj (σ t) (σ j) x y hσtj hxy, decide_eq_true_eq] at hp2
            have hy_eq : y = σ j := by
              rcases hp1 with ⟨rfl, hne1⟩ | ⟨rfl, _⟩
              · rcases hp2 with ⟨h3, _⟩ | ⟨rfl, _⟩
                · exact absurd h3 hσt.1
                · exact absurd rfl hne1
              · rfl
            subst hy_eq
            obtain ⟨i, rfl⟩ := σ.surjective x
            have hi0 : i.1 ≠ 0 := fun h => hp3 ((hknown_mem _).2 (Or.inl (by rw [hσ_eq_0 i h])))
            have hi2 : ¬ 2 ≤ i.1 := fun h => hp3 ((hknown_mem _).2 (Or.inr ⟨i, h, fun heq => hxy (by rw [heq]), rfl⟩))
            rw [hσ_eq_1 i (by omega)]
        have hcol0 : ∀ i : Fin c, 2 ≤ i.1 → col0 i = g (σ i) a0 := by
          intro i hi
          have hσi := hσ_spec i hi
          dsimp only [col0]
          set t : Fin c := if i.1 = 2 then ⟨3, by omega⟩ else ⟨2, by omega⟩
          have ht2 : 2 ≤ t.1 := by dsimp only [t]; split_ifs <;> simp
          have hit : i ≠ t := by dsimp only [t]; split_ifs with h <;> intro heq <;>
            (have := congrArg Fin.val heq; simp at this; omega)
          have hσt := hσ_spec t ht2
          have hσit : σ i ≠ σ t := σ.injective.ne hit
          have hmt : mid i t = g (σ i) (σ t) := hmid i t hi ht2 hit
          have hc1 : col1 i = g (σ i) b0 := hcol1 i (by omega)
          let known := col1 i :: ((List.finRange c).filter fun j => 2 ≤ j.1 && j != i).map fun j => mid i j
          have hknown_mem : ∀ z, z ∈ known ↔ z = g (σ i) b0 ∨ ∃ j : Fin c, 2 ≤ j.1 ∧ j ≠ i ∧ z = g (σ i) (σ j) := by
            intro z; simp only [known, List.mem_cons, List.mem_map, List.mem_filter, List.mem_finRange,
              true_and, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, hc1]
            constructor
            · rintro (rfl | ⟨j, ⟨hj2, hji⟩, rfl⟩); · exact Or.inl rfl
              · exact Or.inr ⟨j, hj2, hji, hmid i j hi hj2 hji.symm⟩
            · rintro (rfl | ⟨j, hj2, hji, rfl⟩); · exact Or.inl rfl
              · exact Or.inr ⟨j, ⟨hj2, hji⟩, hmid i j hi hj2 hji.symm⟩
          refine hfind_uniq S _ (g (σ i) a0) ((hg_mem _).2 ⟨σ i, a0, hσi.1, rfl⟩) ?_ ?_
          · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
            refine ⟨⟨?_, ?_⟩, fun hm => ?_⟩
            · rw [hc1, hg_adj (σ i) b0 (σ i) a0 hσi.2.1 hσi.1]; simp [hab0, hab0.symm]
            · rw [hmt, hg_adj (σ i) (σ t) (σ i) a0 hσit hσi.1]; simp [hσt.1, hσt.1.symm]
            · rcases (hknown_mem _).1 hm with h1 | ⟨j, hj2, hji, h1⟩
              · exact hab0 (hg_inj (σ i) a0 (σ i) b0 hσi.1 hσi.2.1 h1).2
              · exact (hσ_spec j hj2).1 (hg_inj (σ i) a0 (σ i) (σ j) hσi.1 (σ.injective.ne hji.symm) h1).2.symm
          · intro z hz hp
            obtain ⟨x, y, hxy, rfl⟩ := (hg_mem z).1 hz
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp
            obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp
            rw [hc1, hg_adj (σ i) b0 x y hσi.2.1 hxy, decide_eq_true_eq] at hp1
            rw [hmt, hg_adj (σ i) (σ t) x y hσit hxy, decide_eq_true_eq] at hp2
            have hx_eq : x = σ i := by
              rcases hp1 with ⟨rfl, _⟩ | ⟨rfl, hne1⟩
              · rfl
              · rcases hp2 with ⟨rfl, _⟩ | ⟨h3, _⟩
                · exact absurd rfl hne1
                · exact absurd h3 hσt.2.1
            subst hx_eq
            obtain ⟨j, rfl⟩ := σ.surjective y
            have hj1 : j.1 ≠ 1 := fun h => hp3 ((hknown_mem _).2 (Or.inl (by rw [hσ_eq_1 j h])))
            have hj2 : ¬ 2 ≤ j.1 := fun h => hp3 ((hknown_mem _).2 (Or.inr ⟨j, h, fun heq => hxy (by rw [heq]), rfl⟩))
            rw [hσ_eq_0 j (by omega)]
        have hv10 : v10 = g b0 a0 := by
          dsimp only [v10]
          have hσ2 := hσ_spec ⟨2, by omega⟩ (by simp)
          rw [hrow1 ⟨2, by omega⟩ (by simp), hcol0 ⟨2, by omega⟩ (by simp)]
          refine hfind_uniq S _ (g b0 a0) ((hg_mem _).2 ⟨b0, a0, hab0.symm, rfl⟩) ?_ ?_
          · simp only [Bool.and_eq_true]
            exact ⟨by rw [hg_adj b0 (σ ⟨2, by omega⟩) b0 a0 hσ2.2.1.symm hab0.symm]; simp [hσ2.1, hσ2.1.symm],
                   by rw [hg_adj (σ ⟨2, by omega⟩) a0 b0 a0 hσ2.1 hab0.symm]; simp [hσ2.2.1, hσ2.2.1.symm]⟩
          · intro z hz hp
            obtain ⟨x, y, hxy, rfl⟩ := (hg_mem z).1 hz
            simp only [Bool.and_eq_true] at hp
            rw [hg_adj b0 (σ ⟨2, by omega⟩) x y hσ2.2.1.symm hxy, decide_eq_true_eq] at hp
            rw [hg_adj (σ ⟨2, by omega⟩) a0 x y hσ2.1 hxy, decide_eq_true_eq] at hp
            rcases hp.1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hp.2 with ⟨h3, _⟩ | ⟨h3, _⟩
            · exact absurd h3 hσ2.2.1
            · rw [h3]
            · exact absurd h3 hxy.symm
            · exact absurd h3 hσ2.1.symm
        have htbl_eq : ∀ i j : Fin c, i ≠ j → tbl i j = g (σ i) (σ j) := by
          intro i j hij; dsimp only [tbl]; rw [if_neg hij]
          by_cases hi0 : i.1 = 0
          · rw [if_pos hi0, hσ_eq_0 i hi0]; exact hrow0 j (fun h => hij (Fin.ext (hi0.trans h.symm)))
          · rw [if_neg hi0]
            by_cases hj1 : j.1 = 1
            · rw [if_pos hj1, hσ_eq_1 j hj1]; exact hcol1 i (fun h => hij (Fin.ext (h.trans hj1.symm)))
            · rw [if_neg hj1]
              by_cases h10 : i.1 = 1 ∧ j.1 = 0
              · rw [if_pos h10, hσ_eq_1 i h10.1, hσ_eq_0 j h10.2]; exact hv10
              · rw [if_neg h10]
                by_cases hi1 : i.1 = 1
                · rw [if_pos hi1, hσ_eq_1 i hi1]
                  have hj0 : j.1 ≠ 0 := fun h => h10 ⟨hi1, h⟩
                  exact hrow1 j (by omega)
                · rw [if_neg hi1]
                  by_cases hj0 : j.1 = 0
                  · rw [if_pos hj0, hσ_eq_0 j hj0]; exact hcol0 i (by omega)
                  · rw [if_neg hj0]; exact hmid i j (by omega) (by omega) hij
        have hchk : checkRookTable Γ base c S tbl = true := by
          unfold checkRookTable; simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_imp_iff]
          refine ⟨fun i j => ?_, fun i j k l => ?_⟩
          · split_ifs with h; · rfl
            · rw [decide_eq_true_eq, htbl_eq i j h]; exact (hg_mem _).2 ⟨σ i, σ j, σ.injective.ne h, rfl⟩
          · split_ifs with h; · rfl
            · push_neg at h; obtain ⟨hij, hkl⟩ := h
              simp only [Bool.and_eq_true, decide_eq_true_eq, htbl_eq i j hij, htbl_eq k l hkl]
              refine ⟨⟨fun heq => by
                  obtain ⟨h1, h2⟩ := hg_inj _ _ _ _ (σ.injective.ne hij) (σ.injective.ne hkl) heq
                  exact ⟨σ.injective h1, σ.injective h2⟩,
                fun ⟨h1, h2⟩ => by rw [h1, h2]⟩, ?_⟩
              rw [hg_adj _ _ _ _ (σ.injective.ne hij) (σ.injective.ne hkl)]
              simp [σ.injective.eq_iff]
        refine ⟨tbl, σ, ?_, htbl_eq⟩
        unfold reconRookSlice
        rw [dif_pos hc, if_pos hS_len]
        have hstep1 : ∀ L : List (Fin Γ.N), L = v0 :: rest →
            (match L with
            | [] => none
            | v0' :: _ =>
              let N0' := S.filter fun u => heavyAdj Γ base c v0' u
              match N0' with
              | [] => none
              | w0' :: _ =>
                let C1' := w0' :: N0'.filter fun u => heavyAdj Γ base c w0' u
                let C2' := N0'.filter fun u => u != w0' && !heavyAdj Γ base c w0' u
                if C1'.length = c - 2 ∧ C2'.length = c - 2 then
                  let row0' (j : Fin c) : Fin Γ.N := if j.1 = 0 then base else if j.1 = 1 then v0' else C1'.getD (j.1 - 2) base
                  let col1' (i : Fin c) : Fin Γ.N := if i.1 = 0 then v0' else if i.1 = 1 then base else (C2'.find? fun v => (S.filter fun z => heavyAdj Γ base c (row0' i) z && heavyAdj Γ base c v z).length == 1).getD base
                  let mid' (i j : Fin c) : Fin Γ.N := (S.find? fun z => z != v0' && heavyAdj Γ base c (col1' i) z && heavyAdj Γ base c (row0' j) z).getD base
                  let row1' (j : Fin c) : Fin Γ.N :=
                    let t : Fin c := if j.1 = 2 then ⟨3, by omega⟩ else ⟨2, by omega⟩
                    let known := row0' j :: ((List.finRange c).filter fun i => 2 ≤ i.1 && i != j).map fun i => mid' i j
                    (S.find? fun z => heavyAdj Γ base c (row0' j) z && heavyAdj Γ base c (mid' t j) z && !(z ∈ known)).getD base
                  let col0' (i : Fin c) : Fin Γ.N :=
                    let t : Fin c := if i.1 = 2 then ⟨3, by omega⟩ else ⟨2, by omega⟩
                    let known := col1' i :: ((List.finRange c).filter fun j => 2 ≤ j.1 && j != i).map fun j => mid' i j
                    (S.find? fun z => heavyAdj Γ base c (col1' i) z && heavyAdj Γ base c (mid' i t) z && !(z ∈ known)).getD base
                  let v10' : Fin Γ.N := (S.find? fun z => heavyAdj Γ base c (row1' ⟨2, by omega⟩) z && heavyAdj Γ base c (col0' ⟨2, by omega⟩) z).getD base
                  let tbl' (i j : Fin c) : Fin Γ.N := if i = j then base else if i.1 = 0 then row0' j else if j.1 = 1 then col1' i else if i.1 = 1 ∧ j.1 = 0 then v10' else if i.1 = 1 then row1' j else if j.1 = 0 then col0' i else mid' i j
                  if checkRookTable Γ base c S tbl' then some tbl' else none
                else none) = some tbl := by
          intro L hL; subst hL; dsimp only
          have hstep2 : ∀ L2 : List (Fin Γ.N), L2 = w0 :: restN →
              (match L2 with
              | [] => none
              | w0' :: _ =>
                let C1' := w0' :: L2.filter fun u => heavyAdj Γ base c w0' u
                let C2' := L2.filter fun u => u != w0' && !heavyAdj Γ base c w0' u
                if C1'.length = c - 2 ∧ C2'.length = c - 2 then
                  let row0' (j : Fin c) : Fin Γ.N := if j.1 = 0 then base else if j.1 = 1 then v0 else C1'.getD (j.1 - 2) base
                  let col1' (i : Fin c) : Fin Γ.N := if i.1 = 0 then v0 else if i.1 = 1 then base else (C2'.find? fun v => (S.filter fun z => heavyAdj Γ base c (row0' i) z && heavyAdj Γ base c v z).length == 1).getD base
                  let mid' (i j : Fin c) : Fin Γ.N := (S.find? fun z => z != v0 && heavyAdj Γ base c (col1' i) z && heavyAdj Γ base c (row0' j) z).getD base
                  let row1' (j : Fin c) : Fin Γ.N :=
                    let t : Fin c := if j.1 = 2 then ⟨3, by omega⟩ else ⟨2, by omega⟩
                    let known := row0' j :: ((List.finRange c).filter fun i => 2 ≤ i.1 && i != j).map fun i => mid' i j
                    (S.find? fun z => heavyAdj Γ base c (row0' j) z && heavyAdj Γ base c (mid' t j) z && !(z ∈ known)).getD base
                  let col0' (i : Fin c) : Fin Γ.N :=
                    let t : Fin c := if i.1 = 2 then ⟨3, by omega⟩ else ⟨2, by omega⟩
                    let known := col1' i :: ((List.finRange c).filter fun j => 2 ≤ j.1 && j != i).map fun j => mid' i j
                    (S.find? fun z => heavyAdj Γ base c (col1' i) z && heavyAdj Γ base c (mid' i t) z && !(z ∈ known)).getD base
                  let v10' : Fin Γ.N := (S.find? fun z => heavyAdj Γ base c (row1' ⟨2, by omega⟩) z && heavyAdj Γ base c (col0' ⟨2, by omega⟩) z).getD base
                  let tbl' (i j : Fin c) : Fin Γ.N := if i = j then base else if i.1 = 0 then row0' j else if j.1 = 1 then col1' i else if i.1 = 1 ∧ j.1 = 0 then v10' else if i.1 = 1 then row1' j else if j.1 = 0 then col0' i else mid' i j
                  if checkRookTable Γ base c S tbl' then some tbl' else none
                else none) = some tbl := by
            intro L2 hL2; subst hL2; dsimp only
            have hC1_eq : (w0 :: (w0 :: restN).filter fun u => heavyAdj Γ base c w0 u) = C1 := by simp [C1, hN0_eq]
            have hC2_eq : ((w0 :: restN).filter fun u => u != w0 && !heavyAdj Γ base c w0 u) = C2 := by simp [C2, hN0_eq]
            rw [hC1_eq, hC2_eq, if_pos ⟨hC1_len, hC2_len⟩]
            change (if checkRookTable Γ base c S tbl then some tbl else none) = some tbl
            rw [if_pos hchk]
          exact hstep2 N0 hN0_eq
        exact hstep1 S hS_eq
      rcases (hN0_mem w0).1 hw0_mem with ⟨j0, hj0r, hj0c, hw0_eq⟩ | ⟨i0, hi0r, hi0c, hw0_eq⟩
      · obtain ⟨tbl, σ, hrec, heq⟩ := hcore f r0 c0 hrc0 hS_mem hf_inj hf_adj hv0_eq ⟨j0, hj0r, hj0c, hw0_eq⟩
        exact ⟨tbl, σ, hrec, Or.inl heq⟩
      · let fT : Fin c → Fin c → Fin Γ.N := fun i j => f j i
        obtain ⟨tbl, σ, hrec, heq⟩ := hcore fT c0 r0 hrc0.symm
          (fun v => (hS_mem v).trans ⟨fun ⟨i, j, hij, h⟩ => ⟨j, i, hij.symm, h⟩, fun ⟨i, j, hij, h⟩ => ⟨j, i, hij.symm, h⟩⟩)
          (fun i j k l hij hkl h => (hf_inj j i l k hij.symm hkl.symm h).symm)
          (fun i j k l hij hkl => by
            dsimp only [fT]; rw [hf_adj j i l k hij.symm hkl.symm]; congr 1; exact propext or_comm)
          hv0_eq ⟨i0, hi0c, hi0r, hw0_eq⟩
        exact ⟨tbl, σ, hrec, Or.inr heq⟩

/-- Completeness of `reconSliceCore` on any slice `S` of `Γ_model` (`p ≥ 2`, `10 ≤ c`, `p^b + 3 < c`). -/
lemma reconSliceCore_complete {Γ : GraphData} {p c b : ℕ} [Fact p.Prime]
    (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b) (hpb : p ^ b + 3 < c)
    {OB : List (Fin b → ZMod p)} (hOB0 : ∀ w ∈ OB, w ≠ 0)
    (ψ : Fin Γ.N ≃ Fin (p ^ (altDim p c * b)))
    (hψ : ∀ u v, gAdj Γ u v =
      gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB)) (ψ u) (ψ v))
    (x₀ : Fin (altDim p c * b) → ZMod p) {w₀ : Fin b → ZMod p} (hw₀ : w₀ ∈ OB)
    {S : List (Fin Γ.N)} (hS_nd : S.Nodup)
    (hS_mem : ∀ v, v ∈ S ↔ ∃ i j : Fin c, i ≠ j ∧
      v = ψ.symm (zvecEquivFin p (altDim p c * b) hp (x₀ + tensorVec p (altDim p c) b (rootVecA p c i j) w₀))) :
    let e := zvecEquivFin p (altDim p c * b) hp
    ∃ (tbl : Fin c → Fin c → Fin Γ.N) (σ : Perm (Fin c)) (w' : Fin b → ZMod p),
      (w' = w₀ ∨ w' = -w₀) ∧
      reconSliceCore Γ (ψ.symm (e x₀)) p c S = some tbl ∧
      ∀ i j : Fin c, i ≠ j →
        tbl i j = ψ.symm (e (x₀ + tensorVec p (altDim p c) b (rootVecA p c (σ i) (σ j)) w')) := by
  classical
  intro e
  let m := altDim p c * b
  let Γm := modelGraphOfGenList p c b hp (genW2Tensor p c b OB)
  let base := ψ.symm (e x₀)
  let f : Fin c → Fin c → Fin Γ.N := fun i j =>
    ψ.symm (e (x₀ + tensorVec p (altDim p c) b (rootVecA p c i j) w₀))
  have htr_hv : ∀ a d : Fin m → ZMod p,
      heavyAdj Γ base c (ψ.symm (e (x₀ + a))) (ψ.symm (e (x₀ + d))) =
        heavyAdj Γm (e 0) c (e a) (e d) := fun a d => by
    let ψt : Fin Γ.N ≃ Fin Γm.N :=
      ψ.trans ((zvecEquivFin p m hp).symm.trans ((Equiv.addLeft (-x₀)).trans (zvecEquivFin p m hp)))
    have hψt_eq : ∀ y : Fin m → ZMod p, ψt (ψ.symm (e (x₀ + y))) = e y := fun y => by
      simp only [ψt, e, m, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      change zvecEquivFin p (altDim p c * b) hp (-x₀ + (x₀ + y)) = _
      rw [neg_add_cancel_left]
    have hψt_adj : ∀ u v : Fin Γ.N, gAdj Γ u v = gAdj Γm (ψt u) (ψt v) := fun u v => by
      obtain ⟨yu, rfl⟩ : ∃ yu, u = ψ.symm (e (x₀ + yu)) := ⟨e.symm (ψ u) - x₀, by simp [e]⟩
      obtain ⟨yv, rfl⟩ : ∃ yv, v = ψ.symm (e (x₀ + yv)) := ⟨e.symm (ψ v) - x₀, by simp [e]⟩
      rw [hψt_eq, hψt_eq, hψ, ψ.apply_symm_apply, ψ.apply_symm_apply]
      apply Bool.eq_iff_iff.2; rw [modelGraphOfGenList_adj_iff, modelGraphOfGenList_adj_iff]
      simp only [e, Equiv.symm_apply_apply, ne_eq, Equiv.apply_eq_iff_eq, add_right_inj, add_sub_add_left_eq_sub]
    rw [heavyAdj_iso ψt hψt_adj, show ψt base = e 0 by simpa [base] using hψt_eq 0, hψt_eq, hψt_eq]
  have hhv_f : ∀ i j k l : Fin c, i ≠ j → k ≠ l →
      (heavyAdj Γ base c (f i j) (f k l) = true ↔
        ∃ t : Fin c, t ≠ i ∧ t ≠ j ∧
          (tensorVec p (altDim p c) b (rootVecA p c k l) w₀ = tensorVec p (altDim p c) b (rootVecA p c i t) w₀ ∨
           tensorVec p (altDim p c) b (rootVecA p c k l) w₀ = tensorVec p (altDim p c) b (rootVecA p c t j) w₀)) := by
    intro i j k l hij hkl; dsimp only [f]; rw [htr_hv]
    have h := heavyAdj_model_iff hp hc hb hpb hOB0 hij hkl hw₀ hw₀
    dsimp only at h; exact h
  unfold reconSliceCore
  by_cases hp2 : p = 2
  · rw [if_pos hp2]
    have hw_neg : -w₀ = w₀ := by funext k; subst hp2; exact CharTwo.neg_eq (w₀ k)
    have hf_pair : ∀ i j k l : Fin c, i ≠ j → k ≠ l →
        (f i j = f k l ↔ ({i, j} : Finset (Fin c)) = {k, l}) := by
      intro i j k l hij hkl
      constructor
      · intro h
        have h1 := add_left_cancel (e.injective (ψ.symm.injective h))
        rcases (tensorVec_rootVecA_eq_iff (by omega) hb hij hkl (hOB0 w₀ hw₀) (hOB0 w₀ hw₀)).1 h1 with
          ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
        · rfl
        · exact Finset.pair_comm _ _
      · intro h
        have h1 : i = k ∨ i = l := by
          have hm : i ∈ ({k, l} : Finset (Fin c)) := by rw [← h]; simp
          simpa using hm
        have h2 : j = k ∨ j = l := by
          have hm : j ∈ ({k, l} : Finset (Fin c)) := by rw [← h]; simp
          simpa using hm
        dsimp only [f]; congr 3
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact absurd rfl hij
        · rfl
        · rw [tensorVec_rootVecA_neg, ← tensorVec_neg_right, hw_neg]
        · exact absurd rfl hij
    have hS_len : S.length = c * (c - 1) / 2 := by
      rw [← List.toFinset_card_of_nodup hS_nd]
      let gJ : {T : Finset (Fin c) // T.card = 2} → Fin Γ.N := fun T =>
        let h := Finset.card_eq_two.1 T.2
        f h.choose h.choose_spec.choose
      have hgJ_eq : ∀ T i j, i ≠ j → T.1 = {i, j} → gJ T = f i j := fun T i j hij hT =>
        (hf_pair _ _ i j (Finset.card_eq_two.1 T.2).choose_spec.choose_spec.1 hij).2
          ((Finset.card_eq_two.1 T.2).choose_spec.choose_spec.2.symm.trans hT)
      have hEq : S.toFinset = Finset.univ.image gJ := by
        ext v; simp only [List.mem_toFinset, hS_mem, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, j, hij, rfl⟩
          exact ⟨⟨{i, j}, Finset.card_pair hij⟩, hgJ_eq _ i j hij rfl⟩
        · rintro ⟨T, rfl⟩
          obtain ⟨i, j, hij, hT⟩ := Finset.card_eq_two.1 T.2
          exact ⟨i, j, hij, hgJ_eq T i j hij hT⟩
      have hinj : Function.Injective gJ := fun T₁ T₂ h12 => by
        obtain ⟨i₁, j₁, h1, hT1⟩ := Finset.card_eq_two.1 T₁.2
        obtain ⟨i₂, j₂, h2, hT2⟩ := Finset.card_eq_two.1 T₂.2
        rw [hgJ_eq T₁ i₁ j₁ h1 hT1, hgJ_eq T₂ i₂ j₂ h2 hT2, hf_pair i₁ j₁ i₂ j₂ h1 h2] at h12
        exact Subtype.ext (hT1.trans (h12.trans hT2.symm))
      have hcard2 : (Finset.univ.filter fun T : Finset (Fin c) => T.card = 2).card = c.choose 2 := by
        have h1 : (Finset.univ.filter fun T : Finset (Fin c) => T.card = 2) =
            Finset.powersetCard 2 (Finset.univ : Finset (Fin c)) := by
          ext T; simp [Finset.mem_powersetCard]
        rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [hEq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_subtype,
        hcard2, Nat.choose_two_right]
    let G : SimpleGraph (Fin S.length) :=
      { Adj := fun u v => u ≠ v ∧ heavyAdj Γ base c (S.get u) (S.get v) = true
        symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [heavyAdj_symm]; exact h.2⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    letI : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (u ≠ v ∧ _))
    -- Construct `eG : G ≃g johnsonGraph (Fin c) 2`!
    have hex_pair : ∀ u : Fin S.length, ∃! T : {T : Finset (Fin c) // T.card = 2},
        ∃ i j : Fin c, i ≠ j ∧ T.1 = {i, j} ∧ S.get u = f i j := by
      intro u
      obtain ⟨i, j, hij, hu⟩ := (hS_mem (S.get u)).1 (List.get_mem S u)
      refine ⟨⟨{i, j}, Finset.card_pair hij⟩, ⟨i, j, hij, rfl, hu⟩, ?_⟩
      rintro T' ⟨i', j', hij', hT', hu'⟩
      exact Subtype.ext (hT'.trans ((hf_pair i' j' i j hij' hij).1 (hu'.symm.trans hu)))
    let toJ : Fin S.length → {T : Finset (Fin c) // T.card = 2} := fun u => (hex_pair u).choose
    have htoJ_spec : ∀ u, ∃ i j : Fin c, i ≠ j ∧ (toJ u).1 = {i, j} ∧ S.get u = f i j :=
      fun u => (hex_pair u).choose_spec.1
    have htoJ_inj : Function.Injective toJ := fun u₁ u₂ h12 => by
      obtain ⟨i₁, j₁, h1, hT1, hu1⟩ := htoJ_spec u₁
      obtain ⟨i₂, j₂, h2, hT2, hu2⟩ := htoJ_spec u₂
      have hf12 : f i₁ j₁ = f i₂ j₂ := (hf_pair i₁ j₁ i₂ j₂ h1 h2).2 (hT1.symm.trans ((congrArg Subtype.val h12).trans hT2))
      have hget : S.get u₁ = S.get u₂ := hu1.trans (hf12.trans hu2.symm)
      exact (List.nodup_iff_injective_get.1 hS_nd) hget
    have htoJ_bij : Function.Bijective toJ := by
      refine (Fintype.bijective_iff_injective_and_card toJ).2 ⟨htoJ_inj, ?_⟩
      rw [Fintype.card_fin, hS_len, Fintype.card_subtype]
      have hcard2 : (Finset.univ.filter fun T : Finset (Fin c) => T.card = 2).card = c.choose 2 := by
        have h1 : (Finset.univ.filter fun T : Finset (Fin c) => T.card = 2) =
            Finset.powersetCard 2 (Finset.univ : Finset (Fin c)) := by
          ext T; simp [Finset.mem_powersetCard]
        rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [hcard2, Nat.choose_two_right]
    let eG : G ≃g johnsonGraph (Fin c) 2 :=
      { toEquiv := Equiv.ofBijective toJ htoJ_bij
        map_rel_iff' := fun {u₁ u₂} => by
          obtain ⟨i₁, j₁, h1, hT1, hu1⟩ := htoJ_spec u₁
          obtain ⟨i₂, j₂, h2, hT2, hu2⟩ := htoJ_spec u₂
          change (johnsonGraph (Fin c) 2).Adj (toJ u₁) (toJ u₂) ↔ u₁ ≠ u₂ ∧ heavyAdj Γ base c (S.get u₁) (S.get u₂) = true
          rw [hu1, hu2, hhv_f i₁ j₁ i₂ j₂ h1 h2, johnsonGraph_adj_iff]
          simp only [JAdj, (toJ u₁).2, (toJ u₂).2, true_and, hT1, hT2]
          constructor
          · intro hcard
            have hne_u : u₁ ≠ u₂ := fun h => by
              subst h; have := hT1.symm.trans hT2; rw [this, Finset.inter_self, Finset.card_pair h2] at hcard; omega
            refine ⟨hne_u, ?_⟩
            have hne_set : ({i₁, j₁} : Finset (Fin c)) ≠ {i₂, j₂} := fun h => by
              rw [h, Finset.inter_self, Finset.card_pair h2] at hcard; omega
            obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < ({i₁, j₁} ∩ {i₂, j₂} : Finset (Fin c)).card)
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx.1 with hx1 | hx1 <;> rcases hx.2 with hx2 | hx2
            · have heq : i₂ = i₁ := hx2.symm.trans hx1; rw [heq] at h2 hne_set ⊢
              exact ⟨j₂, h2.symm, fun h => hne_set (by simp [h]), Or.inl rfl⟩
            · have heq : j₂ = i₁ := hx2.symm.trans hx1; rw [heq] at h2 hne_set ⊢
              exact ⟨i₂, h2, fun h => hne_set (by simp [h, Finset.pair_comm]),
                Or.inl (by rw [tensorVec_rootVecA_neg, ← tensorVec_neg_right, hw_neg])⟩
            · have heq : i₂ = j₁ := hx2.symm.trans hx1; rw [heq] at h2 hne_set ⊢
              exact ⟨j₂, fun h => hne_set (by simp [h, Finset.pair_comm]), h2.symm,
                Or.inr (by rw [tensorVec_rootVecA_neg, ← tensorVec_neg_right, hw_neg])⟩
            · have heq : j₂ = j₁ := hx2.symm.trans hx1; rw [heq] at h2 hne_set ⊢
              exact ⟨i₂, fun h => hne_set (by simp [h]), h2, Or.inr rfl⟩
          · rintro ⟨_, t, hti, htj, hL | hR⟩
            · rcases (tensorVec_rootVecA_eq_iff (by omega) hb h2 hti.symm (hOB0 w₀ hw₀) (hOB0 w₀ hw₀)).1 hL with
                ⟨hA, hB, _⟩ | ⟨hA, hB, _⟩
              · rw [hA, hB]
                have : ({i₁, j₁} ∩ {i₁, t} : Finset (Fin c)) = {i₁} := by
                  ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨fun ⟨hL, hR⟩ => by rcases hL with rfl | rfl <;> rcases hR with h | h; exact rfl; exact rfl; exact absurd h h1.symm; exact absurd h.symm htj,
                         fun h => ⟨Or.inl h, Or.inl h⟩⟩
                rw [this, Finset.card_singleton]; exact ⟨Finset.card_pair h1, Finset.card_pair hti.symm, rfl⟩
              · rw [hA, hB]
                have : ({i₁, j₁} ∩ {t, i₁} : Finset (Fin c)) = {i₁} := by
                  ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨fun ⟨hL, hR⟩ => by rcases hL with rfl | rfl <;> rcases hR with h | h; exact rfl; exact rfl; exact absurd h.symm htj; exact absurd h h1.symm,
                         fun h => ⟨Or.inl h, Or.inr h⟩⟩
                rw [this, Finset.card_singleton]; exact ⟨Finset.card_pair h1, Finset.card_pair hti, rfl⟩
            · rcases (tensorVec_rootVecA_eq_iff (by omega) hb h2 htj (hOB0 w₀ hw₀) (hOB0 w₀ hw₀)).1 hR with
                ⟨hA, hB, _⟩ | ⟨hA, hB, _⟩
              · rw [hA, hB]
                have : ({i₁, j₁} ∩ {t, j₁} : Finset (Fin c)) = {j₁} := by
                  ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨fun ⟨hL, hR⟩ => by rcases hL with rfl | rfl <;> rcases hR with h | h; exact absurd h.symm hti; exact absurd h h1; exact rfl; exact rfl,
                         fun h => ⟨Or.inr h, Or.inr h⟩⟩
                rw [this, Finset.card_singleton]; exact ⟨Finset.card_pair h1, Finset.card_pair htj, rfl⟩
              · rw [hA, hB]
                have : ({i₁, j₁} ∩ {j₁, t} : Finset (Fin c)) = {j₁} := by
                  ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨fun ⟨hL, hR⟩ => by rcases hL with rfl | rfl <;> rcases hR with h | h; exact absurd h h1; exact absurd h.symm hti; exact rfl; exact rfl,
                         fun h => ⟨Or.inr h, Or.inl h⟩⟩
                rw [this, Finset.card_singleton]; exact ⟨Finset.card_pair h1, Finset.card_pair htj.symm, rfl⟩ }
    have hrec := johnsonRecognize_of_iso eG (by omega : 1 ≤ 2) (by rw [Fintype.card_fin]; omega)
    set fam := Finset.univ.image fun x : Fin c => Finset.univ.filter fun v : Fin S.length => x ∈ (eG v).1
    have hcard : fam.card = c := by
      have := card_family_of_iso eG (by omega : 1 ≤ 2) (by rw [Fintype.card_fin]; omega)
      simpa [fam] using this
    have hchk : (fGraphOf G).Check 2 fam := (recog_sound _ _ hrec).2.2
    let iso := johnsonIsoC hchk
    let autJ : johnsonGraph (Fin c) 2 ≃g johnsonGraph (Fin c) 2 :=
      (johnsonRelabel (finCongr hcard.symm) 2).trans (iso.symm.trans eG)
    obtain ⟨σ, hσ⟩ := whitneyLineGraph_proved c (by omega) autJ
    let tbl (i j : Fin c) : Fin Γ.N :=
      if hij : i = j then base
      else S.get (iso.symm ⟨{finCongr hcard.symm i, finCongr hcard.symm j},
        Finset.card_pair ((finCongr hcard.symm).injective.ne hij)⟩)
    refine ⟨tbl, σ, w₀, Or.inl rfl, ?_, fun i j hij => ?_⟩
    · unfold reconJ2Slice
      rw [dif_pos (by omega), dif_pos hS_nd, dif_pos hS_len]
      dsimp only; rw [hrec]; simp only [↓reduceDIte, hcard]
      exact dif_pos hchk
    · dsimp only [tbl]; rw [dif_neg hij]
      set u := iso.symm ⟨{finCongr hcard.symm i, finCongr hcard.symm j},
        Finset.card_pair ((finCongr hcard.symm).injective.ne hij)⟩
      obtain ⟨a, d, had, hTu, hSu⟩ := htoJ_spec u
      have hT_eq : ({a, d} : Finset (Fin c)) = {σ i, σ j} := by
        have h1 : (eG u).1 = (autJ ⟨{i, j}, Finset.card_pair hij⟩).1 := by
          apply congrArg Subtype.val
          dsimp only [autJ, u, RelIso.trans_apply, johnsonRelabel]
          apply congrArg eG; apply congrArg iso.symm; apply Subtype.ext; ext x; simp
        have h2 := hσ ⟨{i, j}, Finset.card_pair hij⟩
        have h3 : ({i, j} : Finset (Fin c)).map σ.toEmbedding = {σ i, σ j} := by simp
        rw [← hTu]; exact h1.trans (h2.trans h3)
      rw [hSu, (hf_pair a d (σ i) (σ j) had (σ.injective.ne hij)).2 hT_eq]
  · rw [if_neg hp2]
    have hp3 : 3 ≤ p := by omega
    have h2ne0 : (2 : ZMod p) ≠ 0 := by
      intro h; have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)); omega
    have hne_neg : w₀ ≠ -w₀ := fun h => by
      have h2w : (2 : ZMod p) • w₀ = 0 := by
        funext k; have := congrFun h k; simp only [Pi.neg_apply] at this
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; linear_combination this
      exact hOB0 w₀ hw₀ (funext fun k => by
        have := congrFun h2w k; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
        exact (mul_eq_zero.1 this).resolve_left h2ne0)
    have hf_inj : ∀ i j k l : Fin c, i ≠ j → k ≠ l → f i j = f k l → i = k ∧ j = l := by
      intro i j k l hij hkl h
      have h1 := add_left_cancel (e.injective (ψ.symm.injective h))
      rcases (tensorVec_rootVecA_eq_iff (by omega) hb hij hkl (hOB0 w₀ hw₀) (hOB0 w₀ hw₀)).1 h1 with
        ⟨rfl, rfl, _⟩ | ⟨_, _, hn⟩
      · exact ⟨rfl, rfl⟩
      · exact absurd hn hne_neg
    have hf_adj : ∀ i j k l : Fin c, i ≠ j → k ≠ l →
        heavyAdj Γ base c (f i j) (f k l) = decide ((i = k ∧ j ≠ l) ∨ (j = l ∧ i ≠ k)) := by
      intro i j k l hij hkl
      apply Bool.eq_iff_iff.2; rw [hhv_f i j k l hij hkl, decide_eq_true_eq]
      constructor
      · rintro ⟨t, hti, htj, hL | hR⟩
        · rcases (tensorVec_rootVecA_eq_iff (by omega) hb hkl hti.symm (hOB0 w₀ hw₀) (hOB0 w₀ hw₀)).1 hL with
            ⟨rfl, rfl, _⟩ | ⟨_, _, hn⟩
          · exact Or.inl ⟨rfl, htj.symm⟩
          · exact absurd hn hne_neg
        · rcases (tensorVec_rootVecA_eq_iff (by omega) hb hkl htj (hOB0 w₀ hw₀) (hOB0 w₀ hw₀)).1 hR with
            ⟨rfl, rfl, _⟩ | ⟨_, _, hn⟩
          · exact Or.inr ⟨rfl, hti.symm⟩
          · exact absurd hn hne_neg
      · rintro (⟨rfl, hjl⟩ | ⟨rfl, hik⟩)
        · exact ⟨l, hkl.symm, hjl.symm, Or.inl rfl⟩
        · exact ⟨k, hik.symm, hkl, Or.inr rfl⟩
    obtain ⟨tbl, σ, hrec, hdir | hflip⟩ :=
      reconRookSlice_complete_abstract (by omega) hS_nd f hS_mem hf_inj hf_adj
    · exact ⟨tbl, σ, w₀, Or.inl rfl, hrec, hdir⟩
    · refine ⟨tbl, σ, -w₀, Or.inr rfl, hrec, fun i j hij => ?_⟩
      rw [hflip i j hij]; dsimp only [f]
      rw [tensorVec_rootVecA_neg_neg (σ j) (σ i) w₀]


end SliceRecogProofs

end GaloisGroups.E2E.Primitive.PhaseC_HA
