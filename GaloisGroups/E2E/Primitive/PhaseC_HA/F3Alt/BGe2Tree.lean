import Mathlib
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.BGe2Step

set_option autoImplicit false

/-!
# `F3.alt` `b ≥ 2` Multi-Slice Coordinate-Tree Expansion (`F3Alt.BGe2Tree`)

Computable multi-slice coordinate-tree expansion (`expandLayerLoop`, `expandLayer`,
`expandMultiTree`) built on `stepSameSlice` and `stepCrossSlice`, together with `expandLayer_spec`,
`expandMultiTree_spec`, and `expandMultiTree_head`.
-/

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Equiv Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

/-! ### Section 1: Computable `expandLayerLoop`, `expandLayer`, `expandMultiTree` -/

/-- Inner step loop for `expandLayer` along a single basis root pair `(a_i, b_i)` with helper `c₀`. -/
def expandLayerLoop (Γ : GraphData) (p c : ℕ) (r : ℕ)
    (stepChunk : Fin Γ.N → (Fin c → Fin c → Fin Γ.N) → (Fin r → Fin c → Fin c → Fin Γ.N) → Option (List (Fin Γ.N)))
    (a_i b_i c₀ : Fin c) :
    ℕ → Fin Γ.N → (Fin c → Fin c → Fin Γ.N) → (Fin r → Fin c → Fin c → Fin Γ.N) → List (Fin Γ.N) → Option (List (Fin Γ.N))
  | 0, _, _, _, acc => some acc
  | rem' + 1, lx, lS₀, lSrest, acc =>
    match stepChunk lx lS₀ lSrest with
    | none => none
    | some chunk =>
      let acc' := acc ++ chunk
      if rem' = 0 then some acc'
      else
        match stepSameSlice Γ p c lx lS₀ a_i b_i with
        | none => none
        | some nextS₀ =>
          let nextX := lS₀ a_i b_i
          let helperM := lS₀ a_i c₀
          match finTraverse fun j => stepCrossSlice Γ p c lx helperM nextX (lSrest j) with
          | none => none
          | some nextSrest => expandLayerLoop Γ p c r stepChunk a_i b_i c₀ rem' nextX nextS₀ nextSrest acc'

/-- Expand the `k` coordinates of head slice `S₀` while carrying `r` independent tail slices
`Srest` via `stepCrossSlice`, invoking `tail` at each leaf. -/
def expandLayer (Γ : GraphData) (p c : ℕ) (hc : 10 ≤ c) (r : ℕ)
    (tail : Fin Γ.N → (Fin r → Fin c → Fin c → Fin Γ.N) → Option (List (Fin Γ.N))) :
    (k : ℕ) → k ≤ altDim p c → Fin Γ.N → (Fin c → Fin c → Fin Γ.N) → (Fin r → Fin c → Fin c → Fin Γ.N) →
      Option (List (Fin Γ.N))
  | 0, _, x, _, Srest => tail x Srest
  | k' + 1, hk, x, S₀, Srest =>
    let pair := basisPair p c (by omega) ⟨k', by omega⟩
    let c₀ := oneOther c (by omega) pair.1 pair.2
    expandLayerLoop Γ p c r (expandLayer Γ p c hc r tail k' (by omega)) pair.1 pair.2 c₀ p x S₀ Srest []

/-- Expand `r` independent local slices `S : Fin r → Fin c → Fin c → Fin Γ.N` around `x` into
the exact `p ^ (altDim p c * r)`-element vertex list indexed by `blockToIdx`. -/
def expandMultiTree (Γ : GraphData) (p c : ℕ) (hc : 10 ≤ c) :
    (r : ℕ) → Fin Γ.N → (Fin r → Fin c → Fin c → Fin Γ.N) → Option (List (Fin Γ.N))
  | 0, x, _ => some [x]
  | r + 1, x, S =>
    expandLayer Γ p c hc r (expandMultiTree Γ p c hc r) (altDim p c) le_rfl x (S 0) (fun j => S j.succ)

section BGe2TreeComputable
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.expandLayerLoop
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.expandLayer
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.expandMultiTree
end BGe2TreeComputable

/-! ### Section 2: `expandLayer_spec`, `expandMultiTree_spec`, and `expandMultiTree_head` -/

noncomputable section BGe2TreeProofs

private lemma mul_add_lt_of_lt {a b c d M idx : ℕ} (ha : a < b) (hd : d < c) (_hi : M > 0) (hi2 : idx < M) :
    (a + d * b) * M + idx < c * (b * M) := by
  have h1 : d + 1 ≤ c := hd
  have h2 : (d + 1) * b ≤ c * b := Nat.mul_le_mul_right b h1
  have h3 : a + d * b + 1 ≤ c * b := by rw [Nat.add_mul, one_mul] at h2; omega
  have h4 : (a + d * b + 1) * M ≤ (c * b) * M := Nat.mul_le_mul_right M h3
  rw [Nat.add_mul, one_mul, Nat.mul_assoc] at h4
  omega

private lemma mul_add_lt_simple {a b M idx : ℕ} (ha : a < b) (hi : idx < M) :
    a * M + idx < b * M := by
  have h1 : (a + 1) * M ≤ b * M := Nat.mul_le_mul_right M ha
  rw [Nat.add_mul, one_mul] at h1
  omega

lemma expandLayer_spec {Γ : GraphData} {p c b : ℕ} [Fact p.Prime]
    (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b) (hpb : p ^ b + 3 < c)
    {OB : List (Fin b → ZMod p)} (hOB0 : ∀ w ∈ OB, w ≠ 0)
    (ψ : Fin Γ.N ≃ Fin (p ^ (altDim p c * b)))
    (hψ : ∀ u v, gAdj Γ u v =
      gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB)) (ψ u) (ψ v))
    {r : ℕ} (tail : Fin Γ.N → (Fin r → Fin c → Fin c → Fin Γ.N) → Option (List (Fin Γ.N)))
    (σ₀ : Perm (Fin c)) {w₀ : Fin b → ZMod p} (hw₀ : w₀ ∈ OB ∨ -w₀ ∈ OB)
    (σR : Fin r → Perm (Fin c)) (wR : Fin r → Fin b → ZMod p)
    (hwR : ∀ j, wR j ∈ OB ∨ -wR j ∈ OB)
    (hlind : ∀ j (α β : ZMod p), α • w₀ + β • wR j = 0 → α = 0 ∧ β = 0)
    (M : ℕ) (hM : 0 < M) (tailFn : (Fin (altDim p c * b) → ZMod p) → Fin M → Fin Γ.N)
    (htail : ∀ (z₀ : Fin (altDim p c * b) → ZMod p) (SR : Fin r → Fin c → Fin c → Fin Γ.N),
      (∀ j (i₁ i₂ : Fin c), i₁ ≠ i₂ →
        SR j i₁ i₂ = ψ.symm (zvecEquivFin p (altDim p c * b) hp
          (z₀ + tensorVec p (altDim p c) b (rootVecA p c (σR j i₁) (σR j i₂)) (wR j)))) →
      ∃ L : List (Fin Γ.N),
        tail (ψ.symm (zvecEquivFin p (altDim p c * b) hp z₀)) SR = some L ∧
        ∃ hlen : L.length = M, ∀ idx : Fin M, L.get (finCongr hlen.symm idx) = tailFn z₀ idx) :
    let e := zvecEquivFin p (altDim p c * b) hp
    ∀ (k : ℕ) (hk : k ≤ altDim p c) (x₀ : Fin (altDim p c * b) → ZMod p)
      (S₀ : Fin c → Fin c → Fin Γ.N) (SR : Fin r → Fin c → Fin c → Fin Γ.N),
      (∀ i₁ i₂ : Fin c, i₁ ≠ i₂ →
        S₀ i₁ i₂ = ψ.symm (e (x₀ + tensorVec p (altDim p c) b (rootVecA p c (σ₀ i₁) (σ₀ i₂)) w₀))) →
      (∀ j (i₁ i₂ : Fin c), i₁ ≠ i₂ →
        SR j i₁ i₂ = ψ.symm (e (x₀ + tensorVec p (altDim p c) b (rootVecA p c (σR j i₁) (σR j i₂)) (wR j)))) →
      ∃ L : List (Fin Γ.N),
        expandLayer Γ p c hc r tail k hk (ψ.symm (e x₀)) S₀ SR = some L ∧
        ∃ hlen : L.length = p ^ k * M,
        ∀ (v : Fin k → ZMod p) (idx : Fin M),
          L.get ⟨(zvecEquivFin p k hp v).1 * M + idx.1, by
            rw [hlen]; exact mul_add_lt_simple (zvecEquivFin p k hp v).isLt idx.isLt⟩ =
          tailFn (x₀ + tensorVec p (altDim p c) b
            (permActA p c σ₀ (fun t => if ht : t.1 < k then v ⟨t.1, ht⟩ else 0)) w₀) idx := by
  classical
  intro e k
  induction k with
  | zero =>
    intro hk x₀ S₀ SR _ hSR
    obtain ⟨L, hL, hlen, hget⟩ := htail x₀ SR hSR
    refine ⟨L, hL, by simpa using hlen, fun v idx => ?_⟩
    have h0 : (fun t : Fin (altDim p c) => if ht : t.1 < 0 then v ⟨t.1, ht⟩ else 0) = 0 := by funext t; simp
    have hp0 : permActA p c σ₀ 0 = 0 := by
      apply (altVecEquivDeletedPerm p c (by omega)).injective; rw [permActA_eq_equiv, map_zero, map_zero]
    have htz : tensorVec p (altDim p c) b 0 w₀ = 0 := by funext t; simp [tensorVec, matToVec]
    have hv0 : (zvecEquivFin p 0 hp v).1 = 0 := by
      have hlt : (zvecEquivFin p 0 hp v).1 < 1 := by simpa using (zvecEquivFin p 0 hp v).isLt
      omega
    rw [h0, hp0, htz, add_zero]
    rw [← hget idx]; congr 1; apply Fin.ext; simp [hv0]
  | succ k ih =>
    intro hk x₀ S₀ SR hS₀ hSR
    let pair := basisPair p c (by omega) ⟨k, by omega⟩
    have hpair_ne : pair.1 ≠ pair.2 := basisPair_ne (by omega) ⟨k, by omega⟩
    let c₀ := oneOther c (by omega) pair.1 pair.2
    have hc₀ := oneOther_spec (by omega : 3 ≤ c) pair.1 pair.2
    have hpair_root : rootVecA p c (σ₀ pair.1) (σ₀ pair.2) =
        permActA p c σ₀ (Pi.single ⟨k, by omega⟩ (1 : ZMod p)) := by
      rw [← rootVecA_basisPair (by omega) ⟨k, by omega⟩, permActA_rootVecA (by omega)]
    have hloop : ∀ (rem : ℕ) (base_d : ℕ) (curX₀ : Fin (altDim p c * b) → ZMod p)
        (curS₀ : Fin c → Fin c → Fin Γ.N) (curSR : Fin r → Fin c → Fin c → Fin Γ.N) (acc : List (Fin Γ.N)),
        curX₀ = x₀ + tensorVec p (altDim p c) b
          (permActA p c σ₀ ((base_d : ZMod p) • Pi.single ⟨k, by omega⟩ (1 : ZMod p))) w₀ →
        (∀ i₁ i₂ : Fin c, i₁ ≠ i₂ → curS₀ i₁ i₂ = ψ.symm (e (curX₀ + tensorVec p (altDim p c) b (rootVecA p c (σ₀ i₁) (σ₀ i₂)) w₀))) →
        (∀ j (i₁ i₂ : Fin c), i₁ ≠ i₂ → curSR j i₁ i₂ = ψ.symm (e (curX₀ + tensorVec p (altDim p c) b (rootVecA p c (σR j i₁) (σR j i₂)) (wR j)))) →
        (∃ hacc : acc.length = base_d * (p ^ k * M),
          ∀ (d : ℕ) (hd : d < base_d) (u : Fin k → ZMod p) (idx : Fin M),
            acc.get ⟨((zvecEquivFin p k hp u).1 + d * p ^ k) * M + idx.1, by
              rw [hacc]; exact mul_add_lt_of_lt (zvecEquivFin p k hp u).isLt hd hM idx.isLt⟩ =
            tailFn (x₀ + tensorVec p (altDim p c) b
              (permActA p c σ₀ ((d : ZMod p) • Pi.single ⟨k, by omega⟩ (1 : ZMod p) +
                fun t => if ht : t.1 < k then u ⟨t.1, ht⟩ else 0)) w₀) idx) →
        ∃ L : List (Fin Γ.N),
          expandLayerLoop Γ p c r (expandLayer Γ p c hc r tail k (by omega)) pair.1 pair.2 c₀ rem
            (ψ.symm (e curX₀)) curS₀ curSR acc = some L ∧
          ∃ hlen : L.length = (base_d + rem) * (p ^ k * M),
          ∀ (d : ℕ) (hd : d < base_d + rem) (u : Fin k → ZMod p) (idx : Fin M),
            L.get ⟨((zvecEquivFin p k hp u).1 + d * p ^ k) * M + idx.1, by
              rw [hlen]; exact mul_add_lt_of_lt (zvecEquivFin p k hp u).isLt hd hM idx.isLt⟩ =
            tailFn (x₀ + tensorVec p (altDim p c) b
              (permActA p c σ₀ ((d : ZMod p) • Pi.single ⟨k, by omega⟩ (1 : ZMod p) +
                fun t => if ht : t.1 < k then u ⟨t.1, ht⟩ else 0)) w₀) idx := by
      intro rem
      induction rem with
      | zero =>
        intro base_d _ _ _ acc _ _ _ ⟨hacc, hacc_get⟩
        exact ⟨acc, by simp [expandLayerLoop], by simpa using hacc, fun d hd u idx => hacc_get d (by omega) u idx⟩
      | succ rem' ih_r =>
        intro base_d curX₀ curS₀ curSR acc hcur hcurS₀ hcurSR ⟨hacc, hacc_get⟩
        obtain ⟨chunk, hchunk, hchunk_len, hchunk_get⟩ := ih (by omega) curX₀ curS₀ curSR hcurS₀ hcurSR
        let acc' := acc ++ chunk
        have hacc'_len : acc'.length = (base_d + 1) * (p ^ k * M) := by
          rw [List.length_append, hacc, hchunk_len]; ring
        have hacc'_get : ∀ (d : ℕ) (hd : d < base_d + 1) (u : Fin k → ZMod p) (idx : Fin M),
            acc'.get ⟨((zvecEquivFin p k hp u).1 + d * p ^ k) * M + idx.1, by
              rw [hacc'_len]; exact mul_add_lt_of_lt (zvecEquivFin p k hp u).isLt hd hM idx.isLt⟩ =
            tailFn (x₀ + tensorVec p (altDim p c) b
              (permActA p c σ₀ ((d : ZMod p) • Pi.single ⟨k, by omega⟩ (1 : ZMod p) +
                fun t => if ht : t.1 < k then u ⟨t.1, ht⟩ else 0)) w₀) idx := by
          intro d hd u idx
          by_cases hlt : d < base_d
          · have hlt_idx : ((zvecEquivFin p k hp u).1 + d * p ^ k) * M + idx.1 < acc.length := by
              rw [hacc]; exact mul_add_lt_of_lt (zvecEquivFin p k hp u).isLt hlt hM idx.isLt
            simpa [acc', List.get_eq_getElem, List.getElem_append_left hlt_idx] using hacc_get d hlt u idx
          · have hdeq : d = base_d := by omega
            subst hdeq
            have hge_idx : acc.length ≤ ((zvecEquivFin p k hp u).1 + d * p ^ k) * M + idx.1 := by
              rw [hacc, Nat.add_mul, Nat.mul_assoc]; omega
            have hsub_idx : ((zvecEquivFin p k hp u).1 + d * p ^ k) * M + idx.1 - acc.length =
                (zvecEquivFin p k hp u).1 * M + idx.1 := by
              rw [hacc, Nat.add_mul, Nat.mul_assoc]; omega
            have hget_c : acc'.get ⟨((zvecEquivFin p k hp u).1 + d * p ^ k) * M + idx.1, by
                rw [hacc'_len]; exact mul_add_lt_of_lt (zvecEquivFin p k hp u).isLt hd hM idx.isLt⟩ =
                chunk.get ⟨(zvecEquivFin p k hp u).1 * M + idx.1, by
                  rw [hchunk_len]; exact mul_add_lt_simple (zvecEquivFin p k hp u).isLt idx.isLt⟩ := by
              simp only [acc', List.get_eq_getElem, List.getElem_append_right hge_idx]
              congr 1
            rw [hget_c, hchunk_get u idx, hcur, add_assoc, ← tensorVec_add_left, ← permActA_add (by omega)]
        unfold expandLayerLoop; rw [hchunk]; dsimp only
        by_cases hr0 : rem' = 0
        · subst hr0; rw [if_pos rfl]; exact ⟨acc', rfl, hacc'_len, hacc'_get⟩
        · rw [if_neg hr0]
          obtain ⟨nextS₀, hstep₀, hnextS₀⟩ :=
            stepSameSlice_spec hp hc hb hpb hOB0 ψ hψ curX₀ σ₀ hw₀ curS₀ hcurS₀ hpair_ne
          rw [hstep₀]; dsimp only
          have hnextX : curS₀ pair.1 pair.2 =
              ψ.symm (e (curX₀ + tensorVec p (altDim p c) b (rootVecA p c (σ₀ pair.1) (σ₀ pair.2)) w₀)) :=
            hcurS₀ pair.1 pair.2 hpair_ne
          have hhelpM : curS₀ pair.1 c₀ =
              ψ.symm (e (curX₀ + tensorVec p (altDim p c) b (rootVecA p c (σ₀ pair.1) (σ₀ c₀)) w₀)) :=
            hcurS₀ pair.1 c₀ hc₀.1.symm
          have hcross_all : ∀ j : Fin r, ∃ SyR,
              stepCrossSlice Γ p c (ψ.symm (e curX₀)) (curS₀ pair.1 c₀) (curS₀ pair.1 pair.2) (curSR j) = some SyR ∧
              ∀ i₁ i₂ : Fin c, i₁ ≠ i₂ →
                SyR i₁ i₂ = ψ.symm (e ((curX₀ + tensorVec p (altDim p c) b (rootVecA p c (σ₀ pair.1) (σ₀ pair.2)) w₀) +
                  tensorVec p (altDim p c) b (rootVecA p c (σR j i₁) (σR j i₂)) (wR j))) := fun j => by
            rw [hnextX, hhelpM]
            exact stepCrossSlice_spec hp hc hb hpb hOB0 ψ hψ curX₀ (σR j) hw₀ (hwR j) (hlind j)
              (σ₀.injective.ne hpair_ne) (σ₀.injective.ne hc₀.1.symm) (σ₀.injective.ne hc₀.2.symm) (curSR j) (hcurSR j)
          let nextSR : Fin r → Fin c → Fin c → Fin Γ.N := fun j => (hcross_all j).choose
          have htrav : finTraverse (fun j => stepCrossSlice Γ p c (ψ.symm (e curX₀))
              (curS₀ pair.1 c₀) (curS₀ pair.1 pair.2) (curSR j)) = some nextSR :=
            finTraverse_eq_some fun j => (hcross_all j).choose_spec.1
          rw [htrav]; dsimp only; rw [hnextX]
          have hnextX₀ : curX₀ + tensorVec p (altDim p c) b (rootVecA p c (σ₀ pair.1) (σ₀ pair.2)) w₀ =
              x₀ + tensorVec p (altDim p c) b
                (permActA p c σ₀ (((base_d + 1 : ℕ) : ZMod p) • Pi.single ⟨k, by omega⟩ (1 : ZMod p))) w₀ := by
            rw [hcur, add_assoc, ← tensorVec_add_left, hpair_root, ← permActA_add (by omega)]
            push_cast; rw [add_smul, one_smul]
          obtain ⟨L, hL, hLlen, hLget⟩ :=
            ih_r (base_d + 1) _ nextS₀ nextSR acc' hnextX₀ hnextS₀ (fun j => (hcross_all j).choose_spec.2) ⟨hacc'_len, hacc'_get⟩
          refine ⟨L, hL, by rw [hLlen]; ring, fun d hd u idx => hLget d (by omega) u idx⟩
    obtain ⟨L, hL, hlen, hget⟩ := hloop p 0 x₀ S₀ SR []
      (by
        have hp0 : permActA p c σ₀ 0 = 0 := by
          apply (altVecEquivDeletedPerm p c (by omega)).injective; rw [permActA_eq_equiv, map_zero, map_zero]
        have htz : tensorVec p (altDim p c) b 0 w₀ = 0 := by funext t; simp [tensorVec, matToVec]
        simp [hp0, htz])
      hS₀ hSR ⟨by simp, fun d hd => by omega⟩
    have hlen' : L.length = p ^ (k + 1) * M := by rw [hlen, zero_add, pow_succ', mul_assoc]
    refine ⟨L, by simp only [expandLayer]; exact hL, hlen', fun v idx => ?_⟩
    let u : Fin k → ZMod p := fun i => v i.castSucc
    let d : ℕ := (v ⟨k, Nat.lt_succ_self k⟩).val
    have hd : d < p := by have : NeZero p := ⟨by omega⟩; exact ZMod.val_lt _
    have hidx : (zvecEquivFin p (k + 1) hp v).1 = (zvecEquivFin p k hp u).1 + d * p ^ k := by
      simp only [zvecEquivFin, Equiv.coe_fn_mk, zvecToFin]; rw [digitsToNat_snoc p k]; dsimp only [u, d]; ring
    have hvec_eq : (fun t : Fin (altDim p c) => if ht : t.1 < k + 1 then v ⟨t.1, ht⟩ else 0) =
        (d : ZMod p) • Pi.single ⟨k, by omega⟩ (1 : ZMod p) +
        fun t : Fin (altDim p c) => if ht : t.1 < k then u ⟨t.1, ht⟩ else 0 := by
      funext t; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hlt : t.1 < k
      · have hne : t ≠ ⟨k, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [hlt, show t.1 < k + 1 by omega, hne, u]
      · by_cases heq : t.1 = k
        · have ht_eq : t = ⟨k, by omega⟩ := Fin.ext heq
          have : NeZero p := ⟨by omega⟩; simp [ht_eq, d]
        · have hne : t ≠ ⟨k, by omega⟩ := fun h => heq (congrArg Fin.val h)
          have hge : ¬ t.1 < k + 1 := by omega
          simp [hlt, hge, hne]
    rw [hvec_eq, ← hget d (by omega) u idx]; congr 1; apply Fin.ext; simp [hidx]

/-- Exact specification of `expandMultiTree` on `r` pairwise linearly independent slices. -/
theorem expandMultiTree_spec {Γ : GraphData} {p c b : ℕ} [Fact p.Prime]
    (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b) (hpb : p ^ b + 3 < c)
    {OB : List (Fin b → ZMod p)} (hOB0 : ∀ w ∈ OB, w ≠ 0)
    (ψ : Fin Γ.N ≃ Fin (p ^ (altDim p c * b)))
    (hψ : ∀ u v, gAdj Γ u v =
      gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB)) (ψ u) (ψ v)) :
    ∀ (r : ℕ) (x₀ : Fin (altDim p c * b) → ZMod p)
      (σ : Fin r → Perm (Fin c)) (w : Fin r → Fin b → ZMod p)
      (S : Fin r → Fin c → Fin c → Fin Γ.N),
      (∀ j, w j ∈ OB ∨ -w j ∈ OB) →
      (∀ i j : Fin r, i ≠ j → ∀ α β : ZMod p, α • w i + β • w j = 0 → α = 0 ∧ β = 0) →
      (∀ j (i₁ i₂ : Fin c), i₁ ≠ i₂ →
        S j i₁ i₂ = ψ.symm (zvecEquivFin p (altDim p c * b) hp
          (x₀ + tensorVec p (altDim p c) b (rootVecA p c (σ j i₁) (σ j i₂)) (w j)))) →
      ∃ L : List (Fin Γ.N),
        expandMultiTree Γ p c hc r (ψ.symm (zvecEquivFin p (altDim p c * b) hp x₀)) S = some L ∧
        ∃ hlen : L.length = p ^ (altDim p c * r),
        ∀ cols : Fin r → (Fin (altDim p c) → ZMod p),
          L.get (finCongr hlen.symm (blockToIdx p (altDim p c) hp r fun j => zvecEquivFin p (altDim p c) hp (cols j))) =
            ψ.symm (zvecEquivFin p (altDim p c * b) hp
              (x₀ + ∑ j : Fin r, tensorVec p (altDim p c) b (permActA p c (σ j) (cols j)) (w j))) := by
  classical
  let e := zvecEquivFin p (altDim p c * b) hp
  intro r
  induction r with
  | zero =>
    intro x₀ _ _ _ _ _ _
    refine ⟨[ψ.symm (e x₀)], rfl, rfl, fun _ => by simp [blockToIdx, e]⟩
  | succ r ih =>
    intro x₀ σ w S hw hlind hS
    let M := p ^ (altDim p c * r)
    have hM : 0 < M := Nat.pow_pos (by omega)
    let tailFn : (Fin (altDim p c * b) → ZMod p) → Fin M → Fin Γ.N := fun z₀ idx =>
      let bcoords := idxToBlock p (altDim p c) hp r idx
      let cols : Fin r → Fin (altDim p c) → ZMod p := fun j => (zvecEquivFin p (altDim p c) hp).symm (bcoords j)
      ψ.symm (e (z₀ + ∑ j : Fin r, tensorVec p (altDim p c) b (permActA p c (σ j.succ) (cols j)) (w j.succ)))
    have htail : ∀ (z₀ : Fin (altDim p c * b) → ZMod p) (SR : Fin r → Fin c → Fin c → Fin Γ.N),
        (∀ j (i₁ i₂ : Fin c), i₁ ≠ i₂ →
          SR j i₁ i₂ = ψ.symm (e (z₀ + tensorVec p (altDim p c) b (rootVecA p c (σ j.succ i₁) (σ j.succ i₂)) (w j.succ)))) →
        ∃ L : List (Fin Γ.N),
          expandMultiTree Γ p c hc r (ψ.symm (e z₀)) SR = some L ∧
          ∃ hlen : L.length = M, ∀ idx : Fin M, L.get (finCongr hlen.symm idx) = tailFn z₀ idx := by
      intro z₀ SR hSR
      obtain ⟨L, hL, hlen, hget⟩ := ih z₀ (fun j => σ j.succ) (fun j => w j.succ) SR
        (fun j => hw j.succ) (fun i j hij => hlind i.succ j.succ (Fin.succ_injective _ |>.ne hij)) hSR
      refine ⟨L, hL, hlen, fun idx => ?_⟩
      let cols : Fin r → Fin (altDim p c) → ZMod p :=
        fun j => (zvecEquivFin p (altDim p c) hp).symm (idxToBlock p (altDim p c) hp r idx j)
      have hidx_eq : blockToIdx p (altDim p c) hp r (fun j => zvecEquivFin p (altDim p c) hp (cols j)) = idx := by
        have h1 : (fun j => zvecEquivFin p (altDim p c) hp (cols j)) = idxToBlock p (altDim p c) hp r idx := by
          funext j; exact (zvecEquivFin p (altDim p c) hp).apply_symm_apply _
        rw [h1, blockToIdx_idxToBlock hp r idx]
      have hg := hget cols
      rw [hidx_eq] at hg; exact hg
    obtain ⟨L, hL, hlen, hget⟩ := expandLayer_spec hp hc hb hpb hOB0 ψ hψ (expandMultiTree Γ p c hc r)
      (σ 0) (hw 0) (fun j => σ j.succ) (fun j => w j.succ) (fun j => hw j.succ)
      (fun j => hlind 0 j.succ (Fin.succ_ne_zero j).symm) M hM tailFn htail
      (altDim p c) le_rfl x₀ (S 0) (fun j => S j.succ) (hS 0) (fun j => hS j.succ)
    have hlen' : L.length = p ^ (altDim p c * (r + 1)) := by
      rw [hlen]; dsimp only [M]; rw [← pow_add]; congr 1; ring
    refine ⟨L, hL, hlen', fun cols => ?_⟩
    let tailIdx : Fin M := blockToIdx p (altDim p c) hp r fun j => zvecEquivFin p (altDim p c) hp (cols j.succ)
    have hg := hget (cols 0) tailIdx
    have hfun : (fun t : Fin (altDim p c) => if ht : t.1 < altDim p c then cols 0 ⟨t.1, ht⟩ else 0) = cols 0 := by
      funext t; simp [t.isLt]
    rw [hfun] at hg
    have htail_eq : tailFn (x₀ + tensorVec p (altDim p c) b (permActA p c (σ 0) (cols 0)) (w 0)) tailIdx =
        ψ.symm (e (x₀ + ∑ j : Fin (r + 1), tensorVec p (altDim p c) b (permActA p c (σ j) (cols j)) (w j))) := by
      dsimp only [tailFn, tailIdx]
      rw [idxToBlock_blockToIdx hp r]
      simp only [Equiv.symm_apply_apply, Fin.sum_univ_succ, add_assoc]
    rw [← htail_eq, ← hg]; congr 1

/-- The first element of any list returned by `expandMultiTree` is the base vertex `x`. -/
lemma expandMultiTree_head {Γ : GraphData} {p c : ℕ} (hp : 2 ≤ p) (hc : 10 ≤ c) :
    ∀ (r : ℕ) (x : Fin Γ.N) (S : Fin r → Fin c → Fin c → Fin Γ.N) (L : List (Fin Γ.N)),
      expandMultiTree Γ p c hc r x S = some L → L.head? = some x
  | 0, x, _, L, h => by simp [expandMultiTree] at h; rw [← h]; rfl
  | r + 1, x, S, L, h => by
    have hlayer : ∀ (k : ℕ) (hk : k ≤ altDim p c) (cx : Fin Γ.N)
        (cS₀ : Fin c → Fin c → Fin Γ.N) (cSR : Fin r → Fin c → Fin c → Fin Γ.N) (L' : List (Fin Γ.N)),
        expandLayer Γ p c hc r (expandMultiTree Γ p c hc r) k hk cx cS₀ cSR = some L' → L'.head? = some cx := by
      intro k; induction k with
      | zero => intro _ cx _ cSR L' h0; exact expandMultiTree_head hp hc r cx cSR L' h0
      | succ k ihk =>
        intro hk cx cS₀ cSR L' hl
        unfold expandLayer at hl
        have hlp : ∀ (rem : ℕ) (lx : Fin Γ.N) (lS₀ : Fin c → Fin c → Fin Γ.N)
            (lSR : Fin r → Fin c → Fin c → Fin Γ.N) (acc L'' : List (Fin Γ.N)),
            1 ≤ rem →
            expandLayerLoop Γ p c r (expandLayer Γ p c hc r (expandMultiTree Γ p c hc r) k (by omega))
              (basisPair p c (by omega) ⟨k, by omega⟩).1 (basisPair p c (by omega) ⟨k, by omega⟩).2
              (oneOther c (by omega) (basisPair p c (by omega) ⟨k, by omega⟩).1 (basisPair p c (by omega) ⟨k, by omega⟩).2)
              rem lx lS₀ lSR acc = some L'' →
            (acc = [] → L''.head? = some lx) ∧ (acc ≠ [] → L''.head? = acc.head?) := by
          intro rem; induction rem with
          | zero => intro _ _ _ _ _ h1 _; omega
          | succ rem' ihr =>
            intro lx lS₀ lSR acc L'' _ hlp0
            unfold expandLayerLoop at hlp0
            cases hch : expandLayer Γ p c hc r (expandMultiTree Γ p c hc r) k (by omega) lx lS₀ lSR with
            | none => rw [hch] at hlp0; cases hlp0
            | some chunk =>
              rw [hch] at hlp0; dsimp only at hlp0
              have hch_hd := ihk (by omega) lx lS₀ lSR chunk hch
              have hch_ne : chunk ≠ [] := fun h0 => by rw [h0] at hch_hd; cases hch_hd
              split_ifs at hlp0 with hr0
              · obtain rfl := Option.some.inj hlp0
                constructor
                · intro ha; rw [ha, List.nil_append]; exact hch_hd
                · intro ha; cases acc with | nil => exact absurd rfl ha | cons a t => rfl
              · cases hst : stepSameSlice Γ p c lx lS₀ _ _ with
                | none => rw [hst] at hlp0; cases hlp0
                | some nextS₀ =>
                  rw [hst] at hlp0; dsimp only at hlp0
                  cases htr : finTraverse _ with
                  | none => rw [htr] at hlp0; cases hlp0
                  | some nextSR =>
                    rw [htr] at hlp0
                    have hres := (ihr _ _ _ (acc ++ chunk) L'' (by omega) hlp0).2
                      (List.append_ne_nil_of_right_ne_nil acc hch_ne)
                    constructor
                    · intro ha; rw [ha, List.nil_append] at hres; exact hres.trans hch_hd
                    · intro ha; cases acc with | nil => exact absurd rfl ha | cons a t => exact hres
        exact (hlp p cx cS₀ cSR [] L' (by omega) hl).1 rfl
    exact hlayer (altDim p c) le_rfl x (S 0) (fun j => S j.succ) L h

end BGe2TreeProofs

end GaloisGroups.E2E.Primitive.PhaseC_HA
