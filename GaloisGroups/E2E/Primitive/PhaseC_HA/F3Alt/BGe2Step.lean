import Mathlib
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.B1Recog

set_option autoImplicit false

/-!
# `F3.alt` `b ≥ 2` Cross-Slice Transport & Multi-Slice Expansion (`F3Alt.BGe2Step`)

Computable cross-slice parallelogram transport (`stepCrossSlice`) and multi-slice coordinate-tree
expansion (`expandMultiTree`), together with the Rank-2 obstruction lemma and completeness specs
uniform for all primes `p ≥ 2`, `10 ≤ c`, and `p ^ b + 3 < c`.
-/

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Equiv Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

/-! ### Section 1: Computable `finTraverse`, block indexing, `stepCrossSlice`, `expandMultiTree` -/

/-- Sequence `Fin r → Option α` into `Option (Fin r → α)`. -/
def finTraverse {α : Type*} : {r : ℕ} → (Fin r → Option α) → Option (Fin r → α)
  | 0, _ => some Fin.elim0
  | _ + 1, f =>
    match f 0, finTraverse (fun j => f j.succ) with
    | some a, some rest => some (Fin.cons a rest)
    | _, _ => none

/-- Base-`p ^ a` encoding of `r` block coordinates `Fin r → Fin (p ^ a)` into `Fin (p ^ (a * r))`. -/
def blockToIdx (p a : ℕ) (hp : 2 ≤ p) : (r : ℕ) → (Fin r → Fin (p ^ a)) → Fin (p ^ (a * r))
  | 0, _ => ⟨0, by simp⟩
  | r + 1, f =>
    let tail := blockToIdx p a hp r (fun j => f j.succ)
    ⟨(f 0).1 * p ^ (a * r) + tail.1, by
      have h0 : (f 0).1 + 1 ≤ p ^ a := (f 0).isLt
      have hmul : ((f 0).1 + 1) * p ^ (a * r) ≤ p ^ a * p ^ (a * r) :=
        Nat.mul_le_mul_right _ h0
      have hpow : p ^ a * p ^ (a * r) = p ^ (a * (r + 1)) := by
        rw [← pow_add]; congr 1; ring
      have ht := tail.isLt
      nlinarith⟩

/-- Inverse base-`p ^ a` decoding `Fin (p ^ (a * r)) → (Fin r → Fin (p ^ a))`. -/
def idxToBlock (p a : ℕ) (hp : 2 ≤ p) : (r : ℕ) → Fin (p ^ (a * r)) → (Fin r → Fin (p ^ a))
  | 0, _ => Fin.elim0
  | r + 1, idx =>
    let d := p ^ (a * r)
    have hd : 0 < d := Nat.pow_pos (by omega)
    let hi : Fin (p ^ a) := ⟨idx.1 / d, by
      rw [Nat.div_lt_iff_lt_mul hd]
      have hpow : p ^ a * d = p ^ (a * (r + 1)) := by
        dsimp only [d]; rw [← pow_add]; congr 1; ring
      rw [hpow]; exact idx.isLt⟩
    let lo : Fin (p ^ (a * r)) := ⟨idx.1 % d, Nat.mod_lt _ hd⟩
    Fin.cons hi (idxToBlock p a hp r lo)

/-- Score of candidate label `u` for coordinate `i` in `stepCrossSlice`. -/
def stepCrossSliceScore (Γ : GraphData) (c : ℕ) (x y : Fin Γ.N)
    (Sx T : Fin c → Fin c → Fin Γ.N) (i u : Fin c) : ℕ :=
  ((List.finRange c).filter fun j =>
    j != i &&
    match paraUniqueCand Γ x y (Sx i j) with
    | [z] => (List.finRange c).any fun v => v != u && T u v == z
    | _ => false).length

/-- Unique high-scoring label `u` for coordinate `i` in `stepCrossSlice`. -/
def stepCrossSliceUniqueHigh (Γ : GraphData) (c : ℕ) (x y : Fin Γ.N)
    (Sx T : Fin c → Fin c → Fin Γ.N) (i : Fin c) : Option (Fin c) :=
  match (List.finRange c).filter fun u =>
      decide (c - 3 ≤ stepCrossSliceScore Γ c x y Sx T i u) with
  | [u] => some u
  | _ => none

/-- Helper check using auxiliary step `m` to disambiguate the 2 unmatched coordinates. -/
def stepCrossSliceHelperOk (Γ : GraphData) (c : ℕ) (x m : Fin Γ.N)
    (Sx : Fin c → Fin c → Fin Γ.N) (i₁ i₂ : Fin c) (Sy : Fin c → Fin c → Fin Γ.N) : Bool :=
  [i₁, i₂].any fun t =>
    decide (c - 3 ≤ ((List.finRange c).filter fun j =>
      j != t &&
      match paraUniqueCand Γ x m (Sx t j) with
      | [z] => gAdj Γ z (Sy t j)
      | _ => false).length)

/-- Final case split on the unmatched coordinate lists `(unmI, unmU)` in `stepCrossSlice`. -/
def stepCrossSliceDispatch (Γ : GraphData) (c : ℕ) (y : Fin Γ.N)
    (T : Fin c → Fin c → Fin Γ.N) (uh : Fin c → Option (Fin c))
    (hOk : Fin c → Fin c → (Fin c → Fin c → Fin Γ.N) → Bool) :
    List (Fin c) → List (Fin c) → Option (Fin c → Fin c → Fin Γ.N)
  | [], [] =>
    some fun i j => if i = j then y else T ((uh i).getD i) ((uh j).getD j)
  | [i₁], [u₁] =>
    let ρ (i : Fin c) : Fin c := if i = i₁ then u₁ else (uh i).getD i
    some fun i j => if i = j then y else T (ρ i) (ρ j)
  | [i₁, i₂], [u₁, u₂] =>
    let ρ₁ (i : Fin c) : Fin c := if i = i₁ then u₁ else if i = i₂ then u₂ else (uh i).getD i
    let ρ₂ (i : Fin c) : Fin c := if i = i₁ then u₂ else if i = i₂ then u₁ else (uh i).getD i
    let sy1 (i j : Fin c) : Fin Γ.N := if i = j then y else T (ρ₁ i) (ρ₁ j)
    let sy2 (i j : Fin c) : Fin Γ.N := if i = j then y else T (ρ₂ i) (ρ₂ j)
    if hOk i₁ i₂ sy1 then some sy1
    else if hOk i₁ i₂ sy2 then some sy2
    else none
  | _, _ => none

/-- Attempt a single orientation (`flip = false` or `true`) in `stepCrossSlice`. -/
def stepCrossSliceTryOrient (Γ : GraphData) (c : ℕ) (x m y : Fin Γ.N)
    (Sx Ty : Fin c → Fin c → Fin Γ.N) (flip : Bool) : Option (Fin c → Fin c → Fin Γ.N) :=
  let T (u v : Fin c) : Fin Γ.N := if flip then Ty v u else Ty u v
  let uh := stepCrossSliceUniqueHigh Γ c x y Sx T
  let matchedU : List (Fin c) := (List.finRange c).filterMap uh
  let unmI : List (Fin c) := (List.finRange c).filter fun i => (uh i).isNone
  let unmU : List (Fin c) := (List.finRange c).filter fun u => !decide (u ∈ matchedU)
  stepCrossSliceDispatch Γ c y T uh (stepCrossSliceHelperOk Γ c x m Sx) unmI unmU

/-- Transport an independent local slice `Sx` around `x` across a root step `x → y` using an
auxiliary step `m` along the same direction (`y = x + r_{a₀ b₀} ⊗ w_r`, `m = x + r_{a₀ c₀} ⊗ w_r`,
`a₀, b₀, c₀` distinct). -/
def stepCrossSlice (Γ : GraphData) (p c : ℕ) (x m y : Fin Γ.N)
    (Sx : Fin c → Fin c → Fin Γ.N) : Option (Fin c → Fin c → Fin Γ.N) :=
  if _hc : 10 ≤ c then
    let singlePairs : List ((Fin c × Fin c) × Fin Γ.N) :=
      (List.finRange c).flatMap fun i =>
        (List.finRange c).filterMap fun j =>
          if i = j then none
          else match paraUniqueCand Γ x y (Sx i j) with
               | [z] => some ((i, j), z)
               | _ => none
    let Ny := nbrList Γ y
    match singlePairs.find? fun pr =>
        let Cy := heavyCompOf Γ y c Ny pr.2
        decide ((c - 2) * (c - 3) ≤ (singlePairs.filter fun q => decide (q.2 ∈ Cy)).length) with
    | none => none
    | some pr₀ =>
      let Cy := heavyCompOf Γ y c Ny pr₀.2
      match reconSliceCore Γ y p c Cy with
      | none => none
      | some Ty =>
        match stepCrossSliceTryOrient Γ c x m y Sx Ty false with
        | some Sy => some Sy
        | none => stepCrossSliceTryOrient Γ c x m y Sx Ty true
  else none

section BGe2StepComputable
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.finTraverse
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.blockToIdx
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.idxToBlock
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.stepCrossSliceScore
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.stepCrossSliceUniqueHigh
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.stepCrossSliceHelperOk
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.stepCrossSliceDispatch
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.stepCrossSliceTryOrient
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.stepCrossSlice
end BGe2StepComputable

/-! ### Section 2: `finTraverse`, `blockToIdx`, and Rank-2 obstruction lemmas -/

noncomputable section BGe2StepProofs

lemma finTraverse_eq_some {α : Type*} :
    ∀ {r : ℕ} {f : Fin r → Option α} {g : Fin r → α},
      (∀ i, f i = some (g i)) → finTraverse f = some g
  | 0, _, g, _ => by simp only [finTraverse, Option.some.injEq]; funext i; exact i.elim0
  | r + 1, f, g, h => by
    simp only [finTraverse, h 0, finTraverse_eq_some fun j => h j.succ, Option.some.injEq]
    funext i; refine Fin.cases ?_ ?_ i <;> simp

lemma idxToBlock_blockToIdx {p a : ℕ} (hp : 2 ≤ p) :
    ∀ (r : ℕ) (f : Fin r → Fin (p ^ a)), idxToBlock p a hp r (blockToIdx p a hp r f) = f
  | 0, f => by funext i; exact i.elim0
  | r + 1, f => by
    funext i
    let d := p ^ (a * r)
    have hd : 0 < d := Nat.pow_pos (by omega)
    let tail := blockToIdx p a hp r (fun j => f j.succ)
    have hdiv : ((f 0).1 * d + tail.1) / d = (f 0).1 := by
      rw [mul_comm (f 0).1 d, Nat.mul_add_div hd, Nat.div_eq_of_lt tail.isLt, add_zero]
    have hmod : ((f 0).1 * d + tail.1) % d = tail.1 := by
      rw [mul_comm (f 0).1 d, Nat.mul_add_mod, Nat.mod_eq_of_lt tail.isLt]
    refine Fin.cases ?_ ?_ i
    · apply Fin.ext; simpa [idxToBlock, blockToIdx, d, tail] using hdiv
    · intro j
      have hlo : (⟨((f 0).1 * d + tail.1) % d, Nat.mod_lt _ hd⟩ : Fin (p ^ (a * r))) = tail :=
        Fin.ext hmod
      change idxToBlock p a hp r ⟨((f 0).1 * d + tail.1) % d, Nat.mod_lt _ hd⟩ j = f j.succ
      rw [hlo]
      exact congrFun (idxToBlock_blockToIdx hp r (fun k => f k.succ)) j

lemma blockToIdx_idxToBlock {p a : ℕ} (hp : 2 ≤ p) :
    ∀ (r : ℕ) (idx : Fin (p ^ (a * r))), blockToIdx p a hp r (idxToBlock p a hp r idx) = idx
  | 0, idx => by
    apply Fin.ext
    have hlt := idx.isLt
    simp only [mul_zero, pow_zero] at hlt
    change 0 = idx.1
    omega
  | r + 1, idx => by
    apply Fin.ext
    let d := p ^ (a * r)
    have hd : 0 < d := Nat.pow_pos (by omega)
    have hih := congrArg Fin.val (blockToIdx_idxToBlock hp r ⟨idx.1 % d, Nat.mod_lt _ hd⟩)
    simp only [blockToIdx, idxToBlock, Fin.cons_zero, Fin.cons_succ]
    rw [hih, mul_comm (idx.1 / d) d, Nat.div_add_mod]

lemma blockToIdx_zero {p a : ℕ} (hp : 2 ≤ p) :
    ∀ r : ℕ, (blockToIdx p a hp r (fun _ => ⟨0, Nat.pow_pos (by omega)⟩)).1 = 0
  | 0 => rfl
  | r + 1 => by simp [blockToIdx, blockToIdx_zero hp r]

/-- **Rank-2 obstruction lemma** (all primes `p ≥ 2`, `9 ≤ c`, `1 ≤ b`): if `w₁, w₂` are linearly
independent over `ZMod p` and `{a₁, b₁} ≠ {a₂, b₂}` (`a₁ ≠ b₁`, `a₂ ≠ b₂`), then
`r_{a₁ b₁} ⊗ w₁ + r_{a₂ b₂} ⊗ w₂` is neither `0` nor of rank `1` (`r_{a₃ b₃} ⊗ w₃`). -/
lemma rank2_ne_rank1 {p c b : ℕ} [Fact p.Prime] (hc : 9 ≤ c) (hb : 1 ≤ b)
    {w₁ w₂ : Fin b → ZMod p} (hlind : ∀ α β : ZMod p, α • w₁ + β • w₂ = 0 → α = 0 ∧ β = 0)
    {a₁ b₁ a₂ b₂ : Fin c} (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂)
    (hset : ({a₁, b₁} : Finset (Fin c)) ≠ {a₂, b₂})
    (a₃ b₃ : Fin c) (w₃ : Fin b → ZMod p) :
    tensorVec p (altDim p c) b (rootVecA p c a₁ b₁) w₁ +
      tensorVec p (altDim p c) b (rootVecA p c a₂ b₂) w₂ ≠
    tensorVec p (altDim p c) b (rootVecA p c a₃ b₃) w₃ := by
  intro heq
  have h4 : tensorVec p (altDim p c) b (rootVecA p c a₁ b₁) w₁ +
      tensorVec p (altDim p c) b (rootVecA p c a₂ b₂) w₂ +
      tensorVec p (altDim p c) b (rootVecA p c b₃ a₃) w₃ +
      tensorVec p (altDim p c) b (rootVecA p c a₁ a₁) 0 = 0 := by
    rw [heq, tensorVec_rootVecA_neg a₃ b₃ w₃, tensorVec_zero_right]; abel
  have hlit := tensorVec_rootVecA_four_sum_zero hc hb w₁ w₂ w₃ 0 a₁ b₁ a₂ b₂ b₃ a₃ a₁ a₁ h4
  have hcard_u : 3 ≤ ({a₁, b₁, a₂, b₂} : Finset (Fin c)).card := by
    have hsub : ({a₁, b₁} : Finset (Fin c)) ⊂ {a₁, b₁, a₂, b₂} := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl <;> simp,
        fun h => hset ?_⟩
      apply Finset.Subset.antisymm
      · have hcard2 : ({a₁, b₁} : Finset (Fin c)).card = 2 := Finset.card_pair h1
        have hcard2' : ({a₂, b₂} : Finset (Fin c)).card = 2 := Finset.card_pair h2
        have hsub2 : ({a₂, b₂} : Finset (Fin c)) ⊆ {a₁, b₁} := by
          rw [h]; intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl <;> simp
        exact (Finset.eq_of_subset_of_card_le hsub2 (by omega)).symm.subset
      · rw [h]; intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> simp
    have hlt := Finset.card_lt_card hsub
    rw [Finset.card_pair h1] at hlt; omega
  have hcard_diff : 0 < (({a₁, b₁, a₂, b₂} : Finset (Fin c)) \ {a₃, b₃}).card := by
    have h1' : ({a₁, b₁, a₂, b₂} : Finset (Fin c)).card ≤
        (({a₁, b₁, a₂, b₂} : Finset (Fin c)) \ {a₃, b₃}).card + ({a₃, b₃} : Finset (Fin c)).card :=
      Finset.card_le_card_sdiff_add_card
    have h2' : ({a₃, b₃} : Finset (Fin c)).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.1 hcard_diff
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  have hx_lit := hlit x
  simp only [stdRoot, hx.2.1, hx.2.2, ↓reduceIte, sub_self, zero_smul, add_zero] at hx_lit
  obtain ⟨hα, hβ⟩ := hlind _ _ hx_lit
  rcases hx.1 with rfl | rfl | rfl | rfl
  · simp [stdRoot, h1] at hα
  · simp [stdRoot, h1.symm] at hα
  · simp [stdRoot, h2] at hβ
  · simp [stdRoot, h2.symm] at hβ

lemma rank2_ne_zero {p c b : ℕ} [Fact p.Prime] (hc : 9 ≤ c) (hb : 1 ≤ b)
    {w₁ w₂ : Fin b → ZMod p} (hlind : ∀ α β : ZMod p, α • w₁ + β • w₂ = 0 → α = 0 ∧ β = 0)
    {a₁ b₁ a₂ b₂ : Fin c} (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂)
    (hset : ({a₁, b₁} : Finset (Fin c)) ≠ {a₂, b₂}) :
    tensorVec p (altDim p c) b (rootVecA p c a₁ b₁) w₁ +
      tensorVec p (altDim p c) b (rootVecA p c a₂ b₂) w₂ ≠ 0 := by
  have h := rank2_ne_rank1 hc hb hlind h1 h2 hset a₁ b₁ 0
  rwa [tensorVec_zero_right] at h

lemma rank2_not_in_genW2 {p c b : ℕ} [Fact p.Prime] (hc : 9 ≤ c) (hb : 1 ≤ b)
    {OB : List (Fin b → ZMod p)}
    {w₁ w₂ : Fin b → ZMod p} (hlind : ∀ α β : ZMod p, α • w₁ + β • w₂ = 0 → α = 0 ∧ β = 0)
    {a₁ b₁ a₂ b₂ : Fin c} (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂)
    (hset : ({a₁, b₁} : Finset (Fin c)) ≠ {a₂, b₂}) :
    tensorVec p (altDim p c) b (rootVecA p c a₁ b₁) w₁ +
      tensorVec p (altDim p c) b (rootVecA p c a₂ b₂) w₂ ∉ genW2Tensor p c b OB := by
  intro hm
  simp only [genW2Tensor, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and] at hm
  obtain ⟨w₃, _, a₃, b₃, h⟩ := hm
  split_ifs at h with h3
  exact rank2_ne_rank1 hc hb hlind h1 h2 hset a₃ b₃ w₃ (Option.some.inj h).symm

/-! ### Section 3: `stepCrossSlice_spec` -/

/-- Exact completeness specification of `stepCrossSlice`: given an independent slice `Sx` around `x`
with direction `w_k` and an edge `x → y` (with helper `m`) along direction `w_r` linearly independent
from `w_k`, `stepCrossSlice` returns the exact transported slice `Sy` around `y` with the SAME
labeling `σ` and direction `w_k`! -/
lemma stepCrossSlice_spec {Γ : GraphData} {p c b : ℕ} [Fact p.Prime]
    (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b) (hpb : p ^ b + 3 < c)
    {OB : List (Fin b → ZMod p)} (hOB0 : ∀ w ∈ OB, w ≠ 0)
    (ψ : Fin Γ.N ≃ Fin (p ^ (altDim p c * b)))
    (hψ : ∀ u v, gAdj Γ u v =
      gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB)) (ψ u) (ψ v))
    (x₀ : Fin (altDim p c * b) → ZMod p) (σ : Perm (Fin c))
    {w_r w_k : Fin b → ZMod p}
    (hwr : w_r ∈ OB ∨ -w_r ∈ OB) (hwk : w_k ∈ OB ∨ -w_k ∈ OB)
    (hlind : ∀ α β : ZMod p, α • w_r + β • w_k = 0 → α = 0 ∧ β = 0)
    {a₀ b₀ c₀ : Fin c} (hab₀ : a₀ ≠ b₀) (hac₀ : a₀ ≠ c₀) (hbc₀ : b₀ ≠ c₀)
    (Sx : Fin c → Fin c → Fin Γ.N)
    (hSx : ∀ i j : Fin c, i ≠ j →
      Sx i j = ψ.symm (zvecEquivFin p (altDim p c * b) hp
        (x₀ + tensorVec p (altDim p c) b (rootVecA p c (σ i) (σ j)) w_k))) :
    let e := zvecEquivFin p (altDim p c * b) hp
    let y₀ := x₀ + tensorVec p (altDim p c) b (rootVecA p c a₀ b₀) w_r
    let m₀ := x₀ + tensorVec p (altDim p c) b (rootVecA p c a₀ c₀) w_r
    ∃ Sy : Fin c → Fin c → Fin Γ.N,
      stepCrossSlice Γ p c (ψ.symm (e x₀)) (ψ.symm (e m₀)) (ψ.symm (e y₀)) Sx = some Sy ∧
      ∀ i j : Fin c, i ≠ j →
        Sy i j = ψ.symm (e (y₀ + tensorVec p (altDim p c) b (rootVecA p c (σ i) (σ j)) w_k)) := by
  classical
  intro e y₀ m₀
  let m_dim := altDim p c * b
  let Γm := modelGraphOfGenList p c b hp (genW2Tensor p c b OB)
  let x := ψ.symm (e x₀); let y := ψ.symm (e y₀); let m := ψ.symm (e m₀)
  let a₁ : Fin c := σ.symm a₀; let b₁ : Fin c := σ.symm b₀; let c₁ : Fin c := σ.symm c₀
  have hab₁ : a₁ ≠ b₁ := σ.symm.injective.ne hab₀
  have hac₁ : a₁ ≠ c₁ := σ.symm.injective.ne hac₀
  have hbc₁ : b₁ ≠ c₁ := σ.symm.injective.ne hbc₀
  have hwr0 : w_r ≠ 0 := fun h => by have := (hlind 1 0 (by simp [h])).1; exact one_ne_zero this
  have hwk0 : w_k ≠ 0 := fun h => by have := (hlind 0 1 (by simp [h])).2; exact one_ne_zero this
  -- Choose canonical `w_k_pos ∈ OB` with `w_k = ±w_k_pos` and `w_r_pos ∈ OB` with `w_r = ±w_r_pos`.
  obtain ⟨w_k_pos, hwk_pos_mem, hwk_sign⟩ : ∃ w ∈ OB, w_k = w ∨ w_k = -w := by
    rcases hwk with h | h; exact ⟨w_k, h, Or.inl rfl⟩; exact ⟨-w_k, h, Or.inr (neg_neg _).symm⟩
  obtain ⟨w_r_pos, hwr_pos_mem, hwr_sign⟩ : ∃ w ∈ OB, w_r = w ∨ w_r = -w := by
    rcases hwr with h | h; exact ⟨w_r, h, Or.inl rfl⟩; exact ⟨-w_r, h, Or.inr (neg_neg _).symm⟩
  have hmem_W : ∀ z : Fin m_dim → ZMod p, z ∈ genW2Tensor p c b OB ↔
      ∃ w ∈ OB, ∃ u v : Fin c, u ≠ v ∧ z = tensorVec p (altDim p c) b (rootVecA p c u v) w := fun z => by
    simp only [genW2Tensor, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
    exact ⟨fun ⟨w, hw, u, v, h⟩ => by split_ifs at h with huv; exact ⟨w, hw, u, v, huv, (Option.some.inj h).symm⟩,
           fun ⟨w, hw, u, v, huv, h⟩ => ⟨w, hw, u, v, by simp [huv, h]⟩⟩
  have hW_neg : ∀ z, z ∈ genW2Tensor p c b OB → -z ∈ genW2Tensor p c b OB := fun z hz => by
    obtain ⟨w, hw, u, v, huv, rfl⟩ := (hmem_W z).1 hz
    exact (hmem_W _).2 ⟨w, hw, v, u, huv.symm, (tensorVec_rootVecA_neg u v w).symm⟩
  have hmem_Wr : ∀ u v : Fin c, u ≠ v → tensorVec p (altDim p c) b (rootVecA p c u v) w_r ∈ genW2Tensor p c b OB := by
    intro u v huv; rcases hwr_sign with rfl | rfl
    · exact (hmem_W _).2 ⟨w_r, hwr_pos_mem, u, v, huv, rfl⟩
    · exact (hmem_W _).2 ⟨w_r_pos, hwr_pos_mem, v, u, huv.symm, tensorVec_rootVecA_neg_neg v u w_r_pos⟩
  have hmem_Wk : ∀ u v : Fin c, u ≠ v → tensorVec p (altDim p c) b (rootVecA p c u v) w_k ∈ genW2Tensor p c b OB := by
    intro u v huv; rcases hwk_sign with rfl | rfl
    · exact (hmem_W _).2 ⟨w_k, hwk_pos_mem, u, v, huv, rfl⟩
    · exact (hmem_W _).2 ⟨w_k_pos, hwk_pos_mem, v, u, huv.symm, tensorVec_rootVecA_neg_neg v u w_k_pos⟩
  have hadj_vec : ∀ u v : Fin m_dim → ZMod p,
      gAdj Γ (ψ.symm (e u)) (ψ.symm (e v)) = true ↔ v - u ∈ genW2Tensor p c b OB := fun u v => by
    rw [hψ, ψ.apply_symm_apply, ψ.apply_symm_apply, modelGraphOfGenList_adj_iff]
    simp only [e, m_dim, Equiv.symm_apply_apply, ne_eq, (zvecEquivFin p (altDim p c * b) hp).injective.eq_iff]
    constructor
    · rintro ⟨_, h1 | h2⟩; exact h1; simpa [neg_sub] using hW_neg _ h2
    · intro h1; refine ⟨fun h => ?_, Or.inl h1⟩
      subst h; rw [sub_self] at h1
      obtain ⟨w, hw, s, t, hst, heq⟩ := (hmem_W 0).1 h1
      exact tensorVec_rootVecA_ne_zero (by omega) hb hst (hOB0 w hw) heq.symm
  let SyT (i j : Fin c) : Fin Γ.N :=
    ψ.symm (e (y₀ + tensorVec p (altDim p c) b (rootVecA p c (σ i) (σ j)) w_k))
  -- Disjoint parallelogram uniqueness for `(x, y, Sx i j)` and `(x, m, Sx i j)`!
  have hpara_disj : ∀ (u₀ v₀ : Fin c) (huv : u₀ ≠ v₀) (i j : Fin c),
      i ≠ j → σ i ≠ u₀ → σ i ≠ v₀ → σ j ≠ u₀ → σ j ≠ v₀ →
      paraUniqueCand Γ x (ψ.symm (e (x₀ + tensorVec p (altDim p c) b (rootVecA p c u₀ v₀) w_r))) (Sx i j) =
        [ψ.symm (e ((x₀ + tensorVec p (altDim p c) b (rootVecA p c u₀ v₀) w_r) +
          tensorVec p (altDim p c) b (rootVecA p c (σ i) (σ j)) w_k))] := by
    intro u₀ v₀ huv i j hij hiu hiv hju hjv
    have hnd : (paraUniqueCand Γ x (ψ.symm (e (x₀ + tensorVec p (altDim p c) b (rootVecA p c u₀ v₀) w_r))) (Sx i j)).Nodup :=
      ((List.nodup_finRange Γ.N).filter _).filter _
    set z₀ := ψ.symm (e ((x₀ + tensorVec p (altDim p c) b (rootVecA p c u₀ v₀) w_r) +
      tensorVec p (altDim p c) b (rootVecA p c (σ i) (σ j)) w_k))
    -- Express both `r_{u₀ v₀} ⊗ w_r` and `r_{σ i, σ j} ⊗ w_k` using `w_r_pos, w_k_pos ∈ OB`!
    obtain ⟨u₁, v₁, huv₁, hr_eq⟩ : ∃ u₁ v₁ : Fin c, u₁ ≠ v₁ ∧ ({u₁, v₁} : Finset (Fin c)) = {u₀, v₀} ∧
        tensorVec p (altDim p c) b (rootVecA p c u₀ v₀) w_r =
        tensorVec p (altDim p c) b (rootVecA p c u₁ v₁) w_r_pos := by
      rcases hwr_sign with rfl | rfl
      · exact ⟨u₀, v₀, huv, rfl, rfl⟩
      · exact ⟨v₀, u₀, huv.symm, Finset.pair_comm _ _, tensorVec_rootVecA_neg_neg v₀ u₀ w_r_pos⟩
    obtain ⟨i₁, j₁, hij₁, hk_eq⟩ : ∃ i₁ j₁ : Fin c, i₁ ≠ j₁ ∧ ({i₁, j₁} : Finset (Fin c)) = {σ i, σ j} ∧
        tensorVec p (altDim p c) b (rootVecA p c (σ i) (σ j)) w_k =
        tensorVec p (altDim p c) b (rootVecA p c i₁ j₁) w_k_pos := by
      rcases hwk_sign with rfl | rfl
      · exact ⟨σ i, σ j, σ.injective.ne hij, rfl, rfl⟩
      · exact ⟨σ j, σ i, (σ.injective.ne hij).symm, Finset.pair_comm _ _,
          tensorVec_rootVecA_neg_neg (σ j) (σ i) w_k_pos⟩
    have hdisj : u₁ ≠ i₁ ∧ u₁ ≠ j₁ ∧ v₁ ≠ i₁ ∧ v₁ ≠ j₁ := by
      have hu1 : u₁ ∈ ({u₀, v₀} : Finset (Fin c)) := by rw [← hr_eq.1]; simp
      have hv1 : v₁ ∈ ({u₀, v₀} : Finset (Fin c)) := by rw [← hr_eq.1]; simp
      have hi1 : i₁ ∈ ({σ i, σ j} : Finset (Fin c)) := by rw [← hk_eq.1]; simp
      have hj1 : j₁ ∈ ({σ i, σ j} : Finset (Fin c)) := by rw [← hk_eq.1]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hv1 hi1 hj1
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> omega
    have hmem_iff : ∀ z : Fin Γ.N,
        z ∈ paraUniqueCand Γ x (ψ.symm (e (x₀ + tensorVec p (altDim p c) b (rootVecA p c u₀ v₀) w_r))) (Sx i j) ↔ z = z₀ := by
      intro z
      obtain ⟨zv, rfl⟩ : ∃ zv, z = ψ.symm (e (x₀ + zv)) := ⟨e.symm (ψ z) - x₀, by simp [e]⟩
      simp only [paraUniqueCand, commonNbrs, List.mem_filter, List.mem_finRange, true_and,
        Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
      rw [hSx i j hij]
      have htr : ∀ a d : Fin m_dim → ZMod p,
          gAdj Γ (ψ.symm (e (x₀ + a))) (ψ.symm (e (x₀ + d))) = gAdj Γm (e a) (e d) := fun a d => by
        rw [hψ, ψ.apply_symm_apply, ψ.apply_symm_apply]
        apply Bool.eq_iff_iff.2; rw [modelGraphOfGenList_adj_iff, modelGraphOfGenList_adj_iff]
        simp only [e, m_dim, Equiv.symm_apply_apply, ne_eq, Equiv.apply_eq_iff_eq, add_right_inj, add_sub_add_left_eq_sub]
      have hx0 : x = ψ.symm (e (x₀ + 0)) := by simp [x]
      rw [htr _ zv, htr _ zv, hx0, htr 0 zv, ne_eq, ψ.symm.injective.eq_iff, e.injective.eq_iff, add_right_inj,
        hr_eq.2, hk_eq.2]
      have hpa := para_unique_model hp hc hb hOB0 huv₁ hij₁ hdisj hwr_pos_mem hwk_pos_mem zv
      have hpa' : (((gAdj Γm (e (tensorVec p (altDim p c) b (rootVecA p c u₁ v₁) w_r_pos)) (e zv) = true ∧
          gAdj Γm (e (tensorVec p (altDim p c) b (rootVecA p c i₁ j₁) w_k_pos)) (e zv) = true) ∧ zv ≠ 0) ∧
          gAdj Γm (e 0) (e zv) = false) ↔
          zv = tensorVec p (altDim p c) b (rootVecA p c u₁ v₁) w_r_pos +
            tensorVec p (altDim p c) b (rootVecA p c i₁ j₁) w_k_pos := by
        simpa [Γm, e, m_dim, and_assoc] using hpa
      rw [← and_assoc, hpa', ← hr_eq.2, ← hk_eq.2]
      constructor
      · intro hz; dsimp only [z₀]; rw [hz, add_assoc]
      · intro hz; have := e.injective (ψ.symm.injective hz); rw [add_assoc] at this; exact add_left_cancel this
    cases hL : paraUniqueCand Γ x (ψ.symm (e (x₀ + tensorVec p (altDim p c) b (rootVecA p c u₀ v₀) w_r))) (Sx i j) with
    | nil => exact absurd ((hmem_iff z₀).2 rfl) (by rw [hL]; simp)
    | cons h t =>
      have hh : h = z₀ := (hmem_iff h).1 (by rw [hL]; exact List.mem_cons_self)
      subst hh; congr 1
      cases t with
      | nil => rfl
      | cons h₂ t₂ =>
        rw [hL] at hnd
        have hh₂ : h₂ = z₀ := (hmem_iff h₂).1 (by rw [hL]; simp)
        subst hh₂; exact absurd List.mem_cons_self (List.nodup_cons.1 hnd).1
  -- Even for non-disjoint `i ≠ j` (when `{σ i, σ j} ≠ {u₀, v₀}`), the true parallelogram vertex ALWAYS lies in `paraUniqueCand`!
  have hpara_mem_rank2 : ∀ (u₀ v₀ : Fin c) (huv : u₀ ≠ v₀) (i j : Fin c),
      i ≠ j → ({u₀, v₀} : Finset (Fin c)) ≠ {σ i, σ j} →
      ψ.symm (e ((x₀ + tensorVec p (altDim p c) b (rootVecA p c u₀ v₀) w_r) +
        tensorVec p (altDim p c) b (rootVecA p c (σ i) (σ j)) w_k)) ∈
      paraUniqueCand Γ x (ψ.symm (e (x₀ + tensorVec p (altDim p c) b (rootVecA p c u₀ v₀) w_r))) (Sx i j) := by
    intro u₀ v₀ huv i j hij hset
    simp only [paraUniqueCand, commonNbrs, List.mem_filter, List.mem_finRange, true_and,
      Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
    rw [hSx i j hij]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hadj_vec, add_sub_cancel_left]; exact hmem_Wk _ _ (σ.injective.ne hij)
    · rw [hadj_vec, show x₀ + tensorVec p (altDim p c) b (rootVecA p c u₀ v₀) w_r +
          tensorVec p (altDim p c) b (rootVecA p c (σ i) (σ j)) w_k -
          (x₀ + tensorVec p (altDim p c) b (rootVecA p c (σ i) (σ j)) w_k) =
          tensorVec p (altDim p c) b (rootVecA p c u₀ v₀) w_r by abel]
      exact hmem_Wr _ _ huv
    · intro h
      have h0 : tensorVec p (altDim p c) b (rootVecA p c u₀ v₀) w_r +
          tensorVec p (altDim p c) b (rootVecA p c (σ i) (σ j)) w_k = 0 := by
        have := e.injective (ψ.symm.injective h)
        rw [add_assoc] at this; exact add_left_cancel (a := x₀) (by rw [add_zero]; exact this)
      exact rank2_ne_zero (by omega) hb hlind huv (σ.injective.ne hij) hset h0
    · rw [Bool.eq_false_iff]; intro hadj; rw [hadj_vec] at hadj
      have hdiff : x₀ + tensorVec p (altDim p c) b (rootVecA p c u₀ v₀) w_r +
          tensorVec p (altDim p c) b (rootVecA p c (σ i) (σ j)) w_k - x₀ =
          tensorVec p (altDim p c) b (rootVecA p c u₀ v₀) w_r +
          tensorVec p (altDim p c) b (rootVecA p c (σ i) (σ j)) w_k := by abel
      rw [hdiff] at hadj
      exact rank2_not_in_genW2 (by omega) hb hlind huv (σ.injective.ne hij) hset hadj
  -- Step 1: Identify `Cy` via `singlePairs`!
  let singlePairs : List ((Fin c × Fin c) × Fin Γ.N) :=
    (List.finRange c).flatMap fun i =>
      (List.finRange c).filterMap fun j =>
        if i = j then none
        else match paraUniqueCand Γ x y (Sx i j) with
             | [z] => some ((i, j), z)
             | _ => none
  have hsp_mem : ∀ i j z, ((i, j), z) ∈ singlePairs ↔ i ≠ j ∧ paraUniqueCand Γ x y (Sx i j) = [z] := by
    intro i j z; simp only [singlePairs, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨i', j', h⟩; split_ifs at h with h1
      cases hpq : paraUniqueCand Γ x y (Sx i' j') with
      | nil => rw [hpq] at h; cases h
      | cons a t =>
        cases t with
        | nil =>
          rw [hpq] at h; obtain ⟨hpair, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair; exact ⟨h1, hpq⟩
        | cons _ _ => rw [hpq] at h; cases h
    · rintro ⟨hij, hpq⟩; exact ⟨i, j, by simp [hij, hpq]⟩
  have hsp_nd : singlePairs.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun i _ => ?_, ?_⟩
    · refine List.Nodup.filterMap ?_ (List.nodup_finRange c)
      intro j₁ j₂ _ h1 h2
      split_ifs at h1 with hij1; · cases h1
      split_ifs at h2 with hij2; · cases h2
      cases hp1 : paraUniqueCand Γ x y (Sx i j₁) with
      | nil => rw [hp1] at h1; cases h1
      | cons z₁ t₁ =>
        cases t₁ with
        | cons _ _ => rw [hp1] at h1; cases h1
        | nil =>
          rw [hp1] at h1
          cases hp2 : paraUniqueCand Γ x y (Sx i j₂) with
          | nil => rw [hp2] at h2; cases h2
          | cons z₂ t₂ =>
            cases t₂ with
            | cons _ _ => rw [hp2] at h2; cases h2
            | nil =>
              rw [hp2] at h2
              simp only [Option.mem_def, Option.some.injEq] at h1 h2
              have heq := h1.trans h2.symm
              exact (Prod.mk.inj (Prod.mk.inj heq).1).2
    · refine (List.nodup_finRange c).imp fun {i₁ i₂} hne => ?_
      intro pr h1 h2
      simp only [List.mem_filterMap, List.mem_finRange, true_and] at h1 h2
      obtain ⟨j₁, hj1⟩ := h1; obtain ⟨j₂, hj2⟩ := h2
      split_ifs at hj1
      split_ifs at hj2
      cases hp1 : paraUniqueCand Γ x y (Sx i₁ j₁) with
      | nil => rw [hp1] at hj1; cases hj1
      | cons z₁ t₁ =>
        cases t₁ with
        | cons _ _ => rw [hp1] at hj1; cases hj1
        | nil =>
          rw [hp1] at hj1
          cases hp2 : paraUniqueCand Γ x y (Sx i₂ j₂) with
          | nil => rw [hp2] at hj2; cases hj2
          | cons z₂ t₂ =>
            cases t₂ with
            | cons _ _ => rw [hp2] at hj2; cases hj2
            | nil =>
              rw [hp2] at hj2
              dsimp only at hj1 hj2
              have heq := (Option.some.inj hj1).trans (Option.some.inj hj2).symm
              exact hne (Prod.mk.inj (Prod.mk.inj heq).1).1
  have hsp_len : singlePairs.length ≤ c * (c - 1) := by
    rw [← List.toFinset_card_of_nodup hsp_nd]
    let proj : (Fin c × Fin c) × Fin Γ.N → Fin c × Fin c := Prod.fst
    have hinj : Set.InjOn proj (singlePairs.toFinset : Set _) := by
      rintro ⟨⟨i₁, j₁⟩, z₁⟩ h1 ⟨⟨i₂, j₂⟩, z₂⟩ h2 heq
      simp only [proj] at heq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hp1 := ((hsp_mem i₁ j₁ z₁).1 (List.mem_toFinset.1 h1)).2
      have hp2 := ((hsp_mem i₁ j₁ z₂).1 (List.mem_toFinset.1 h2)).2
      exact congrArg (Prod.mk (i₁, j₁)) (List.cons.inj (hp1.symm.trans hp2)).1
    rw [← Finset.card_image_of_injOn hinj]
    have hsub : singlePairs.toFinset.image proj ⊆ (Finset.univ : Finset (Fin c)).offDiag := by
      intro pr hpr; obtain ⟨⟨⟨i, j⟩, z⟩, hz, rfl⟩ := Finset.mem_image.1 hpr
      exact Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, ((hsp_mem i j z).1 (List.mem_toFinset.1 hz)).1⟩
    calc (singlePairs.toFinset.image proj).card
        ≤ (Finset.univ : Finset (Fin c)).offDiag.card := Finset.card_le_card hsub
      _ = c * c - c := by rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
      _ = c * (c - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
  -- Define the exact true slice `CyTrue` around `y`!
  let i0_g : Fin c := oneOther c (by omega) a₁ b₁
  have hi0_g := oneOther_spec (by omega : 3 ≤ c) a₁ b₁
  have hj0_g := twoOther_spec (by omega : 5 ≤ c) a₁ b₁ i0_g
  rcases h2o : twoOther c (by omega) a₁ b₁ i0_g with ⟨j0_g, j1_g⟩
  rw [h2o] at hj0_g
  obtain ⟨_, hj0_a, hj0_b, hj0_i, _⟩ := hj0_g
  have hij0_g : i0_g ≠ j0_g := hj0_i.symm
  have hCyTrue_spec : ∀ u : Fin Γ.N, u ∈ nbrList Γ y →
      ∃ w ∈ OB, ∃ s t : Fin c, s ≠ t ∧
        u = ψ.symm (e (y₀ + tensorVec p (altDim p c) b (rootVecA p c s t) w)) ∧
        (heavyCompOf Γ y c (nbrList Γ y) u).Nodup ∧
        (∀ v, v ∈ heavyCompOf Γ y c (nbrList Γ y) u ↔
          ∃ r₁ r₂ : Fin c, r₁ ≠ r₂ ∧ v = ψ.symm (e (y₀ + tensorVec p (altDim p c) b (rootVecA p c r₁ r₂) w))) := by
    intro u hu
    simp only [nbrList, List.mem_filter, List.mem_finRange, true_and] at hu
    obtain ⟨zv, rfl⟩ : ∃ zv, u = ψ.symm (e (y₀ + zv)) := ⟨e.symm (ψ u) - y₀, by simp [e]⟩
    rw [hadj_vec, add_sub_cancel_left] at hu
    obtain ⟨w, hw, s, t, hst, rfl⟩ := (hmem_W zv).1 hu
    obtain ⟨hnd, hmem⟩ := heavyCompOf_model_eq hp hc hb hpb hOB0 ψ hψ y₀ hw hst
    exact ⟨w, hw, s, t, hst, rfl, hnd, hmem⟩
  have hmem_Cy_wk : ∀ v : Fin Γ.N,
      (∃ r₁ r₂ : Fin c, r₁ ≠ r₂ ∧ v = ψ.symm (e (y₀ + tensorVec p (altDim p c) b (rootVecA p c r₁ r₂) w_k_pos))) ↔
      (∃ r₁ r₂ : Fin c, r₁ ≠ r₂ ∧ v = ψ.symm (e (y₀ + tensorVec p (altDim p c) b (rootVecA p c r₁ r₂) w_k))) := fun v => by
    rcases hwk_sign with rfl | rfl
    · rfl
    · constructor
      · rintro ⟨r₁, r₂, h12, rfl⟩; exact ⟨r₂, r₁, h12.symm, by rw [tensorVec_rootVecA_neg_neg r₁ r₂ w_k_pos]⟩
      · rintro ⟨r₁, r₂, h12, rfl⟩; exact ⟨r₂, r₁, h12.symm, by rw [tensorVec_rootVecA_neg_neg r₂ r₁ w_k_pos]⟩
  -- For every good pair `(i, j)` disjoint from `{a₁, b₁}`, `((i, j), SyT i j) ∈ singlePairs`!
  let goodSet : Finset (Fin c × Fin c) := ((Finset.univ.erase a₁).erase b₁).offDiag
  have hgood_card : goodSet.card = (c - 2) * (c - 3) := by
    have hcard_base : ((Finset.univ.erase a₁).erase b₁ : Finset (Fin c)).card = c - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab₁.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    rw [Finset.offDiag_card, hcard_base]
    calc (c - 2) * (c - 2) - (c - 2)
        = (c - 2) * (c - 2) - (c - 2) * 1 := by rw [mul_one]
      _ = (c - 2) * (c - 2 - 1) := (Nat.mul_sub_left_distrib _ _ _).symm
      _ = (c - 2) * (c - 3) := by rw [Nat.sub_sub]
  have hgood_sp : ∀ pr ∈ goodSet, (pr, SyT pr.1 pr.2) ∈ singlePairs := by
    rintro ⟨i, j⟩ hpr
    simp only [goodSet, Finset.mem_offDiag, Finset.mem_erase, Finset.mem_univ, and_true] at hpr
    refine (hsp_mem i j _).2 ⟨hpr.2.2, ?_⟩
    exact hpara_disj a₀ b₀ hab₀ i j hpr.2.2
      (fun h => hpr.1.2 (σ.injective (by simpa [a₁] using h)))
      (fun h => hpr.1.1 (σ.injective (by simpa [b₁] using h)))
      (fun h => hpr.2.1.2 (σ.injective (by simpa [a₁] using h)))
      (fun h => hpr.2.1.1 (σ.injective (by simpa [b₁] using h)))
  have hsp_good_ge : ∀ Cy : List (Fin Γ.N),
      (∀ v, v ∈ Cy ↔ ∃ r₁ r₂ : Fin c, r₁ ≠ r₂ ∧ v = ψ.symm (e (y₀ + tensorVec p (altDim p c) b (rootVecA p c r₁ r₂) w_k))) →
      (c - 2) * (c - 3) ≤ (singlePairs.filter fun q => decide (q.2 ∈ Cy)).length := by
    intro Cy hCy
    rw [← List.toFinset_card_of_nodup (hsp_nd.filter _)]
    have hsub : goodSet.image (fun pr => (pr, SyT pr.1 pr.2)) ⊆ (singlePairs.filter fun q => decide (q.2 ∈ Cy)).toFinset := by
      intro x hx; obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.1 hx
      have hij_ne : i ≠ j := (Finset.mem_offDiag.1 hij).2.2
      rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨hgood_sp (i, j) hij, (hCy _).2 ⟨σ i, σ j, σ.injective.ne hij_ne, rfl⟩⟩
    have hinj : Function.Injective (fun pr : Fin c × Fin c => (pr, SyT pr.1 pr.2)) :=
      fun _ _ h => (Prod.mk.inj h).1
    calc (c - 2) * (c - 3) = goodSet.card := hgood_card.symm
      _ = (goodSet.image (fun pr => (pr, SyT pr.1 pr.2))).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hsp_bad_lt : ∀ {w : Fin b → ZMod p} (hw : w ∈ OB) (Cy : List (Fin Γ.N)),
      (w ≠ w_k ∧ w ≠ -w_k) →
      (∀ v, v ∈ Cy ↔ ∃ r₁ r₂ : Fin c, r₁ ≠ r₂ ∧ v = ψ.symm (e (y₀ + tensorVec p (altDim p c) b (rootVecA p c r₁ r₂) w))) →
      (singlePairs.filter fun q => decide (q.2 ∈ Cy)).length < (c - 2) * (c - 3) := by
    intro w hw Cy ⟨hn1, hn2⟩ hCy
    have hCyT_ex : ∃ CyT : List (Fin Γ.N), ∀ v, v ∈ CyT ↔
        ∃ r₁ r₂ : Fin c, r₁ ≠ r₂ ∧ v = ψ.symm (e (y₀ + tensorVec p (altDim p c) b (rootVecA p c r₁ r₂) w_k)) := by
      obtain ⟨_, hmem⟩ := heavyCompOf_model_eq hp hc hb hpb hOB0 ψ hψ y₀ hwk_pos_mem hab₀
      exact ⟨_, fun v => (hmem v).trans (hmem_Cy_wk v)⟩
    obtain ⟨CyT, hCyT⟩ := hCyT_ex
    have hdisj_Cy : ∀ q : (Fin c × Fin c) × Fin Γ.N, q.2 ∈ Cy → q.2 ∉ CyT := by
      intro q h1 h2
      obtain ⟨r₁, r₂, h12, hq1⟩ := (hCy q.2).1 h1
      obtain ⟨s₁, s₂, h34, hq2⟩ := (hCyT q.2).1 h2
      have heq := add_left_cancel (e.injective (ψ.symm.injective (hq1.symm.trans hq2)))
      rcases (tensorVec_rootVecA_eq_iff (by omega) hb h12 h34 (hOB0 w hw) hwk0).1 heq with
        ⟨_, _, hw_eq⟩ | ⟨_, _, hw_eq⟩
      · exact hn1 hw_eq
      · exact hn2 hw_eq
    have hle_not : (singlePairs.filter fun q => decide (q.2 ∈ Cy)).length ≤
        (singlePairs.filter fun q => !decide (q.2 ∈ CyT)).length := by
      have hsub : (singlePairs.filter fun q => decide (q.2 ∈ Cy)).toFinset ⊆
          (singlePairs.filter fun q => !decide (q.2 ∈ CyT)).toFinset := by
        intro q hq
        rw [List.mem_toFinset, List.mem_filter] at hq
        rw [List.mem_toFinset, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
        exact ⟨hq.1, hdisj_Cy q (of_decide_eq_true hq.2)⟩
      rw [← List.toFinset_card_of_nodup (hsp_nd.filter _), ← List.toFinset_card_of_nodup (hsp_nd.filter _)]
      exact Finset.card_le_card hsub
    have hsum : (singlePairs.filter fun q => decide (q.2 ∈ CyT)).length +
        (singlePairs.filter fun q => !decide (q.2 ∈ CyT)).length = singlePairs.length := by
      have haux : ∀ (l : List ((Fin c × Fin c) × Fin Γ.N)),
          (l.filter fun q => decide (q.2 ∈ CyT)).length +
          (l.filter fun q => !decide (q.2 ∈ CyT)).length = l.length := fun l => by
        induction l with
        | nil => rfl
        | cons a t ih => simp only [List.filter_cons]; cases decide (a.2 ∈ CyT) <;> simp <;> omega
      exact haux singlePairs
    have hge := hsp_good_ge CyT hCyT
    have h1' : c - 1 + 1 = c := by omega
    have h2' : c - 2 + 2 = c := by omega
    have h3' : c - 3 + 3 = c := by omega
    nlinarith
  have hfind_ex : ∃ pr₀ ∈ singlePairs,
      decide ((c - 2) * (c - 3) ≤
        (singlePairs.filter fun q => decide (q.2 ∈ heavyCompOf Γ y c (nbrList Γ y) pr₀.2)).length) = true := by
    have hgood0 : (i0_g, j0_g) ∈ goodSet := by
      simp only [goodSet, Finset.mem_offDiag, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨⟨hi0_g.2, hi0_g.1⟩, ⟨hj0_b, hj0_a⟩, hij0_g⟩
    refine ⟨((i0_g, j0_g), SyT i0_g j0_g), hgood_sp _ hgood0, decide_eq_true ?_⟩
    have hu_nbr : SyT i0_g j0_g ∈ nbrList Γ y := by
      simp only [nbrList, List.mem_filter, List.mem_finRange, true_and]
      rw [hadj_vec, add_sub_cancel_left]; exact hmem_Wk _ _ (σ.injective.ne hij0_g)
    obtain ⟨w, hw, s, t, hst, heq, _, hCy⟩ := hCyTrue_spec _ hu_nbr
    have hten := add_left_cancel (e.injective (ψ.symm.injective heq))
    have hwk_eq : w = w_k ∨ w = -w_k := by
      rcases (tensorVec_rootVecA_eq_iff (by omega) hb (σ.injective.ne hij0_g) hst hwk0 (hOB0 w hw)).1 hten with
        ⟨_, _, h⟩ | ⟨_, _, h⟩
      · exact Or.inl h.symm
      · exact Or.inr (neg_eq_iff_eq_neg.1 h.symm)
    refine hsp_good_ge _ fun v => (hCy v).trans ?_
    rcases hwk_eq with rfl | rfl
    · rfl
    · constructor
      · rintro ⟨r₁, r₂, h12, rfl⟩; exact ⟨r₂, r₁, h12.symm, by rw [tensorVec_rootVecA_neg_neg r₂ r₁ w_k]⟩
      · rintro ⟨r₁, r₂, h12, rfl⟩; exact ⟨r₂, r₁, h12.symm, by rw [tensorVec_rootVecA_neg_neg r₁ r₂ w_k]⟩
  cases hfind : singlePairs.find? (fun pr =>
      let Cy := heavyCompOf Γ y c (nbrList Γ y) pr.2
      decide ((c - 2) * (c - 3) ≤ (singlePairs.filter fun q => decide (q.2 ∈ Cy)).length)) with
  | none =>
    obtain ⟨pr₀, hpr₀, hpred⟩ := hfind_ex
    exact absurd (List.find?_eq_none.1 hfind pr₀ hpr₀) (by simp [hpred])
  | some pr₀ =>
    have hpr₀_mem : pr₀ ∈ singlePairs := List.mem_of_find?_eq_some hfind
    have hpr₀_p := List.find?_some hfind
    dsimp only at hpr₀_p
    have hpr₀_cnt : (c - 2) * (c - 3) ≤
        (singlePairs.filter fun q => decide (q.2 ∈ heavyCompOf Γ y c (nbrList Γ y) pr₀.2)).length :=
      of_decide_eq_true hpr₀_p
    have hpr₀_nbr : pr₀.2 ∈ nbrList Γ y := by
      obtain ⟨_, hpq⟩ := (hsp_mem pr₀.1.1 pr₀.1.2 pr₀.2).1 hpr₀_mem
      have hm : pr₀.2 ∈ paraUniqueCand Γ x y (Sx pr₀.1.1 pr₀.1.2) := by rw [hpq]; exact List.mem_cons_self
      simp only [paraUniqueCand, commonNbrs, List.mem_filter, List.mem_finRange, true_and,
        Bool.and_eq_true] at hm
      simp [nbrList, hm.1.1]
    obtain ⟨w_f, hwf_OB, _, _, _, _, hCy_nd, hCy_mem⟩ := hCyTrue_spec _ hpr₀_nbr
    have hwf_wk : w_f = w_k ∨ w_f = -w_k := by
      by_contra hno; push_neg at hno
      have := hsp_bad_lt hwf_OB _ hno hCy_mem; omega
    have hCy_wk_pos : ∀ v, v ∈ heavyCompOf Γ y c (nbrList Γ y) pr₀.2 ↔
        ∃ r₁ r₂ : Fin c, r₁ ≠ r₂ ∧ v = ψ.symm (e (y₀ + tensorVec p (altDim p c) b (rootVecA p c r₁ r₂) w_k_pos)) := by
      intro v; rw [hCy_mem v, hmem_Cy_wk v]
      rcases hwf_wk with rfl | rfl
      · rfl
      · constructor
        · rintro ⟨r₁, r₂, h12, rfl⟩; exact ⟨r₂, r₁, h12.symm, by rw [tensorVec_rootVecA_neg_neg r₂ r₁ w_k]⟩
        · rintro ⟨r₁, r₂, h12, rfl⟩; exact ⟨r₂, r₁, h12.symm, by rw [tensorVec_rootVecA_neg_neg r₁ r₂ w_k]⟩
    -- Step 2: `reconSliceCore` on `Cy` returns `Ty` with `(τ, w_ty)` where `w_ty = ±w_k`!
    obtain ⟨Ty, τ, w_ty, hw_ty_sign, hreconTy, hTy_eq⟩ :=
      reconSliceCore_complete hp hc hb hpb hOB0 ψ hψ y₀ hwk_pos_mem hCy_nd hCy_wk_pos
    have hty_wk : w_ty = w_k ∨ w_ty = -w_k := by
      rcases hw_ty_sign with rfl | rfl <;> rcases hwk_sign with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (neg_neg _).symm
      · exact Or.inr rfl
      · exact Or.inl rfl
    let ρT : Perm (Fin c) := τ.symm * σ
    -- Characterize `stepCrossSliceTryOrient` on ANY `flip : Bool`!
    -- Key Lemma A: Whenever `T u v = ψ.symm (e (y₀ + r_{τ u, τ v} ⊗ w_k))`, `stepCrossSliceTryOrient ... flip` returns `some Sy` matching `SyT`!
    have htry_good : ∀ (flip : Bool),
        (∀ u v : Fin c, u ≠ v → (if flip then Ty v u else Ty u v) =
          ψ.symm (e (y₀ + tensorVec p (altDim p c) b (rootVecA p c (τ u) (τ v)) w_k))) →
        ∃ Sy, stepCrossSliceTryOrient Γ c x m y Sx Ty flip = some Sy ∧ ∀ i j : Fin c, i ≠ j → Sy i j = SyT i j := by
      intro flip hT_eq
      clear hsp_len hfind_ex hfind hpr₀_mem hpr₀_p hpr₀_cnt hpr₀_nbr hCy_nd hCy_mem hCy_wk_pos
        hreconTy hsp_good_ge hsp_bad_lt hgood_sp hgood_card hCyTrue_spec hmem_Cy_wk hsp_nd
        hsp_mem hW_neg hmem_W hmem_Wk hTy_eq hw_ty_sign hty_wk hwf_wk hwf_OB
      let T (u v : Fin c) : Fin Γ.N := if flip then Ty v u else Ty u v
      let score := stepCrossSliceScore Γ c x y Sx T
      let uniqueHigh := stepCrossSliceUniqueHigh Γ c x y Sx T
      -- For EVERY `i : Fin c` and EVERY `u ≠ ρT i`, `score i u ≤ 3 < c - 3`!
      have hscore_bad : ∀ i u : Fin c, u ≠ ρT i → score i u < c - 3 := by
        intro i u hu_ne
        have hsub : ((List.finRange c).filter fun j =>
            j != i && match paraUniqueCand Γ x y (Sx i j) with
            | [z] => (List.finRange c).any fun v => v != u && T u v == z
            | _ => false).toFinset ⊆ ({a₁, b₁, ρT.symm u} : Finset (Fin c)) := by
          intro j hj
          rw [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hj
          obtain ⟨_, hji, hm⟩ := hj
          by_contra hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have hset_ne : ({a₀, b₀} : Finset (Fin c)) ≠ {σ i, σ j} := by
            intro h
            have : σ j ∈ ({a₀, b₀} : Finset (Fin c)) := by rw [h]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h1 | h1
            · exact hnot.1 (σ.injective (by simpa [a₁] using h1))
            · exact hnot.2.1 (σ.injective (by simpa [b₁] using h1))
          have hSy_in := hpara_mem_rank2 a₀ b₀ hab₀ i j hji.symm hset_ne
          cases hpq : paraUniqueCand Γ x y (Sx i j) with
          | nil => rw [hpq] at hm; cases hm
          | cons z t =>
            cases t with
            | cons _ _ => rw [hpq] at hm; cases hm
            | nil =>
              rw [hpq] at hm hSy_in
              have hz_eq : z = SyT i j := (List.mem_singleton.1 hSy_in).symm
              subst hz_eq
              simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hm
              obtain ⟨v, hvu, hTuv⟩ := hm
              dsimp only [T] at hTuv
              rw [hT_eq u v hvu.symm] at hTuv
              have hten := add_left_cancel (e.injective (ψ.symm.injective hTuv))
              rcases (tensorVec_rootVecA_eq_iff (by omega) hb (τ.injective.ne hvu.symm)
                  (σ.injective.ne hji.symm) hwk0 hwk0).1 hten with
                ⟨hA, _, _⟩ | ⟨hA, _, _⟩
              · exact hu_ne (by dsimp only [ρT]; rw [Equiv.Perm.mul_apply, ← hA, τ.symm_apply_apply])
              · exact hnot.2.2 (by
                  have hu' : u = ρT j := by dsimp only [ρT]; rw [Equiv.Perm.mul_apply, ← hA, τ.symm_apply_apply]
                  rw [hu', ρT.symm_apply_apply])
        have hnd : ((List.finRange c).filter fun j =>
            j != i && match paraUniqueCand Γ x y (Sx i j) with
            | [z] => (List.finRange c).any fun v => v != u && T u v == z
            | _ => false).Nodup := (List.nodup_finRange c).filter _
        dsimp only [score, stepCrossSliceScore]
        rw [← List.toFinset_card_of_nodup hnd]
        have hle3 : ({a₁, b₁, ρT.symm u} : Finset (Fin c)).card ≤ 3 := by
          calc ({a₁, b₁, ρT.symm u} : Finset (Fin c)).card
              ≤ ({b₁, ρT.symm u} : Finset (Fin c)).card + 1 := Finset.card_insert_le _ _
            _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
        have := Finset.card_le_card hsub; omega
      -- For EVERY `i ∉ {a₁, b₁}`, `c - 3 ≤ score i (ρT i)`!
      have hscore_good : ∀ i : Fin c, i ≠ a₁ → i ≠ b₁ → c - 3 ≤ score i (ρT i) := by
        intro i hia hib
        let Sgood : Finset (Fin c) := ((Finset.univ.erase a₁).erase b₁).erase i
        have hSgood_card : Sgood.card = c - 3 := by
          rw [Finset.card_erase_of_mem (by simp [hia, hib]),
            Finset.card_erase_of_mem (by simp [hab₁.symm]),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
        have hsub : Sgood ⊆ ((List.finRange c).filter fun j =>
            j != i && match paraUniqueCand Γ x y (Sx i j) with
            | [z] => (List.finRange c).any fun v => v != ρT i && T (ρT i) v == z
            | _ => false).toFinset := by
          intro j hj
          simp only [Sgood, Finset.mem_erase, Finset.mem_univ, and_true] at hj
          rw [List.mem_toFinset, List.mem_filter]
          refine ⟨List.mem_finRange j, ?_⟩
          rw [Bool.and_eq_true, bne_iff_ne]
          refine ⟨hj.1, ?_⟩
          have hpq := hpara_disj a₀ b₀ hab₀ i j hj.1.symm
            (fun h => hia (σ.injective (by simpa [a₁] using h)))
            (fun h => hib (σ.injective (by simpa [b₁] using h)))
            (fun h => hj.2.2 (σ.injective (by simpa [a₁] using h)))
            (fun h => hj.2.1 (σ.injective (by simpa [b₁] using h)))
          rw [hpq]
          simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
          refine ⟨ρT j, ρT.injective.ne hj.1, ?_⟩
          dsimp only [T]
          rw [hT_eq (ρT i) (ρT j) (ρT.injective.ne hj.1.symm)]
          simp [ρT, y₀]
        have hnd := (List.nodup_finRange c).filter (fun j =>
          j != i && match paraUniqueCand Γ x y (Sx i j) with
          | [z] => (List.finRange c).any fun v => v != ρT i && T (ρT i) v == z
          | _ => false)
        dsimp only [score, stepCrossSliceScore]
        rw [← List.toFinset_card_of_nodup hnd, ← hSgood_card]
        exact Finset.card_le_card hsub
      -- Hence `uniqueHigh i` is ALWAYS `some (ρT i)` (for `i ∉ {a₁, b₁}`) or `∈ {some (ρT i), none}` (for all `i`)!
      have huh_eq : ∀ i : Fin c, uniqueHigh i = some (ρT i) ∨ uniqueHigh i = none := by
        intro i; dsimp only [uniqueHigh, stepCrossSliceUniqueHigh]
        have hnd : ((List.finRange c).filter fun u => decide (c - 3 ≤ score i u)).Nodup :=
          (List.nodup_finRange c).filter _
        cases hf : (List.finRange c).filter fun u => decide (c - 3 ≤ score i u) with
        | nil => exact Or.inr rfl
        | cons u t =>
          have hu_mem : u ∈ (List.finRange c).filter fun u => decide (c - 3 ≤ score i u) := by
            rw [hf]; exact List.mem_cons_self
          have hu_ge : c - 3 ≤ score i u := of_decide_eq_true (List.mem_filter.1 hu_mem).2
          have hu_eq : u = ρT i := by
            by_contra hne; exact absurd hu_ge (not_le.2 (hscore_bad i u hne))
          subst hu_eq
          cases t with
          | nil => exact Or.inl rfl
          | cons u₂ t₂ =>
            rw [hf] at hnd
            have hu2_mem : u₂ ∈ (List.finRange c).filter fun u => decide (c - 3 ≤ score i u) := by
              rw [hf]; simp
            have hu2_ge : c - 3 ≤ score i u₂ := of_decide_eq_true (List.mem_filter.1 hu2_mem).2
            have hu2_eq : u₂ = ρT i := by
              by_contra hne; exact absurd hu2_ge (not_le.2 (hscore_bad i u₂ hne))
            subst hu2_eq; exact absurd List.mem_cons_self (List.nodup_cons.1 hnd).1
      have huh_good : ∀ i : Fin c, i ≠ a₁ → i ≠ b₁ → uniqueHigh i = some (ρT i) := by
        intro i hia hib
        rcases huh_eq i with h | h
        · exact h
        · exfalso
          dsimp only [uniqueHigh, stepCrossSliceUniqueHigh] at h
          have hmem : ρT i ∈ (List.finRange c).filter fun u => decide (c - 3 ≤ score i u) :=
            List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true (hscore_good i hia hib)⟩
          cases hf : (List.finRange c).filter fun u => decide (c - 3 ≤ score i u) with
          | nil => rw [hf] at hmem; cases hmem
          | cons u t =>
            cases t with
            | nil => rw [hf] at h; cases h
            | cons u₂ t₂ =>
              have hnd : (u :: u₂ :: t₂).Nodup := hf ▸ (List.nodup_finRange c).filter _
              have hu1_mem : u ∈ (List.finRange c).filter fun u => decide (c - 3 ≤ score i u) := by
                rw [hf]; exact List.mem_cons_self
              have hu1 : u = ρT i := by
                by_contra hne
                exact absurd (of_decide_eq_true (List.mem_filter.1 hu1_mem).2)
                  (not_le.2 (hscore_bad i u hne))
              have hu2_mem : u₂ ∈ (List.finRange c).filter fun u => decide (c - 3 ≤ score i u) := by
                rw [hf]; simp
              have hu2 : u₂ = ρT i := by
                by_contra hne
                exact absurd (of_decide_eq_true (List.mem_filter.1 hu2_mem).2)
                  (not_le.2 (hscore_bad i u₂ hne))
              subst hu1 hu2; exact absurd List.mem_cons_self (List.nodup_cons.1 hnd).1
      -- Now match `unmI` and `unmU`!
      let matchedU : List (Fin c) := (List.finRange c).filterMap uniqueHigh
      let unmI : List (Fin c) := (List.finRange c).filter fun i => (uniqueHigh i).isNone
      let unmU : List (Fin c) := (List.finRange c).filter fun u => !decide (u ∈ matchedU)
      have hunmI_nd : unmI.Nodup := (List.nodup_finRange c).filter _
      have hunmU_nd : unmU.Nodup := (List.nodup_finRange c).filter _
      have hunmI_sub : ∀ i ∈ unmI, i = a₁ ∨ i = b₁ := by
        intro i hi; rw [List.mem_filter] at hi
        by_contra hno; push_neg at hno
        rw [huh_good i hno.1 hno.2] at hi; simp at hi
      have hunmU_iff : ∀ u : Fin c, u ∈ unmU ↔ ρT.symm u ∈ unmI := by
        intro u
        simp only [unmU, unmI, matchedU, List.mem_filter, List.mem_finRange, true_and,
          Bool.not_eq_true', decide_eq_false_iff_not, List.mem_filterMap, not_exists]
        constructor
        · intro h
          rcases huh_eq (ρT.symm u) with h1 | h1
          · exfalso; exact h (ρT.symm u) (by rw [h1, ρT.apply_symm_apply])
          · simp [h1]
        · intro h i hi
          rcases huh_eq i with h1 | h1
          · rw [h1, Option.some.injEq] at hi
            have hieq : i = ρT.symm u := by rw [← hi, ρT.symm_apply_apply]
            rw [hieq] at h1; rw [h1] at h; simp at h
          · rw [h1] at hi; cases hi
      have hcard_eq : unmU.length = unmI.length := by
        rw [← List.toFinset_card_of_nodup hunmU_nd, ← List.toFinset_card_of_nodup hunmI_nd]
        have heq : unmU.toFinset = unmI.toFinset.image ρT := by
          ext u; simp only [List.mem_toFinset, hunmU_iff, Finset.mem_image]
          exact ⟨fun h => ⟨ρT.symm u, h, ρT.apply_symm_apply u⟩, fun ⟨i, hi, heq⟩ => by rw [← heq, ρT.symm_apply_apply]; exact hi⟩
        rw [heq, Finset.card_image_of_injective _ ρT.injective]
      have hunmI_le : unmI.length ≤ 2 := by
        rw [← List.toFinset_card_of_nodup hunmI_nd]
        have hsub : unmI.toFinset ⊆ ({a₁, b₁} : Finset (Fin c)) := fun i hi => by
          simpa using hunmI_sub i (List.mem_toFinset.1 hi)
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      have hmkSy_eq : ∀ ρ : Fin c → Fin c, (∀ i, ρ i = ρT i) →
          ∀ i j : Fin c, i ≠ j → (if i = j then y else T (ρ i) (ρ j)) = SyT i j := by
        intro ρ hρ i j hij
        rw [if_neg hij, hρ i, hρ j]
        dsimp only [T]
        rw [hT_eq (ρT i) (ρT j) (ρT.injective.ne hij)]
        simp [ρT, SyT]
      have htry_eq : stepCrossSliceTryOrient Γ c x m y Sx Ty flip =
          stepCrossSliceDispatch Γ c y T uniqueHigh (stepCrossSliceHelperOk Γ c x m Sx) unmI unmU := rfl
      rw [htry_eq]
      cases hI : unmI with
      | nil =>
        cases hU : unmU with
        | cons _ _ => rw [hI, hU] at hcard_eq; simp at hcard_eq
        | nil =>
          refine ⟨_, rfl, hmkSy_eq (fun i => (uniqueHigh i).getD i) fun i => ?_⟩
          rcases huh_eq i with h1 | h1
          · simp [h1]
          · exfalso; have : i ∈ unmI := List.mem_filter.2 ⟨List.mem_finRange i, by simp [h1]⟩
            rw [hI] at this; cases this
      | cons i₁ tI =>
        cases tI with
        | nil =>
          cases hU : unmU with
          | nil => rw [hI, hU] at hcard_eq; simp at hcard_eq
          | cons u₁ tU =>
            cases tU with
            | cons _ _ => rw [hI, hU] at hcard_eq; simp at hcard_eq
            | nil =>
              have hu1_eq : u₁ = ρT i₁ := by
                have h1 : ρT.symm u₁ ∈ unmI := (hunmU_iff u₁).1 (by rw [hU]; exact List.mem_cons_self)
                rw [hI, List.mem_singleton] at h1
                rw [← h1, ρT.apply_symm_apply]
              refine ⟨_, rfl, hmkSy_eq (fun i => if i = i₁ then u₁ else (uniqueHigh i).getD i) fun i => ?_⟩
              by_cases hi : i = i₁
              · rw [if_pos hi, hi, hu1_eq]
              · rw [if_neg hi]
                rcases huh_eq i with h1 | h1
                · simp [h1]
                · exfalso; have : i ∈ unmI := List.mem_filter.2 ⟨List.mem_finRange i, by simp [h1]⟩
                  rw [hI, List.mem_singleton] at this; exact hi this
        | cons i₂ tI2 =>
          cases tI2 with
          | cons _ _ => rw [hI] at hunmI_le; simp at hunmI_le
          | nil =>
            cases hU : unmU with
            | nil => rw [hI, hU] at hcard_eq; simp at hcard_eq
            | cons u₁ tU =>
              cases tU with
              | nil => rw [hI, hU] at hcard_eq; simp at hcard_eq
              | cons u₂ tU2 =>
                cases tU2 with
                | cons _ _ => rw [hI, hU] at hcard_eq; simp at hcard_eq
                | nil =>
                  -- `{i₁, i₂} = {a₁, b₁}` and `{u₁, u₂} = {ρT i₁, ρT i₂}`!
                  have hi12 : i₁ ≠ i₂ := by
                    rw [hI] at hunmI_nd; exact fun h => (List.nodup_cons.1 hunmI_nd).1 (by simp [h])
                  have hu12 : u₁ ≠ u₂ := by
                    rw [hU] at hunmU_nd; exact fun h => (List.nodup_cons.1 hunmU_nd).1 (by simp [h])
                  have hi_set : (i₁ = a₁ ∧ i₂ = b₁) ∨ (i₁ = b₁ ∧ i₂ = a₁) := by
                    have h1 := hunmI_sub i₁ (by rw [hI]; simp)
                    have h2 := hunmI_sub i₂ (by rw [hI]; simp)
                    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
                    · exact absurd rfl hi12
                    · exact Or.inl ⟨rfl, rfl⟩
                    · exact Or.inr ⟨rfl, rfl⟩
                    · exact absurd rfl hi12
                  have hu_set : (u₁ = ρT i₁ ∧ u₂ = ρT i₂) ∨ (u₁ = ρT i₂ ∧ u₂ = ρT i₁) := by
                    have h1 : ρT.symm u₁ ∈ unmI := (hunmU_iff u₁).1 (by rw [hU]; simp)
                    have h2 : ρT.symm u₂ ∈ unmI := (hunmU_iff u₂).1 (by rw [hU]; simp)
                    rw [hI, List.mem_cons, List.mem_singleton] at h1 h2
                    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
                    · exact absurd (ρT.symm.injective (h1.trans h2.symm)) hu12
                    · exact Or.inl ⟨by rw [← h1, ρT.apply_symm_apply], by rw [← h2, ρT.apply_symm_apply]⟩
                    · exact Or.inr ⟨by rw [← h1, ρT.apply_symm_apply], by rw [← h2, ρT.apply_symm_apply]⟩
                    · exact absurd (ρT.symm.injective (h1.trans h2.symm)) hu12
                  let ρ₁ (i : Fin c) : Fin c := if i = i₁ then u₁ else if i = i₂ then u₂ else (uniqueHigh i).getD i
                  let ρ₂ (i : Fin c) : Fin c := if i = i₁ then u₂ else if i = i₂ then u₁ else (uniqueHigh i).getD i
                  let mkSy (ρ : Fin c → Fin c) : Fin c → Fin c → Fin Γ.N := fun i j => if i = j then y else T (ρ i) (ρ j)
                  -- Helper: `stepCrossSliceHelperOk` is `true` for the true `ρT`, and `false` for `ρT ∘ swap a₁ b₁`!
                  have hok_true : ∀ ρ : Fin c → Fin c, (∀ i, ρ i = ρT i) →
                      stepCrossSliceHelperOk Γ c x m Sx i₁ i₂ (mkSy ρ) = true := by
                    intro ρ hρ
                    unfold stepCrossSliceHelperOk; rw [List.any_eq_true]
                    refine ⟨b₁, by rcases hi_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp, decide_eq_true ?_⟩
                    let Sgood : Finset (Fin c) := ((Finset.univ.erase a₁).erase b₁).erase c₁
                    have hSg : Sgood.card = c - 3 := by
                      rw [Finset.card_erase_of_mem (by simp [hac₁.symm, hbc₁.symm]),
                        Finset.card_erase_of_mem (by simp [hab₁.symm]),
                        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
                    have hsub : Sgood ⊆ ((List.finRange c).filter fun j =>
                        j != b₁ && match paraUniqueCand Γ x m (Sx b₁ j) with
                        | [z] => gAdj Γ z (mkSy ρ b₁ j) | _ => false).toFinset := by
                      intro j hj
                      simp only [Sgood, Finset.mem_erase, Finset.mem_univ, and_true] at hj
                      rw [List.mem_toFinset, List.mem_filter]
                      refine ⟨List.mem_finRange j, ?_⟩
                      rw [Bool.and_eq_true, bne_iff_ne]
                      refine ⟨hj.2.1, ?_⟩
                      have hpq := hpara_disj a₀ c₀ hac₀ b₁ j hj.2.1.symm
                        (by simpa [b₁] using hab₀.symm) (by simpa [b₁] using hbc₀)
                        (fun h => hj.2.2 (σ.injective (by simpa [a₁] using h)))
                        (fun h => hj.1 (σ.injective (by simpa [c₁] using h)))
                      rw [hpq]; dsimp only [mkSy]
                      rw [hmkSy_eq ρ hρ b₁ j hj.2.1.symm, hadj_vec]
                      have hdiff : y₀ + tensorVec p (altDim p c) b (rootVecA p c (σ b₁) (σ j)) w_k -
                          (m₀ + tensorVec p (altDim p c) b (rootVecA p c (σ b₁) (σ j)) w_k) =
                          tensorVec p (altDim p c) b (rootVecA p c c₀ b₀) w_r := by
                        dsimp only [y₀, m₀]
                        have hsub_r : tensorVec p (altDim p c) b (rootVecA p c a₀ b₀) w_r -
                            tensorVec p (altDim p c) b (rootVecA p c a₀ c₀) w_r =
                            tensorVec p (altDim p c) b (rootVecA p c c₀ b₀) w_r := by
                          rw [sub_eq_add_neg, ← tensorVec_rootVecA_neg, ← tensorVec_add_left,
                            add_comm (rootVecA p c a₀ b₀), rootVecA_add_chain]
                        calc x₀ + tensorVec p (altDim p c) b (rootVecA p c a₀ b₀) w_r +
                              tensorVec p (altDim p c) b (rootVecA p c (σ b₁) (σ j)) w_k -
                              (x₀ + tensorVec p (altDim p c) b (rootVecA p c a₀ c₀) w_r +
                              tensorVec p (altDim p c) b (rootVecA p c (σ b₁) (σ j)) w_k)
                            = tensorVec p (altDim p c) b (rootVecA p c a₀ b₀) w_r -
                              tensorVec p (altDim p c) b (rootVecA p c a₀ c₀) w_r := by abel
                          _ = _ := hsub_r
                      rw [hdiff]; exact hmem_Wr c₀ b₀ hbc₀.symm
                    have hnd := (List.nodup_finRange c).filter (fun j =>
                      j != b₁ && match paraUniqueCand Γ x m (Sx b₁ j) with
                      | [z] => gAdj Γ z (mkSy ρ b₁ j) | _ => false)
                    rw [← List.toFinset_card_of_nodup hnd, ← hSg]; exact Finset.card_le_card hsub
                  have hok_swap : ∀ ρ : Fin c → Fin c,
                      (∀ i, ρ i = ρT (Equiv.swap a₁ b₁ i)) →
                      stepCrossSliceHelperOk Γ c x m Sx i₁ i₂ (mkSy ρ) = false := by
                    intro ρ hρ
                    unfold stepCrossSliceHelperOk; rw [Bool.eq_false_iff]; intro h
                    rw [List.any_eq_true] at h
                    obtain ⟨t, ht_mem, hcnt⟩ := h
                    have hcnt' := of_decide_eq_true hcnt
                    have ht_ab : t = a₁ ∨ t = b₁ := by
                      rcases hi_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · simpa using ht_mem
                      · exact (by simpa using ht_mem : t = b₁ ∨ t = a₁).symm
                    have hsub : ((List.finRange c).filter fun j =>
                        j != t && match paraUniqueCand Γ x m (Sx t j) with
                        | [z] => gAdj Γ z (mkSy ρ t j) | _ => false).toFinset ⊆ ({a₁, b₁, c₁} : Finset (Fin c)) := by
                      intro j hj
                      rw [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hj
                      obtain ⟨_, hjt, hm⟩ := hj
                      by_contra hnot
                      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
                      have hset_ne : ({a₀, c₀} : Finset (Fin c)) ≠ {σ t, σ j} := by
                        intro heq
                        have : σ j ∈ ({a₀, c₀} : Finset (Fin c)) := by rw [heq]; simp
                        simp only [Finset.mem_insert, Finset.mem_singleton] at this
                        rcases this with h1 | h1
                        · exact hnot.1 (σ.injective (by simpa [a₁] using h1))
                        · exact hnot.2.2 (σ.injective (by simpa [c₁] using h1))
                      have hzm_in := hpara_mem_rank2 a₀ c₀ hac₀ t j hjt.symm hset_ne
                      cases hpq : paraUniqueCand Γ x m (Sx t j) with
                      | nil => rw [hpq] at hm; cases hm
                      | cons z tl =>
                        cases tl with
                        | cons _ _ => rw [hpq] at hm; cases hm
                        | nil =>
                          rw [hpq] at hm hzm_in
                          have hz_eq : z = ψ.symm (e (m₀ + tensorVec p (altDim p c) b (rootVecA p c (σ t) (σ j)) w_k)) :=
                            (List.mem_singleton.1 hzm_in).symm
                          rw [hz_eq] at hm
                          have hne_sw : Equiv.swap a₁ b₁ t ≠ j := by
                            intro heq
                            rcases ht_ab with rfl | rfl
                            · rw [Equiv.swap_apply_left] at heq; exact hnot.2.1 heq.symm
                            · rw [Equiv.swap_apply_right] at heq; exact hnot.1 heq.symm
                          have hSy_val : mkSy ρ t j = ψ.symm (e (y₀ +
                              tensorVec p (altDim p c) b (rootVecA p c (σ (Equiv.swap a₁ b₁ t)) (σ j)) w_k)) := by
                            dsimp only [mkSy, T]
                            rw [if_neg hjt.symm, hρ t, hρ j,
                              Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2.1,
                              hT_eq _ _ (ρT.injective.ne hne_sw)]
                            simp [ρT]
                          rw [hSy_val, hadj_vec] at hm
                          have hdiff : y₀ + tensorVec p (altDim p c) b (rootVecA p c (σ (Equiv.swap a₁ b₁ t)) (σ j)) w_k -
                              (m₀ + tensorVec p (altDim p c) b (rootVecA p c (σ t) (σ j)) w_k) =
                              tensorVec p (altDim p c) b (rootVecA p c c₀ b₀) w_r +
                              tensorVec p (altDim p c) b (rootVecA p c (σ (Equiv.swap a₁ b₁ t)) (σ t)) w_k := by
                            dsimp only [y₀, m₀]
                            have h1 : tensorVec p (altDim p c) b (rootVecA p c a₀ b₀) w_r -
                                tensorVec p (altDim p c) b (rootVecA p c a₀ c₀) w_r =
                                tensorVec p (altDim p c) b (rootVecA p c c₀ b₀) w_r := by
                              rw [sub_eq_add_neg, ← tensorVec_rootVecA_neg, ← tensorVec_add_left,
                                add_comm (rootVecA p c a₀ b₀), rootVecA_add_chain]
                            have h2 : tensorVec p (altDim p c) b (rootVecA p c (σ (Equiv.swap a₁ b₁ t)) (σ j)) w_k -
                                tensorVec p (altDim p c) b (rootVecA p c (σ t) (σ j)) w_k =
                                tensorVec p (altDim p c) b (rootVecA p c (σ (Equiv.swap a₁ b₁ t)) (σ t)) w_k := by
                              rw [sub_eq_add_neg, ← tensorVec_rootVecA_neg, ← tensorVec_add_left, rootVecA_add_chain]
                            calc x₀ + tensorVec p (altDim p c) b (rootVecA p c a₀ b₀) w_r +
                                  tensorVec p (altDim p c) b (rootVecA p c (σ (Equiv.swap a₁ b₁ t)) (σ j)) w_k -
                                  (x₀ + tensorVec p (altDim p c) b (rootVecA p c a₀ c₀) w_r +
                                  tensorVec p (altDim p c) b (rootVecA p c (σ t) (σ j)) w_k)
                                = (tensorVec p (altDim p c) b (rootVecA p c a₀ b₀) w_r -
                                  tensorVec p (altDim p c) b (rootVecA p c a₀ c₀) w_r) +
                                  (tensorVec p (altDim p c) b (rootVecA p c (σ (Equiv.swap a₁ b₁ t)) (σ j)) w_k -
                                  tensorVec p (altDim p c) b (rootVecA p c (σ t) (σ j)) w_k) := by abel
                              _ = _ := by rw [h1, h2]
                          rw [hdiff] at hm
                          rcases ht_ab with rfl | rfl
                          · simp only [Equiv.swap_apply_left, a₁, b₁, Equiv.apply_symm_apply] at hm
                            exact rank2_not_in_genW2 (by omega) hb hlind hbc₀.symm hab₀.symm
                              (fun heq => by
                                have : a₀ ∈ ({c₀, b₀} : Finset (Fin c)) := by rw [heq]; simp
                                simp [hac₀, hab₀] at this) hm
                          · simp only [Equiv.swap_apply_right, a₁, b₁, Equiv.apply_symm_apply] at hm
                            exact rank2_not_in_genW2 (by omega) hb hlind hbc₀.symm hab₀
                              (fun heq => by
                                have : a₀ ∈ ({c₀, b₀} : Finset (Fin c)) := by rw [heq]; simp
                                simp [hac₀, hab₀] at this) hm
                    have hnd := (List.nodup_finRange c).filter (fun j =>
                      j != t && match paraUniqueCand Γ x m (Sx t j) with
                      | [z] => gAdj Γ z (mkSy ρ t j) | _ => false)
                    rw [← List.toFinset_card_of_nodup hnd] at hcnt'
                    have hle3 : ({a₁, b₁, c₁} : Finset (Fin c)).card ≤ 3 :=
                      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
                    have := Finset.card_le_card hsub; omega
                  have hrest_eq : ∀ i : Fin c, i ≠ i₁ → i ≠ i₂ → (uniqueHigh i).getD i = ρT i := by
                    intro i h1 h2
                    rcases huh_eq i with h | h
                    · simp [h]
                    · exfalso; have : i ∈ unmI := List.mem_filter.2 ⟨List.mem_finRange i, by simp [h]⟩
                      rw [hI, List.mem_cons, List.mem_singleton] at this
                      rcases this with rfl | rfl
                      · exact h1 rfl
                      · exact h2 rfl
                  rcases hu_set with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
                  · have hρ1_eq : ∀ i, ρ₁ i = ρT i := fun i => by
                      dsimp only [ρ₁]; split_ifs with h1 h2
                      · rw [h1, hu1]
                      · rw [h2, hu2]
                      · exact hrest_eq i h1 h2
                    refine ⟨mkSy ρ₁, ?_, hmkSy_eq ρ₁ hρ1_eq⟩
                    dsimp only [stepCrossSliceDispatch]
                    rw [if_pos (hok_true ρ₁ hρ1_eq)]
                  · have hρ2_eq : ∀ i, ρ₂ i = ρT i := fun i => by
                      dsimp only [ρ₂]; split_ifs with h1 h2
                      · rw [h1, hu2]
                      · rw [h2, hu1]
                      · exact hrest_eq i h1 h2
                    have hρ1_sw : ∀ i, ρ₁ i = ρT (Equiv.swap a₁ b₁ i) := fun i => by
                      dsimp only [ρ₁]; split_ifs with h1 h2
                      · rw [h1, hu1]; rcases hi_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
                      · rw [h2, hu2]; rcases hi_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
                      · rw [hrest_eq i h1 h2]
                        have hna : i ≠ a₁ := fun h => by
                          rcases hi_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                          · exact h1 h
                          · exact h2 h
                        have hnb : i ≠ b₁ := fun h => by
                          rcases hi_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                          · exact h2 h
                          · exact h1 h
                        rw [Equiv.swap_apply_of_ne_of_ne hna hnb]
                    refine ⟨mkSy ρ₂, ?_, hmkSy_eq ρ₂ hρ2_eq⟩
                    dsimp only [stepCrossSliceDispatch]
                    have h1 : stepCrossSliceHelperOk Γ c x m Sx i₁ i₂ (mkSy ρ₁) = false := hok_swap ρ₁ hρ1_sw
                    have h2 : stepCrossSliceHelperOk Γ c x m Sx i₁ i₂ (mkSy ρ₂) = true := hok_true ρ₂ hρ2_eq
                    change (if stepCrossSliceHelperOk Γ c x m Sx i₁ i₂ (mkSy ρ₁) = true then some (mkSy ρ₁)
                      else if stepCrossSliceHelperOk Γ c x m Sx i₁ i₂ (mkSy ρ₂) = true then some (mkSy ρ₂)
                      else none) = some (mkSy ρ₂)
                    rw [h1, h2]; rfl
    -- Key Lemma B: If `p ≥ 3` and `w_ty = -w_k`, then `stepCrossSliceTryOrient ... false = none`!
    have htry_bad_false : w_ty = -w_k → p ≠ 2 → stepCrossSliceTryOrient Γ c x m y Sx Ty false = none := by
      intro hwty hp2
      clear hsp_len hfind_ex hfind hpr₀_mem hpr₀_p hpr₀_cnt hpr₀_nbr hCy_nd hCy_mem hCy_wk_pos
        hreconTy hsp_good_ge hsp_bad_lt hgood_sp hgood_card hCyTrue_spec hmem_Cy_wk hsp_nd
        hsp_mem hW_neg hmem_W hmem_Wk htry_good hpara_mem_rank2 hadj_vec hmem_Wr
      have h2ne0 : (2 : ZMod p) ≠ 0 := by
        intro h; have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)); omega
      have hne_neg : w_k ≠ -w_k := fun h => hwk0 (funext fun k => by
        have h1 : (2 : ZMod p) * w_k k = 0 := by
          have := congrFun h k; simp only [Pi.neg_apply] at this; linear_combination this
        exact (mul_eq_zero.1 h1).resolve_left h2ne0)
      let T0 (u v : Fin c) : Fin Γ.N := if false then Ty v u else Ty u v
      let score := stepCrossSliceScore Γ c x y Sx T0
      have hsc_lt : ∀ i u : Fin c, i ≠ a₁ → i ≠ b₁ → score i u < c - 3 := by
        intro i u hia hib
        have hsub : ((List.finRange c).filter fun j =>
            j != i && match paraUniqueCand Γ x y (Sx i j) with
            | [z] => (List.finRange c).any fun v => v != u && T0 u v == z | _ => false).toFinset ⊆
            ({a₁, b₁, ρT.symm u} : Finset (Fin c)) := by
          intro j hj
          rw [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hj
          obtain ⟨_, hji, hm⟩ := hj
          by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have hpq := hpara_disj a₀ b₀ hab₀ i j hji.symm
            (fun h => hia (σ.injective (by simpa [a₁] using h)))
            (fun h => hib (σ.injective (by simpa [b₁] using h)))
            (fun h => hnot.1 (σ.injective (by simpa [a₁] using h)))
            (fun h => hnot.2.1 (σ.injective (by simpa [b₁] using h)))
          rw [hpq] at hm
          simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hm
          obtain ⟨v, hvu, hTuv⟩ := hm
          dsimp only [T0] at hTuv; simp only [Bool.false_eq_true, ↓reduceIte] at hTuv
          rw [hTy_eq u v hvu.symm, hwty] at hTuv
          have hten := add_left_cancel (e.injective (ψ.symm.injective hTuv))
          rcases (tensorVec_rootVecA_eq_iff (by omega) hb (τ.injective.ne hvu.symm)
              (σ.injective.ne hji.symm) (neg_ne_zero.2 hwk0) hwk0).1 hten with
            ⟨_, _, h⟩ | ⟨hA, _, _⟩
          · exact hne_neg h.symm
          · exact hnot.2.2 (by
              have hu' : u = ρT j := by dsimp only [ρT]; rw [Equiv.Perm.mul_apply, ← hA, τ.symm_apply_apply]
              rw [hu', ρT.symm_apply_apply])
        have hnd := (List.nodup_finRange c).filter (fun j =>
          j != i && match paraUniqueCand Γ x y (Sx i j) with
          | [z] => (List.finRange c).any fun v => v != u && T0 u v == z | _ => false)
        dsimp only [score, stepCrossSliceScore]
        rw [← List.toFinset_card_of_nodup hnd]
        have hle3 : ({a₁, b₁, ρT.symm u} : Finset (Fin c)).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
        have := Finset.card_le_card hsub; omega
      let uh0 := stepCrossSliceUniqueHigh Γ c x y Sx T0
      let unmI : List (Fin c) := (List.finRange c).filter fun i => (uh0 i).isNone
      have hlen_ge : 3 ≤ unmI.length := by
        have hunm_nd : unmI.Nodup := (List.nodup_finRange c).filter _
        rw [← List.toFinset_card_of_nodup hunm_nd]
        have hsub : ((Finset.univ.erase a₁).erase b₁ : Finset (Fin c)) ⊆ unmI.toFinset := by
          intro i hi
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
          rw [List.mem_toFinset, List.mem_filter]
          refine ⟨List.mem_finRange i, ?_⟩
          have hempty : ((List.finRange c).filter fun u => decide (c - 3 ≤ score i u)) = [] :=
            List.filter_eq_nil_iff.2 fun u _ => by simp [not_le.2 (hsc_lt i u hi.2 hi.1)]
          dsimp only [uh0, stepCrossSliceUniqueHigh]; rw [hempty]; rfl
        have hcard : ((Finset.univ.erase a₁).erase b₁ : Finset (Fin c)).card = c - 2 := by
          rw [Finset.card_erase_of_mem (by simp [hab₁.symm]),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
        have := Finset.card_le_card hsub; omega
      change stepCrossSliceDispatch Γ c y T0 uh0 (stepCrossSliceHelperOk Γ c x m Sx) unmI _ = none
      cases hI : unmI with
      | nil => rw [hI] at hlen_ge; simp at hlen_ge
      | cons a t1 =>
        cases t1 with
        | nil => rw [hI] at hlen_ge; simp at hlen_ge
        | cons b t2 =>
          cases t2 with
          | nil => rw [hI] at hlen_ge; simp at hlen_ge
          | cons d t3 => rfl
    -- Conclude by combining `stepCrossSlice` unfolding with `htry_good` and `htry_bad_false`!
    have hstep_eq : stepCrossSlice Γ p c x m y Sx =
        match stepCrossSliceTryOrient Γ c x m y Sx Ty false with
        | some Sy => some Sy
        | none => stepCrossSliceTryOrient Γ c x m y Sx Ty true := by
      unfold stepCrossSlice
      rw [dif_pos hc]
      change (match singlePairs.find? (fun pr =>
          let Cy := heavyCompOf Γ y c (nbrList Γ y) pr.2
          decide ((c - 2) * (c - 3) ≤ (singlePairs.filter fun q => decide (q.2 ∈ Cy)).length)) with
        | none => none
        | some pr => match reconSliceCore Γ y p c (heavyCompOf Γ y c (nbrList Γ y) pr.2) with
          | none => none
          | some Ty' => match stepCrossSliceTryOrient Γ c x m y Sx Ty' false with
            | some Sy => some Sy
            | none => stepCrossSliceTryOrient Γ c x m y Sx Ty' true) = _
      rw [hfind]; dsimp only
      rw [hreconTy]
    rw [hstep_eq]
    rcases hty_wk with rfl | hwty
    · obtain ⟨Sy, hSy, hSy_eq⟩ := htry_good false (fun u v huv => by simpa using hTy_eq u v huv)
      exact ⟨Sy, by rw [hSy], hSy_eq⟩
    · by_cases hp2 : p = 2
      · have hneg2 : -w_k = w_k := by funext k; subst hp2; exact CharTwo.neg_eq (w_k k)
        obtain ⟨Sy, hSy, hSy_eq⟩ := htry_good false (fun u v huv => by
          simpa [hwty, hneg2] using hTy_eq u v huv)
        exact ⟨Sy, by rw [hSy], hSy_eq⟩
      · rw [htry_bad_false hwty hp2]
        obtain ⟨Sy, hSy, hSy_eq⟩ := htry_good true (fun u v huv => by
          simp only [↓reduceIte, hTy_eq v u huv.symm, hwty, tensorVec_rootVecA_neg_neg (τ u) (τ v) w_k]; rfl)
        exact ⟨Sy, hSy, hSy_eq⟩

end BGe2StepProofs

end GaloisGroups.E2E.Primitive.PhaseC_HA
