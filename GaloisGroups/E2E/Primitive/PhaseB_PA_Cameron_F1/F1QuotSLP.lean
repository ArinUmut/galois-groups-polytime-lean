import GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.F1Algebra
import GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.F1SliceEquivar
import GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.F1Primality

/-!
# Quotient-Invariant SLPs for `PA-F1` (`PhaseB_PA_Cameron_F1/F1QuotSLP.lean`)

Constructs computable `S_d`-discriminant quotient-invariant SLPs `f1QuotSLP` directly from
`coordFiberSLP` and `fc.rel c₀` (independent of `O_glob` / `parts_at`, so invariant/equivariant on
all of `S_d` and `Wr cand.m cand.l`):

* `f1QuotFindParamsP`: searches `(t₁, t₂)` via two calls to `firstSomeLabResP` certifying that all
  vertex invariants `f1VertexPhiE` at every `(c, u) ∈ Fin cand.l × Fin d` are pairwise distinct.
* `f1QuotDiscEval_wr_equivar`: exact `W`-equivariance under `cand.wrToPerm` along `coordAlign`.
* `slpVal_f1QuotSLP_relabel_perm`: `slpVal ((quotSLP c).relabel (wrLift c τ)) = (sign σ : ℂ) * val`,
  yielding `M/B` faithfulness (`B = A_d`, `M = S_d`) cleanly for `PAWreathLiftOps.case2QuotInvLiftP`.
* `f1QuotFindParamsP_cost`, `f1QuotSLP_size_le`, & `f1QuotSLP_measure_le`: uniform `PolyB (inSize f a)` bounds.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1

open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CartProdCore GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD
open scoped Polynomial

section ComputableDefs

/-- Canonical ordered pairs `(u, v) : Fin d × Fin d` with `u.1 < v.1`. -/
def f1PairIndexList (d : ℕ) : List (Fin d × Fin d) :=
  (List.finRange d).flatMap fun u =>
    ((List.finRange d).filter fun v => decide (u.1 < v.1)).map fun v => (u, v)

/-- Coordinate values `x : Fin m` whose equipartition puts `u` and `v` in the same block. -/
def f1AlignedRelPairs {m d : ℕ} (rel0 : Fin m → Fin d → Fin d → Bool) (u v : Fin d) :
    List (Fin m) :=
  (List.finRange m).filter fun x => rel0 x u v

/-- Pair polynomial `∏_{x ∈ S(u, v)} (t₁ - ξ(c, x))` in aligned coordinate fibers. -/
def f1RelPairE {n : ℕ} (cand : CartProdCand n) (c₀ : ℤ)
    (coordAlign : Fin cand.l → Perm (Fin cand.m)) {d : ℕ}
    (rel0 : Fin cand.m → Fin d → Fin d → Bool) (t₁ : ℕ) (c : Fin cand.l) (u v : Fin d) :
    SExpr n :=
  SExpr.prodE ((f1AlignedRelPairs rel0 u v).map fun x =>
    SExpr.sub (.const (t₁ : ℤ)) (coordFiberE cand c₀ c ((coordAlign c).symm x)))

/-- Vertex invariant `∏_{v ≠ u} (t₂ - R_{c, u, v}(t₁))` for `u : Fin d` at slice `c`. -/
def f1VertexPhiE {n : ℕ} (cand : CartProdCand n) (c₀ : ℤ)
    (coordAlign : Fin cand.l → Perm (Fin cand.m)) {d : ℕ}
    (rel0 : Fin cand.m → Fin d → Fin d → Bool) (t₁ t₂ : ℕ) (c : Fin cand.l) (u : Fin d) :
    SExpr n :=
  SExpr.prodE (((List.finRange d).filter fun v => decide (v ≠ u)).map fun v =>
    SExpr.sub (.const (t₂ : ℤ)) (f1RelPairE cand c₀ coordAlign rel0 t₁ c u v))

/-- Vandermonde discriminant `∏_{u < v} (Φ_{c, v}(t₁, t₂) - Φ_{c, u}(t₁, t₂))` at slice `c`. -/
def f1QuotDiscE {n : ℕ} (cand : CartProdCand n) (c₀ : ℤ)
    (coordAlign : Fin cand.l → Perm (Fin cand.m)) {d : ℕ}
    (rel0 : Fin cand.m → Fin d → Fin d → Bool) (t₁ t₂ : ℕ) (c : Fin cand.l) : SExpr n :=
  SExpr.prodE ((f1PairIndexList d).map fun uv =>
    SExpr.sub (f1VertexPhiE cand c₀ coordAlign rel0 t₁ t₂ c uv.2)
      (f1VertexPhiE cand c₀ coordAlign rel0 t₁ t₂ c uv.1))

/-- Compiled SLP for `f1QuotDiscE`. -/
def f1QuotSLP {n : ℕ} (cand : CartProdCand n) (c₀ : ℤ)
    (coordAlign : Fin cand.l → Perm (Fin cand.m)) {d : ℕ}
    (rel0 : Fin cand.m → Fin d → Fin d → Bool) (t₁ t₂ : ℕ) (c : Fin cand.l) : SLP n :=
  (f1QuotDiscE cand c₀ coordAlign rel0 t₁ t₂ c).toSLP

/-- Find small separating integers `(t₁, t₂)` for `f1RelPairE` and `f1VertexPhiE` via `firstSomeLabResP`. -/
def f1QuotFindParamsP (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree) (c₀ : ℤ)
    (coordAlign : Fin cand.l → Perm (Fin cand.m)) {d : ℕ}
    (rel0 : Fin cand.m → Fin d → Fin d → Bool) : GProg (Option (ℕ × ℕ)) := do
  let pairs := (List.finRange cand.l).flatMap fun c =>
    (f1PairIndexList d).map fun uv => (c, uv)
  let Ns := pairs.length
  if Ns == 0 then pure none else
  match ← firstSomeLabResP f a Ns (Ns * (f.natDegree + 1) + 1)
      ((List.range (Ns ^ 2 * cand.m + 1)).map (· + 1))
      (fun t₁ idx => let q := pairs.get idx
        (f1RelPairE cand c₀ coordAlign rel0 t₁ q.1 q.2.1 q.2.2).toSLP) with
  | none => pure none
  | some (t₁, _, _) =>
  let verts := (List.finRange cand.l).flatMap fun c => (List.finRange d).map fun u => (c, u)
  let Nv := verts.length
  if Nv == 0 then pure none else
  match ← firstSomeLabResP f a Nv (Nv * (f.natDegree + 1) + 1)
      ((List.range (Nv ^ 2 * d + 1)).map (· + 1))
      (fun t₂ idx => let cu := verts.get idx
        (f1VertexPhiE cand c₀ coordAlign rel0 t₁ t₂ cu.1 cu.2).toSLP) with
  | none => pure none
  | some (t₂, _, _) => pure (some (t₁, t₂))

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.f1PairIndexList
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.f1AlignedRelPairs
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.f1RelPairE
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.f1VertexPhiE
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.f1QuotDiscE
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.f1QuotSLP
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.f1QuotFindParamsP

end ComputableDefs

noncomputable section Proofs

local macro "polyB_auto" : tactic =>
  `(tactic| repeat first
    | assumption | exact polyB_id | exact polyB_const _
    | apply polyB_add | apply polyB_mul | apply polyB_pow | apply polyB_cbd)

/-! ### 1. Combinatorial list and equipartition separation lemmas -/

section CombSep

theorem mem_f1PairIndexList {d : ℕ} {uv : Fin d × Fin d} :
    uv ∈ f1PairIndexList d ↔ uv.1.1 < uv.2.1 := by
  simp only [f1PairIndexList, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨fun ⟨_, _, hlt, he⟩ => he ▸ hlt, fun hlt => ⟨uv.1, uv.2, hlt, Prod.mk.eta⟩⟩

theorem nodup_f1PairIndexList (d : ℕ) : (f1PairIndexList d).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun u _ => ((List.nodup_finRange d).filter _).map
    fun _ _ h => congrArg Prod.snd h, (List.nodup_finRange d).imp fun {u₁ u₂} hne _ h1 h2 => hne ?_⟩
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at h1 h2
  obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2e⟩ := h2
  exact (congrArg Prod.fst h2e).symm

theorem length_f1PairIndexList_le (d : ℕ) : (f1PairIndexList d).length ≤ d * d := by
  unfold f1PairIndexList
  rw [List.length_flatMap]
  refine (List.sum_le_length_nsmul _ d fun x hx => ?_).trans (by simp)
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 hx
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

private lemma perm_map_three {α : Type*} [DecidableEq α] {p q r x₀ x₁ x₂ : α}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hx01 : x₀ ≠ x₁) (hx02 : x₀ ≠ x₂) (hx12 : x₁ ≠ x₂) :
    ∃ σ : Perm α, σ p = x₀ ∧ σ q = x₁ ∧ σ r = x₂ := by
  let σ₁ : Perm α := Equiv.swap p x₀
  let q₁ := σ₁ q; let r₁ := σ₁ r
  have hq1 : q₁ ≠ x₀ := fun h => hpq (σ₁.injective ((Equiv.swap_apply_left p x₀).trans h.symm))
  have hr1 : r₁ ≠ x₀ := fun h => hpr (σ₁.injective ((Equiv.swap_apply_left p x₀).trans h.symm))
  have hqr1 : q₁ ≠ r₁ := fun h => hqr (σ₁.injective h)
  let σ₂ : Perm α := Equiv.swap q₁ x₁
  let r₂ := σ₂ r₁
  have hr20 : r₂ ≠ x₀ := by
    rw [show x₀ = σ₂ x₀ from (Equiv.swap_apply_of_ne_of_ne hq1.symm hx01).symm]
    exact fun h => hr1 (σ₂.injective h)
  have hr21 : r₂ ≠ x₁ := fun h => hqr1 (σ₂.injective ((Equiv.swap_apply_left q₁ x₁).trans h.symm))
  let σ₃ : Perm α := Equiv.swap r₂ x₂
  refine ⟨σ₃ * σ₂ * σ₁, ?_, ?_, ?_⟩
  · change σ₃ (σ₂ (σ₁ p)) = x₀
    rw [Equiv.swap_apply_left p x₀, Equiv.swap_apply_of_ne_of_ne hq1.symm hx01,
      Equiv.swap_apply_of_ne_of_ne hr20.symm hx02]
  · change σ₃ (σ₂ (σ₁ q)) = x₁
    change σ₃ (σ₂ q₁) = x₁
    rw [Equiv.swap_apply_left q₁ x₁, Equiv.swap_apply_of_ne_of_ne hr21.symm hx12]
  · change σ₃ (σ₂ (σ₁ r)) = x₂
    change σ₃ r₂ = x₂
    exact Equiv.swap_apply_left r₂ x₂

private lemma perm_map_four {α : Type*} [DecidableEq α] {p q r s x₀ x₁ x₂ x₃ : α}
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hx01 : x₀ ≠ x₁) (hx02 : x₀ ≠ x₂) (hx03 : x₀ ≠ x₃)
    (hx12 : x₁ ≠ x₂) (hx13 : x₁ ≠ x₃) (hx23 : x₂ ≠ x₃) :
    ∃ σ : Perm α, σ p = x₀ ∧ σ q = x₁ ∧ σ r = x₂ ∧ σ s = x₃ := by
  obtain ⟨τ, htp, htq, htr⟩ := perm_map_three hpq hpr hqr hx01 hx02 hx12
  let s' := τ s
  have hs0 : s' ≠ x₀ := fun h => hps (τ.injective (htp.trans h.symm))
  have hs1 : s' ≠ x₁ := fun h => hqs (τ.injective (htq.trans h.symm))
  have hs2 : s' ≠ x₂ := fun h => hrs (τ.injective (htr.trans h.symm))
  let σ₄ : Perm α := Equiv.swap s' x₃
  refine ⟨σ₄ * τ, ?_, ?_, ?_, ?_⟩
  · change σ₄ (τ p) = x₀; rw [htp, Equiv.swap_apply_of_ne_of_ne hs0.symm hx03]
  · change σ₄ (τ q) = x₁; rw [htq, Equiv.swap_apply_of_ne_of_ne hs1.symm hx13]
  · change σ₄ (τ r) = x₂; rw [htr, Equiv.swap_apply_of_ne_of_ne hs2.symm hx23]
  · exact Equiv.swap_apply_left s' x₃

private lemma sameBlock_baseEquipartitionAB_iff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (u v : Fin (a * b)) :
    (∃ B ∈ (baseEquipartitionAB a b ha hb).1, u ∈ B ∧ v ∈ B) ↔ u.1 / a = v.1 / a := by
  constructor
  · rintro ⟨_, hB, hu, hv⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact hu.trans hv.symm
  · intro h
    refine ⟨_, Finset.mem_image.2 ⟨⟨u.1 / a, Nat.div_lt_of_lt_mul u.2⟩, Finset.mem_univ _, rfl⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h.symm⟩⟩

private lemma sameBlock_partAct_iff {a b : ℕ} {σ : Perm (Fin (a * b))}
    {P : Equipartition a b (a * b)} {u v : Fin (a * b)} :
    (∃ B ∈ (partAct σ P).1, u ∈ B ∧ v ∈ B) ↔ ∃ B ∈ P.1, σ⁻¹ u ∈ B ∧ σ⁻¹ v ∈ B := by
  simp only [partAct_swap_mem_iff]
  constructor
  · rintro ⟨_, ⟨B, hB, rfl⟩, hu, hv⟩
    obtain ⟨u', hu', hu'e⟩ := Finset.mem_map.1 hu
    obtain ⟨v', hv', hv'e⟩ := Finset.mem_map.1 hv
    exact ⟨B, hB, (σ.eq_symm_apply.2 hu'e) ▸ hu', (σ.eq_symm_apply.2 hv'e) ▸ hv'⟩
  · rintro ⟨B, hB, hu, hv⟩
    exact ⟨B.map σ.toEmbedding, ⟨B, hB, rfl⟩,
      Finset.mem_map.2 ⟨σ⁻¹ u, hu, by simp⟩, Finset.mem_map.2 ⟨σ⁻¹ v, hv, by simp⟩⟩

theorem equipartition_pair_nonempty {a b : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b)
    {u v : Fin (a * b)} (hne : u ≠ v) :
    ∃ P : Equipartition a b (a * b), ∃ B ∈ P.1, u ∈ B ∧ v ∈ B := by
  have ha0 : 1 ≤ a := by omega
  have hb0 : 1 ≤ b := by omega
  have hlt0 : 0 < a * b := by nlinarith
  have hlt1 : 1 < a * b := by nlinarith
  have hlt2 : a < a * b := by nlinarith
  let x₀ : Fin (a * b) := ⟨0, hlt0⟩
  let x₁ : Fin (a * b) := ⟨1, hlt1⟩
  let x₂ : Fin (a * b) := ⟨a, hlt2⟩
  obtain ⟨r, hr⟩ : ∃ r : Fin (a * b), r ≠ u ∧ r ≠ v := by
    have hlt_card : ({u, v} : Finset (Fin (a * b))).card < (Finset.univ : Finset (Fin (a * b))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (Finset.card_le_two).trans_lt (by nlinarith)
    obtain ⟨r, -, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    exact ⟨r, hr.1, hr.2⟩
  have hx01 : x₀ ≠ x₁ := by intro h; have := congrArg Fin.val h; simp [x₀, x₁] at this
  have hx02 : x₀ ≠ x₂ := by intro h; have := congrArg Fin.val h; simp [x₀, x₂] at this; omega
  have hx12 : x₁ ≠ x₂ := by intro h; have := congrArg Fin.val h; simp [x₁, x₂] at this; omega
  obtain ⟨σ, hsu, hsv, -⟩ := perm_map_three hne hr.1.symm hr.2.symm hx01 hx02 hx12
  refine ⟨partAct σ⁻¹ (baseEquipartitionAB a b ha0 hb0), ?_⟩
  rw [sameBlock_partAct_iff, inv_inv, sameBlock_baseEquipartitionAB_iff, hsu, hsv]
  change 0 / a = 1 / a
  rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]

theorem equipartition_pair_diff {a b : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b)
    {u₁ v₁ u₂ v₂ : Fin (a * b)} (h1 : u₁ < v₁) (h2 : u₂ < v₂) (hne : (u₁, v₁) ≠ (u₂, v₂)) :
    ∃ P : Equipartition a b (a * b),
      (∃ B ∈ P.1, u₁ ∈ B ∧ v₁ ∈ B) ∧ ¬ (∃ B ∈ P.1, u₂ ∈ B ∧ v₂ ∈ B) := by
  have ha0 : 1 ≤ a := by omega
  have hb0 : 1 ≤ b := by omega
  have h1ne : u₁ ≠ v₁ := Fin.ne_of_lt h1
  have h2ne : u₂ ≠ v₂ := Fin.ne_of_lt h2
  have hlt0 : 0 < a * b := by nlinarith
  have hlt1 : 1 < a * b := by nlinarith
  have hlt2 : 2 < a * b := by nlinarith
  have hlta : a < a * b := by nlinarith
  let x₀ : Fin (a * b) := ⟨0, hlt0⟩
  let x₁ : Fin (a * b) := ⟨1, hlt1⟩
  let x₂ : Fin (a * b) := ⟨2, hlt2⟩
  let xa : Fin (a * b) := ⟨a, hlta⟩
  have hx01 : x₀ ≠ x₁ := by intro h; have := congrArg Fin.val h; simp [x₀, x₁] at this
  have hx02 : x₀ ≠ x₂ := by intro h; have := congrArg Fin.val h; simp [x₀, x₂] at this
  have hx0a : x₀ ≠ xa := by intro h; have := congrArg Fin.val h; simp [x₀, xa] at this; omega
  have hx12 : x₁ ≠ x₂ := by intro h; have := congrArg Fin.val h; simp [x₁, x₂] at this
  have hx1a : x₁ ≠ xa := by intro h; have := congrArg Fin.val h; simp [x₁, xa] at this; omega
  have hx2a : x₂ ≠ xa := by intro h; have := congrArg Fin.val h; simp [x₂, xa] at this; omega
  have hnot_both : ¬ ((u₂ = u₁ ∨ u₂ = v₁) ∧ (v₂ = u₁ ∨ v₂ = v₁)) := by
    rintro ⟨hu2, hv2⟩
    rcases hu2 with rfl | rfl <;> rcases hv2 with h' | h'
    · exact h2ne h'.symm
    · exact hne (Prod.ext rfl h'.symm)
    · exact absurd (lt_trans h1 h2) (lt_irrefl _ ∘ (h' ▸ ·))
    · exact h2ne h'.symm
  by_cases hu2 : u₂ = u₁ ∨ u₂ = v₁
  · have hv2 : v₂ ≠ u₁ ∧ v₂ ≠ v₁ := by
      constructor <;> intro h <;> exact hnot_both ⟨hu2, by simp [h]⟩
    obtain ⟨σ, hsu1, hsv1, hsv2⟩ := perm_map_three h1ne hv2.1.symm hv2.2.symm hx01 hx0a hx1a
    refine ⟨partAct σ⁻¹ (baseEquipartitionAB a b ha0 hb0), ?_⟩
    simp only [sameBlock_partAct_iff, inv_inv, sameBlock_baseEquipartitionAB_iff]
    refine ⟨?_, ?_⟩
    · rw [hsu1, hsv1]; change 0 / a = 1 / a; rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
    · rw [hsv2]; rcases hu2 with rfl | rfl
      · rw [hsu1]; change 0 / a = a / a → False; rw [Nat.div_eq_of_lt (by omega), Nat.div_self (by omega)]; omega
      · rw [hsv1]; change 1 / a = a / a → False; rw [Nat.div_eq_of_lt (by omega), Nat.div_self (by omega)]; omega
  · by_cases hv2 : v₂ = u₁ ∨ v₂ = v₁
    · obtain ⟨hu2_1, hu2_2⟩ := not_or.1 hu2
      obtain ⟨σ, hsu1, hsv1, hsu2⟩ := perm_map_three h1ne (Ne.symm hu2_1) (Ne.symm hu2_2) hx01 hx0a hx1a
      refine ⟨partAct σ⁻¹ (baseEquipartitionAB a b ha0 hb0), ?_⟩
      simp only [sameBlock_partAct_iff, inv_inv, sameBlock_baseEquipartitionAB_iff]
      refine ⟨?_, ?_⟩
      · rw [hsu1, hsv1]; change 0 / a = 1 / a; rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
      · rw [hsu2]; rcases hv2 with rfl | rfl
        · rw [hsu1]; change a / a = 0 / a → False; rw [Nat.div_self (by omega), Nat.div_eq_of_lt (by omega)]; omega
        · rw [hsv1]; change a / a = 1 / a → False; rw [Nat.div_self (by omega), Nat.div_eq_of_lt (by omega)]; omega
    · obtain ⟨hu2_1, hu2_2⟩ := not_or.1 hu2
      obtain ⟨hv2_1, hv2_2⟩ := not_or.1 hv2
      obtain ⟨σ, hsu1, hsv1, hsu2, hsv2⟩ := perm_map_four h1ne (Ne.symm hu2_1) (Ne.symm hv2_1)
        (Ne.symm hu2_2) (Ne.symm hv2_2) h2ne hx01 hx0a hx02 hx1a hx12 hx2a.symm
      refine ⟨partAct σ⁻¹ (baseEquipartitionAB a b ha0 hb0), ?_⟩
      simp only [sameBlock_partAct_iff, inv_inv, sameBlock_baseEquipartitionAB_iff]
      refine ⟨?_, ?_⟩
      · rw [hsu1, hsv1]; change 0 / a = 1 / a; rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
      · rw [hsu2, hsv2]; change a / a = 2 / a → False; rw [Nat.div_self (by omega), Nat.div_eq_of_lt (by omega)]; omega

end CombSep

/-! ### 2. Evaluators, relabeling identities, and `W`/`M` equivariance -/

section EvalAndEquivar

private lemma perm_apply_inv {α : Type*} (p : Perm α) (x : α) : p (p⁻¹ x) = x := p.apply_symm_apply x

private lemma perm_inv_apply {α : Type*} (p : Perm α) (x : α) : p⁻¹ (p x) = x := p.symm_apply_apply x

private lemma slpVal_relabel_one {f : ℤ[X]} (ℓ : Labelling f) (P : SLP f.natDegree) :
    slpVal ℓ (P.relabel (1 : Perm (Fin f.natDegree))) = slpVal ℓ P := by
  unfold slpVal; rw [SLP.eval_relabel]; rfl

private lemma slpVal_relabel_relabel {f : ℤ[X]} (ℓ : Labelling f) (P : SLP f.natDegree)
    (π₁ π₂ : Perm (Fin f.natDegree)) :
    slpVal ℓ ((P.relabel π₁).relabel π₂) =
      slpVal ℓ (P.relabel ((π₂ * π₁ : Perm (Fin f.natDegree)) : Fin f.natDegree → Fin f.natDegree)) := by
  unfold slpVal; rw [SLP.eval_relabel, SLP.eval_relabel, SLP.eval_relabel]; congr 1

private def f1RelPairEval {m d : ℕ} (v : Fin m → ℂ) (rel0 : Fin m → Fin d → Fin d → Bool)
    (t₁ : ℕ) (u v' : Fin d) : ℂ :=
  ((f1AlignedRelPairs rel0 u v').map fun x => (t₁ : ℂ) - v x).prod

private def f1VertexPhiEval {m d : ℕ} (v : Fin m → ℂ) (rel0 : Fin m → Fin d → Fin d → Bool)
    (t₁ t₂ : ℕ) (u : Fin d) : ℂ :=
  (((List.finRange d).filter fun v' => decide (v' ≠ u)).map fun v' =>
    (t₂ : ℂ) - f1RelPairEval v rel0 t₁ u v').prod

private def f1QuotDiscEval {m d : ℕ} (v : Fin m → ℂ) (rel0 : Fin m → Fin d → Fin d → Bool)
    (t₁ t₂ : ℕ) : ℂ :=
  ((f1PairIndexList d).map fun uv =>
    f1VertexPhiEval v rel0 t₁ t₂ uv.2 - f1VertexPhiEval v rel0 t₁ t₂ uv.1).prod

private lemma slpVal_f1RelPairE_relabel {f : ℤ[X]} (ℓ : Labelling f)
    (cand : CartProdCand f.natDegree) (c₀ : ℤ) (coordAlign : Fin cand.l → Perm (Fin cand.m))
    {d : ℕ} (rel0 : Fin cand.m → Fin d → Fin d → Bool) (t₁ : ℕ) (c : Fin cand.l) (u v' : Fin d)
    (π : Perm (Fin f.natDegree)) :
    slpVal ℓ ((f1RelPairE cand c₀ coordAlign rel0 t₁ c u v').toSLP.relabel π) =
      f1RelPairEval (fun x => slpVal ℓ ((coordFiberSLP cand c₀ c ((coordAlign c).symm x)).relabel π))
        rel0 t₁ u v' := by
  unfold f1RelPairE f1RelPairEval slpVal
  rw [eval_relabel_eq, SExpr.eval_toSLP, SExpr.eval_prodE, List.map_map]
  congr 1; apply List.map_congr_left; intro x _
  simp only [Function.comp_apply, SExpr.eval, Int.cast_natCast, coordFiberSLP, eval_relabel_eq, SExpr.eval_toSLP]

private lemma slpVal_f1VertexPhiE_relabel {f : ℤ[X]} (ℓ : Labelling f)
    (cand : CartProdCand f.natDegree) (c₀ : ℤ) (coordAlign : Fin cand.l → Perm (Fin cand.m))
    {d : ℕ} (rel0 : Fin cand.m → Fin d → Fin d → Bool) (t₁ t₂ : ℕ) (c : Fin cand.l) (u : Fin d)
    (π : Perm (Fin f.natDegree)) :
    slpVal ℓ ((f1VertexPhiE cand c₀ coordAlign rel0 t₁ t₂ c u).toSLP.relabel π) =
      f1VertexPhiEval (fun x => slpVal ℓ ((coordFiberSLP cand c₀ c ((coordAlign c).symm x)).relabel π))
        rel0 t₁ t₂ u := by
  unfold f1VertexPhiE f1VertexPhiEval slpVal
  rw [eval_relabel_eq, SExpr.eval_toSLP, SExpr.eval_prodE, List.map_map]
  congr 1; apply List.map_congr_left; intro v' _
  have hpair := slpVal_f1RelPairE_relabel ℓ cand c₀ coordAlign rel0 t₁ c u v' π
  unfold slpVal at hpair; rw [eval_relabel_eq, SExpr.eval_toSLP] at hpair
  simp only [Function.comp_apply, SExpr.eval, Int.cast_natCast]
  rw [← hpair]

theorem slpVal_f1QuotSLP_relabel {f : ℤ[X]} (ℓ : Labelling f)
    (cand : CartProdCand f.natDegree) (c₀ : ℤ) (coordAlign : Fin cand.l → Perm (Fin cand.m))
    {d : ℕ} (rel0 : Fin cand.m → Fin d → Fin d → Bool) (t₁ t₂ : ℕ) (c : Fin cand.l)
    (π : Perm (Fin f.natDegree)) :
    slpVal ℓ ((f1QuotSLP cand c₀ coordAlign rel0 t₁ t₂ c).relabel π) =
      f1QuotDiscEval (fun x => slpVal ℓ ((coordFiberSLP cand c₀ c ((coordAlign c).symm x)).relabel π))
        rel0 t₁ t₂ := by
  unfold f1QuotSLP f1QuotDiscE f1QuotDiscEval slpVal
  rw [eval_relabel_eq, SExpr.eval_toSLP, SExpr.eval_prodE, List.map_map]
  congr 1; apply List.map_congr_left; intro uv _
  have h1 := slpVal_f1VertexPhiE_relabel ℓ cand c₀ coordAlign rel0 t₁ t₂ c uv.1 π
  have h2 := slpVal_f1VertexPhiE_relabel ℓ cand c₀ coordAlign rel0 t₁ t₂ c uv.2 π
  unfold slpVal at h1 h2; rw [eval_relabel_eq, SExpr.eval_toSLP] at h1 h2
  simp only [Function.comp_apply, SExpr.eval]
  rw [← h1, ← h2]

theorem slpVal_relabel_coordFiberSLP_aligned {f : ℤ[X]} (ℓ : Labelling f)
    (cand : CartProdCand f.natDegree) (c₀ : ℤ) (coordAlign : Fin cand.l → Perm (Fin cand.m))
    (w : Wr cand.m cand.l) (c : Fin cand.l) (x : Fin cand.m) :
    slpVal ℓ ((coordFiberSLP cand c₀ c ((coordAlign c).symm x)).relabel
      (cand.wrToPerm ⟨fun i => (coordAlign i)⁻¹ * w.left i * coordAlign (w.right⁻¹ i), w.right⟩)) =
      slpVal ℓ (coordFiberSLP cand c₀ (w.right c) ((coordAlign (w.right c)).symm (w.left (w.right c) x))) := by
  rw [slpVal_relabel_coordFiberSLP]
  congr 2
  dsimp only
  rw [perm_inv_apply w.right c]
  simp only [Perm.mul_apply, Equiv.apply_symm_apply]
  rfl

private lemma f1RelPairEval_perm {m d : ℕ} (v : Fin m → ℂ)
    (rel0 : Fin m → Fin d → Fin d → Bool) (t₁ : ℕ) (τ : Perm (Fin m)) (σ : Perm (Fin d))
    (hrel : ∀ x u' v', rel0 (τ x) u' v' = rel0 x (σ⁻¹ u') (σ⁻¹ v')) (u v' : Fin d) :
    f1RelPairEval (fun x => v (τ x)) rel0 t₁ u v' = f1RelPairEval v rel0 t₁ (σ u) (σ v') := by
  unfold f1RelPairEval f1AlignedRelPairs
  have hnd : ∀ a b, ((List.finRange m).filter fun x => rel0 x a b).Nodup := fun _ _ =>
    (List.nodup_finRange m).filter _
  rw [← List.prod_toFinset _ (hnd u v'), ← List.prod_toFinset _ (hnd (σ u) (σ v'))]
  refine Finset.prod_bij (fun x _ => τ x) ?_ (fun _ _ _ _ h => τ.injective h) ?_ fun _ _ => rfl
  · intro x hx
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and] at hx ⊢
    rw [hrel x (σ u) (σ v'), perm_inv_apply, perm_inv_apply]; exact hx
  · intro y hy
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and] at hy
    refine ⟨τ⁻¹ y, ?_, perm_apply_inv τ y⟩
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and]
    have h' := hrel (τ⁻¹ y) (σ u) (σ v')
    rw [perm_apply_inv, perm_inv_apply, perm_inv_apply] at h'
    exact h'.symm.trans hy

private lemma f1RelPairEval_symm {m d : ℕ} (v : Fin m → ℂ)
    (rel0 : Fin m → Fin d → Fin d → Bool) (hsymm : ∀ x u v', rel0 x u v' = rel0 x v' u)
    (t₁ : ℕ) (u v' : Fin d) :
    f1RelPairEval v rel0 t₁ u v' = f1RelPairEval v rel0 t₁ v' u := by
  unfold f1RelPairEval f1AlignedRelPairs
  congr 2; exact List.filter_congr fun x _ => congrArg (· == true) (hsymm x u v')

private lemma f1VertexPhiEval_perm {m d : ℕ} (v : Fin m → ℂ)
    (rel0 : Fin m → Fin d → Fin d → Bool) (t₁ t₂ : ℕ) (τ : Perm (Fin m)) (σ : Perm (Fin d))
    (hrel : ∀ x u' v', rel0 (τ x) u' v' = rel0 x (σ⁻¹ u') (σ⁻¹ v')) (u : Fin d) :
    f1VertexPhiEval (fun x => v (τ x)) rel0 t₁ t₂ u = f1VertexPhiEval v rel0 t₁ t₂ (σ u) := by
  unfold f1VertexPhiEval
  have hnd : ∀ a : Fin d, ((List.finRange d).filter fun v' => decide (v' ≠ a)).Nodup := fun _ =>
    (List.nodup_finRange d).filter _
  rw [← List.prod_toFinset _ (hnd u), ← List.prod_toFinset _ (hnd (σ u))]
  refine Finset.prod_bij (fun v' _ => σ v') ?_ (fun _ _ _ _ h => σ.injective h) ?_ fun v' _ => ?_
  · intro v' hv'
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hv' ⊢
    exact fun h => hv' (σ.injective h)
  · intro w hw
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hw
    refine ⟨σ⁻¹ w, ?_, perm_apply_inv σ w⟩
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact fun h => hw (by rw [← h, perm_apply_inv])
  · simp only [f1RelPairEval_perm v rel0 t₁ τ σ hrel]

private lemma f1QuotDiscEval_perm {m d : ℕ} (v : Fin m → ℂ)
    (rel0 : Fin m → Fin d → Fin d → Bool) (t₁ t₂ : ℕ) (τ : Perm (Fin m)) (σ : Perm (Fin d))
    (hrel : ∀ x u' v', rel0 (τ x) u' v' = rel0 x (σ⁻¹ u') (σ⁻¹ v')) :
    f1QuotDiscEval (fun x => v (τ x)) rel0 t₁ t₂ =
      (Equiv.Perm.sign σ : ℂ) * f1QuotDiscEval v rel0 t₁ t₂ := by
  have hprod_fm : ∀ (l : List (Fin d)) (g : Fin d → List ℂ),
      (l.flatMap g).prod = (l.map fun a => (g a).prod).prod := fun l g => by
    induction l with
    | nil => simp
    | cons a t ih => simp [List.flatMap_cons, List.prod_append, ih]
  have hprod_eq : ∀ y : Fin d → ℂ,
      ((f1PairIndexList d).map fun uv => y uv.2 - y uv.1).prod =
        Matrix.det (Matrix.vandermonde y) := fun y => by
    rw [Matrix.det_vandermonde, f1PairIndexList, List.map_flatMap]
    simp only [List.map_map, Function.comp_def]
    rw [hprod_fm]
    have h1 : ∀ (l : List (Fin d)) (g : Fin d → ℂ), l.Nodup → (l.map g).prod = ∏ a ∈ l.toFinset, g a := fun l g hl => by
      induction l with
      | nil => simp
      | cons a t ih =>
        obtain ⟨ha, ht⟩ := List.nodup_cons.1 hl
        rw [List.map_cons, List.prod_cons, List.toFinset_cons, Finset.prod_insert (by simpa using ha), ih ht]
    rw [h1 (List.finRange d) _ (List.nodup_finRange d)]
    have huniv : (List.finRange d).toFinset = Finset.univ := by ext i; simp
    rw [huniv]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [h1 _ _ ((List.nodup_finRange d).filter _)]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext j; simp only [Finset.mem_Ioi, List.mem_toFinset, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq, Fin.lt_def]
  let y : Fin d → ℂ := f1VertexPhiEval v rel0 t₁ t₂
  have hlhs : f1QuotDiscEval (fun x => v (τ x)) rel0 t₁ t₂ =
      ((f1PairIndexList d).map fun uv => (y ∘ σ) uv.2 - (y ∘ σ) uv.1).prod := by
    unfold f1QuotDiscEval
    congr 1; apply List.map_congr_left; intro uv _
    simp only [Function.comp_apply, y, f1VertexPhiEval_perm v rel0 t₁ t₂ τ σ hrel]
  rw [hlhs, hprod_eq (y ∘ σ)]
  change Matrix.det (Matrix.vandermonde (y ∘ σ)) = (Equiv.Perm.sign σ : ℂ) * f1QuotDiscEval v rel0 t₁ t₂
  have hsub : Matrix.vandermonde (y ∘ σ) = (Matrix.vandermonde y).submatrix σ id := rfl
  rw [hsub, Matrix.det_permute, ← hprod_eq y]
  change ((Equiv.Perm.sign σ : ℤ) : ℂ) * _ = _
  norm_cast

private lemma f1QuotDiscEval_ne_zero {m d : ℕ} (v : Fin m → ℂ)
    (rel0 : Fin m → Fin d → Fin d → Bool) (t₁ t₂ : ℕ)
    (hinj : Function.Injective (f1VertexPhiEval v rel0 t₁ t₂)) :
    f1QuotDiscEval v rel0 t₁ t₂ ≠ 0 := by
  unfold f1QuotDiscEval
  refine List.prod_ne_zero fun h0 => ?_
  obtain ⟨uv, huv, hdiff⟩ := List.mem_map.1 h0
  have hlt := mem_f1PairIndexList.1 huv
  exact (Fin.ne_of_lt hlt).symm (hinj (sub_eq_zero.1 hdiff))

theorem f1QuotDiscEval_wr_equivar {f : ℤ[X]} (ℓ : Labelling f)
    (cand : CartProdCand f.natDegree) (c₀ : ℤ) (coordAlign : Fin cand.l → Perm (Fin cand.m))
    {d : ℕ} (rel0 : Fin cand.m → Fin d → Fin d → Bool) (t₁ t₂ : ℕ)
    (w : Wr cand.m cand.l) (c : Fin cand.l) (τ : Perm (Fin cand.m)) :
    slpVal ℓ (((f1QuotSLP cand c₀ coordAlign rel0 t₁ t₂ c).relabel
        (cand.wrToPerm ⟨Function.update 1 c ((coordAlign c)⁻¹ * τ * coordAlign c), 1⟩)).relabel
        (cand.wrToPerm ⟨fun i => (coordAlign i)⁻¹ * w.left i * coordAlign (w.right⁻¹ i), w.right⟩)) =
      slpVal ℓ ((f1QuotSLP cand c₀ coordAlign rel0 t₁ t₂ (w.right c)).relabel
        (cand.wrToPerm ⟨Function.update 1 (w.right c)
          ((coordAlign (w.right c))⁻¹ * (w.left (w.right c) * τ) * coordAlign (w.right c)), 1⟩)) := by
  let w₁ : Wr cand.m cand.l := ⟨fun i => (coordAlign i)⁻¹ * w.left i * coordAlign (w.right⁻¹ i), w.right⟩
  let w₂ : Wr cand.m cand.l := ⟨Function.update 1 c ((coordAlign c)⁻¹ * τ * coordAlign c), 1⟩
  let w₃ : Wr cand.m cand.l := ⟨Function.update 1 (w.right c)
    ((coordAlign (w.right c))⁻¹ * (w.left (w.right c) * τ) * coordAlign (w.right c)), 1⟩
  rw [slpVal_relabel_relabel, slpVal_f1QuotSLP_relabel, slpVal_f1QuotSLP_relabel]
  congr 1; funext x
  rw [show cand.wrToPerm w₁ * cand.wrToPerm w₂ = cand.wrToPerm (w₁ * w₂) from (map_mul _ _ _).symm]
  rw [slpVal_relabel_coordFiberSLP, slpVal_relabel_coordFiberSLP]
  have hr12 : (w₁ * w₂).right = w.right := by simp [w₁, w₂]
  have hl12 : (w₁ * w₂).left (w.right c) ((coordAlign c).symm x) =
      (coordAlign (w.right c)).symm (w.left (w.right c) (τ x)) := by
    rw [Wr.mul_left_apply]; dsimp only [w₁, w₂]
    rw [perm_inv_apply w.right c]
    simp only [Function.update_self, Perm.mul_apply, Equiv.apply_symm_apply, perm_apply_inv]
    rfl
  have hr3 : w₃.right (w.right c) = w.right c := rfl
  have hl3 : w₃.left (w.right c) ((coordAlign (w.right c)).symm x) =
      (coordAlign (w.right c)).symm (w.left (w.right c) (τ x)) := by
    simp only [w₃, Function.update_self, Perm.mul_apply, Equiv.apply_symm_apply]
    rfl
  rw [hr12, hl12, hr3, hl3]

theorem slpVal_f1QuotSLP_relabel_perm {f : ℤ[X]} (ℓ : Labelling f)
    (cand : CartProdCand f.natDegree) (c₀ : ℤ) (coordAlign : Fin cand.l → Perm (Fin cand.m))
    {d : ℕ} (rel0 : Fin cand.m → Fin d → Fin d → Bool) (t₁ t₂ : ℕ) (c : Fin cand.l)
    (τ : Perm (Fin cand.m)) (σ : Perm (Fin d))
    (hrel : ∀ x u' v', rel0 (τ x) u' v' = rel0 x (σ⁻¹ u') (σ⁻¹ v')) :
    slpVal ℓ ((f1QuotSLP cand c₀ coordAlign rel0 t₁ t₂ c).relabel
        (cand.wrToPerm ⟨Function.update 1 c ((coordAlign c)⁻¹ * τ * coordAlign c), 1⟩)) =
      (Equiv.Perm.sign σ : ℂ) * slpVal ℓ (f1QuotSLP cand c₀ coordAlign rel0 t₁ t₂ c) := by
  have h1 : slpVal ℓ ((f1QuotSLP cand c₀ coordAlign rel0 t₁ t₂ c).relabel
      (cand.wrToPerm ⟨Function.update 1 c ((coordAlign c)⁻¹ * τ * coordAlign c), 1⟩)) =
      f1QuotDiscEval (fun x => slpVal ℓ (coordFiberSLP cand c₀ c ((coordAlign c).symm (τ x)))) rel0 t₁ t₂ := by
    rw [slpVal_f1QuotSLP_relabel]
    congr 1; funext x
    rw [slpVal_relabel_coordFiberSLP]
    simp only [Perm.one_apply, Function.update_self, Perm.mul_apply, Equiv.apply_symm_apply]
    rfl
  have h2 : slpVal ℓ (f1QuotSLP cand c₀ coordAlign rel0 t₁ t₂ c) =
      f1QuotDiscEval (fun x => slpVal ℓ (coordFiberSLP cand c₀ c ((coordAlign c).symm x))) rel0 t₁ t₂ := by
    have h := slpVal_f1QuotSLP_relabel ℓ cand c₀ coordAlign rel0 t₁ t₂ c 1
    rw [slpVal_relabel_one] at h
    have hfib : (fun x => slpVal ℓ ((coordFiberSLP cand c₀ c ((coordAlign c).symm x)).relabel
        (1 : Perm (Fin f.natDegree)))) =
        fun x => slpVal ℓ (coordFiberSLP cand c₀ c ((coordAlign c).symm x)) :=
      funext fun x => slpVal_relabel_one ℓ _
    rw [hfib] at h; exact h
  rw [h1, h2]
  exact f1QuotDiscEval_perm (fun x => slpVal ℓ (coordFiberSLP cand c₀ c ((coordAlign c).symm x)))
    rel0 t₁ t₂ τ σ hrel

theorem slpVal_f1QuotSLP_ne_zero_of_inj {f : ℤ[X]} (ℓ : Labelling f)
    (cand : CartProdCand f.natDegree) (c₀ : ℤ) (coordAlign : Fin cand.l → Perm (Fin cand.m))
    {d : ℕ} (rel0 : Fin cand.m → Fin d → Fin d → Bool) (t₁ t₂ : ℕ) (c : Fin cand.l)
    (hinj : Function.Injective fun u : Fin d =>
      slpVal ℓ (f1VertexPhiE cand c₀ coordAlign rel0 t₁ t₂ c u).toSLP) :
    slpVal ℓ (f1QuotSLP cand c₀ coordAlign rel0 t₁ t₂ c) ≠ 0 := by
  have h0 : slpVal ℓ (f1QuotSLP cand c₀ coordAlign rel0 t₁ t₂ c) =
      f1QuotDiscEval (fun x => slpVal ℓ (coordFiberSLP cand c₀ c ((coordAlign c).symm x))) rel0 t₁ t₂ := by
    have h := slpVal_f1QuotSLP_relabel ℓ cand c₀ coordAlign rel0 t₁ t₂ c 1
    rw [slpVal_relabel_one] at h
    have hfib : (fun x => slpVal ℓ ((coordFiberSLP cand c₀ c ((coordAlign c).symm x)).relabel
        (1 : Perm (Fin f.natDegree)))) =
        fun x => slpVal ℓ (coordFiberSLP cand c₀ c ((coordAlign c).symm x)) :=
      funext fun x => slpVal_relabel_one ℓ _
    rw [hfib] at h; exact h
  rw [h0]
  refine f1QuotDiscEval_ne_zero _ rel0 t₁ t₂ fun u₁ u₂ hu => hinj ?_
  have h1 := slpVal_f1VertexPhiE_relabel ℓ cand c₀ coordAlign rel0 t₁ t₂ c u₁ 1
  have h2 := slpVal_f1VertexPhiE_relabel ℓ cand c₀ coordAlign rel0 t₁ t₂ c u₂ 1
  simp_rw [slpVal_relabel_one] at h1 h2
  dsimp only; rw [h1, h2, hu]

end EvalAndEquivar

/-! ### 3. Soundness, completeness, and polynomial cost of `f1QuotFindParamsP` -/

section FindParams

private lemma f1RelSound_equivar_aligned {f : ℤ[X]} {ℓ : Labelling f}
    {cand : CartProdCand f.natDegree} {fc : F1CompData f.natDegree cand}
    (hrel : F1RelSound f ℓ cand fc) (coordAlign : Fin cand.l → Perm (Fin cand.m))
    (hrel_align : ∀ c x, fc.rel ⟨0, by have := cand.hl; omega⟩ (coordAlign c x) = fc.rel c x)
    (w : Wr cand.m cand.l) (hw : cand.wrToPerm w ∈ GalLab f ℓ) (c : Fin cand.l) :
    ∃ σ : Perm (Fin (fc.a_p * fc.b_p)), ∀ x u v,
      fc.rel ⟨0, by have := cand.hl; omega⟩
        (coordAlign (w.right c) (w.left (w.right c) ((coordAlign c).symm x))) (σ u) (σ v) =
      fc.rel ⟨0, by have := cand.hl; omega⟩ x u v := by
  obtain ⟨-, -, -, hequiv, -⟩ := hrel
  obtain ⟨σ, hσ⟩ := hequiv w hw c
  refine ⟨σ, fun x u v => ?_⟩
  rw [hrel_align (w.right c), hσ ((coordAlign c).symm x) u v, ← hrel_align c, Equiv.apply_symm_apply]

private lemma wrToPerm_relabel_relPair {f : ℤ[X]} (ℓ : Labelling f)
    (cand : CartProdCand f.natDegree) (c₀ : ℤ) (coordAlign : Fin cand.l → Perm (Fin cand.m))
    {d : ℕ} (rel0 : Fin cand.m → Fin d → Fin d → Bool) (t₁ : ℕ)
    (w : Wr cand.m cand.l) (σ : Perm (Fin d)) (c : Fin cand.l) (u v' : Fin d)
    (hσ : ∀ x a b, rel0 (coordAlign (w.right c) (w.left (w.right c) ((coordAlign c).symm x))) (σ a) (σ b) = rel0 x a b) :
    slpVal ℓ ((f1RelPairE cand c₀ coordAlign rel0 t₁ c u v').toSLP.relabel (cand.wrToPerm w)) =
      slpVal ℓ (f1RelPairE cand c₀ coordAlign rel0 t₁ (w.right c) (σ u) (σ v')).toSLP := by
  let τ : Perm (Fin cand.m) := coordAlign (w.right c) * w.left (w.right c) * (coordAlign c).symm
  have hrelτ : ∀ x u' v', rel0 (τ x) u' v' = rel0 x (σ⁻¹ u') (σ⁻¹ v') := fun x u' v' => by
    have h' := hσ x (σ⁻¹ u') (σ⁻¹ v')
    rw [perm_apply_inv σ u', perm_apply_inv σ v'] at h'
    exact h'
  have h1 := slpVal_f1RelPairE_relabel ℓ cand c₀ coordAlign rel0 t₁ c u v' (cand.wrToPerm w)
  have h2 := slpVal_f1RelPairE_relabel ℓ cand c₀ coordAlign rel0 t₁ (w.right c) (σ u) (σ v') 1
  simp_rw [slpVal_relabel_one] at h2
  have hfib : (fun x => slpVal ℓ ((coordFiberSLP cand c₀ c ((coordAlign c).symm x)).relabel (cand.wrToPerm w))) =
      (fun x => slpVal ℓ (coordFiberSLP cand c₀ (w.right c) ((coordAlign (w.right c)).symm (τ x)))) := funext fun x => by
    rw [slpVal_relabel_coordFiberSLP]; congr 2
    simp only [τ, Perm.mul_apply, Equiv.symm_apply_apply]
  rw [h1, hfib, f1RelPairEval_perm (fun x => slpVal ℓ (coordFiberSLP cand c₀ (w.right c)
    ((coordAlign (w.right c)).symm x))) rel0 t₁ τ σ hrelτ u v', h2]

private lemma wrToPerm_relabel_vertexPhi {f : ℤ[X]} (ℓ : Labelling f)
    (cand : CartProdCand f.natDegree) (c₀ : ℤ) (coordAlign : Fin cand.l → Perm (Fin cand.m))
    {d : ℕ} (rel0 : Fin cand.m → Fin d → Fin d → Bool) (t₁ t₂ : ℕ)
    (w : Wr cand.m cand.l) (σ : Perm (Fin d)) (c : Fin cand.l) (u : Fin d)
    (hσ : ∀ x a b, rel0 (coordAlign (w.right c) (w.left (w.right c) ((coordAlign c).symm x))) (σ a) (σ b) = rel0 x a b) :
    slpVal ℓ ((f1VertexPhiE cand c₀ coordAlign rel0 t₁ t₂ c u).toSLP.relabel (cand.wrToPerm w)) =
      slpVal ℓ (f1VertexPhiE cand c₀ coordAlign rel0 t₁ t₂ (w.right c) (σ u)).toSLP := by
  let τ : Perm (Fin cand.m) := coordAlign (w.right c) * w.left (w.right c) * (coordAlign c).symm
  have hrelτ : ∀ x u' v', rel0 (τ x) u' v' = rel0 x (σ⁻¹ u') (σ⁻¹ v') := fun x u' v' => by
    have h' := hσ x (σ⁻¹ u') (σ⁻¹ v')
    rw [perm_apply_inv σ u', perm_apply_inv σ v'] at h'
    exact h'
  have h1 := slpVal_f1VertexPhiE_relabel ℓ cand c₀ coordAlign rel0 t₁ t₂ c u (cand.wrToPerm w)
  have h2 := slpVal_f1VertexPhiE_relabel ℓ cand c₀ coordAlign rel0 t₁ t₂ (w.right c) (σ u) 1
  simp_rw [slpVal_relabel_one] at h2
  have hfib : (fun x => slpVal ℓ ((coordFiberSLP cand c₀ c ((coordAlign c).symm x)).relabel (cand.wrToPerm w))) =
      (fun x => slpVal ℓ (coordFiberSLP cand c₀ (w.right c) ((coordAlign (w.right c)).symm (τ x)))) := funext fun x => by
    rw [slpVal_relabel_coordFiberSLP]; congr 2
    simp only [τ, Perm.mul_apply, Equiv.symm_apply_apply]
  rw [h1, hfib, f1VertexPhiEval_perm (fun x => slpVal ℓ (coordFiberSLP cand c₀ (w.right c)
    ((coordAlign (w.right c)).symm x))) rel0 t₁ t₂ τ σ hrelτ u, h2]

private lemma f1_relPair_stable {f : ℤ[X]} (ℓ : Labelling f)
    {cand : CartProdCand f.natDegree} (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    {fc : F1CompData f.natDegree cand} (hrel : F1RelSound f ℓ cand fc)
    (coordAlign : Fin cand.l → Perm (Fin cand.m))
    (hrel_align : ∀ c x, fc.rel ⟨0, by have := cand.hl; omega⟩ (coordAlign c x) = fc.rel c x) :
    let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
    let rel0 := fc.rel c₀
    let d := fc.a_p * fc.b_p
    let pairs := (List.finRange cand.l).flatMap fun c => (f1PairIndexList d).map fun uv => (c, uv)
    ∀ t₁ : ℕ, ∀ π ∈ GalLab f ℓ,
      (Finset.univ.val.map fun idx : Fin pairs.length =>
        slpVal ℓ (((f1RelPairE cand fc.st.tower.c₀ coordAlign rel0 t₁ (pairs.get idx).1
          (pairs.get idx).2.1 (pairs.get idx).2.2).toSLP).relabel π)) =
      Finset.univ.val.map fun idx : Fin pairs.length =>
        slpVal ℓ (f1RelPairE cand fc.st.tower.c₀ coordAlign rel0 t₁ (pairs.get idx).1
          (pairs.get idx).2.1 (pairs.get idx).2.2).toSLP := by
  classical
  intro c₀ rel0 d pairs t₁ π hπ
  obtain ⟨w, rfl⟩ := hle hπ
  choose σw hσw using fun c => f1RelSound_equivar_aligned hrel coordAlign hrel_align w hπ c
  obtain ⟨_, heq_all, _⟩ := hrel
  have hsymm : ∀ x a b, rel0 x a b = rel0 x b a := fun x a b => by
    have hv := heq_all c₀ x
    simp only [isEquivPartitionAB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
      true_implies, Bool.or_eq_true, Bool.not_eq_true'] at hv
    have hab := hv.1.1.1.2 a b
    have hba := hv.1.1.1.2 b a
    dsimp only [rel0]
    cases h1 : fc.rel c₀ x a b <;> cases h2 : fc.rel c₀ x b a
    · rfl
    · exact absurd (hba.resolve_left (by simp [h2])) (by simp [h1])
    · exact absurd (hab.resolve_left (by simp [h1])) (by simp [h2])
    · rfl
  have hpairs_nd : pairs.Nodup := List.nodup_flatMap.2 ⟨fun _ _ => (nodup_f1PairIndexList d).map
    fun _ _ h => congrArg Prod.snd h, (List.nodup_finRange cand.l).imp fun {a b} hne _ h1 h2 => hne <| by
      simp only [List.mem_map] at h1 h2; obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, he⟩ := h2
      exact (congrArg Prod.fst he).symm⟩
  let mkOrd : Fin d → Fin d → Fin d × Fin d := fun a b => if a.1 < b.1 then (a, b) else (b, a)
  have hmk_mem : ∀ {a b : Fin d}, a ≠ b → mkOrd a b ∈ f1PairIndexList d := fun {a b} hne => by
    refine mem_f1PairIndexList.2 ?_
    dsimp only [mkOrd]; split_ifs with hlt
    · exact hlt
    · exact Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun heq => hne (Fin.ext heq.symm))
  let φFun : Fin pairs.length → Fin pairs.length := fun idx =>
    let q := pairs.get idx
    let uv' := mkOrd (σw q.1 q.2.1) (σw q.1 q.2.2)
    have hlt : q.2.1 < q.2.2 := mem_f1PairIndexList.1 (by
      have hm := List.get_mem pairs idx
      simp only [pairs, List.mem_flatMap, List.mem_map] at hm
      obtain ⟨_, _, _, huv, he⟩ := hm; exact (congrArg Prod.snd he) ▸ huv)
    have hmem : (w.right q.1, uv') ∈ pairs := List.mem_flatMap.2
      ⟨w.right q.1, List.mem_finRange _, List.mem_map.2
        ⟨uv', hmk_mem ((σw q.1).injective.ne (Fin.ne_of_lt hlt)), rfl⟩⟩
    ⟨pairs.idxOf (w.right q.1, uv'), List.idxOf_lt_length_of_mem hmem⟩
  have hφ_inj : Function.Injective φFun := fun i j hij => by
    have heq_get := congrArg pairs.get hij
    simp only [φFun, List.get_eq_getElem, List.getElem_idxOf] at heq_get
    have hc_eq : pairs[(i : ℕ)].1 = pairs[(j : ℕ)].1 := w.right.injective (congrArg Prod.fst heq_get)
    have hi_lt : pairs[(i : ℕ)].2.1 < pairs[(i : ℕ)].2.2 := mem_f1PairIndexList.1 (by
      have hm := List.get_mem pairs i; simp only [pairs, List.mem_flatMap, List.mem_map] at hm
      obtain ⟨_, _, _, huv, he⟩ := hm; exact (congrArg Prod.snd he) ▸ huv)
    have hj_lt : pairs[(j : ℕ)].2.1 < pairs[(j : ℕ)].2.2 := mem_f1PairIndexList.1 (by
      have hm := List.get_mem pairs j; simp only [pairs, List.mem_flatMap, List.mem_map] at hm
      obtain ⟨_, _, _, huv, he⟩ := hm; exact (congrArg Prod.snd he) ▸ huv)
    have huv_eq := congrArg Prod.snd heq_get
    dsimp only at huv_eq
    rw [hc_eq] at huv_eq
    have hset : ({pairs[(i : ℕ)].2.1, pairs[(i : ℕ)].2.2} : Finset (Fin d)) =
        {pairs[(j : ℕ)].2.1, pairs[(j : ℕ)].2.2} := by
      have hmk : ∀ a b : Fin d, ({(mkOrd a b).1, (mkOrd a b).2} : Finset (Fin d)) = {a, b} := fun a b => by
        dsimp only [mkOrd]; split_ifs <;> [rfl; exact Finset.pair_comm _ _]
      have h1 := congrArg (fun p : Fin d × Fin d => ({p.1, p.2} : Finset (Fin d))) huv_eq
      rw [hmk, hmk] at h1
      have hmap := congrArg (Finset.image (σw pairs[(j : ℕ)].1).symm) h1
      simpa only [Finset.image_insert, Finset.image_singleton, Equiv.symm_apply_apply] using hmap
    have hp2 : pairs[(i : ℕ)].2 = pairs[(j : ℕ)].2 := by
      have hm1 : pairs[(i : ℕ)].2.1 ∈ ({pairs[(j : ℕ)].2.1, pairs[(j : ℕ)].2.2} : Finset (Fin d)) :=
        hset ▸ Finset.mem_insert_self _ _
      have hm2 : pairs[(i : ℕ)].2.2 ∈ ({pairs[(j : ℕ)].2.1, pairs[(j : ℕ)].2.2} : Finset (Fin d)) :=
        hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
      · exact absurd (h11.trans h21.symm) (Fin.ne_of_lt hi_lt)
      · exact Prod.ext h11 h22
      · rw [h12, h21] at hi_lt; exact absurd (lt_trans hj_lt hi_lt) (lt_irrefl _)
      · exact absurd (h12.trans h22.symm) (Fin.ne_of_lt hi_lt)
    exact hpairs_nd.get_inj_iff.1 (by simp only [List.get_eq_getElem]; exact Prod.ext hc_eq hp2)
  let φ : Perm (Fin pairs.length) := Equiv.ofBijective φFun
    ((Fintype.bijective_iff_injective_and_card φFun).2 ⟨hφ_inj, rfl⟩)
  have hval_φ : ∀ idx : Fin pairs.length,
      slpVal ℓ (((f1RelPairE cand fc.st.tower.c₀ coordAlign rel0 t₁ (pairs.get idx).1
        (pairs.get idx).2.1 (pairs.get idx).2.2).toSLP).relabel (cand.wrToPerm w)) =
      slpVal ℓ (f1RelPairE cand fc.st.tower.c₀ coordAlign rel0 t₁ (pairs.get (φ idx)).1
        (pairs.get (φ idx)).2.1 (pairs.get (φ idx)).2.2).toSLP := fun idx => by
    rw [wrToPerm_relabel_relPair ℓ cand fc.st.tower.c₀ coordAlign rel0 t₁ w (σw _) _ _ _ (hσw _)]
    have hget : pairs.get (φ idx) = (w.right (pairs.get idx).1,
        mkOrd (σw (pairs.get idx).1 (pairs.get idx).2.1) (σw (pairs.get idx).1 (pairs.get idx).2.2)) := by
      simp only [φ, Equiv.ofBijective_apply, φFun, List.get_eq_getElem, List.getElem_idxOf]
    rw [hget]
    dsimp only [mkOrd]
    split_ifs
    · rfl
    · have h1 := slpVal_f1RelPairE_relabel ℓ cand fc.st.tower.c₀ coordAlign rel0 t₁
        (w.right (pairs.get idx).1) (σw (pairs.get idx).1 (pairs.get idx).2.1)
        (σw (pairs.get idx).1 (pairs.get idx).2.2) 1
      have h2 := slpVal_f1RelPairE_relabel ℓ cand fc.st.tower.c₀ coordAlign rel0 t₁
        (w.right (pairs.get idx).1) (σw (pairs.get idx).1 (pairs.get idx).2.2)
        (σw (pairs.get idx).1 (pairs.get idx).2.1) 1
      simp only [slpVal_relabel_one] at h1 h2
      rw [h1, h2]; exact f1RelPairEval_symm _ rel0 hsymm t₁ _ _
  have hfun : (fun idx : Fin pairs.length =>
      slpVal ℓ (((f1RelPairE cand fc.st.tower.c₀ coordAlign rel0 t₁ (pairs.get idx).1
        (pairs.get idx).2.1 (pairs.get idx).2.2).toSLP).relabel (cand.wrToPerm w))) =
      (fun idx : Fin pairs.length =>
        slpVal ℓ (f1RelPairE cand fc.st.tower.c₀ coordAlign rel0 t₁ (pairs.get idx).1
          (pairs.get idx).2.1 (pairs.get idx).2.2).toSLP) ∘ φ := funext hval_φ
  rw [hfun, ← Multiset.map_map]
  exact congrArg (Multiset.map _) (congrArg Finset.val (Finset.map_univ_equiv φ))

private lemma f1_vertexPhi_stable {f : ℤ[X]} (ℓ : Labelling f)
    {cand : CartProdCand f.natDegree} (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    {fc : F1CompData f.natDegree cand} (hrel : F1RelSound f ℓ cand fc)
    (coordAlign : Fin cand.l → Perm (Fin cand.m))
    (hrel_align : ∀ c x, fc.rel ⟨0, by have := cand.hl; omega⟩ (coordAlign c x) = fc.rel c x) :
    let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
    let rel0 := fc.rel c₀
    let d := fc.a_p * fc.b_p
    let verts := (List.finRange cand.l).flatMap fun c => (List.finRange d).map fun u => (c, u)
    ∀ t₁ t₂ : ℕ, ∀ π ∈ GalLab f ℓ,
      (Finset.univ.val.map fun idx : Fin verts.length =>
        slpVal ℓ (((f1VertexPhiE cand fc.st.tower.c₀ coordAlign rel0 t₁ t₂ (verts.get idx).1
          (verts.get idx).2).toSLP).relabel π)) =
      Finset.univ.val.map fun idx : Fin verts.length =>
        slpVal ℓ (f1VertexPhiE cand fc.st.tower.c₀ coordAlign rel0 t₁ t₂ (verts.get idx).1
          (verts.get idx).2).toSLP := by
  classical
  intro c₀ rel0 d verts t₁ t₂ π hπ
  obtain ⟨w, rfl⟩ := hle hπ
  choose σw hσw using fun c => f1RelSound_equivar_aligned hrel coordAlign hrel_align w hπ c
  have hverts_nd : verts.Nodup := List.nodup_flatMap.2 ⟨fun _ _ => (List.nodup_finRange d).map
    fun _ _ h => congrArg Prod.snd h, (List.nodup_finRange cand.l).imp fun {a b} hne _ h1 h2 => hne <| by
      simp only [List.mem_map] at h1 h2; obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, he⟩ := h2
      exact (congrArg Prod.fst he).symm⟩
  let φFun : Fin verts.length → Fin verts.length := fun idx =>
    let cu := verts.get idx
    let cu' : Fin cand.l × Fin d := (w.right cu.1, σw cu.1 cu.2)
    have hmem : cu' ∈ verts := List.mem_flatMap.2
      ⟨cu'.1, List.mem_finRange _, List.mem_map.2 ⟨cu'.2, List.mem_finRange _, rfl⟩⟩
    ⟨verts.idxOf cu', List.idxOf_lt_length_of_mem hmem⟩
  have hφ_inj : Function.Injective φFun := fun i j hij => by
    have heq_get := congrArg verts.get hij
    simp only [φFun, List.get_eq_getElem, List.getElem_idxOf] at heq_get
    have h1 : verts[(i : ℕ)].1 = verts[(j : ℕ)].1 := w.right.injective (congrArg Prod.fst heq_get)
    have h2 : verts[(i : ℕ)].2 = verts[(j : ℕ)].2 := by
      have := congrArg Prod.snd heq_get; dsimp only at this; rw [h1] at this; exact (σw _).injective this
    exact hverts_nd.get_inj_iff.1 (by simp only [List.get_eq_getElem]; exact Prod.ext h1 h2)
  let φ : Perm (Fin verts.length) := Equiv.ofBijective φFun
    ((Fintype.bijective_iff_injective_and_card φFun).2 ⟨hφ_inj, rfl⟩)
  have hval_φ : ∀ idx : Fin verts.length,
      slpVal ℓ (((f1VertexPhiE cand fc.st.tower.c₀ coordAlign rel0 t₁ t₂ (verts.get idx).1
        (verts.get idx).2).toSLP).relabel (cand.wrToPerm w)) =
      slpVal ℓ (f1VertexPhiE cand fc.st.tower.c₀ coordAlign rel0 t₁ t₂ (verts.get (φ idx)).1
        (verts.get (φ idx)).2).toSLP := fun idx => by
    rw [wrToPerm_relabel_vertexPhi ℓ cand fc.st.tower.c₀ coordAlign rel0 t₁ t₂ w (σw _) _ _ (hσw _)]
    have hget : verts.get (φ idx) = (w.right (verts.get idx).1, σw (verts.get idx).1 (verts.get idx).2) := by
      simp only [φ, Equiv.ofBijective_apply, φFun, List.get_eq_getElem, List.getElem_idxOf]
    rw [hget]
  have hfun : (fun idx : Fin verts.length =>
      slpVal ℓ (((f1VertexPhiE cand fc.st.tower.c₀ coordAlign rel0 t₁ t₂ (verts.get idx).1
        (verts.get idx).2).toSLP).relabel (cand.wrToPerm w))) =
      (fun idx : Fin verts.length =>
        slpVal ℓ (f1VertexPhiE cand fc.st.tower.c₀ coordAlign rel0 t₁ t₂ (verts.get idx).1
          (verts.get idx).2).toSLP) ∘ φ := funext hval_φ
  rw [hfun, ← Multiset.map_map]
  exact congrArg (Multiset.map _) (congrArg Finset.val (Finset.map_univ_equiv φ))

theorem f1QuotFindParamsP_sound {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {cand : CartProdCand f.natDegree} (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    {fc : F1CompData f.natDegree cand} (hrel : F1RelSound f ℓ cand fc)
    (coordAlign : Fin cand.l → Perm (Fin cand.m))
    (hrel_align : ∀ c x, fc.rel ⟨0, by have := cand.hl; omega⟩ (coordAlign c x) = fc.rel c x)
    {t₁ t₂ : ℕ}
    (hrun : (f1QuotFindParamsP f a cand fc.st.tower.c₀ coordAlign
      (fc.rel ⟨0, by have := cand.hl; omega⟩)).run O = some (t₁, t₂)) :
    ∀ c : Fin cand.l, Function.Injective fun u : Fin (fc.a_p * fc.b_p) =>
      slpVal ℓ (f1VertexPhiE cand fc.st.tower.c₀ coordAlign
        (fc.rel ⟨0, by have := cand.hl; omega⟩) t₁ t₂ c u).toSLP := by
  classical
  let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
  let d := fc.a_p * fc.b_p
  let rel0 := fc.rel c₀
  let pairs := (List.finRange cand.l).flatMap fun c => (f1PairIndexList d).map fun uv => (c, uv)
  let verts := (List.finRange cand.l).flatMap fun c => (List.finRange d).map fun u => (c, u)
  have hverts_nd : verts.Nodup := List.nodup_flatMap.2 ⟨fun _ _ => (List.nodup_finRange d).map
    fun _ _ h => congrArg Prod.snd h, (List.nodup_finRange cand.l).imp fun {a b} hne _ h1 h2 => hne <| by
      simp only [List.mem_map] at h1 h2; obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, he⟩ := h2
      exact (congrArg Prod.fst he).symm⟩
  unfold f1QuotFindParamsP at hrun
  by_cases hNs : (pairs.length == 0) = true
  · dsimp only [pairs, d] at hNs; simp only [hNs, ↓reduceIte, Prog.run_pure'] at hrun; cases hrun
  · dsimp only [pairs, d] at hNs; simp only [hNs, Bool.false_eq_true, ↓reduceIte, Prog.run_bind] at hrun
    cases hres1 : (firstSomeLabResP f a pairs.length (pairs.length * (f.natDegree + 1) + 1)
        ((List.range (pairs.length ^ 2 * cand.m + 1)).map (· + 1))
        (fun t idx => let q := pairs.get idx
          (f1RelPairE cand fc.st.tower.c₀ coordAlign rel0 t q.1 q.2.1 q.2.2).toSLP)).run O with
    | none =>
      have hres1' := hres1; dsimp only [pairs, rel0, c₀, d] at hres1'
      rw [hres1'] at hrun; cases hrun
    | some triple1 =>
      rcases triple1 with ⟨t₁', R₁, b₁⟩
      have hres1' := hres1; dsimp only [pairs, rel0, c₀, d] at hres1'
      rw [hres1'] at hrun; dsimp only at hrun
      by_cases hNv : (verts.length == 0) = true
      · dsimp only [verts, d] at hNv; simp only [hNv, ↓reduceIte, Prog.run_pure'] at hrun; cases hrun
      · dsimp only [verts, d] at hNv; simp only [hNv, Bool.false_eq_true, ↓reduceIte, Prog.run_bind] at hrun
        cases hres2 : (firstSomeLabResP f a verts.length (verts.length * (f.natDegree + 1) + 1)
            ((List.range (verts.length ^ 2 * d + 1)).map (· + 1))
            (fun t idx => let cu := verts.get idx
              (f1VertexPhiE cand fc.st.tower.c₀ coordAlign rel0 t₁' t cu.1 cu.2).toSLP)).run O with
        | none =>
          have hres2' := hres2; dsimp only [verts, rel0, c₀, d] at hres2'
          rw [hres2'] at hrun; cases hrun
        | some triple2 =>
          rcases triple2 with ⟨t₂', R₂, b₂⟩
          have hres2' := hres2; dsimp only [verts, rel0, c₀, d] at hres2'
          rw [hres2', Prog.run_pure', Option.some.injEq, Prod.ext_iff] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          have hinj2 := (firstSomeLabResP_sound hO hg
            (fun t _ => f1_vertexPhi_stable ℓ hle hrel coordAlign hrel_align t₁' t) hres2).2.1
          intro c u₁ u₂ hu
          have hm1 : (c, u₁) ∈ verts := List.mem_flatMap.2
            ⟨c, List.mem_finRange _, List.mem_map.2 ⟨u₁, List.mem_finRange _, rfl⟩⟩
          have hm2 : (c, u₂) ∈ verts := List.mem_flatMap.2
            ⟨c, List.mem_finRange _, List.mem_map.2 ⟨u₂, List.mem_finRange _, rfl⟩⟩
          let idx₁ : Fin verts.length := ⟨verts.idxOf (c, u₁), List.idxOf_lt_length_of_mem hm1⟩
          let idx₂ : Fin verts.length := ⟨verts.idxOf (c, u₂), List.idxOf_lt_length_of_mem hm2⟩
          have he1 : verts.get idx₁ = (c, u₁) := List.getElem_idxOf _
          have he2 : verts.get idx₂ = (c, u₂) := List.getElem_idxOf _
          have hidx : idx₁ = idx₂ := hinj2 (by
            change slpVal ℓ (f1VertexPhiE cand fc.st.tower.c₀ coordAlign rel0 t₁' t₂' (verts.get idx₁).1
              (verts.get idx₁).2).toSLP =
              slpVal ℓ (f1VertexPhiE cand fc.st.tower.c₀ coordAlign rel0 t₁' t₂' (verts.get idx₂).1
                (verts.get idx₂).2).toSLP
            rw [he1, he2]; exact hu)
          have hget := congrArg verts.get hidx
          rw [he1, he2] at hget
          exact (Prod.ext_iff.1 hget).2

theorem f1QuotFindParamsP_complete {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {cand : CartProdCand f.natDegree} (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    {fc : F1CompData f.natDegree cand} (hrel : F1RelSound f ℓ cand fc)
    (htheta : Function.Injective fun p : Fin cand.l × Fin cand.m =>
      slpVal ℓ (coordFiberSLP cand fc.st.tower.c₀ p.1 p.2))
    (coordAlign : Fin cand.l → Perm (Fin cand.m))
    (hrel_align : ∀ c x, fc.rel ⟨0, by have := cand.hl; omega⟩ (coordAlign c x) = fc.rel c x) :
    ∃ t₁ t₂ : ℕ, (f1QuotFindParamsP f a cand fc.st.tower.c₀ coordAlign
      (fc.rel ⟨0, by have := cand.hl; omega⟩)).run O = some (t₁, t₂) := by
  classical
  let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
  let d := fc.a_p * fc.b_p
  let rel0 := fc.rel c₀
  have hrel' := hrel
  obtain ⟨hcard, heq_all, hnd_all, -, -⟩ := hrel'
  have hd6 : 6 ≤ d := by have := fc.ha; have := fc.hb; dsimp [d]; nlinarith
  let pairs := (List.finRange cand.l).flatMap fun c => (f1PairIndexList d).map fun uv => (c, uv)
  let verts := (List.finRange cand.l).flatMap fun c => (List.finRange d).map fun u => (c, u)
  have hNs0 : pairs.length ≠ 0 := by
    have hmem : (c₀, (⟨0, by omega⟩, ⟨1, by omega⟩)) ∈ pairs := List.mem_flatMap.2
      ⟨c₀, List.mem_finRange _, List.mem_map.2
        ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), mem_f1PairIndexList.2 (show (0 : ℕ) < 1 by omega), rfl⟩⟩
    exact (List.length_pos_iff.2 (List.ne_nil_of_mem hmem)).ne'
  have hNv0 : verts.length ≠ 0 := by
    have hmem : (c₀, ⟨0, by omega⟩) ∈ verts := List.mem_flatMap.2
      ⟨c₀, List.mem_finRange _, List.mem_map.2 ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩⟩
    exact (List.length_pos_iff.2 (List.ne_nil_of_mem hmem)).ne'
  have hpairs_nd : pairs.Nodup := List.nodup_flatMap.2 ⟨fun _ _ => (nodup_f1PairIndexList d).map
    fun _ _ h => congrArg Prod.snd h, (List.nodup_finRange cand.l).imp fun {a b} hne _ h1 h2 => hne <| by
      simp only [List.mem_map] at h1 h2; obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, he⟩ := h2
      exact (congrArg Prod.fst he).symm⟩
  have hverts_nd : verts.Nodup := List.nodup_flatMap.2 ⟨fun _ _ => (List.nodup_finRange d).map
    fun _ _ h => congrArg Prod.snd h, (List.nodup_finRange cand.l).imp fun {a b} hne _ h1 h2 => hne <| by
      simp only [List.mem_map] at h1 h2; obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, he⟩ := h2
      exact (congrArg Prod.fst he).symm⟩
  let e₀ := f1RelToEquiv fc.ha fc.hb hcard rel0 (heq_all c₀) (hnd_all c₀)
  let v : Fin cand.l → Fin cand.m → ℂ := fun c x =>
    slpVal ℓ (coordFiberSLP cand fc.st.tower.c₀ c ((coordAlign c).symm x))
  have hv_inj : ∀ c₁ x₁ c₂ x₂, v c₁ x₁ = v c₂ x₂ → c₁ = c₂ ∧ x₁ = x₂ := fun c₁ x₁ c₂ x₂ h => by
    obtain ⟨hc, hx⟩ := Prod.ext_iff.1 (@htheta (c₁, (coordAlign c₁).symm x₁) (c₂, (coordAlign c₂).symm x₂) h)
    dsimp only at hc hx
    subst hc
    exact ⟨rfl, (coordAlign c₁).symm.injective hx⟩
  let S : Fin pairs.length → Finset ℂ := fun idx =>
    ((f1AlignedRelPairs rel0 (pairs.get idx).2.1 (pairs.get idx).2.2).map fun x =>
      v (pairs.get idx).1 x).toFinset
  have hS_inj : Function.Injective S := fun idx₁ idx₂ hS => by
    have hlt1 : (pairs.get idx₁).2.1 < (pairs.get idx₁).2.2 := mem_f1PairIndexList.1 (by
      have hm := List.get_mem pairs idx₁; simp only [pairs, List.mem_flatMap, List.mem_map] at hm
      obtain ⟨_, _, _, huv, he⟩ := hm; exact (congrArg Prod.snd he) ▸ huv)
    have hlt2 : (pairs.get idx₂).2.1 < (pairs.get idx₂).2.2 := mem_f1PairIndexList.1 (by
      have hm := List.get_mem pairs idx₂; simp only [pairs, List.mem_flatMap, List.mem_map] at hm
      obtain ⟨_, _, _, huv, he⟩ := hm; exact (congrArg Prod.snd he) ▸ huv)
    obtain ⟨P₀, hB0⟩ := equipartition_pair_nonempty fc.ha fc.hb (Fin.ne_of_lt hlt1)
    let x₀ := e₀.symm P₀
    have hx0 : rel0 x₀ (pairs.get idx₁).2.1 (pairs.get idx₁).2.2 = true :=
      (f1RelToEquiv_rel_iff fc.ha fc.hb hcard rel0 (heq_all c₀) (hnd_all c₀) x₀ _ _).1
        (by change ∃ B ∈ (e₀ x₀).1, _; dsimp only [x₀]; rw [e₀.apply_symm_apply]; exact hB0)
    have hvx0 : v (pairs.get idx₁).1 x₀ ∈ S idx₂ := hS ▸ List.mem_toFinset.2 (List.mem_map.2
      ⟨x₀, List.mem_filter.2 ⟨List.mem_finRange _, hx0⟩, rfl⟩)
    obtain ⟨y₀, hy0, hxy0⟩ := List.mem_map.1 (List.mem_toFinset.1 hvx0)
    have hc_eq : (pairs.get idx₁).1 = (pairs.get idx₂).1 := (hv_inj _ _ _ _ hxy0.symm).1
    have huv_eq : (pairs.get idx₁).2 = (pairs.get idx₂).2 := by
      by_contra hne
      obtain ⟨P₁, hB1, hB2⟩ := equipartition_pair_diff fc.ha fc.hb hlt1 hlt2 hne
      let x₁ := e₀.symm P₁
      have hx1 : rel0 x₁ (pairs.get idx₁).2.1 (pairs.get idx₁).2.2 = true :=
        (f1RelToEquiv_rel_iff fc.ha fc.hb hcard rel0 (heq_all c₀) (hnd_all c₀) x₁ _ _).1
          (by change ∃ B ∈ (e₀ x₁).1, _; dsimp only [x₁]; rw [e₀.apply_symm_apply]; exact hB1)
      have hx2 : rel0 x₁ (pairs.get idx₂).2.1 (pairs.get idx₂).2.2 = true → False := fun h => hB2 <| by
        have h' := (f1RelToEquiv_rel_iff fc.ha fc.hb hcard rel0 (heq_all c₀) (hnd_all c₀) x₁ _ _).2 h
        change ∃ B ∈ (e₀ x₁).1, _ at h'; dsimp only [x₁] at h'; rwa [e₀.apply_symm_apply] at h'
      have hvx1 : v (pairs.get idx₁).1 x₁ ∈ S idx₂ := hS ▸ List.mem_toFinset.2 (List.mem_map.2
        ⟨x₁, List.mem_filter.2 ⟨List.mem_finRange _, hx1⟩, rfl⟩)
      obtain ⟨y₁, hy1, hxy1⟩ := List.mem_map.1 (List.mem_toFinset.1 hvx1)
      simp only [f1AlignedRelPairs, List.mem_filter, List.mem_finRange, true_and] at hy1
      have heqx := (hv_inj _ _ _ _ hxy1.symm).2
      exact hx2 (heqx ▸ hy1)
    exact hpairs_nd.get_inj_iff.1 (Prod.ext hc_eq huv_eq)
  have hSD : ∀ idx : Fin pairs.length, (S idx).card ≤ cand.m := fun idx =>
    (List.toFinset_card_le _).trans <| (List.length_map _).le.trans <|
      (List.length_filter_le _ _).trans (by simp)
  obtain ⟨t₁z, ht1_mem, ht1_inj⟩ := prod_sep_exists S hS_inj cand.m hSD
  obtain ⟨k₁, hk₁, rfl⟩ := List.mem_map.1 ht1_mem
  have hS_prod : ∀ t idx,
      slpVal ℓ (f1RelPairE cand fc.st.tower.c₀ coordAlign rel0 t (pairs.get idx).1
        (pairs.get idx).2.1 (pairs.get idx).2.2).toSLP =
      ∏ z ∈ S idx, ((t : ℂ) - z) := fun t idx => by
    have h1 := slpVal_f1RelPairE_relabel ℓ cand fc.st.tower.c₀ coordAlign rel0 t
      (pairs.get idx).1 (pairs.get idx).2.1 (pairs.get idx).2.2 1
    simp_rw [slpVal_relabel_one] at h1
    rw [h1, f1RelPairEval]
    have hndL : ((f1AlignedRelPairs rel0 (pairs.get idx).2.1 (pairs.get idx).2.2).map
        fun x => v (pairs.get idx).1 x).Nodup :=
      ((List.nodup_finRange cand.m).filter _).map fun _ _ h => (hv_inj _ _ _ _ h).2
    have hm : ((f1AlignedRelPairs rel0 (pairs.get idx).2.1 (pairs.get idx).2.2).map fun x =>
          (t : ℂ) - slpVal ℓ (coordFiberSLP cand fc.st.tower.c₀ (pairs.get idx).1
            ((coordAlign (pairs.get idx).1).symm x))) =
        ((f1AlignedRelPairs rel0 (pairs.get idx).2.1 (pairs.get idx).2.2).map fun x =>
          v (pairs.get idx).1 x).map fun z => (t : ℂ) - z := List.map_map.symm
    rw [hm, ← List.prod_toFinset _ hndL]
  have ht1_inj' : Function.Injective fun idx : Fin pairs.length =>
      slpVal ℓ (f1RelPairE cand fc.st.tower.c₀ coordAlign rel0 (k₁ + 1) (pairs.get idx).1
        (pairs.get idx).2.1 (pairs.get idx).2.2).toSLP := fun i j hij => by
    have hij' := hij
    dsimp only at hij'
    rw [hS_prod (k₁ + 1) i, hS_prod (k₁ + 1) j] at hij'
    exact ht1_inj (by simpa only [Int.cast_natCast] using hij')
  obtain ⟨t₁', R₁, b₁, hres1⟩ := firstSomeLabResP_complete (N := pairs.length)
    (stepBudget := pairs.length * (f.natDegree + 1) + 1)
    (cands := (List.range (pairs.length ^ 2 * cand.m + 1)).map (· + 1))
    (E := fun t idx => let q := pairs.get idx; (f1RelPairE cand fc.st.tower.c₀ coordAlign rel0 t q.1 q.2.1 q.2.2).toSLP)
    hO hg (List.mem_map.2 ⟨k₁, by simpa only [Fintype.card_fin] using hk₁, rfl⟩)
    (f1_relPair_stable ℓ hle hrel coordAlign hrel_align (k₁ + 1)) ht1_inj'
  have hinj1 := (firstSomeLabResP_sound hO hg
    (fun t _ => f1_relPair_stable ℓ hle hrel coordAlign hrel_align t) hres1).2.1
  have hsymm : ∀ x a b, rel0 x a b = rel0 x b a := fun x a b => by
    have hv := heq_all c₀ x
    simp only [isEquivPartitionAB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
      true_implies, Bool.or_eq_true, Bool.not_eq_true'] at hv
    have hab := hv.1.1.1.2 a b
    have hba := hv.1.1.1.2 b a
    dsimp only [rel0]
    cases h1 : fc.rel c₀ x a b <;> cases h2 : fc.rel c₀ x b a
    · rfl
    · exact absurd (hba.resolve_left (by simp [h2])) (by simp [h1])
    · exact absurd (hab.resolve_left (by simp [h1])) (by simp [h2])
    · rfl
  have hinj_pair_any : ∀ {c₁ c₂ : Fin cand.l} {u₁ v₁ u₂ v₂ : Fin d}, u₁ ≠ v₁ → u₂ ≠ v₂ →
      slpVal ℓ (f1RelPairE cand fc.st.tower.c₀ coordAlign rel0 t₁' c₁ u₁ v₁).toSLP =
      slpVal ℓ (f1RelPairE cand fc.st.tower.c₀ coordAlign rel0 t₁' c₂ u₂ v₂).toSLP →
      c₁ = c₂ ∧ (({u₁, v₁} : Finset (Fin d)) = {u₂, v₂}) := by
    intro c₁ c₂ u₁ v₁ u₂ v₂ hne1 hne2 heq
    let mkOrd : Fin d → Fin d → Fin d × Fin d := fun a b => if a.1 < b.1 then (a, b) else (b, a)
    have hmk_mem : ∀ {c : Fin cand.l} {a b : Fin d}, a ≠ b → (c, mkOrd a b) ∈ pairs := fun {c a b} hne =>
      List.mem_flatMap.2 ⟨c, List.mem_finRange _, List.mem_map.2 ⟨mkOrd a b, mem_f1PairIndexList.2 (by
        dsimp only [mkOrd]; split_ifs with hlt
        · exact hlt
        · exact Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hne (Fin.ext h.symm))), rfl⟩⟩
    let i₁ : Fin pairs.length := ⟨pairs.idxOf (c₁, mkOrd u₁ v₁), List.idxOf_lt_length_of_mem (hmk_mem hne1)⟩
    let i₂ : Fin pairs.length := ⟨pairs.idxOf (c₂, mkOrd u₂ v₂), List.idxOf_lt_length_of_mem (hmk_mem hne2)⟩
    have hg1 : pairs.get i₁ = (c₁, mkOrd u₁ v₁) := List.getElem_idxOf _
    have hg2 : pairs.get i₂ = (c₂, mkOrd u₂ v₂) := List.getElem_idxOf _
    have hval_mk : ∀ (c : Fin cand.l) (a b : Fin d),
        slpVal ℓ (f1RelPairE cand fc.st.tower.c₀ coordAlign rel0 t₁' c (mkOrd a b).1 (mkOrd a b).2).toSLP =
        slpVal ℓ (f1RelPairE cand fc.st.tower.c₀ coordAlign rel0 t₁' c a b).toSLP := fun c a b => by
      dsimp only [mkOrd]; split_ifs
      · rfl
      · have ha := slpVal_f1RelPairE_relabel ℓ cand fc.st.tower.c₀ coordAlign rel0 t₁' c b a 1
        have hb := slpVal_f1RelPairE_relabel ℓ cand fc.st.tower.c₀ coordAlign rel0 t₁' c a b 1
        simp only [slpVal_relabel_one] at ha hb
        rw [ha, hb]; exact f1RelPairEval_symm _ rel0 hsymm t₁' b a
    have hidx_eq : i₁ = i₂ := hinj1 (by
      change slpVal ℓ (f1RelPairE cand fc.st.tower.c₀ coordAlign rel0 t₁' (pairs.get i₁).1
        (pairs.get i₁).2.1 (pairs.get i₁).2.2).toSLP =
        slpVal ℓ (f1RelPairE cand fc.st.tower.c₀ coordAlign rel0 t₁' (pairs.get i₂).1
          (pairs.get i₂).2.1 (pairs.get i₂).2.2).toSLP
      rw [hg1, hg2, hval_mk, hval_mk]; exact heq)
    have hpair_eq := congrArg pairs.get hidx_eq
    rw [hg1, hg2] at hpair_eq
    refine ⟨congrArg Prod.fst hpair_eq, ?_⟩
    have hmk_set : ∀ a b : Fin d, ({(mkOrd a b).1, (mkOrd a b).2} : Finset (Fin d)) = {a, b} := fun a b => by
      dsimp only [mkOrd]; split_ifs <;> [rfl; exact Finset.pair_comm _ _]
    have hsnd := congrArg Prod.snd hpair_eq
    dsimp only at hsnd
    rw [← hmk_set u₁ v₁, ← hmk_set u₂ v₂, hsnd]
  let T : Fin verts.length → Finset ℂ := fun idx =>
    (((List.finRange d).filter fun v' => decide (v' ≠ (verts.get idx).2)).map fun v' =>
      slpVal ℓ (f1RelPairE cand fc.st.tower.c₀ coordAlign rel0 t₁' (verts.get idx).1
        (verts.get idx).2 v').toSLP).toFinset
  have hT_inj : Function.Injective T := fun idx₁ idx₂ hT => by
    let cu₁ := verts.get idx₁; let cu₂ := verts.get idx₂
    have hcard_lt : ({cu₁.2, cu₂.2} : Finset (Fin d)).card < (Finset.univ : Finset (Fin d)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact Finset.card_le_two.trans_lt (by omega)
    obtain ⟨w₁, -, hw1⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw1
    have hmem1 : slpVal ℓ (f1RelPairE cand fc.st.tower.c₀ coordAlign rel0 t₁' cu₁.1 cu₁.2 w₁).toSLP ∈ T idx₂ :=
      hT ▸ List.mem_toFinset.2 (List.mem_map.2 ⟨w₁, List.mem_filter.2
        ⟨List.mem_finRange _, decide_eq_true hw1.1⟩, rfl⟩)
    obtain ⟨w₂, hw2_mem, hw2_eq⟩ := List.mem_map.1 (List.mem_toFinset.1 hmem1)
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hw2_mem
    obtain ⟨hc, hset⟩ := hinj_pair_any (Ne.symm hw1.1) hw2_mem.symm hw2_eq.symm
    have hm_u1 : cu₁.2 ∈ ({cu₂.2, w₂} : Finset (Fin d)) := hset ▸ Finset.mem_insert_self _ _
    have hm_w1 : w₁ ∈ ({cu₂.2, w₂} : Finset (Fin d)) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm_u1 hm_w1
    have hw12 : w₁ = w₂ := hm_w1.resolve_left hw1.2
    have hu12 : cu₁.2 = cu₂.2 := hm_u1.resolve_right (fun h => hw1.1 (hw12.trans h.symm))
    exact hverts_nd.get_inj_iff.1 (Prod.ext hc hu12)
  have hTD : ∀ idx : Fin verts.length, (T idx).card ≤ d := fun idx =>
    (List.toFinset_card_le _).trans <| (List.length_map _).le.trans <|
      (List.length_filter_le _ _).trans (by simp)
  obtain ⟨t₂z, ht2_mem, ht2_inj⟩ := prod_sep_exists T hT_inj d hTD
  obtain ⟨k₂, hk₂, rfl⟩ := List.mem_map.1 ht2_mem
  have hT_prod : ∀ t idx,
      slpVal ℓ (f1VertexPhiE cand fc.st.tower.c₀ coordAlign rel0 t₁' t
        (verts.get idx).1 (verts.get idx).2).toSLP = ∏ z ∈ T idx, ((t : ℂ) - z) := fun t idx => by
    have h1 := slpVal_f1VertexPhiE_relabel ℓ cand fc.st.tower.c₀ coordAlign rel0 t₁' t
      (verts.get idx).1 (verts.get idx).2 1
    simp only [slpVal_relabel_one] at h1
    rw [h1, f1VertexPhiEval]
    have hndL : (((List.finRange d).filter fun v' => decide (v' ≠ (verts.get idx).2)).map fun v' =>
        slpVal ℓ (f1RelPairE cand fc.st.tower.c₀ coordAlign rel0 t₁' (verts.get idx).1
          (verts.get idx).2 v').toSLP).Nodup := by
      refine ((List.nodup_finRange d).filter _).map_on fun a ha b hb heq => ?_
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha hb
      obtain ⟨-, hset⟩ := hinj_pair_any ha.symm hb.symm heq
      have hmb : b ∈ ({(verts.get idx).2, a} : Finset (Fin d)) := hset.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmb
      exact (hmb.resolve_left hb).symm
    have hmap_sub : (((List.finRange d).filter fun v' => decide (v' ≠ (verts.get idx).2)).map fun v' =>
        (t : ℂ) - f1RelPairEval (fun x => v (verts.get idx).1 x) rel0 t₁' (verts.get idx).2 v') =
        ((((List.finRange d).filter fun v' => decide (v' ≠ (verts.get idx).2)).map fun v' =>
          slpVal ℓ (f1RelPairE cand fc.st.tower.c₀ coordAlign rel0 t₁' (verts.get idx).1
            (verts.get idx).2 v').toSLP).map fun z => (t : ℂ) - z) := by
      rw [List.map_map]; apply List.map_congr_left; intro v' _
      have hp := slpVal_f1RelPairE_relabel ℓ cand fc.st.tower.c₀ coordAlign rel0 t₁'
        (verts.get idx).1 (verts.get idx).2 v' 1
      simp only [slpVal_relabel_one] at hp
      dsimp only [Function.comp_apply]; rw [hp]
    rw [hmap_sub, ← List.prod_toFinset _ hndL]
  have ht2_inj' : Function.Injective fun idx : Fin verts.length =>
      slpVal ℓ (f1VertexPhiE cand fc.st.tower.c₀ coordAlign rel0 t₁' (k₂ + 1)
        (verts.get idx).1 (verts.get idx).2).toSLP := fun i j hij => by
    have hij' := hij
    dsimp only at hij'
    rw [hT_prod (k₂ + 1) i, hT_prod (k₂ + 1) j] at hij'
    exact ht2_inj (by simpa only [Int.cast_natCast] using hij')
  obtain ⟨t₂', R₂, b₂, hres2⟩ := firstSomeLabResP_complete (N := verts.length)
    (stepBudget := verts.length * (f.natDegree + 1) + 1)
    (cands := (List.range (verts.length ^ 2 * d + 1)).map (· + 1))
    (E := fun t idx => let cu := verts.get idx; (f1VertexPhiE cand fc.st.tower.c₀ coordAlign rel0 t₁' t cu.1 cu.2).toSLP)
    hO hg (List.mem_map.2 ⟨k₂, by simpa only [Fintype.card_fin] using hk₂, rfl⟩)
    (f1_vertexPhi_stable ℓ hle hrel coordAlign hrel_align t₁' (k₂ + 1)) ht2_inj'
  refine ⟨t₁', t₂', ?_⟩
  unfold f1QuotFindParamsP
  dsimp only [pairs, d] at hNs0; dsimp only [verts, d] at hNv0
  have hres1' := hres1; dsimp only [pairs, rel0, c₀, d] at hres1'
  have hres2' := hres2; dsimp only [verts, rel0, c₀, d] at hres2'
  simp only [beq_iff_eq, hNs0, ↓reduceIte, Prog.run_bind]
  rw [hres1']; dsimp only
  simp only [hNv0, ↓reduceIte, Prog.run_bind]
  rw [hres2']; rfl

private lemma f1RelPairE_bounds {n : ℕ} (cand : CartProdCand n) (c₀ : ℤ)
    (coordAlign : Fin cand.l → Perm (Fin cand.m)) {d : ℕ}
    (rel0 : Fin cand.m → Fin d → Fin d → Bool) (t₁ : ℕ) (c : Fin cand.l) (u v : Fin d) :
    (f1RelPairE cand c₀ coordAlign rel0 t₁ c u v).nodes ≤ cand.m * (n * 4 + 4) + 1 ∧
    (f1RelPairE cand c₀ coordAlign rel0 t₁ c u v).cbits ≤ cand.m * (bitLen (t₁ : ℤ) + n * bitLen c₀ + 2) + 2 ∧
    (f1RelPairE cand c₀ coordAlign rel0 t₁ c u v).tdeg ≤ cand.m * (n * 2 + 2) + 1 := by
  have hlen : (f1AlignedRelPairs rel0 u v).length ≤ cand.m :=
    (List.length_filter_le _ _).trans (by simp)
  refine ⟨?_, ?_, ?_⟩
  · rw [f1RelPairE, SExpr.nodes_prodE]
    have h1 := SExpr.sum_map_le ((f1AlignedRelPairs rel0 u v).map fun x =>
        SExpr.sub (.const (t₁ : ℤ)) (coordFiberE cand c₀ c ((coordAlign c).symm x)))
      (fun e => e.nodes + 1) (n * 4 + 4) fun e he => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 he
        have := (coordFiberE_bounds cand c₀ c ((coordAlign c).symm x)).1
        simp [SExpr.nodes]; omega
    rw [List.length_map] at h1
    exact (Nat.add_le_add_right (h1.trans (Nat.mul_le_mul_right _ hlen)) 1)
  · rw [f1RelPairE, SExpr.cbits_prodE]
    have h1 := SExpr.sum_map_le ((f1AlignedRelPairs rel0 u v).map fun x =>
        SExpr.sub (.const (t₁ : ℤ)) (coordFiberE cand c₀ c ((coordAlign c).symm x)))
      SExpr.cbits (bitLen (t₁ : ℤ) + n * bitLen c₀ + 2) fun e he => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 he
        have := (coordFiberE_bounds cand c₀ c ((coordAlign c).symm x)).2.1
        simp [SExpr.cbits]; omega
    rw [List.length_map] at h1
    exact Nat.add_le_add_right (h1.trans (Nat.mul_le_mul_right _ hlen)) 2
  · rw [f1RelPairE, SExpr.tdeg_prodE]
    have h1 := SExpr.sum_map_le ((f1AlignedRelPairs rel0 u v).map fun x =>
        SExpr.sub (.const (t₁ : ℤ)) (coordFiberE cand c₀ c ((coordAlign c).symm x)))
      SExpr.tdeg (n * 2 + 2) fun e he => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 he
        have := (coordFiberE_bounds cand c₀ c ((coordAlign c).symm x)).2.2
        simp [SExpr.tdeg]; omega
    rw [List.length_map] at h1
    exact Nat.add_le_add_right (h1.trans (Nat.mul_le_mul_right _ hlen)) 1

private lemma f1VertexPhiE_bounds {n : ℕ} (cand : CartProdCand n) (c₀ : ℤ)
    (coordAlign : Fin cand.l → Perm (Fin cand.m)) {d : ℕ}
    (rel0 : Fin cand.m → Fin d → Fin d → Bool) (t₁ t₂ : ℕ) (c : Fin cand.l) (u : Fin d) :
    (f1VertexPhiE cand c₀ coordAlign rel0 t₁ t₂ c u).nodes ≤
      d * (cand.m * (n * 4 + 4) + 4) + 1 ∧
    (f1VertexPhiE cand c₀ coordAlign rel0 t₁ t₂ c u).cbits ≤
      d * (bitLen (t₂ : ℤ) + cand.m * (bitLen (t₁ : ℤ) + n * bitLen c₀ + 2) + 2) + 2 ∧
    (f1VertexPhiE cand c₀ coordAlign rel0 t₁ t₂ c u).tdeg ≤
      d * (cand.m * (n * 2 + 2) + 2) + 1 := by
  have hlen : ((List.finRange d).filter fun v' => decide (v' ≠ u)).length ≤ d :=
    (List.length_filter_le _ _).trans (by simp)
  refine ⟨?_, ?_, ?_⟩
  · rw [f1VertexPhiE, SExpr.nodes_prodE]
    have h1 := SExpr.sum_map_le (((List.finRange d).filter fun v' => decide (v' ≠ u)).map fun v' =>
        SExpr.sub (.const (t₂ : ℤ)) (f1RelPairE cand c₀ coordAlign rel0 t₁ c u v'))
      (fun e => e.nodes + 1) (cand.m * (n * 4 + 4) + 4) fun e he => by
        obtain ⟨v', -, rfl⟩ := List.mem_map.1 he
        have := (f1RelPairE_bounds cand c₀ coordAlign rel0 t₁ c u v').1
        simp [SExpr.nodes]; omega
    rw [List.length_map] at h1
    exact Nat.add_le_add_right (h1.trans (Nat.mul_le_mul_right _ hlen)) 1
  · rw [f1VertexPhiE, SExpr.cbits_prodE]
    have h1 := SExpr.sum_map_le (((List.finRange d).filter fun v' => decide (v' ≠ u)).map fun v' =>
        SExpr.sub (.const (t₂ : ℤ)) (f1RelPairE cand c₀ coordAlign rel0 t₁ c u v'))
      SExpr.cbits (bitLen (t₂ : ℤ) + cand.m * (bitLen (t₁ : ℤ) + n * bitLen c₀ + 2) + 2) fun e he => by
        obtain ⟨v', -, rfl⟩ := List.mem_map.1 he
        have := (f1RelPairE_bounds cand c₀ coordAlign rel0 t₁ c u v').2.1
        simp [SExpr.cbits]; omega
    rw [List.length_map] at h1
    exact Nat.add_le_add_right (h1.trans (Nat.mul_le_mul_right _ hlen)) 2
  · rw [f1VertexPhiE, SExpr.tdeg_prodE]
    have h1 := SExpr.sum_map_le (((List.finRange d).filter fun v' => decide (v' ≠ u)).map fun v' =>
        SExpr.sub (.const (t₂ : ℤ)) (f1RelPairE cand c₀ coordAlign rel0 t₁ c u v'))
      SExpr.tdeg (cand.m * (n * 2 + 2) + 2) fun e he => by
        obtain ⟨v', -, rfl⟩ := List.mem_map.1 he
        have := (f1RelPairE_bounds cand c₀ coordAlign rel0 t₁ c u v').2.2
        simp [SExpr.tdeg]; omega
    rw [List.length_map] at h1
    exact Nat.add_le_add_right (h1.trans (Nat.mul_le_mul_right _ hlen)) 1

theorem f1QuotSLP_size_le {n : ℕ} (cand : CartProdCand n) (c₀ : ℤ)
    (coordAlign : Fin cand.l → Perm (Fin cand.m)) {d : ℕ}
    (rel0 : Fin cand.m → Fin d → Fin d → Bool) (t₁ t₂ : ℕ) (c : Fin cand.l) :
    (f1QuotSLP cand c₀ coordAlign rel0 t₁ t₂ c).size ≤
      d * d * (2 * (d * (cand.m * (n * 4 + 4) + 4) + 1) + 2 +
        2 * (d * (bitLen (t₂ : ℤ) + cand.m * (bitLen (t₁ : ℤ) + n * bitLen c₀ + 2) + 2) + 2)) + 3 := by
  unfold f1QuotSLP f1QuotDiscE
  rw [SExpr.size_toSLP, SExpr.nodes_prodE, SExpr.cbits_prodE]
  have hlen := length_f1PairIndexList_le d
  have h1 := SExpr.sum_map_le ((f1PairIndexList d).map fun uv =>
      SExpr.sub (f1VertexPhiE cand c₀ coordAlign rel0 t₁ t₂ c uv.2)
        (f1VertexPhiE cand c₀ coordAlign rel0 t₁ t₂ c uv.1))
    (fun e => e.nodes + 1) (2 * (d * (cand.m * (n * 4 + 4) + 4) + 1) + 2) fun e he => by
      obtain ⟨uv, -, rfl⟩ := List.mem_map.1 he
      have ha := (f1VertexPhiE_bounds cand c₀ coordAlign rel0 t₁ t₂ c uv.2).1
      have hb := (f1VertexPhiE_bounds cand c₀ coordAlign rel0 t₁ t₂ c uv.1).1
      simp [SExpr.nodes]; omega
  have h2 := SExpr.sum_map_le ((f1PairIndexList d).map fun uv =>
      SExpr.sub (f1VertexPhiE cand c₀ coordAlign rel0 t₁ t₂ c uv.2)
        (f1VertexPhiE cand c₀ coordAlign rel0 t₁ t₂ c uv.1))
    SExpr.cbits (2 * (d * (bitLen (t₂ : ℤ) + cand.m * (bitLen (t₁ : ℤ) + n * bitLen c₀ + 2) + 2) + 2)) fun e he => by
      obtain ⟨uv, -, rfl⟩ := List.mem_map.1 he
      have ha := (f1VertexPhiE_bounds cand c₀ coordAlign rel0 t₁ t₂ c uv.2).2.1
      have hb := (f1VertexPhiE_bounds cand c₀ coordAlign rel0 t₁ t₂ c uv.1).2.1
      simp [SExpr.cbits]; omega
  rw [List.length_map] at h1 h2
  have h1' := h1.trans (Nat.mul_le_mul_right _ hlen)
  have h2' := h2.trans (Nat.mul_le_mul_right _ hlen)
  have hmul : d * d * (2 * (d * (cand.m * (n * 4 + 4) + 4) + 1) + 2) +
      d * d * (2 * (d * (bitLen (t₂ : ℤ) + cand.m * (bitLen (t₁ : ℤ) + n * bitLen c₀ + 2) + 2) + 2)) =
      d * d * (2 * (d * (cand.m * (n * 4 + 4) + 4) + 1) + 2 +
        2 * (d * (bitLen (t₂ : ℤ) + cand.m * (bitLen (t₁ : ℤ) + n * bitLen c₀ + 2) + 2) + 2)) := by ring
  omega

theorem f1QuotSLP_measure_le {n : ℕ} (cand : CartProdCand n) (c₀ : ℤ)
    (coordAlign : Fin cand.l → Perm (Fin cand.m)) {d : ℕ}
    (rel0 : Fin cand.m → Fin d → Fin d → Bool) (t₁ t₂ : ℕ) (c : Fin cand.l) :
    slpMeasure (f1QuotSLP cand c₀ coordAlign rel0 t₁ t₂ c) ≤
      d * d * (2 * (d * (cand.m * (n * 4 + 4) + 4) + 1) + 2 +
        2 * (d * (bitLen (t₂ : ℤ) + cand.m * (bitLen (t₁ : ℤ) + n * bitLen c₀ + 2) + 2) + 2) +
        (d * (cand.m * (n * 2 + 2) + 2) + 2)) + 4 := by
  have hsz := f1QuotSLP_size_le cand c₀ coordAlign rel0 t₁ t₂ c
  have hdeg : (f1QuotSLP cand c₀ coordAlign rel0 t₁ t₂ c).deg ≤
      d * d * (d * (cand.m * (n * 2 + 2) + 2) + 2) + 1 := by
    refine (SExpr.deg_toSLP_le _).trans ?_
    unfold f1QuotDiscE
    rw [SExpr.tdeg_prodE]
    have hlen := length_f1PairIndexList_le d
    have h3 := SExpr.sum_map_le ((f1PairIndexList d).map fun uv =>
        SExpr.sub (f1VertexPhiE cand c₀ coordAlign rel0 t₁ t₂ c uv.2)
          (f1VertexPhiE cand c₀ coordAlign rel0 t₁ t₂ c uv.1))
      SExpr.tdeg (d * (cand.m * (n * 2 + 2) + 2) + 2) fun e he => by
        obtain ⟨uv, -, rfl⟩ := List.mem_map.1 he
        have ha := (f1VertexPhiE_bounds cand c₀ coordAlign rel0 t₁ t₂ c uv.2).2.2
        have hb := (f1VertexPhiE_bounds cand c₀ coordAlign rel0 t₁ t₂ c uv.1).2.2
        simp [SExpr.tdeg]; omega
    rw [List.length_map] at h3
    have h3' := h3.trans (Nat.mul_le_mul_right _ hlen)
    omega
  have hmul :
      d * d * (2 * (d * (cand.m * (n * 4 + 4) + 4) + 1) + 2 +
        2 * (d * (bitLen (t₂ : ℤ) + cand.m * (bitLen (t₁ : ℤ) + n * bitLen c₀ + 2) + 2) + 2)) +
      d * d * (d * (cand.m * (n * 2 + 2) + 2) + 2) =
      d * d * (2 * (d * (cand.m * (n * 4 + 4) + 4) + 1) + 2 +
        2 * (d * (bitLen (t₂ : ℤ) + cand.m * (bitLen (t₁ : ℤ) + n * bitLen c₀ + 2) + 2) + 2) +
        (d * (cand.m * (n * 2 + 2) + 2) + 2)) := by ring
  unfold slpMeasure
  omega

theorem f1QuotFindParamsP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {Bc₀ : ℕ → ℕ} (hBc₀ : PolyB Bc₀) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree) (c₀ : ℤ)
      (coordAlign : Fin cand.l → Perm (Fin cand.m)) {d : ℕ}
      (rel0 : Fin cand.m → Fin d → Fin d → Bool),
      d ≤ f.natDegree → c₀.natAbs ≤ Bc₀ (inSize f a) →
      (f1QuotFindParamsP f a cand c₀ coordAlign rel0).cost O ≤ K * (inSize f a + 2) ^ K ∧
      ∀ t₁ t₂ : ℕ, (f1QuotFindParamsP f a cand c₀ coordAlign rel0).run O = some (t₁, t₂) →
        t₁ ≤ (inSize f a) ^ 7 + 1 ∧ t₂ ≤ (inSize f a) ^ 5 + 1 := by
  obtain ⟨Kb0, hKb0⟩ := hBc₀
  let B0 : ℕ → ℕ := fun X => Kb0 * (X + 2) ^ Kb0 + 2
  let Bc1 : ℕ → ℕ := fun X => X ^ 7 + 1
  let BN1 : ℕ → ℕ := fun X => X ^ 3
  let Bs1 : ℕ → ℕ := fun X => X ^ 3 * (X + 1) + 1
  let Bm1 : ℕ → ℕ := fun X =>
    (X * (X * 4 + 4) + 1) + (X * (X ^ 7 + 3 + X * B0 X + 2) + 2) + (X * (X * 2 + 2) + 1)
  obtain ⟨K1, hK1⟩ := firstSomeLabResP_cost hO hA (Bc := Bc1) (BN := BN1) (Bs := Bs1) (Bm := Bm1)
    (by dsimp only [Bc1]; polyB_auto) (by dsimp only [BN1]; polyB_auto)
    (by dsimp only [Bs1]; polyB_auto) (by dsimp only [Bm1, B0]; polyB_auto)
  let Bc2 : ℕ → ℕ := fun X => X ^ 5 + 1
  let BN2 : ℕ → ℕ := fun X => X ^ 2
  let Bs2 : ℕ → ℕ := fun X => X ^ 2 * (X + 1) + 1
  let Bm2 : ℕ → ℕ := fun X =>
    (X * (X * (X * 4 + 4) + 4) + 1) +
    (X * ((X ^ 5 + 3) + X * (X ^ 7 + 3 + X * B0 X + 2) + 2) + 2) +
    (X * (X * (X * 2 + 2) + 2) + 1)
  obtain ⟨K2, hK2⟩ := firstSomeLabResP_cost hO hA (Bc := Bc2) (BN := BN2) (Bs := Bs2) (Bm := Bm2)
    (by dsimp only [Bc2]; polyB_auto) (by dsimp only [BN2]; polyB_auto)
    (by dsimp only [Bs2]; polyB_auto) (by dsimp only [Bm2, B0]; polyB_auto)
  let U : ℕ → ℕ := fun X => cbd K1 X + cbd K2 X
  obtain ⟨K, hK⟩ : PolyB U := by dsimp only [U]; polyB_auto
  refine ⟨K, fun f a cand c₀ coordAlign {d} rel0 hd hc₀ => ?_⟩
  set X := inSize f a
  have hdeg : f.natDegree ≤ X := (natDegree_le_polySize f).trans (by simp [X, inSize])
  have hl_le : cand.l ≤ X := (cartProdCand_mul_le cand).2.1.trans hdeg
  have hm_le : cand.m ≤ X := (cartProdCand_mul_le cand).2.2.trans hdeg
  have hd_le : d ≤ X := hd.trans hdeg
  have hc₀_bl : bitLen c₀ ≤ B0 X := by
    have h1 := bitLen_le_natAbs_add_two c₀
    have h2 := hc₀.trans (hKb0 X)
    dsimp only [B0]; omega
  let pairs := (List.finRange cand.l).flatMap fun c => (f1PairIndexList d).map fun uv => (c, uv)
  let verts := (List.finRange cand.l).flatMap fun c => (List.finRange d).map fun u => (c, u)
  have hp_len : pairs.length ≤ X ^ 3 := by
    rw [List.length_flatMap]
    have hsum := List.sum_le_length_nsmul ( (List.finRange cand.l).map fun c =>
        ((f1PairIndexList d).map fun uv => (c, uv)).length ) (X * X) fun x hx => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
      rw [List.length_map]
      exact (length_f1PairIndexList_le d).trans (Nat.mul_le_mul hd_le hd_le)
    rw [List.length_map, List.length_finRange] at hsum
    have hmul : cand.l * (X * X) ≤ X * (X * X) := Nat.mul_le_mul_right _ hl_le
    exact hsum.trans (hmul.trans_eq (by ring))
  have hv_len : verts.length ≤ X ^ 2 := by
    rw [List.length_flatMap]
    have hsum := List.sum_le_length_nsmul ( (List.finRange cand.l).map fun c =>
        ((List.finRange d).map fun u => (c, u)).length ) X fun x hx => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx; rw [List.length_map, List.length_finRange]; exact hd_le
    rw [List.length_map, List.length_finRange] at hsum
    exact hsum.trans ((Nat.mul_le_mul_right _ hl_le).trans_eq (sq X).symm)
  have hcl1 : ((List.range (pairs.length ^ 2 * cand.m + 1)).map (· + 1)).length ≤ Bc1 X := by
    rw [List.length_map, List.length_range]
    have hpow := Nat.mul_le_mul (Nat.pow_le_pow_left hp_len 2) hm_le
    have hx7 : (X ^ 3) ^ 2 * X = X ^ 7 := by ring
    dsimp only [Bc1]; omega
  have hcl2 : ((List.range (verts.length ^ 2 * d + 1)).map (· + 1)).length ≤ Bc2 X := by
    rw [List.length_map, List.length_range]
    have hpow := Nat.mul_le_mul (Nat.pow_le_pow_left hv_len 2) hd_le
    have hx5 : (X ^ 2) ^ 2 * X = X ^ 5 := by ring
    dsimp only [Bc2]; omega
  have hc1_cost := (hK1 f a pairs.length (pairs.length * (f.natDegree + 1) + 1)
    ((List.range (pairs.length ^ 2 * cand.m + 1)).map (· + 1))
    (fun t idx => let q := pairs.get idx; (f1RelPairE cand c₀ coordAlign rel0 t q.1 q.2.1 q.2.2).toSLP)
    hcl1 hp_len (by
      have hsb := Nat.mul_le_mul hp_len (Nat.add_le_add_right hdeg 1)
      dsimp only [Bs1]; exact Nat.add_le_add_right hsb 1)
    fun t ht idx => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ht; rw [List.mem_range] at hk
      have ht_bl : bitLen ((k + 1 : ℕ) : ℤ) ≤ X ^ 7 + 3 :=
        (bitLen_le_natAbs_add_two _).trans (by
          rw [Int.natAbs_natCast]; have := hcl1
          rw [List.length_map, List.length_range] at this; dsimp only [Bc1] at this; omega)
      have hb := f1RelPairE_bounds cand c₀ coordAlign rel0 (k + 1) (pairs.get idx).1 (pairs.get idx).2.1 (pairs.get idx).2.2
      dsimp only
      change slpMeasure (f1RelPairE cand c₀ coordAlign rel0 (k + 1) (pairs.get idx).1
        (pairs.get idx).2.1 (pairs.get idx).2.2).toSLP ≤ Bm1 X
      unfold slpMeasure; rw [SExpr.size_toSLP]
      have hdeg_s := SExpr.deg_toSLP_le
        (f1RelPairE cand c₀ coordAlign rel0 (k + 1) (pairs.get idx).1 (pairs.get idx).2.1 (pairs.get idx).2.2)
      have hmn1 : cand.m * (f.natDegree * 4 + 4) + 1 ≤ X * (X * 4 + 4) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul hm_le (Nat.add_le_add_right (Nat.mul_le_mul_right 4 hdeg) 4)) 1
      have hmn2 : cand.m * (bitLen ((k + 1 : ℕ) : ℤ) + f.natDegree * bitLen c₀ + 2) + 2 ≤
          X * (X ^ 7 + 3 + X * B0 X + 2) + 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul hm_le (Nat.add_le_add_right
          (Nat.add_le_add ht_bl (Nat.mul_le_mul hdeg hc₀_bl)) 2)) 2
      have hmn3 : cand.m * (f.natDegree * 2 + 2) + 1 ≤ X * (X * 2 + 2) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul hm_le (Nat.add_le_add_right (Nat.mul_le_mul_right 2 hdeg) 2)) 1
      dsimp only [Bm1]; omega).1
  have hcost_le : (f1QuotFindParamsP f a cand c₀ coordAlign rel0).cost O ≤ U X := by
    unfold f1QuotFindParamsP; dsimp only
    by_cases hNs : (pairs.length == 0) = true
    · dsimp only [pairs] at hNs; simp only [hNs, ↓reduceIte, Prog.cost_pure', Nat.zero_le]
    · dsimp only [pairs] at hNs; simp only [hNs, Bool.false_eq_true, ↓reduceIte, Prog.cost_bind]
      refine (Nat.add_le_add hc1_cost ?_).trans (by dsimp only [U]; rfl)
      cases hres1 : (firstSomeLabResP f a pairs.length (pairs.length * (f.natDegree + 1) + 1)
          ((List.range (pairs.length ^ 2 * cand.m + 1)).map (· + 1))
          (fun t idx => let q := pairs.get idx; (f1RelPairE cand c₀ coordAlign rel0 t q.1 q.2.1 q.2.2).toSLP)).run O with
      | none => simp
      | some triple1 =>
        rcases triple1 with ⟨t₁, R₁, b₁⟩
        dsimp only
        by_cases hNv : (verts.length == 0) = true
        · dsimp only [verts] at hNv; simp only [hNv, ↓reduceIte, Prog.cost_pure', Nat.zero_le]
        · dsimp only [verts] at hNv; simp only [hNv, Bool.false_eq_true, ↓reduceIte, Prog.cost_bind]
          have ht1_le : t₁ ≤ X ^ 7 + 1 := by
            obtain ⟨k, hk, rfl⟩ := List.mem_map.1 (firstSomeLabResP_mem hres1).1
            rw [List.mem_range] at hk; change k < pairs.length ^ 2 * cand.m + 1 at hk
            rw [List.length_map, List.length_range] at hcl1; dsimp only [Bc1] at hcl1; omega
          have ht1_bl : bitLen (t₁ : ℤ) ≤ X ^ 7 + 3 :=
            (bitLen_le_natAbs_add_two (t₁ : ℤ)).trans (by rw [Int.natAbs_natCast]; omega)
          have hc2_cost := (hK2 f a verts.length (verts.length * (f.natDegree + 1) + 1)
            ((List.range (verts.length ^ 2 * d + 1)).map (· + 1))
            (fun t idx => let cu := verts.get idx; (f1VertexPhiE cand c₀ coordAlign rel0 t₁ t cu.1 cu.2).toSLP)
            hcl2 hv_len (by
              have hsb := Nat.mul_le_mul hv_len (Nat.add_le_add_right hdeg 1)
              dsimp only [Bs2]; exact Nat.add_le_add_right hsb 1)
            fun t ht idx => by
              obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ht; rw [List.mem_range] at hk
              have ht2_bl : bitLen ((k + 1 : ℕ) : ℤ) ≤ X ^ 5 + 3 :=
                (bitLen_le_natAbs_add_two _).trans (by
                  rw [Int.natAbs_natCast]; have := hcl2
                  rw [List.length_map, List.length_range] at this; dsimp only [Bc2] at this; omega)
              have hb := f1VertexPhiE_bounds cand c₀ coordAlign rel0 t₁ (k + 1) (verts.get idx).1 (verts.get idx).2
              dsimp only
              change slpMeasure (f1VertexPhiE cand c₀ coordAlign rel0 t₁ (k + 1) (verts.get idx).1
                (verts.get idx).2).toSLP ≤ Bm2 X
              unfold slpMeasure; rw [SExpr.size_toSLP]
              have hdeg_s := SExpr.deg_toSLP_le
                (f1VertexPhiE cand c₀ coordAlign rel0 t₁ (k + 1) (verts.get idx).1 (verts.get idx).2)
              have hm1 : cand.m * (f.natDegree * 4 + 4) + 4 ≤ X * (X * 4 + 4) + 4 :=
                Nat.add_le_add_right (Nat.mul_le_mul hm_le (Nat.add_le_add_right (Nat.mul_le_mul_right 4 hdeg) 4)) 4
              have hm2 : bitLen ((k + 1 : ℕ) : ℤ) + cand.m * (bitLen (t₁ : ℤ) + f.natDegree * bitLen c₀ + 2) + 2 ≤
                  (X ^ 5 + 3) + X * (X ^ 7 + 3 + X * B0 X + 2) + 2 :=
                Nat.add_le_add_right (Nat.add_le_add ht2_bl (Nat.mul_le_mul hm_le
                  (Nat.add_le_add_right (Nat.add_le_add ht1_bl (Nat.mul_le_mul hdeg hc₀_bl)) 2))) 2
              have hm3 : cand.m * (f.natDegree * 2 + 2) + 2 ≤ X * (X * 2 + 2) + 2 :=
                Nat.add_le_add_right (Nat.mul_le_mul hm_le (Nat.add_le_add_right (Nat.mul_le_mul_right 2 hdeg) 2)) 2
              have hd1 := Nat.add_le_add_right (Nat.mul_le_mul hd_le hm1) 1
              have hd2 := Nat.add_le_add_right (Nat.mul_le_mul hd_le hm2) 2
              have hd3 := Nat.add_le_add_right (Nat.mul_le_mul hd_le hm3) 1
              dsimp only [Bm2]; omega).1
          cases hres2 : (firstSomeLabResP f a verts.length (verts.length * (f.natDegree + 1) + 1)
              ((List.range (verts.length ^ 2 * d + 1)).map (· + 1))
              (fun t idx => let cu := verts.get idx; (f1VertexPhiE cand c₀ coordAlign rel0 t₁ t cu.1 cu.2).toSLP)).run O with
          | none => simp only [Prog.cost_pure', add_zero]; exact hc2_cost
          | some triple2 => simp only [Prog.cost_pure', add_zero]; exact hc2_cost
  refine ⟨hcost_le.trans (hK X), fun t₁ t₂ hrun => ?_⟩
  unfold f1QuotFindParamsP at hrun
  by_cases hNs : (pairs.length == 0) = true
  · dsimp only [pairs] at hNs; simp only [hNs, ↓reduceIte, Prog.run_pure'] at hrun; cases hrun
  · dsimp only [pairs] at hNs; simp only [hNs, Bool.false_eq_true, ↓reduceIte, Prog.run_bind] at hrun
    cases hres1 : (firstSomeLabResP f a pairs.length (pairs.length * (f.natDegree + 1) + 1)
        ((List.range (pairs.length ^ 2 * cand.m + 1)).map (· + 1))
        (fun t idx => let q := pairs.get idx; (f1RelPairE cand c₀ coordAlign rel0 t q.1 q.2.1 q.2.2).toSLP)).run O with
    | none =>
      have hres1' := hres1; dsimp only [pairs] at hres1'
      rw [hres1'] at hrun; cases hrun
    | some triple1 =>
      rcases triple1 with ⟨t₁', R₁, b₁⟩
      have hres1' := hres1; dsimp only [pairs] at hres1'
      rw [hres1'] at hrun; dsimp only at hrun
      by_cases hNv : (verts.length == 0) = true
      · dsimp only [verts] at hNv; simp only [hNv, ↓reduceIte, Prog.run_pure'] at hrun; cases hrun
      · dsimp only [verts] at hNv; simp only [hNv, Bool.false_eq_true, ↓reduceIte, Prog.run_bind] at hrun
        cases hres2 : (firstSomeLabResP f a verts.length (verts.length * (f.natDegree + 1) + 1)
            ((List.range (verts.length ^ 2 * d + 1)).map (· + 1))
            (fun t idx => let cu := verts.get idx; (f1VertexPhiE cand c₀ coordAlign rel0 t₁' t cu.1 cu.2).toSLP)).run O with
        | none =>
          have hres2' := hres2; dsimp only [verts] at hres2'
          rw [hres2'] at hrun; cases hrun
        | some triple2 =>
          rcases triple2 with ⟨t₂', R₂, b₂⟩
          have hres2' := hres2; dsimp only [verts] at hres2'
          rw [hres2', Prog.run_pure', Option.some.injEq, Prod.ext_iff] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          obtain ⟨k₁, hk₁, ht1⟩ := List.mem_map.1 (firstSomeLabResP_mem hres1).1
          obtain ⟨k₂, hk₂, ht2⟩ := List.mem_map.1 (firstSomeLabResP_mem hres2).1
          rw [List.mem_range] at hk₁ hk₂
          change k₁ < pairs.length ^ 2 * cand.m + 1 at hk₁
          change k₂ < verts.length ^ 2 * d + 1 at hk₂
          rw [List.length_map, List.length_range] at hcl1 hcl2
          dsimp only [Bc1] at hcl1; dsimp only [Bc2] at hcl2
          exact ⟨by omega, by omega⟩

end FindParams

end Proofs

end GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1
