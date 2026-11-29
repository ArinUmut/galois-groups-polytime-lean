import Mathlib
import GaloisGroups.E2E.Three.Checks

/-!
# Local computations of Algorithm 4.3 and their meaning

* `stepAll l p`: `l.all p`, charged one primitive step (`Query.prim .step`) per element
  (`run_stepAll`, `cost_stepAll`).
* Step 1: `transTest out t` reads transitivity of the stabilizer of `0, …, t-1` off the stabilizer
  orbits of Lemma 2.3 (`all_transTest_iff`).
* Step 3: `fixedTest out L i` (no other label of `L` in the orbit of `i`); the labels `≥ 3` fixed by
  `G_{(0,1,2)}` are the linear factors of `f` over `K_3` (`fixedList_eq_filter`,
  `isCompletion_of_fixed`, `fixed_eq_singleton`).
* Step 3, transport to all triples: `complTable o4 z₀ z₁ z₂ w₀ a b c` is the label `w` with
  `(a, b, c, w)` in the orbit of `(0, 1, 2, w₀)` on ordered `4`-tuples; it is the completion of
  `(a, b, c)` (`isCompletion_complTable`). This takes the place of evaluating `P(α_a, α_b, α_c)`:
  both give `g(w₀)` for `g ∈ G` mapping `(0, 1, 2)` to `(a, b, c)`.
-/

namespace GaloisGroups.E2E

open Polynomial Equiv MulAction

/-! ### Charged loops -/

/-- `l.all p`, charged one primitive step per element. -/
def stepAll {α : Type} : List α → (α → Bool) → GProg Bool
  | [], _ => pure true
  | x :: l, p => do
      let _ ← ask (.prim .step)
      let r ← stepAll l p
      pure (p x && r)

theorem run_stepAll (O : GOracle) {α : Type} (l : List α) (p : α → Bool) :
    (stepAll l p).run O = l.all p := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [stepAll, Prog.run_bind, Prog.run_pure', List.all_cons]
    rw [ih]

theorem cost_stepAll (O : GOracle) {α : Type} (l : List α) (p : α → Bool) :
    (stepAll l p).cost O = l.length * O.cost (.prim .step) := by
  induction l with
  | nil => simp only [stepAll, Prog.cost_pure', List.length_nil, zero_mul]
  | cons x l ih =>
    simp only [stepAll, Prog.cost_bind, Prog.cost_pure', List.length_cons]
    rw [ih]
    simp only [ask, Prog.cost_ask]
    ring

/-! ### Step 1 -/

/-- Label `i` is in the orbit of label `t` (or `i < t`). -/
def transTest (out : List (List ℕ)) (t i : ℕ) : Bool :=
  decide (i < t) || out.any fun B => B.contains t && B.contains i

theorem all_transTest_iff {n t : ℕ} (ht : t < n) (out : List (List ℕ)) (P : Fin n → Fin n → Prop)
    (hspec : ∀ i j : Fin n, t ≤ (i : ℕ) → t ≤ (j : ℕ) →
      ((∃ B ∈ out, (i : ℕ) ∈ B ∧ (j : ℕ) ∈ B) ↔ P i j)) :
    (List.range n).all (transTest out t) = true ↔ ∀ i : Fin n, t ≤ (i : ℕ) → P ⟨t, ht⟩ i := by
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    have := h i (List.mem_range.2 i.2)
    simp only [transTest, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
      List.contains_iff_mem] at this
    rcases this with h1 | ⟨B, hB, h1, h2⟩
    · omega
    · exact (hspec ⟨t, ht⟩ i le_rfl hi).1 ⟨B, hB, h1, h2⟩
  · intro h i hi
    simp only [transTest, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
      List.contains_iff_mem]
    by_cases hit : i < t
    · exact Or.inl hit
    · right
      have hin : i < n := List.mem_range.1 hi
      obtain ⟨B, hB, h1, h2⟩ := (hspec ⟨t, ht⟩ ⟨i, hin⟩ le_rfl (by simp; omega)).2
        (h ⟨i, hin⟩ (by simp; omega))
      exact ⟨B, hB, h1, h2⟩

/-! ### Step 3: the linear factors over `K_3` -/

/-- No other label of `L` lies in the orbit of `i`. -/
def fixedTest (out : List (List ℕ)) (i j : ℕ) : Bool :=
  (j == i) || !(out.any fun B => B.contains i && B.contains j)

/-- The labels of `L` whose flag is set. -/
def selectFlags (L : List ℕ) (flags : List Bool) : List ℕ :=
  (L.zip flags).filterMap fun p => if p.2 then some p.1 else none

theorem selectFlags_map (L : List ℕ) (g : ℕ → Bool) : selectFlags L (L.map g) = L.filter g := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [selectFlags, List.map_cons, List.zip_cons_cons, List.filterMap_cons,
      List.filter_cons] at ih ⊢
    split_ifs <;> simp [ih]

variable {n : ℕ}

/-- The meaning of `fixedTest`: label `i ≥ 3` is fixed by `G_{(0,1,2)}`. -/
theorem all_fixedTest_iff (hn : 3 ≤ n) (out : List (List ℕ)) (G : Subgroup (Perm (Fin n)))
    (hspec : ∀ i j : Fin n, 3 ≤ (i : ℕ) → 3 ≤ (j : ℕ) →
      ((∃ B ∈ out, (i : ℕ) ∈ B ∧ (j : ℕ) ∈ B) ↔
        ∃ π ∈ G, (∀ k : Fin n, (k : ℕ) < 3 → π k = k) ∧ π i = j))
    (i : Fin n) (hi : 3 ≤ (i : ℕ)) :
    (List.range' 3 (n - 3)).all (fixedTest out i) = true ↔
      ∀ π ∈ G, (∀ k : Fin n, (k : ℕ) < 3 → π k = k) → π i = i := by
  rw [List.all_eq_true]
  constructor
  · intro h π hπ hfix
    have hπi : 3 ≤ ((π i : Fin n) : ℕ) := by
      by_contra hlt
      have e := π.injective (hfix (π i) (by omega))
      rw [e] at hlt
      omega
    have hmem : ((π i : Fin n) : ℕ) ∈ List.range' 3 (n - 3) := by
      rw [List.mem_range'_1]; have := (π i).2; omega
    have := h _ hmem
    simp only [fixedTest, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', List.any_eq_false,
      Bool.and_eq_true, List.contains_iff_mem, not_and] at this
    rcases this with h1 | h1
    · exact Fin.ext h1
    · exfalso
      obtain ⟨B, hB, h2, h3⟩ := (hspec i (π i) hi hπi).2 ⟨π, hπ, hfix, rfl⟩
      exact h1 B hB h2 h3
  · intro h j hj
    have hj' : 3 ≤ j ∧ j < n := by rw [List.mem_range'_1] at hj; omega
    simp only [fixedTest, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', List.any_eq_false,
      Bool.and_eq_true, List.contains_iff_mem, not_and]
    by_cases hji : j = i
    · exact Or.inl hji
    · right
      intro B hB h1 h2
      obtain ⟨π, hπ, hfix, hπi⟩ := (hspec i ⟨j, hj'.2⟩ hi hj'.1).1 ⟨B, hB, h1, h2⟩
      apply hji
      have := h π hπ hfix
      rw [this] at hπi
      exact (congrArg Fin.val hπi).symm

theorem eq_singleton_of_nodup {l : List ℕ} {a : ℕ} (hl : l.Nodup) (h : ∀ x ∈ l, x = a)
    (ha : a ∈ l) : l = [a] := by
  cases l with
  | nil => simp at ha
  | cons x l =>
    have hx := h x List.mem_cons_self
    subst hx
    cases l with
    | nil => rfl
    | cons y l =>
      have hy := h y (by simp)
      subst hy
      simp at hl

/-- The labels `≥ 3` of the step-3 list are exactly the fixed points of `G_{(0,1,2)}`; a single one
is the completion of `(0, 1, 2)`. -/
theorem isCompletion_of_fixed (hn : 3 ≤ n) (G : Subgroup (Perm (Fin n)))
    (fixedP : ℕ → Bool)
    (hfixed : ∀ i : Fin n, 3 ≤ (i : ℕ) →
      (fixedP i = true ↔ ∀ π ∈ G, (∀ k : Fin n, (k : ℕ) < 3 → π k = k) → π i = i))
    {w₀ : ℕ} (hw : (List.range' 3 (n - 3)).filter fixedP = [w₀]) :
    ∃ hw₀ : w₀ < n, IsCompletion (G : Set (Perm (Fin n))) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
      ⟨w₀, hw₀⟩ := by
  have hmem : w₀ ∈ (List.range' 3 (n - 3)).filter fixedP := by rw [hw]; exact List.mem_singleton_self _
  rw [List.mem_filter, List.mem_range'_1] at hmem
  obtain ⟨⟨h3, hlt⟩, hfw⟩ := hmem
  have hw₀ : w₀ < n := by omega
  refine ⟨hw₀, ?_⟩
  have hfix := (hfixed ⟨w₀, hw₀⟩ (by simp; omega)).1 hfw
  have lt3 : ∀ k : Fin n, (k : ℕ) < 3 → k = ⟨0, by omega⟩ ∨ k = ⟨1, by omega⟩ ∨ k = ⟨2, by omega⟩ :=
    fun k hk => by
      rcases k with ⟨k, hk'⟩
      interval_cases k <;> simp
  refine ⟨fun h => by simp [Fin.ext_iff] at h; omega, fun h => by simp [Fin.ext_iff] at h; omega,
    fun h => by simp [Fin.ext_iff] at h; omega, fun g hg g0 g1 g2 => hfix g hg fun k hk => ?_,
    fun w' h0 h1 h2 hf => ?_⟩
  · rcases lt3 k hk with rfl | rfl | rfl <;> assumption
  · have hw'3 : 3 ≤ (w' : ℕ) := by
      by_contra hlt
      rcases lt3 w' (by omega) with rfl | rfl | rfl
      · exact h0 rfl
      · exact h1 rfl
      · exact h2 rfl
    have hfw' : fixedP w' = true := (hfixed w' hw'3).2 fun π hπ hk =>
      hf π hπ (hk _ (by simp)) (hk _ (by simp)) (hk _ (by simp))
    have : (w' : ℕ) ∈ (List.range' 3 (n - 3)).filter fixedP := by
      rw [List.mem_filter, List.mem_range'_1]
      exact ⟨⟨hw'3, by have := w'.2; omega⟩, hfw'⟩
    rw [hw, List.mem_singleton] at this
    exact Fin.ext this

/-- Conversely, if `(0, 1, 2)` has a completion `w`, the step-3 list is `[w]`. -/
theorem fixed_eq_singleton (hn : 3 ≤ n) (G : Subgroup (Perm (Fin n))) (fixedP : ℕ → Bool)
    (hfixed : ∀ i : Fin n, 3 ≤ (i : ℕ) →
      (fixedP i = true ↔ ∀ π ∈ G, (∀ k : Fin n, (k : ℕ) < 3 → π k = k) → π i = i))
    {w : Fin n} (hc : IsCompletion (G : Set (Perm (Fin n))) ⟨0, by omega⟩ ⟨1, by omega⟩
      ⟨2, by omega⟩ w) :
    (List.range' 3 (n - 3)).filter fixedP = [(w : ℕ)] := by
  obtain ⟨h0, h1, h2, hfix, huniq⟩ := hc
  have hw3 : 3 ≤ (w : ℕ) := by
    by_contra hlt
    have hw := w.2
    rcases w with ⟨w, hw'⟩
    simp only [ne_eq, Fin.mk.injEq] at h0 h1 h2
    simp only at hlt
    omega
  have fixP : ∀ i : Fin n, 3 ≤ (i : ℕ) → (fixedP i = true ↔ i = w) := by
    intro i hi
    rw [hfixed i hi]
    constructor
    · intro h
      refine huniq i (fun e => ?_) (fun e => ?_) (fun e => ?_) fun g hg g0 g1 g2 => h g hg ?_
      · rw [e] at hi; simp at hi
      · rw [e] at hi; simp at hi
      · rw [e] at hi; simp at hi
      · intro k hk
        rcases k with ⟨k, hk'⟩
        interval_cases k
        · exact g0
        · exact g1
        · exact g2
    · rintro rfl π hπ hk
      exact hfix π hπ (hk _ (by simp)) (hk _ (by simp)) (hk _ (by simp))
  apply eq_singleton_of_nodup ((List.nodup_range' ..).filter _)
  · intro x hx
    rw [List.mem_filter, List.mem_range'_1] at hx
    have hxn : x < n := by omega
    exact congrArg Fin.val ((fixP ⟨x, hxn⟩ (by simp; omega)).1 hx.2)
  · rw [List.mem_filter, List.mem_range'_1]
    exact ⟨⟨hw3, by have := w.2; omega⟩, (fixP w hw3).2 rfl⟩

/-! ### Step 3: the completion table from the orbits on `4`-tuples -/

/-- The injective `4`-tuple `(a, b, c, w)`. -/
def quadEmb (a b c w : Fin n) (h : [a, b, c, w].Nodup) : Fin 4 ↪ Fin n :=
  ⟨![a, b, c, w], by
    intro i j hij
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true] at h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩

/-- Some tuple of `B` is `(a, b, c, w)`. -/
def inBlock4 (B : List (Fin 4 ↪ Fin n)) (a b c w : Fin n) : Bool :=
  B.any fun x => decide (x 0 = a ∧ x 1 = b ∧ x 2 = c ∧ x 3 = w)

/-- `(a, b, c, w)` lies in the orbit of `(z₀, z₁, z₂, w₀)`, read off the orbit list. -/
def sameOrb4 (o4 : List (List (Fin 4 ↪ Fin n))) (z₀ z₁ z₂ w₀ a b c w : Fin n) : Bool :=
  o4.any fun B => inBlock4 B z₀ z₁ z₂ w₀ && inBlock4 B a b c w

/-- **The completion table**: `w(a, b, c)` is the label `w` with `(a, b, c, w)` in the orbit of
`(z₀, z₁, z₂, w₀)` (`z₀` if there is none). -/
def complTable (o4 : List (List (Fin 4 ↪ Fin n))) (z₀ z₁ z₂ w₀ a b c : Fin n) : Fin n :=
  ((List.finRange n).find? fun w => sameOrb4 o4 z₀ z₁ z₂ w₀ a b c w).getD z₀

theorem isCompletion_complTable (G : Subgroup (Perm (Fin n)))
    (h3 : IsMultiplyPretransitive G (Fin n) 3) (o4 : List (List (Fin 4 ↪ Fin n)))
    (hspec : ∀ x y : Fin 4 ↪ Fin n,
      ((∃ B ∈ o4, x ∈ B ∧ y ∈ B) ↔ ∃ π ∈ G, x.trans π.toEmbedding = y))
    {z₀ z₁ z₂ w₀ : Fin n} (h01 : z₀ ≠ z₁) (h12 : z₁ ≠ z₂) (h02 : z₀ ≠ z₂)
    (hc : IsCompletion (G : Set (Perm (Fin n))) z₀ z₁ z₂ w₀) {a b c : Fin n} (hab : a ≠ b)
    (hbc : b ≠ c) (hac : a ≠ c) :
    IsCompletion (G : Set (Perm (Fin n))) a b c (complTable o4 z₀ z₁ z₂ w₀ a b c) := by
  obtain ⟨π, hπ, π0, π1, π2⟩ := three_trans_apply h3 h01 h12 h02 hab hbc hac
  have hcπ : IsCompletion (G : Set (Perm (Fin n))) a b c (π w₀) := by
    have := hc.map G hπ
    rwa [π0, π1, π2] at this
  have hsame : ∀ w, sameOrb4 o4 z₀ z₁ z₂ w₀ a b c w = true ↔ w = π w₀ := by
    intro w
    simp only [sameOrb4, inBlock4, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨B, hB, ⟨x, hx, x0, x1, x2, x3⟩, ⟨y, hy, y0, y1, y2, y3⟩⟩
      obtain ⟨π', hπ', hxy⟩ := (hspec x y).1 ⟨B, hB, hx, hy⟩
      have e : ∀ i, π' (x i) = y i := fun i => by rw [← hxy]; rfl
      have hfix : ((π : Perm (Fin n))⁻¹ * π') w₀ = w₀ := by
        refine hc.2.2.2.1 _ (G.mul_mem (G.inv_mem hπ) hπ') ?_ ?_ ?_
        · rw [Perm.mul_apply, ← x0, e, y0, x0, ← π0, perm_inv_apply_self]
        · rw [Perm.mul_apply, ← x1, e, y1, x1, ← π1, perm_inv_apply_self]
        · rw [Perm.mul_apply, ← x2, e, y2, x2, ← π2, perm_inv_apply_self]
      rw [Perm.mul_apply, Perm.inv_eq_iff_eq] at hfix
      rw [← y3, ← e, x3, hfix]
    · rintro rfl
      have hnd : [z₀, z₁, z₂, w₀].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨h01, h02, Ne.symm hc.1⟩, ⟨h12, Ne.symm hc.2.1⟩, Ne.symm hc.2.2.1⟩
      have hnd' : [a, b, c, π w₀].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hab, hac, Ne.symm hcπ.1⟩, ⟨hbc, Ne.symm hcπ.2.1⟩, Ne.symm hcπ.2.2.1⟩
      let x := quadEmb z₀ z₁ z₂ w₀ hnd
      let y := quadEmb a b c (π w₀) hnd'
      obtain ⟨B, hB, hx, hy⟩ := (hspec x y).2 ⟨π, hπ, by
        ext i
        fin_cases i
        · exact congrArg Fin.val π0
        · exact congrArg Fin.val π1
        · exact congrArg Fin.val π2
        · rfl⟩
      exact ⟨B, hB, ⟨x, hx, rfl, rfl, rfl, rfl⟩, ⟨y, hy, rfl, rfl, rfl, rfl⟩⟩
  have hfind : (List.finRange n).find? (fun w => sameOrb4 o4 z₀ z₁ z₂ w₀ a b c w) = some (π w₀) := by
    cases h : (List.finRange n).find? (fun w => sameOrb4 o4 z₀ z₁ z₂ w₀ a b c w) with
    | none =>
      exfalso
      have := List.find?_eq_none.1 h (π w₀) (List.mem_finRange _)
      rw [(hsame _).2 rfl] at this
      exact this rfl
    | some w =>
      have := List.find?_some h
      rw [(hsame w).1 this]
  unfold complTable
  rw [hfind]
  exact hcπ

end GaloisGroups.E2E
