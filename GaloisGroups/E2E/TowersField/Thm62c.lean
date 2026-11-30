import Mathlib
import GaloisGroups.E2E.TowersField.SqTestNF
import GaloisGroups.E2E.TowersField.Thm62
import GaloisGroups.E2E.Towers.H1Layers

/-!
# Theorem 6.2 (c): the layer scan (plan items G.11, G.12)

Assume `G_{r-1} = W_{r-1}` and `R_r ≠ 0`, so `R_r = V_{j*}` (`thm62a_tower`). The program tests
`V_j ⊆ R_r` for `j = 2, 3, …` and returns the last `j` that passes: `j* = dim R_r`, hence
`|G_r| = |W_{r-1}| 2^{2^{r-1} - j*}`.

* `scanLayers test f cur`: the scan (one test per step, at most `f` steps); `run_scanLayers`.
* `layerTest data j`: the unconditional test of Theorem 6.2 (b), (c): `data j` presents `F_S` and the
  `2^{t_S}` elements `γ_S ∏ θ_i^{e_i}`, and the test is `2^{t_S}` square tests in `F_S`
  (`squareTestNF`). The data subroutine is specified by `LayerDataOK` (correct presentation:
  `γ_S ∈ Θ_S` iff one of the elements is a square in `F_S`; a contract for WP-1/WP-9).
* `thm62c_run`: the program returns `dim R_r` and `|G_r|`.
* `thm62c_cost`: cost `≤ K · j_max · 2^t · (s + 2)^K` with `t` the bound on `t_S`
  (`thm62c_tS_bound`: `t_S = O_C(r log r)` for `j ≤ C r + 1`), the unconditional bound.
* `thm62c_cost_qrh`: with a layer test of cost polynomial in `2^r` and the input size (the symbol test
  of the paper under QRH), the scan costs `≤ K j_max (2^r + s + 2)^K`.
* `fieldS_degree_le`: the fields `F_S` of the scan have degree `≤ 2^{2^k - 1} ≤ 2^{2 C r}`, polynomial in
  `2^r`.
-/

namespace GaloisGroups.E2E.TowersField

open Polynomial IntermediateField GaloisGroups GaloisGroups.E2E

/-! ### The programs -/

/-- Is one of the elements a square in `K`?

Uncharged local steps: the `if` on the Boolean answer: constant per element. -/
def anySq (K : NFData) : List (List ℚ) → GProg Bool
  | [] => pure false
  | x :: xs => do
      let b ← squareTestNF K x
      if b then pure true else anySq K xs

/-- Layer data: a presentation of `F_S` and the candidate elements `γ_S ∏ θ_i^{e_i}`. -/
abbrev LayerData : Type := ℕ → GProg (NFData × List (List ℚ))

/-- **The test `V_j ⊆ R_r`** (Theorem 6.2 (b)): square tests in `F_S`.

Uncharged local steps: constant-size bookkeeping only. -/
def layerTest (data : LayerData) (j : ℕ) : GProg Bool := do
  let p ← data j
  anySq p.1 p.2

/-- **The scan of Theorem 6.2 (c)**: starting from `cur`, test `cur + 1`, `cur + 2`, … for at most
`f` steps and return the last index that passed.

Uncharged local steps: the `if` on the Boolean answer and `cur + 1`: constant per step. -/
def scanLayers (test : ℕ → GProg Bool) : ℕ → ℕ → GProg ℕ
  | 0, cur => pure cur
  | f + 1, cur => do
      let b ← test (cur + 1)
      if b then scanLayers test f (cur + 1) else pure cur

/-- **Theorem 6.2 (c), the program**: `dim R_r` and `|G_r| = 2^{2^{n}-1} 2^{2^{n} - dim R_r}` for the
top level `n = r - 1`, scanning `j ≤ j_max`.

Uncharged local steps: computing `2 ^ (2 ^ n - 1) * 2 ^ (2 ^ n - j*)` (`O(2^n)` bits). -/
def thm62cProg (test : ℕ → GProg Bool) (n jmax : ℕ) : GProg (ℕ × ℕ) := do
  let js ← scanLayers test (jmax - 1) 1
  pure (js, 2 ^ (2 ^ n - 1) * 2 ^ (2 ^ n - js))

/-! ### Run and cost of the generic pieces -/

theorem run_anySq {O : GOracle} (hO : Level0Spec O) {K : NFData} (hK : K.Valid)
    (xs : List (List ℚ)) :
    (anySq K xs).run O = true ↔
      ∃ x ∈ xs, ∃ y : K.field, y ^ 2 = ⟨eltVal K x, eltVal_mem K x⟩ := by
  induction xs with
  | nil => simp [anySq]
  | cons x xs ih =>
    simp only [anySq, Prog.run_bind]
    by_cases hb : (squareTestNF K x).run O = true
    · rw [hb]
      simp only [if_true, Prog.run_pure', true_iff]
      exact ⟨x, by simp, (squareTestNF_correct hO hK x).1 hb⟩
    · rw [Bool.not_eq_true] at hb
      rw [hb]
      simp only [Bool.false_eq_true, if_false, ih, List.mem_cons]
      constructor
      · rintro ⟨x', hx', hy⟩; exact ⟨x', Or.inr hx', hy⟩
      · rintro ⟨x', hx' | hx', hy⟩
        · subst hx'
          rw [← squareTestNF_correct hO hK, hb] at hy
          exact absurd hy (by decide)
        · exact ⟨x', hx', hy⟩

theorem cost_anySq {O : GOracle} (K : NFData) (xs : List (List ℚ)) {c : ℕ}
    (hc : ∀ x ∈ xs, O.cost (.factorNF K (sqPoly x)) ≤ c) : (anySq K xs).cost O ≤ xs.length * c := by
  induction xs with
  | nil => simp [anySq]
  | cons x xs ih =>
    simp only [anySq, Prog.cost_bind, List.length_cons]
    have h1 : (squareTestNF K x).cost O ≤ c := by
      simp only [squareTestNF, Prog.cost_bind, Prog.cost_ask, Prog.cost_pure', add_zero]
      exact hc x (by simp)
    have h2 := ih fun x' hx' => hc x' (by simp [hx'])
    split_ifs
    · simp only [Prog.cost_pure']; nlinarith
    · nlinarith

theorem run_scanLayers (test : ℕ → GProg Bool) (O : GOracle) (jstar : ℕ) :
    ∀ f cur, cur ≤ jstar →
      (∀ j, cur < j → j ≤ cur + f → j ≤ jstar + 1 → ((test j).run O = true ↔ j ≤ jstar)) →
      (scanLayers test f cur).run O = min jstar (cur + f) := by
  intro f
  induction f with
  | zero => intro cur hc _; simp [scanLayers, min_eq_right hc]
  | succ f ih =>
    intro cur hc ht
    simp only [scanLayers, Prog.run_bind]
    have hb := ht (cur + 1) (by omega) (by omega) (by omega)
    by_cases h : cur + 1 ≤ jstar
    · rw [hb.2 h, if_pos rfl, ih (cur + 1) h fun j h1 h2 h3 => ht j (by omega) (by omega) h3]
      congr 1; omega
    · have hf : (test (cur + 1)).run O = false := by
        rw [← Bool.not_eq_true]; exact fun h' => h (hb.1 h')
      rw [hf]
      simp only [Bool.false_eq_true, if_false, Prog.run_pure']
      omega

theorem cost_scanLayers (test : ℕ → GProg Bool) (O : GOracle) {c : ℕ}
    (hc : ∀ j, (test j).cost O ≤ c) : ∀ f cur, (scanLayers test f cur).cost O ≤ f * c := by
  intro f
  induction f with
  | zero => intro cur; simp [scanLayers]
  | succ f ih =>
    intro cur
    simp only [scanLayers, Prog.cost_bind]
    split_ifs
    · have := ih (cur + 1); have := hc (cur + 1); nlinarith
    · simp only [Prog.cost_pure']; have := hc (cur + 1); nlinarith

/-! ### Theorem 6.2 (c) on the tower -/

namespace QTower

section Tower

variable {F L : Type*} [Field F] [CharZero F] [Field L] [Algebra F L] {r : ℕ} (T : QTower F L r)
  [Normal F L] [FiniteDimensional F L] [IsGalois F L]

/-- A correct test of `V_j ⊆ R_{n+1}`, given `V_{j-1} ⊆ R_{n+1}` (Theorem 6.2 (b)). -/
def LayerTestOK (test : ℕ → GProg Bool) (O : GOracle) (n : ℕ) (hn : n < r) : Prop :=
  ∀ j, 2 ≤ j → j ≤ 2 ^ n → Vspan n (j - 1) ≤ T.relMod n hn →
    ((test j).run O = true ↔ Vspan n j ≤ T.relMod n hn)

/-- **Contract for the layer data** (requested from WP-1/WP-9): `data j` is a valid presentation of
`F_S` together with elements whose squares in `F_S` detect `γ_S ∈ Θ_S`, i.e. `V_j ⊆ R_{n+1}`. -/
def LayerDataOK (data : LayerData) (O : GOracle) (n : ℕ) (hn : n < r) : Prop :=
  ∀ j, 2 ≤ j → j ≤ 2 ^ n → Vspan n (j - 1) ≤ T.relMod n hn →
    ((data j).run O).1.Valid ∧
      ((∃ x ∈ ((data j).run O).2, ∃ y : ((data j).run O).1.field,
          y ^ 2 = ⟨eltVal _ x, eltVal_mem _ x⟩) ↔ Vspan n j ≤ T.relMod n hn)

theorem layerTest_ok {O : GOracle} (hO : Level0Spec O) {data : LayerData} {n : ℕ} {hn : n < r}
    (h : T.LayerDataOK data O n hn) : T.LayerTestOK (layerTest data) O n hn := by
  intro j hj1 hj2 hV
  obtain ⟨hK, hiff⟩ := h j hj1 hj2 hV
  simp only [layerTest, Prog.run_bind]
  rw [run_anySq hO hK, hiff]

/-- **Theorem 6.2 (c), correctness.** If `G_n = W_n`, `R_{n+1} ≠ 0` and `dim R_{n+1} ≤ j_max ≤ 2^n`,
the scan with a correct layer test returns `dim R_{n+1}` and `|G_{n+1}| = [L_{n+1} : F]`. -/
theorem thm62c_run {test : ℕ → GProg Bool} {O : GOracle} {n : ℕ} (hn : n < r)
    (hmax : T.IsMaximalLevel n) (hne : T.relMod n hn ≠ ⊥) {jmax : ℕ}
    (hdim : Module.finrank (ZMod 2) (T.relMod n hn) ≤ jmax) (hjmax : jmax ≤ 2 ^ n)
    (htest : T.LayerTestOK test O n hn) :
    (thm62cProg test n jmax).run O =
      (Module.finrank (ZMod 2) (T.relMod n hn), Module.finrank F (T.Lc (n + 1))) := by
  obtain ⟨h1R, hR, hord⟩ := T.thm62a_tower n hn hmax hne
  set js := Module.finrank (ZMod 2) (T.relMod n hn)
  have hjs2 : js ≤ 2 ^ n := by
    have := Submodule.finrank_le (T.relMod n hn)
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
  have hscan : (scanLayers test (jmax - 1) 1).run O = js := by
    rw [run_scanLayers test O js (jmax - 1) 1 h1R]
    · omega
    · intro j h1 h2 h3
      have hj2 : j ≤ 2 ^ n := by omega
      have hV : Vspan n (j - 1) ≤ T.relMod n hn := by
        rw [hR]; exact Vspan_mono (by omega)
      rw [htest j (by omega) hj2 hV]
      constructor
      · intro hle
        rw [hR] at hle
        have := Submodule.finrank_mono hle
        rwa [finrank_Vspan_of_le hj2, finrank_Vspan_of_le hjs2] at this
      · intro hle
        rw [hR]; exact Vspan_mono hle
  simp only [thm62cProg, Prog.run_bind, hscan, Prog.run_pure']
  rw [hord, card_wreathW]

/-- **Theorem 6.2 (c), unconditional cost**: `2^t` square tests per layer, `t` the bound on `t_S`. -/
theorem thm62c_cost {O : GOracle} (hO : Level0Spec O) {data : LayerData} {K t sz : ℕ}
    (hdata : ∀ j, (data j).cost O ≤ K * 2 ^ t * (sz + 2) ^ K ∧
      ((data j).run O).2.length ≤ 2 ^ t ∧
      ∀ x ∈ ((data j).run O).2, ((data j).run O).1.size + (sqPoly x).size ≤ K * (sz + 2) ^ K) :
    ∃ K' : ℕ, ∀ n jmax, (thm62cProg (layerTest data) n jmax).cost O ≤
      K' * jmax * 2 ^ t * (sz + 2) ^ K' := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  set A := K + K₀ * (K + 2) ^ K₀
  set E := K + K * K₀
  refine ⟨A + E, fun n jmax => ?_⟩
  set S := sz + 2
  have hS : 1 ≤ S := by omega
  have htest : ∀ j, (layerTest data j).cost O ≤ 2 ^ t * (A * S ^ E) := by
    intro j
    obtain ⟨hc, hl, hs⟩ := hdata j
    simp only [layerTest, Prog.cost_bind]
    have hq : ∀ x ∈ ((data j).run O).2,
        O.cost (.factorNF ((data j).run O).1 (sqPoly x)) ≤ K₀ * ((K + 2) * S ^ K) ^ K₀ := by
      intro x hx
      refine (hK₀ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
      have := hs x hx
      have hSK : 1 ≤ S ^ K := Nat.one_le_pow _ _ hS
      change ((data j).run O).1.size + (sqPoly x).size + 2 ≤ _
      nlinarith
    have ha := cost_anySq _ _ hq
    have hS1 : S ^ K ≤ S ^ E := Nat.pow_le_pow_right hS (Nat.le_add_right _ _)
    have hS2 : (S ^ K) ^ K₀ ≤ S ^ E := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right hS (Nat.le_add_left _ _)
    calc (data j).cost O + (anySq ((data j).run O).1 ((data j).run O).2).cost O
        ≤ K * 2 ^ t * S ^ K + 2 ^ t * (K₀ * ((K + 2) * S ^ K) ^ K₀) :=
          Nat.add_le_add hc (ha.trans (Nat.mul_le_mul_right _ hl))
      _ = 2 ^ t * (K * S ^ K + K₀ * (K + 2) ^ K₀ * (S ^ K) ^ K₀) := by rw [mul_pow]; ring
      _ ≤ 2 ^ t * (K * S ^ E + K₀ * (K + 2) ^ K₀ * S ^ E) := by gcongr
      _ = 2 ^ t * (A * S ^ E) := by ring
  have hscan := cost_scanLayers (layerTest data) O htest (jmax - 1) 1
  simp only [thm62cProg, Prog.cost_bind, Prog.cost_pure', add_zero]
  calc (scanLayers (layerTest data) (jmax - 1) 1).cost O ≤ (jmax - 1) * (2 ^ t * (A * S ^ E)) := hscan
    _ ≤ jmax * (2 ^ t * (A * S ^ E)) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ = A * jmax * 2 ^ t * S ^ E := by ring
    _ ≤ (A + E) * jmax * 2 ^ t * S ^ (A + E) := by
        gcongr
        · omega
        · exact Nat.le_add_left _ _

/-- **Theorem 6.2 (c) under QRH, cost**: with a layer test of cost polynomial in `2^n` and the input
size (the symbol test of the paper), the scan costs `≤ K j_max (2^n + s + 2)^K`. -/
theorem thm62c_cost_qrh {O : GOracle} {test : ℕ → GProg Bool} {K sz n : ℕ}
    (htest : ∀ j, (test j).cost O ≤ K * (2 ^ n + sz + 2) ^ K) (jmax : ℕ) :
    (thm62cProg test n jmax).cost O ≤ jmax * (K * (2 ^ n + sz + 2) ^ K) := by
  simp only [thm62cProg, Prog.cost_bind, Prog.cost_pure', add_zero]
  exact (cost_scanLayers test O htest (jmax - 1) 1).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

end Tower

end QTower

/-- **The degree of the fields of the scan.** For `2 ≤ j ≤ C r + 1` and `k = ⌈log₂ j⌉`, the field `F_S`
has degree `≤ 2^{2^k - 1}` (`finrank_fieldS_le`), and `2^k - 1 ≤ 2 C r`: so `[F_S : ℚ] ≤ (2^r)^{2C}`,
polynomial in `2^r`. -/
theorem fieldS_degree_le {j C r : ℕ} (hj : 2 ≤ j) (hjC : j ≤ C * r + 1) :
    2 ^ (2 ^ Nat.clog 2 j - 1) ≤ (2 ^ r) ^ (2 * C) := by
  obtain ⟨-, h2⟩ := thm62c_two_pow_lt hj
  rw [← pow_mul]
  have hm : r * (2 * C) = 2 * (C * r) := by ring
  exact Nat.pow_le_pow_right (by norm_num) (by rw [hm]; omega)

end GaloisGroups.E2E.TowersField
