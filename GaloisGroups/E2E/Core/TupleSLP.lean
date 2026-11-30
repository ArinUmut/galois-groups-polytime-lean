import Mathlib
import GaloisGroups.E2E.Core.SymSLP
import GaloisGroups.E2E.Core.TupleExpr

/-!
# Straight-line programs for linear forms and tuples

* `linSLP ts` computes `Σ_k a_k X_{v_k}` for `ts = [(a_0, v_0), …]` with `4 |ts| + 1` gates
  (`eval_linSLP`, `relabel_linSLP`, `size_linSLP`, `deg_linSLP_le`);
* `tupleSLP c x = linSLP [(c^i, x_i)]_i` computes `θ_{c,x} = Σ_i c^i α_{x_i}`
  (`slpVal_tupleSLP`: it is the value of `tupleExpr c x`).
-/

namespace GaloisGroups.E2E.Core

open Polynomial GaloisGroups GaloisGroups.E2E

variable {n : ℕ}

/-- The gates of a linear form, the accumulated sum before term `k` sitting at position `4k`. -/
def linGates : List (ℤ × Fin n) → ℕ → List (SLPGate n)
  | [], _ => []
  | (a, v) :: ts, k => .const a :: .var v :: .mul (4 * k + 1) (4 * k + 2) ::
      .add (4 * k) (4 * k + 3) :: linGates ts (k + 1)

/-- **The linear form `Σ_k a_k X_{v_k}`.** -/
def linSLP (ts : List (ℤ × Fin n)) : SLP n := ⟨.const 0 :: linGates ts 0⟩

theorem slpScan_append {α : Type*} (step : List α → SLPGate n → α) (gs₁ gs₂ : List (SLPGate n))
    (acc : List α) : slpScan step (gs₁ ++ gs₂) acc = slpScan step gs₂ (slpScan step gs₁ acc) := by
  induction gs₁ generalizing acc with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, slpScan_cons, ih]

section Eval

variable {R : Type*} [CommRing R] (x : Fin n → R)

theorem scan_block (a : ℤ) (v : Fin n) (k : ℕ) (vs : List R) (h : vs.length = 4 * k + 1) :
    slpScan (fun vs g => g.eval x vs)
        [.const a, .var v, .mul (4 * k + 1) (4 * k + 2), .add (4 * k) (4 * k + 3)] vs =
      vs ++ [(a : R), x v, (a : R) * x v, vs.getD (4 * k) 0 + (a : R) * x v] := by
  simp only [slpScan_cons, slpScan_nil]
  have e1 : SLPGate.eval x vs (.const a) = (a : R) := rfl
  have e2 : SLPGate.eval x (vs ++ [(a : R)]) (.var v) = x v := rfl
  have e3 : SLPGate.eval x (vs ++ [(a : R)] ++ [x v]) (.mul (4 * k + 1) (4 * k + 2)) =
      (a : R) * x v := by
    show (vs ++ [(a : R)] ++ [x v]).getD (4 * k + 1) 0 * (vs ++ [(a : R)] ++ [x v]).getD (4 * k + 2) 0
      = _
    have hl : (vs ++ [(a : R)] ++ [x v]).length = 4 * k + 3 := by simp [h]
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    have i1 : (vs ++ [(a : R)] ++ [x v])[4 * k + 1]'(by omega) = a := by
      rw [List.getElem_append_left (by simp [h]), List.getElem_append_right (by omega)]
      simp [h]
    have i2 : (vs ++ [(a : R)] ++ [x v])[4 * k + 2]'(by omega) = x v := by
      rw [List.getElem_append_right (by simp [h])]
      simp [h]
    rw [i1, i2]
  rw [e1, e2, e3]
  have e4 : SLPGate.eval x (vs ++ [(a : R)] ++ [x v] ++ [(a : R) * x v]) (.add (4 * k) (4 * k + 3)) =
      vs.getD (4 * k) 0 + (a : R) * x v := by
    show (vs ++ [(a : R)] ++ [x v] ++ [(a : R) * x v]).getD (4 * k) 0 +
      (vs ++ [(a : R)] ++ [x v] ++ [(a : R) * x v]).getD (4 * k + 3) 0 = _
    have hl : (vs ++ [(a : R)] ++ [x v] ++ [(a : R) * x v]).length = 4 * k + 4 := by simp [h]
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    have i1 : (vs ++ [(a : R)] ++ [x v] ++ [(a : R) * x v])[4 * k]'(by omega) = vs.getD (4 * k) 0 := by
      rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, h]; omega),
        List.getElem_append_left (by simp only [List.length_append, List.length_singleton, h]; omega),
        List.getElem_append_left (by omega), List.getD_eq_getElem _ _ (by omega)]
    have i2 : (vs ++ [(a : R)] ++ [x v] ++ [(a : R) * x v])[4 * k + 3]'(by omega) = (a : R) * x v := by
      rw [List.getElem_append_right (by simp [h])]
      simp [h]
    rw [i1, i2]
  rw [e4]
  simp

theorem scan_linGates : ∀ (ts : List (ℤ × Fin n)) (k : ℕ) (vs : List R), vs.length = 4 * k + 1 →
    (slpScan (fun vs g => g.eval x vs) (linGates ts k) vs).length = 4 * (k + ts.length) + 1 ∧
      (slpScan (fun vs g => g.eval x vs) (linGates ts k) vs).getD (4 * (k + ts.length)) 0 =
        vs.getD (4 * k) 0 + (ts.map fun p => (p.1 : R) * x p.2).sum
  | [], k, vs, h => by simp [linGates, h]
  | (a, v) :: ts, k, vs, h => by
    have hg : linGates ((a, v) :: ts) k =
        [.const a, .var v, .mul (4 * k + 1) (4 * k + 2), .add (4 * k) (4 * k + 3)] ++
          linGates ts (k + 1) := rfl
    rw [hg, slpScan_append, scan_block x a v k vs h]
    set vs₄ := vs ++ [(a : R), x v, (a : R) * x v, vs.getD (4 * k) 0 + (a : R) * x v]
    have hl4 : vs₄.length = 4 * (k + 1) + 1 := by simp [vs₄, h]; ring
    have ih := scan_linGates ts (k + 1) vs₄ hl4
    have hS : vs₄.getD (4 * (k + 1)) 0 = vs.getD (4 * k) 0 + (a : R) * x v := by
      simp only [vs₄]
      rw [List.getD_append_right _ _ _ _ (by omega), h, show 4 * (k + 1) - (4 * k + 1) = 3 by omega]
      rfl
    refine ⟨by rw [ih.1]; simp; ring, ?_⟩
    rw [show 4 * (k + ((a, v) :: ts).length) = 4 * (k + 1 + ts.length) by simp; ring, ih.2, hS]
    simp only [List.map_cons, List.sum_cons]
    ring
theorem eval_linSLP (ts : List (ℤ × Fin n)) :
    (linSLP ts).eval x = (ts.map fun p => (p.1 : R) * x p.2).sum := by
  unfold SLP.eval SLP.values linSLP
  rw [slpScan_cons]
  have h0 : SLPGate.eval x ([] : List R) (.const 0) = ((0 : ℤ) : R) := rfl
  rw [h0, List.nil_append]
  obtain ⟨h1, h2⟩ := scan_linGates x ts 0 [((0 : ℤ) : R)] (by simp)
  rw [getLastD_eq_getD, h1, show 4 * (0 + ts.length) + 1 - 1 = 4 * (0 + ts.length) by omega, h2]
  simp

end Eval

theorem relabel_linGates {m : ℕ} (π : Fin n → Fin m) :
    ∀ (ts : List (ℤ × Fin n)) (k : ℕ),
      (linGates ts k).map (SLPGate.relabel π) = linGates (ts.map fun p => (p.1, π p.2)) k
  | [], _ => rfl
  | (a, v) :: ts, k => by
    simp only [linGates, List.map_cons, SLPGate.relabel, relabel_linGates π ts (k + 1)]

theorem relabel_linSLP {m : ℕ} (ts : List (ℤ × Fin n)) (π : Fin n → Fin m) :
    (linSLP ts).relabel π = linSLP (ts.map fun p => (p.1, π p.2)) := by
  simp only [linSLP, SLP.relabel, List.map_cons, SLPGate.relabel, relabel_linGates]

/-! ### Size and degree -/

theorem length_linGates : ∀ (ts : List (ℤ × Fin n)) (k : ℕ), (linGates ts k).length = 4 * ts.length
  | [], _ => rfl
  | (a, v) :: ts, k => by simp [linGates, length_linGates ts (k + 1)]; ring

theorem constBits_linGates : ∀ (ts : List (ℤ × Fin n)) (k : ℕ),
    ((linGates ts k).map SLPGate.constBits).sum = (ts.map fun p => bitLen p.1).sum
  | [], _ => rfl
  | (a, v) :: ts, k => by
    simp [linGates, SLPGate.constBits, constBits_linGates ts (k + 1)]

theorem size_linSLP (ts : List (ℤ × Fin n)) :
    (linSLP ts).size = 4 * ts.length + 2 + (ts.map fun p => bitLen p.1).sum := by
  simp only [SLP.size, linSLP, List.length_cons, List.map_cons, List.sum_cons, length_linGates,
    constBits_linGates, SLPGate.constBits]
  simp [bitLen]
  ring

theorem deg_block (k : ℕ) (a : ℤ) (v : Fin n) (es : List ℕ) (h : es.length = 4 * k + 1) :
    slpScan (fun es g => g.deg es)
        [.const a, .var v, .mul (4 * k + 1) (4 * k + 2), .add (4 * k) (4 * k + 3)] es =
      es ++ [1, 1, 2, max (es.getD (4 * k) 0) 2 + 1] := by
  simp only [slpScan_cons, slpScan_nil, SLPGate.deg]
  simp [getD_snoc, h, List.getElem?_append_left (show 4 * k < es.length by omega)]

theorem degs_linGates : ∀ (ts : List (ℤ × Fin n)) (k : ℕ) (es : List ℕ), es.length = 4 * k + 1 →
    (∀ d ∈ es, d ≤ k + 2) → ∀ d ∈ slpScan (fun es g => g.deg es) (linGates ts k) es,
      d ≤ k + ts.length + 2
  | [], k, es, _, h => by simpa [linGates] using h
  | (a, v) :: ts, k, es, hl, h => by
    have hg : linGates ((a, v) :: ts) k =
        [.const a, .var v, .mul (4 * k + 1) (4 * k + 2), .add (4 * k) (4 * k + 3)] ++
          linGates ts (k + 1) := rfl
    rw [hg, slpScan_append, deg_block k a v es hl]
    intro d hd
    have hlast : es.getD (4 * k) 0 ≤ k + 2 := by
      by_cases hi : 4 * k < es.length
      · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; omega
    have := degs_linGates ts (k + 1) _ (by simp [hl]; ring) (by
      intro d' hd'
      simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hd'
      rcases hd' with hd' | rfl | rfl | rfl | rfl
      · have := h d' hd'; omega
      · omega
      · omega
      · omega
      · omega) d hd
    simp only [List.length_cons]
    omega

theorem deg_linSLP_le (ts : List (ℤ × Fin n)) : (linSLP ts).deg ≤ ts.length + 2 := by
  unfold SLP.deg SLP.degs linSLP
  simp only [slpScan_cons, SLPGate.deg, List.nil_append]
  refine foldr_max_le fun d hd => ?_
  have := degs_linGates ts 0 [1] (by simp) (by simp) d hd
  omega

/-! ### Tuples -/

/-- `θ_{c,x} = Σ_i c^i X_{x_i}` as a straight-line program. -/
def tupleSLP {t : ℕ} (c : ℕ) (x : Fin t ↪ Fin n) : SLP n :=
  linSLP (List.ofFn fun i : Fin t => ((c : ℤ) ^ (i : ℕ), x i))

theorem eval_tupleSLP {R : Type*} [CommRing R] {t : ℕ} (c : ℕ) (x : Fin t ↪ Fin n)
    (y : Fin n → R) : (tupleSLP c x).eval y = ∑ i : Fin t, (c : R) ^ (i : ℕ) * y (x i) := by
  rw [tupleSLP, eval_linSLP, List.map_ofFn, List.sum_ofFn]
  simp

theorem slpVal_tupleSLP {f : ℤ[X]} (ℓ : Labelling f) {t : ℕ} (c : ℕ)
    (x : Fin t ↪ Fin f.natDegree) : slpVal ℓ (tupleSLP c x) = exprVal ℓ (tupleExpr c x) := by
  rw [slpVal, eval_tupleSLP, exprVal_tupleExpr]

theorem slpVal_relabel_tupleSLP {f : ℤ[X]} (ℓ : Labelling f) {t : ℕ} (c : ℕ)
    (x : Fin t ↪ Fin f.natDegree) (π : Equiv.Perm (Fin f.natDegree)) :
    slpVal ℓ ((tupleSLP c x).relabel π) = slpVal ℓ (tupleSLP c (tupleAct π x)) := by
  rw [slpVal_relabel, eval_tupleSLP, slpVal, eval_tupleSLP]
  rfl

/-- A bound for the exponent `slpΔ` of the tuple programs. -/
def tΔ (t c : ℕ) : ℕ := (4 * t + 2 + t * (t * bitLen (c : ℤ) + 2) + 1) ^ 2 * (t + 3) + 1

theorem size_tupleSLP_le {t : ℕ} (c : ℕ) (x : Fin t ↪ Fin n) :
    (tupleSLP c x).size ≤ 4 * t + 2 + t * (t * bitLen (c : ℤ) + 2) := by
  rw [tupleSLP, size_linSLP, List.length_ofFn, List.map_ofFn, List.sum_ofFn]
  have : ∀ i : Fin t, bitLen ((c : ℤ) ^ (i : ℕ)) ≤ t * bitLen (c : ℤ) + 2 := fun i => by
    have h1 := bitLen_pow_le (c : ℤ) i
    have h2 : (i : ℕ) * bitLen (c : ℤ) ≤ t * bitLen (c : ℤ) := Nat.mul_le_mul_right _ i.2.le
    omega
  have hs := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin t))) => this i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  simp only [Function.comp_def]
  omega

theorem deg_tupleSLP_le {t : ℕ} (c : ℕ) (x : Fin t ↪ Fin n) : (tupleSLP c x).deg ≤ t + 2 := by
  have := deg_linSLP_le (List.ofFn fun i : Fin t => ((c : ℤ) ^ (i : ℕ), x i))
  rwa [List.length_ofFn] at this

theorem slpΔ_tupleSLP_le {t : ℕ} (c : ℕ) (x : Fin t ↪ Fin n) : slpΔ (tupleSLP c x) ≤ tΔ t c := by
  unfold slpΔ tΔ
  have h1 := Nat.pow_le_pow_left (Nat.add_le_add_right (size_tupleSLP_le c x) 1) 2
  have h2 := Nat.mul_le_mul h1 (show (tupleSLP c x).deg + 1 ≤ t + 3 by
    have := deg_tupleSLP_le c x; omega)
  omega

theorem slpMeasure_tupleSLP_le {t : ℕ} (c : ℕ) (x : Fin t ↪ Fin n) :
    slpMeasure (tupleSLP c x) ≤ 4 * t + 2 + t * (t * bitLen (c : ℤ) + 2) + (t + 2) := by
  have := size_tupleSLP_le c x
  have := deg_tupleSLP_le c x
  unfold slpMeasure; omega

end GaloisGroups.E2E.Core