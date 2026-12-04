import Mathlib
import GaloisGroups.E2E.Interface.Computable
import GaloisGroups.E2E.Core.SymSLP

/-!
# Shared-DAG Computable SLP Primitives for `GiantCoreTree`

This module implements the shared-DAG straight-line program constructors used by `GiantCoreSLP`
(`slpConstOne`, `slpAddConstMul`, `blockProdAtSLP`, `emitBlockProds`, `hornerFromIdxs`,
`vdmFromIdxs`, `prodShiftSLP` — all verified `#assert_computable`) together with their exact
well-formedness, ring-evaluation semantics, gate-count, degree, and bit-size bounds.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E

section SharedDAGCore

variable {n : ℕ}

/-- Shift all gate references in an `SLPGate n` upward by `off`. -/
def SLPGate.shift (off : ℕ) : SLPGate n → SLPGate n
  | .const c => .const c
  | .var i => .var i
  | .add j k => .add (j + off) (k + off)
  | .sub j k => .sub (j + off) (k + off)
  | .mul j k => .mul (j + off) (k + off)

/-- Predicate stating that all gate references in `g` are strictly less than `m`. -/
def SLPGate.refsLt (m : ℕ) : SLPGate n → Prop
  | .const _ => True
  | .var _ => True
  | .add j k => j < m ∧ k < m
  | .sub j k => j < m ∧ k < m
  | .mul j k => j < m ∧ k < m

/-- Well-formedness of an `SLP n`: nonempty gate list and every gate only references strictly
earlier gates. -/
def SLP.WellFormed (P : SLP n) : Prop :=
  P.gates ≠ [] ∧ ∀ (m : ℕ) (hm : m < P.gates.length), P.gates[m].refsLt m

/-- info: GaloisGroups.E2E.SLPGate.shift is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.SLPGate.shift

end SharedDAGCore

end GaloisGroups.E2E

namespace GaloisGroups.E2E.Primitive

open Equiv Polynomial
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Shared-DAG computable SLP builders and well-formedness -/

section SharedDAG

variable {n : ℕ}

/-- Constant `1` straight-line program (1 gate, degree 1). -/
def slpConstOne (n : ℕ) : SLP n := ⟨[.const 1]⟩

/-- Combine two SLPs into `P₁ + μ * P₂` by shifting `P₂` onto the end of `P₁` and appending 3 gates. -/
def slpAddConstMul (P₁ P₂ : SLP n) (μ : ℤ) : SLP n :=
  let off := P₁.gates.length
  let gs₂ := P₂.gates.map (SLPGate.shift off)
  let i₁ := off - 1
  let i₂ := off + P₂.gates.length - 1
  let iμ := off + P₂.gates.length
  ⟨P₁.gates ++ gs₂ ++ [.const μ, .mul iμ i₂, .add i₁ (iμ + 1)]⟩

/-- Emit shared-DAG gates for `∏_{x ∈ xs} (t - X_x)` starting at gate index `off`.
Gate count is exact: `2 + 3 * xs.length`. Constant `t` is emitted once. -/
def emitLeafProdAux (i_t : ℕ) : List (Fin n) → ℕ → ℕ → List (SLPGate n)
  | [], _, _ => []
  | x :: xs, cur, acc =>
    [.var x, .sub i_t cur, .mul acc (cur + 1)] ++ emitLeafProdAux i_t xs (cur + 3) (cur + 2)

/-- Emit gates for `∏_{x ∈ xs} (t - X_x)` starting at gate index `off`. -/
def emitLeafProd (n : ℕ) (t : ℤ) (xs : List (Fin n)) (off : ℕ) : List (SLPGate n) :=
  [.const t, .const 1] ++ emitLeafProdAux off xs (off + 2) (off + 1)

/-- Standalone SLP for `∏_{x ∈ xs} (t - X_x)`. -/
def blockProdAtSLP (n : ℕ) (t : ℤ) (xs : List (Fin n)) : SLP n :=
  ⟨emitLeafProd n t xs 0⟩

/-- Emit all block products `s_j = ∏_{x ∈ Ls[j]} (t - X_x)` into a single shared gate list,
returning `(gates, outIdxs)` where `outIdxs[j]` is the gate index of `s_j`. -/
def emitBlockProdsAux (n : ℕ) (t : ℤ) :
    List (List (Fin n)) → List (SLPGate n) → List ℕ → List (SLPGate n) × List ℕ
  | [], gs, idxs => (gs, idxs.reverse)
  | L :: Ls, gs, idxs =>
    let gL := emitLeafProd n t L gs.length
    let gs' := gs ++ gL
    emitBlockProdsAux n t Ls gs' ((gs'.length - 1) :: idxs)

/-- Shared-DAG block products `s_0, …, s_{d-1}` at integer `t`. -/
def emitBlockProds (n : ℕ) (t : ℤ) (Ls : List (List (Fin n))) : List (SLPGate n) × List ℕ :=
  emitBlockProdsAux n t Ls [] []

/-- Horner tail gates for `∑_{j=0}^{d-1} c^j * v_j` from reversed index list `ridxs`. -/
def hornerTailGates (i_c : ℕ) : List ℕ → ℕ → ℕ → List (SLPGate n)
  | [], _, _ => []
  | idx :: rest, cur, acc =>
    [.mul acc i_c, .add cur idx] ++ hornerTailGates i_c rest (cur + 2) (cur + 1)

/-- Build `∑_{j=0}^{d-1} c^j * v_j` on top of an existing gate prefix `gs` with output indices `idxs`. -/
def hornerFromIdxs (n : ℕ) (c : ℤ) (gs : List (SLPGate n)) (idxs : List ℕ) : SLP n :=
  let i_c := gs.length
  let acc0 := gs.length + 1
  ⟨gs ++ [.const c, .const 0] ++ hornerTailGates i_c idxs.reverse (gs.length + 2) acc0⟩

/-- All ordered pairs `(idx_i, idx_j)` with `i < j` from `idxs`. -/
def orderedIndexPairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a :: tl => (tl.map fun b => (a, b)) ++ orderedIndexPairs tl

/-- Vandermonde tail gates computing `∏_{(a,b) ∈ pairs} (v_b - v_a)`. -/
def vdmTailGates : List (ℕ × ℕ) → ℕ → ℕ → List (SLPGate n)
  | [], _, _ => []
  | (a, b) :: rest, cur, acc =>
    [.sub b a, .mul acc cur] ++ vdmTailGates rest (cur + 2) (cur + 1)

/-- Build `∏_{0 ≤ i < j < d} (v_j - v_i)` on top of an existing gate prefix `gs` with output indices `idxs`. -/
def vdmFromIdxs (n : ℕ) (gs : List (SLPGate n)) (idxs : List ℕ) : SLP n :=
  let acc0 := gs.length
  ⟨gs ++ [.const 1] ++ vdmTailGates (orderedIndexPairs idxs) (gs.length + 1) acc0⟩

/-- Append shifted copies of `zs` and multiply `∏_{z ∈ zs} (t - z)`. -/
def prodShiftTail (i_t : ℕ) : List (SLP n) → ℕ → ℕ → List (SLPGate n)
  | [], _, _ => []
  | z :: rest, cur, acc =>
    let gz := z.gates.map (SLPGate.shift cur)
    let iz := cur + z.gates.length - 1
    let c1 := cur + z.gates.length
    gz ++ [.sub i_t iz, .mul acc c1] ++ prodShiftTail i_t rest (c1 + 2) (c1 + 1)

/-- Build `∏_{z ∈ zs} (t - z)` as a single shared-DAG SLP. -/
def prodShiftSLP (n : ℕ) (t : ℤ) (zs : List (SLP n)) : SLP n :=
  ⟨[.const t, .const 1] ++ prodShiftTail 0 zs 2 1⟩

/-- info: GaloisGroups.E2E.Primitive.slpConstOne is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.slpConstOne

/-- info: GaloisGroups.E2E.Primitive.slpAddConstMul is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.slpAddConstMul

/-- info: GaloisGroups.E2E.Primitive.blockProdAtSLP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.blockProdAtSLP

/-- info: GaloisGroups.E2E.Primitive.emitBlockProds is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.emitBlockProds

/-- info: GaloisGroups.E2E.Primitive.hornerFromIdxs is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.hornerFromIdxs

/-- info: GaloisGroups.E2E.Primitive.vdmFromIdxs is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.vdmFromIdxs

/-- info: GaloisGroups.E2E.Primitive.prodShiftSLP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.prodShiftSLP

end SharedDAG


/-! ## 4. Exact SLP Semantics, Well-Formedness, Gate-Count, Degree, and Size Bounds -/

section SLPLemmas

variable {n : ℕ}

theorem SLPGate.eval_shift {R : Type*} [CommRing R] (x : Fin n → R) (acc vs : List R)
    (g : SLPGate n) (_href : g.refsLt vs.length) :
    (g.shift acc.length).eval x (acc ++ vs) = g.eval x vs := by
  cases g with
  | const c => rfl
  | var i => rfl
  | add j k =>
    rw [SLPGate.shift, SLPGate.eval, SLPGate.eval,
      List.getD_append_right _ _ _ _ (Nat.le_add_left _ _),
      List.getD_append_right _ _ _ _ (Nat.le_add_left _ _),
      Nat.add_sub_cancel, Nat.add_sub_cancel]
  | sub j k =>
    rw [SLPGate.shift, SLPGate.eval, SLPGate.eval,
      List.getD_append_right _ _ _ _ (Nat.le_add_left _ _),
      List.getD_append_right _ _ _ _ (Nat.le_add_left _ _),
      Nat.add_sub_cancel, Nat.add_sub_cancel]
  | mul j k =>
    rw [SLPGate.shift, SLPGate.eval, SLPGate.eval,
      List.getD_append_right _ _ _ _ (Nat.le_add_left _ _),
      List.getD_append_right _ _ _ _ (Nat.le_add_left _ _),
      Nat.add_sub_cancel, Nat.add_sub_cancel]

theorem SLPGate.deg_shift (acc es : List ℕ) (g : SLPGate n) (_href : g.refsLt es.length) :
    (g.shift acc.length).deg (acc ++ es) = g.deg es := by
  cases g with
  | const c => rfl
  | var i => rfl
  | add j k =>
    rw [SLPGate.shift, SLPGate.deg, SLPGate.deg,
      List.getD_append_right _ _ _ _ (Nat.le_add_left _ _),
      List.getD_append_right _ _ _ _ (Nat.le_add_left _ _),
      Nat.add_sub_cancel, Nat.add_sub_cancel]
  | sub j k =>
    rw [SLPGate.shift, SLPGate.deg, SLPGate.deg,
      List.getD_append_right _ _ _ _ (Nat.le_add_left _ _),
      List.getD_append_right _ _ _ _ (Nat.le_add_left _ _),
      Nat.add_sub_cancel, Nat.add_sub_cancel]
  | mul j k =>
    rw [SLPGate.shift, SLPGate.deg, SLPGate.deg,
      List.getD_append_right _ _ _ _ (Nat.le_add_left _ _),
      List.getD_append_right _ _ _ _ (Nat.le_add_left _ _),
      Nat.add_sub_cancel, Nat.add_sub_cancel]

theorem SLPGate.constBits_shift (off : ℕ) (g : SLPGate n) :
    (g.shift off).constBits = g.constBits := by
  cases g <;> rfl

theorem SLPGate.refsLt_shift (off m : ℕ) (g : SLPGate n) (h : g.refsLt m) :
    (g.shift off).refsLt (m + off) := by
  cases g with
  | const _ => trivial
  | var _ => trivial
  | add j k => exact ⟨Nat.add_lt_add_right h.1 off, Nat.add_lt_add_right h.2 off⟩
  | sub j k => exact ⟨Nat.add_lt_add_right h.1 off, Nat.add_lt_add_right h.2 off⟩
  | mul j k => exact ⟨Nat.add_lt_add_right h.1 off, Nat.add_lt_add_right h.2 off⟩

theorem slpScan_append' {α : Type*} (step : List α → SLPGate n → α) :
    ∀ (gs₁ gs₂ : List (SLPGate n)) (acc : List α),
      slpScan step (gs₁ ++ gs₂) acc = slpScan step gs₂ (slpScan step gs₁ acc)
  | [], _, acc => rfl
  | g :: gs₁, gs₂, acc => by
    simp only [List.cons_append, slpScan_cons, slpScan_append']

theorem slpScan_eval_const {R : Type*} [CommRing R] (x : Fin n → R) (c : ℤ)
    (gs : List (SLPGate n)) (vs : List R) :
    slpScan (fun ws g => g.eval x ws) (.const c :: gs) vs =
      slpScan (fun ws g => g.eval x ws) gs (vs ++ [(c : R)]) := rfl

theorem slpScan_eval_var {R : Type*} [CommRing R] (x : Fin n → R) (i : Fin n)
    (gs : List (SLPGate n)) (vs : List R) :
    slpScan (fun ws g => g.eval x ws) (.var i :: gs) vs =
      slpScan (fun ws g => g.eval x ws) gs (vs ++ [x i]) := rfl

theorem slpScan_eval_add {R : Type*} [CommRing R] (x : Fin n → R) (j k : ℕ)
    (gs : List (SLPGate n)) (vs : List R) :
    slpScan (fun ws g => g.eval x ws) (.add j k :: gs) vs =
      slpScan (fun ws g => g.eval x ws) gs (vs ++ [vs.getD j 0 + vs.getD k 0]) := rfl

theorem slpScan_eval_sub {R : Type*} [CommRing R] (x : Fin n → R) (j k : ℕ)
    (gs : List (SLPGate n)) (vs : List R) :
    slpScan (fun ws g => g.eval x ws) (.sub j k :: gs) vs =
      slpScan (fun ws g => g.eval x ws) gs (vs ++ [vs.getD j 0 - vs.getD k 0]) := rfl

theorem slpScan_eval_mul {R : Type*} [CommRing R] (x : Fin n → R) (j k : ℕ)
    (gs : List (SLPGate n)) (vs : List R) :
    slpScan (fun ws g => g.eval x ws) (.mul j k :: gs) vs =
      slpScan (fun ws g => g.eval x ws) gs (vs ++ [vs.getD j 0 * vs.getD k 0]) := rfl

theorem slpScan_deg_const (c : ℤ) (gs : List (SLPGate n)) (es : List ℕ) :
    slpScan (fun ds g => g.deg ds) (.const c :: gs) es =
      slpScan (fun ds g => g.deg ds) gs (es ++ [1]) := rfl

theorem slpScan_deg_var (i : Fin n) (gs : List (SLPGate n)) (es : List ℕ) :
    slpScan (fun ds g => g.deg ds) (.var i :: gs) es =
      slpScan (fun ds g => g.deg ds) gs (es ++ [1]) := rfl

theorem slpScan_deg_add (j k : ℕ) (gs : List (SLPGate n)) (es : List ℕ) :
    slpScan (fun ds g => g.deg ds) (.add j k :: gs) es =
      slpScan (fun ds g => g.deg ds) gs (es ++ [max (es.getD j 0) (es.getD k 0) + 1]) := rfl

theorem slpScan_deg_sub (j k : ℕ) (gs : List (SLPGate n)) (es : List ℕ) :
    slpScan (fun ds g => g.deg ds) (.sub j k :: gs) es =
      slpScan (fun ds g => g.deg ds) gs (es ++ [max (es.getD j 0) (es.getD k 0) + 1]) := rfl

theorem slpScan_deg_mul (j k : ℕ) (gs : List (SLPGate n)) (es : List ℕ) :
    slpScan (fun ds g => g.deg ds) (.mul j k :: gs) es =
      slpScan (fun ds g => g.deg ds) gs (es ++ [es.getD j 0 + es.getD k 0]) := rfl

/-- Generic shifted-scan lemma: shifting a self-contained gate list `gs` by `acc.length`
appends its exact unshifted scan to `acc`. -/
theorem slpScan_shift {α : Type*} (step : List α → SLPGate n → α)
    (hstep : ∀ (acc vs : List α) (g : SLPGate n), g.refsLt vs.length →
      step (acc ++ vs) (g.shift acc.length) = step vs g) :
    ∀ (gs : List (SLPGate n)) (acc vs : List α),
      (∀ (m : ℕ) (hm : m < gs.length), gs[m].refsLt (vs.length + m)) →
      slpScan step (gs.map (SLPGate.shift acc.length)) (acc ++ vs) =
        acc ++ slpScan step gs vs
  | [], acc, vs, _ => rfl
  | g :: gs, acc, vs, href => by
    simp only [List.map_cons, slpScan_cons]
    have hg0 : g.refsLt vs.length := href 0 (by simp)
    rw [hstep acc vs g hg0, List.append_assoc]
    refine slpScan_shift step hstep gs acc (vs ++ [step vs g]) fun m hm => ?_
    have hm' := href (m + 1) (by simp [hm])
    simpa [List.length_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hm'

theorem slpScan_values_shift {R : Type*} [CommRing R] (x : Fin n → R) (acc : List R)
    {P : SLP n} (hW : P.WellFormed) :
    slpScan (fun vs g => g.eval x vs) (P.gates.map (SLPGate.shift acc.length)) acc =
      acc ++ P.values x := by
  have h := slpScan_shift (fun vs g => g.eval x vs)
    (fun a v g hr => SLPGate.eval_shift x a v g hr) P.gates acc []
    (fun m hm => by simpa using hW.2 m hm)
  simpa [SLP.values] using h

theorem slpScan_degs_shift (acc : List ℕ) {P : SLP n} (hW : P.WellFormed) :
    slpScan (fun es g => g.deg es) (P.gates.map (SLPGate.shift acc.length)) acc =
      acc ++ P.degs := by
  have h := slpScan_shift (fun es g => g.deg es)
    (fun a e g hr => SLPGate.deg_shift a e g hr) P.gates acc []
    (fun m hm => by simpa using hW.2 m hm)
  simpa [SLP.degs] using h

theorem foldr_max_append (l₁ l₂ : List ℕ) :
    (l₁ ++ l₂).foldr max 0 = max (l₁.foldr max 0) (l₂.foldr max 0) := by
  induction l₁ with
  | nil => simp
  | cons a tl ih => simp [ih, max_assoc]

theorem slpConstOne_wellFormed (n : ℕ) : (slpConstOne n).WellFormed :=
  ⟨by simp [slpConstOne], fun m hm => by
    have hm0 : m = 0 := by simp [slpConstOne] at hm; omega
    subst hm0; trivial⟩

theorem slpConstOne_eval {R : Type*} [CommRing R] (x : Fin n → R) :
    (slpConstOne n).eval x = 1 := by
  simp [slpConstOne, SLP.eval, SLP.values, SLPGate.eval]

theorem slpConstOne_bounds (n : ℕ) :
    (slpConstOne n).gates.length = 1 ∧ (slpConstOne n).deg = 1 ∧ (slpConstOne n).size = 1 + bitLen 1 := by
  simp [slpConstOne, SLP.deg, SLP.degs, SLPGate.deg, SLP.size, SLPGate.constBits]

theorem slp_wellFormed_relabel {m : ℕ} {P : SLP n} (hW : P.WellFormed) (π : Fin n → Fin m) :
    (P.relabel π).WellFormed := by
  refine ⟨by simp [SLP.relabel, hW.1], fun k hk => ?_⟩
  simp only [SLP.relabel, List.length_map] at hk
  simp only [SLP.relabel, List.getElem_map]
  have h := hW.2 k hk
  cases hg : P.gates[k] with
  | const _ => trivial
  | var _ => trivial
  | add _ _ => rw [hg] at h; exact h
  | sub _ _ => rw [hg] at h; exact h
  | mul _ _ => rw [hg] at h; exact h

theorem slp_size_relabel {m : ℕ} (P : SLP n) (π : Fin n → Fin m) :
    (P.relabel π).size = P.size := by
  unfold SLP.size SLP.relabel
  rw [List.length_map, List.map_map]
  congr 1; congr 1
  exact List.map_congr_left fun g _ => by cases g <;> rfl

theorem slp_deg_relabel {m : ℕ} (P : SLP n) (π : Fin n → Fin m) :
    (P.relabel π).deg = P.deg := by
  unfold SLP.deg SLP.degs SLP.relabel
  congr 1
  have hscan : ∀ (gs : List (SLPGate n)) (acc : List ℕ),
      slpScan (fun es g => g.deg es) (gs.map (SLPGate.relabel π)) acc =
        slpScan (fun es g => g.deg es) gs acc := by
    intro gs; induction gs with
    | nil => intro _; rfl
    | cons g tl ih =>
      intro acc
      simp only [List.map_cons, slpScan_cons]
      have hgd : (g.relabel π).deg acc = g.deg acc := by cases g <;> rfl
      rw [hgd]; exact ih _
  exact hscan P.gates []

theorem slpΔ_relabel {m : ℕ} (P : SLP n) (π : Fin n → Fin m) :
    slpΔ (P.relabel π) = slpΔ P := by
  simp [slpΔ, slp_size_relabel, slp_deg_relabel]

/-- Exact semantics, well-formedness, gate count, degree, and size of `slpAddConstMul`. -/
theorem slpAddConstMul_spec {P₁ P₂ : SLP n} (hW₁ : P₁.WellFormed) (hW₂ : P₂.WellFormed) (μ : ℤ) :
    (slpAddConstMul P₁ P₂ μ).WellFormed ∧
    (∀ {R : Type*} [CommRing R] (x : Fin n → R),
      (slpAddConstMul P₁ P₂ μ).eval x = P₁.eval x + (μ : R) * P₂.eval x) ∧
    (slpAddConstMul P₁ P₂ μ).gates.length = P₁.gates.length + P₂.gates.length + 3 ∧
    (slpAddConstMul P₁ P₂ μ).deg ≤ max P₁.deg P₂.deg + 2 ∧
    (slpAddConstMul P₁ P₂ μ).size = P₁.size + P₂.size + bitLen μ + 3 := by
  have h1pos : 0 < P₁.gates.length := List.length_pos_iff.2 hW₁.1
  have h2pos : 0 < P₂.gates.length := List.length_pos_iff.2 hW₂.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by simp [slpAddConstMul], fun m hm => ?_⟩
    simp only [slpAddConstMul, List.length_append, List.length_map, List.length_cons,
      List.length_nil] at hm ⊢
    by_cases hm1 : m < P₁.gates.length
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hm1]
      exact hW₁.2 m hm1
    · by_cases hm2 : m < P₁.gates.length + P₂.gates.length
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega),
          List.getElem_map]
        have hsub := SLPGate.refsLt_shift P₁.gates.length (m - P₁.gates.length)
          P₂.gates[m - P₁.gates.length] (hW₂.2 _ (by omega))
        simpa [Nat.sub_add_cancel (by omega : P₁.gates.length ≤ m)] using hsub
      · rw [List.getElem_append_right (by simp; omega)]
        have hk : m - (P₁.gates.length + P₂.gates.length) < 3 := by omega
        have hcases : m = P₁.gates.length + P₂.gates.length ∨
            m = P₁.gates.length + P₂.gates.length + 1 ∨
            m = P₁.gates.length + P₂.gates.length + 2 := by omega
        rcases hcases with rfl | rfl | rfl
        · simp [SLPGate.refsLt]
        · simp [SLPGate.refsLt]
        · simp [SLPGate.refsLt]; omega
  · intro R _ x
    unfold slpAddConstMul SLP.eval SLP.values
    rw [slpScan_append', slpScan_append']
    have hv1 : slpScan (fun vs g => g.eval x vs) P₁.gates [] = P₁.values x := rfl
    have hl1 : (P₁.values x).length = P₁.gates.length := by
      simp [SLP.values, length_slpScan]
    have hl2 : (P₂.values x).length = P₂.gates.length := by
      simp [SLP.values, length_slpScan]
    rw [hv1, ← hl1, slpScan_values_shift x (P₁.values x) hW₂]
    simp only [slpScan_eval_const, slpScan_eval_mul, slpScan_eval_add, slpScan_nil]
    rw [hl1]
    have hget1 : ∀ (l : List R),
        ((P₁.values x ++ P₂.values x) ++ l).getD (P₁.gates.length - 1) 0 = P₁.eval x := fun l => by
      rw [List.getD_append _ _ _ _ (by simp [hl1]; omega),
        List.getD_append _ _ _ _ (by omega), ← hl1, ← getLastD_eq_getD]; rfl
    have hget2 : ∀ (l : List R),
        ((P₁.values x ++ P₂.values x) ++ l).getD (P₁.gates.length + P₂.gates.length - 1) 0 =
          P₂.eval x := fun l => by
      rw [List.getD_append _ _ _ _ (by simp [hl1, hl2]; omega),
        List.getD_append_right _ _ _ _ (by omega)]
      rw [show P₁.gates.length + P₂.gates.length - 1 - (P₁.values x).length =
          (P₂.values x).length - 1 by omega, ← getLastD_eq_getD]; rfl
    have hgetμ : ((P₁.values x ++ P₂.values x) ++ [(μ : R)]).getD
        (P₁.gates.length + P₂.gates.length) 0 = (μ : R) := by
      rw [List.getD_append_right _ _ _ _ (by simp [hl1, hl2])]
      simp [hl1, hl2]
    have hgetp : (((P₁.values x ++ P₂.values x) ++ [(μ : R)]) ++
        [((P₁.values x ++ P₂.values x) ++ [(μ : R)]).getD (P₁.gates.length + P₂.gates.length) 0 *
          ((P₁.values x ++ P₂.values x) ++ [(μ : R)]).getD (P₁.gates.length + P₂.gates.length - 1) 0]).getD
        (P₁.gates.length + P₂.gates.length + 1) 0 = (μ : R) * P₂.eval x := by
      have hsub0 : P₁.gates.length + P₂.gates.length + 1 -
          ((P₁.values x ++ P₂.values x) ++ [(μ : R)]).length = 0 := by
        simp [hl1, hl2]
      rw [List.getD_append_right _ _ _ _ (by simp [hl1, hl2]; omega), hsub0,
        List.getD_cons_zero, hgetμ, hget2]
    have hget1' : (((P₁.values x ++ P₂.values x) ++ [(μ : R)]) ++
        [((P₁.values x ++ P₂.values x) ++ [(μ : R)]).getD (P₁.gates.length + P₂.gates.length) 0 *
          ((P₁.values x ++ P₂.values x) ++ [(μ : R)]).getD (P₁.gates.length + P₂.gates.length - 1) 0]).getD
        (P₁.gates.length - 1) 0 = P₁.eval x := by
      rw [List.append_assoc]; exact hget1 _
    rw [getLastD_eq_getD, List.length_append, List.length_singleton, Nat.add_sub_cancel,
      List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero, hget1', hgetp]
    rfl
  · simp [slpAddConstMul]; omega
  · unfold slpAddConstMul SLP.deg SLP.degs
    rw [slpScan_append', slpScan_append']
    have hd1 : slpScan (fun es g => g.deg es) P₁.gates [] = P₁.degs := rfl
    have hl1 : P₁.degs.length = P₁.gates.length := by simp [SLP.degs, length_slpScan]
    have hl2 : P₂.degs.length = P₂.gates.length := by simp [SLP.degs, length_slpScan]
    rw [hd1, ← hl1, slpScan_degs_shift P₁.degs hW₂]
    simp only [slpScan_deg_const, slpScan_deg_mul, slpScan_deg_add, slpScan_nil]
    rw [hl1]
    set base := P₁.degs ++ P₂.degs
    have hbase_max : base.foldr max 0 = max P₁.deg P₂.deg := by
      simp only [base, foldr_max_append, SLP.deg]
    have hb1 : (base ++ [1]).getD (P₁.gates.length + P₂.gates.length) 0 = 1 := by
      rw [List.getD_append_right _ _ _ _ (by simp [base, hl1, hl2])]; simp [base, hl1, hl2]
    have hb2 : (base ++ [1]).getD (P₁.gates.length + P₂.gates.length - 1) 0 ≤ max P₁.deg P₂.deg := by
      rw [List.getD_append _ _ _ _ (by simp [base, hl1, hl2]; omega)]
      exact (getD_le_foldr_max base _).trans (le_of_eq hbase_max)
    have hbp : ((base ++ [1]) ++ [(base ++ [1]).getD (P₁.gates.length + P₂.gates.length) 0 +
        (base ++ [1]).getD (P₁.gates.length + P₂.gates.length - 1) 0]).getD
        (P₁.gates.length + P₂.gates.length + 1) 0 ≤ max P₁.deg P₂.deg + 1 := by
      have hsub0 : P₁.gates.length + P₂.gates.length + 1 - (base ++ [1]).length = 0 := by
        simp [base, hl1, hl2]
      rw [List.getD_append_right _ _ _ _ (by simp [base, hl1, hl2]; omega), hsub0,
        List.getD_cons_zero, hb1]
      omega
    have hbi1 : ((base ++ [1]) ++ [(base ++ [1]).getD (P₁.gates.length + P₂.gates.length) 0 +
        (base ++ [1]).getD (P₁.gates.length + P₂.gates.length - 1) 0]).getD
        (P₁.gates.length - 1) 0 ≤ max P₁.deg P₂.deg := by
      rw [List.append_assoc, List.getD_append _ _ _ _ (by simp [base, hl1]; omega)]
      exact (getD_le_foldr_max base _).trans (le_of_eq hbase_max)
    simp only [foldr_max_append, List.foldr_cons, List.foldr_nil, hbase_max]
    change max (max (max (max P₁.deg P₂.deg) 1) _) _ ≤ max P₁.deg P₂.deg + 2
    omega
  · unfold slpAddConstMul SLP.size
    have hcb : ((P₂.gates.map (SLPGate.shift P₁.gates.length)).map SLPGate.constBits).sum =
        (P₂.gates.map SLPGate.constBits).sum := by
      rw [List.map_map]; congr 1; exact List.map_congr_left fun g _ => SLPGate.constBits_shift _ g
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil,
      List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      SLPGate.constBits, hcb]
    omega

/-! ### Block product `emitLeafProd` / `blockProdAtSLP` / `emitBlockProds` -/

theorem length_emitLeafProdAux (i_t : ℕ) :
    ∀ (xs : List (Fin n)) (cur acc : ℕ), (emitLeafProdAux i_t xs cur acc).length = 3 * xs.length
  | [], _, _ => rfl
  | _ :: xs, cur, acc => by simp [emitLeafProdAux, length_emitLeafProdAux i_t xs]; omega

theorem length_emitLeafProd (n : ℕ) (t : ℤ) (xs : List (Fin n)) (off : ℕ) :
    (emitLeafProd n t xs off).length = 2 + 3 * xs.length := by
  simp [emitLeafProd, length_emitLeafProdAux]; omega

theorem constBits_emitLeafProdAux (i_t : ℕ) :
    ∀ (xs : List (Fin n)) (cur acc : ℕ),
      ((emitLeafProdAux i_t xs cur acc).map SLPGate.constBits).sum = 0
  | [], _, _ => rfl
  | _ :: xs, cur, acc => by
    simp [emitLeafProdAux, SLPGate.constBits, constBits_emitLeafProdAux i_t xs]

theorem constBits_emitLeafProd (n : ℕ) (t : ℤ) (xs : List (Fin n)) (off : ℕ) :
    ((emitLeafProd n t xs off).map SLPGate.constBits).sum = bitLen t + bitLen 1 := by
  simp [emitLeafProd, SLPGate.constBits, constBits_emitLeafProdAux]

theorem refsLt_emitLeafProdAux (i_t : ℕ) :
    ∀ (xs : List (Fin n)) (cur acc : ℕ), i_t < cur → acc < cur →
      ∀ (m : ℕ) (hm : m < (emitLeafProdAux i_t xs cur acc).length),
        (emitLeafProdAux i_t xs cur acc)[m].refsLt (cur + m)
  | [], _, _, _, _, m, hm => by simp [emitLeafProdAux] at hm
  | x :: xs, cur, acc, hit, hacc, m, hm => by
    simp only [emitLeafProdAux] at hm ⊢
    by_cases hm3 : m < 3
    · rw [List.getElem_append_left (by simp; omega)]
      have hc : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hc with rfl | rfl | rfl
      · trivial
      · simp [SLPGate.refsLt]; omega
      · simp [SLPGate.refsLt]; omega
    · rw [List.getElem_append_right (by simp; omega)]
      have hrec := refsLt_emitLeafProdAux i_t xs (cur + 3) (cur + 2) (by omega) (by omega)
        (m - 3) (by simp at hm ⊢; omega)
      simpa [show cur + 3 + (m - 3) = cur + m by omega] using hrec

theorem refsLt_emitLeafProd (n : ℕ) (t : ℤ) (xs : List (Fin n)) (off : ℕ)
    (m : ℕ) (hm : m < (emitLeafProd n t xs off).length) :
    (emitLeafProd n t xs off)[m].refsLt (off + m) := by
  simp only [emitLeafProd] at hm ⊢
  by_cases hm2 : m < 2
  · rw [List.getElem_append_left (by simp; omega)]
    have hc : m = 0 ∨ m = 1 := by omega
    rcases hc with rfl | rfl <;> trivial
  · rw [List.getElem_append_right (by simp; omega)]
    have hrec := refsLt_emitLeafProdAux off xs (off + 2) (off + 1) (by omega) (by omega)
      (m - 2) (by simp at hm ⊢; omega)
    simpa [show off + 2 + (m - 2) = off + m by omega] using hrec

theorem scan_values_emitLeafProdAux {R : Type*} [CommRing R] (x : Fin n → R) (t : R) (i_t : ℕ) :
    ∀ (xs : List (Fin n)) (vs : List R),
      0 < vs.length → i_t < vs.length → vs.getD i_t 0 = t →
      (slpScan (fun ws g => g.eval x ws) (emitLeafProdAux i_t xs vs.length (vs.length - 1)) vs).getD
        (vs.length + 3 * xs.length - 1) 0 =
        vs.getD (vs.length - 1) 0 * (xs.map fun k => t - x k).prod
  | [], vs, _, _, _ => by simp [emitLeafProdAux]
  | k :: xs, vs, hpos, hit, hvt => by
    simp only [emitLeafProdAux, slpScan_append', slpScan_eval_var, slpScan_eval_sub,
      slpScan_eval_mul, slpScan_nil]
    set cur := vs.length
    set v1 := vs ++ [x k]
    set v2 := v1 ++ [v1.getD i_t 0 - v1.getD cur 0]
    set v3 := v2 ++ [v2.getD (cur - 1) 0 * v2.getD (cur + 1) 0]
    have hv1_len : v1.length = cur + 1 := by simp [v1, cur]
    have hv2_len : v2.length = cur + 2 := by simp [v2, hv1_len]
    have hv3_len : v3.length = cur + 3 := by simp [v3, hv2_len]
    have hv1_t : v1.getD i_t 0 = t := by
      rw [List.getD_append _ _ _ _ (by omega)]; exact hvt
    have hv1_k : v1.getD cur 0 = x k := by
      rw [List.getD_append_right _ _ _ _ le_rfl]; simp
    have hv2_sub : v2.getD (cur + 1) 0 = t - x k := by
      rw [List.getD_append_right _ _ _ _ (by omega), show cur + 1 - v1.length = 0 by omega,
        List.getD_cons_zero, hv1_t, hv1_k]
    have hv2_acc : v2.getD (cur - 1) 0 = vs.getD (cur - 1) 0 := by
      rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
    have hv3_t : v3.getD i_t 0 = t := by
      rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega), hv1_t]
    have hv3_last : v3.getD (cur + 2) 0 = vs.getD (cur - 1) 0 * (t - x k) := by
      rw [List.getD_append_right _ _ _ _ (by omega), show cur + 2 - v2.length = 0 by omega,
        List.getD_cons_zero, hv2_acc, hv2_sub]
    have ih := scan_values_emitLeafProdAux x t i_t xs v3 (by omega) (by omega) hv3_t
    have hidx : cur + 3 * (k :: xs).length - 1 = cur + 3 + 3 * xs.length - 1 := by
      simp; omega
    rw [hv3_len, show cur + 3 - 1 = cur + 2 by omega] at ih
    rw [hidx, ih, hv3_last]
    simp only [List.map_cons, List.prod_cons, mul_assoc]

theorem scan_values_emitLeafProd {R : Type*} [CommRing R] (x : Fin n → R) (t : ℤ)
    (xs : List (Fin n)) (vs : List R) :
    let out := slpScan (fun ws g => g.eval x ws) (emitLeafProd n t xs vs.length) vs
    out.length = vs.length + (2 + 3 * xs.length) ∧
    out.getD (out.length - 1) 0 = (xs.map fun k => (t : R) - x k).prod := by
  have hlen : (slpScan (fun ws g => g.eval x ws) (emitLeafProd n t xs vs.length) vs).length =
      vs.length + (2 + 3 * xs.length) := by
    rw [length_slpScan, length_emitLeafProd]
  refine ⟨hlen, ?_⟩
  rw [hlen]
  simp only [emitLeafProd, slpScan_append', slpScan_eval_const, slpScan_nil]
  set vs2 := (vs ++ [(t : R)]) ++ [((1 : ℤ) : R)]
  have hvs2_len : vs2.length = vs.length + 2 := by simp [vs2]
  have hvs2_t : vs2.getD vs.length 0 = (t : R) := by
    rw [List.getD_append _ _ _ _ (by simp), List.getD_append_right _ _ _ _ le_rfl]; simp
  have hvs2_1 : vs2.getD (vs.length + 1) 0 = (1 : R) := by
    rw [List.getD_append_right _ _ _ _ (by simp)]; simp
  have h := scan_values_emitLeafProdAux x (t : R) vs.length xs vs2 (by omega) (by omega) hvs2_t
  rw [hvs2_len, show vs.length + 2 - 1 = vs.length + 1 by omega, hvs2_1, one_mul] at h
  rw [show vs.length + (2 + 3 * xs.length) - 1 = vs.length + 2 + 3 * xs.length - 1 by omega]
  exact h

theorem scan_degs_emitLeafProdAux (i_t : ℕ) :
    ∀ (xs : List (Fin n)) (es : List ℕ) (M : ℕ),
      0 < es.length → i_t < es.length → es.getD i_t 0 = 1 →
      es.foldr max 0 ≤ M → es.getD (es.length - 1) 0 + 2 * xs.length ≤ M →
      (slpScan (fun ds g => g.deg ds) (emitLeafProdAux i_t xs es.length (es.length - 1)) es).foldr max 0 ≤ M
  | [], es, _, _, _, _, hM, _ => by simpa [emitLeafProdAux] using hM
  | k :: xs, es, M, hpos, hit, het, hM, hlast => by
    simp only [emitLeafProdAux, slpScan_append', slpScan_deg_var, slpScan_deg_sub,
      slpScan_deg_mul, slpScan_nil]
    set cur := es.length
    set e1 := es ++ [1]
    set e2 := e1 ++ [max (e1.getD i_t 0) (e1.getD cur 0) + 1]
    set e3 := e2 ++ [e2.getD (cur - 1) 0 + e2.getD (cur + 1) 0]
    have he1_len : e1.length = cur + 1 := by simp [e1, cur]
    have he2_len : e2.length = cur + 2 := by simp [e2, he1_len]
    have he3_len : e3.length = cur + 3 := by simp [e3, he2_len]
    have he1_t : e1.getD i_t 0 = 1 := by rw [List.getD_append _ _ _ _ (by omega)]; exact het
    have he1_k : e1.getD cur 0 = 1 := by rw [List.getD_append_right _ _ _ _ le_rfl]; simp
    have he2_sub : e2.getD (cur + 1) 0 = 2 := by
      rw [List.getD_append_right _ _ _ _ (by omega), show cur + 1 - e1.length = 0 by omega,
        List.getD_cons_zero, he1_t, he1_k]; rfl
    have he2_acc : e2.getD (cur - 1) 0 = es.getD (cur - 1) 0 := by
      rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
    have he3_t : e3.getD i_t 0 = 1 := by
      rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega), he1_t]
    have he3_last : e3.getD (cur + 2) 0 = es.getD (cur - 1) 0 + 2 := by
      rw [List.getD_append_right _ _ _ _ (by omega), show cur + 2 - e2.length = 0 by omega,
        List.getD_cons_zero, he2_acc, he2_sub]
    have hM3 : e3.foldr max 0 ≤ M := by
      have he2_max : e2.foldr max 0 ≤ max M 2 := by
        simp only [e2, e1, foldr_max_append, List.foldr_cons, List.foldr_nil, he1_t, he1_k]
        omega
      simp only [e3, foldr_max_append, List.foldr_cons, List.foldr_nil, he2_acc, he2_sub]
      simp only [List.length_cons] at hlast
      omega
    have hrec := scan_degs_emitLeafProdAux i_t xs e3 M (by omega) (by omega) he3_t hM3
      (by rw [he3_len, show cur + 3 - 1 = cur + 2 by omega, he3_last]; simp only [List.length_cons] at hlast; omega)
    simpa [he3_len] using hrec

theorem blockProdAtSLP_spec (n : ℕ) (t : ℤ) (xs : List (Fin n)) :
    (blockProdAtSLP n t xs).WellFormed ∧
    (∀ {R : Type*} [CommRing R] (x : Fin n → R),
      (blockProdAtSLP n t xs).eval x = (xs.map fun k => (t : R) - x k).prod) ∧
    (blockProdAtSLP n t xs).gates.length = 2 + 3 * xs.length ∧
    (blockProdAtSLP n t xs).deg ≤ 1 + 2 * xs.length ∧
    (blockProdAtSLP n t xs).size = 2 + 3 * xs.length + bitLen t + bitLen 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by simp [blockProdAtSLP, emitLeafProd], fun m hm => ?_⟩
    have h := refsLt_emitLeafProd n t xs 0 m hm
    rw [Nat.zero_add] at h
    exact h
  · intro R _ x
    have h := scan_values_emitLeafProd x t xs []
    unfold blockProdAtSLP SLP.eval SLP.values
    rw [getLastD_eq_getD]
    exact h.2
  · exact length_emitLeafProd n t xs 0
  · unfold blockProdAtSLP SLP.deg SLP.degs
    simp only [emitLeafProd, slpScan_append', slpScan_deg_const, slpScan_nil]
    exact scan_degs_emitLeafProdAux 0 xs ([1] ++ [1]) (1 + 2 * xs.length) (by simp) (by simp)
      (by simp) (by simp) (by simp)
  · unfold blockProdAtSLP SLP.size
    rw [length_emitLeafProd, constBits_emitLeafProd]; omega

/-! ### Shared block products `emitBlockProds` -/

theorem emitBlockProdsAux_spec (n : ℕ) (t : ℤ) :
    ∀ (Ls : List (List (Fin n))) (gs : List (SLPGate n)) (idxs : List ℕ),
      (∀ (m : ℕ) (hm : m < gs.length), gs[m].refsLt m) →
      (∀ idx ∈ idxs, idx < gs.length) →
      let res := emitBlockProdsAux n t Ls gs idxs
      res.1.length = gs.length + 2 * Ls.length + 3 * (Ls.map List.length).sum ∧
      ((res.1.map SLPGate.constBits).sum =
        (gs.map SLPGate.constBits).sum + Ls.length * (bitLen t + bitLen 1)) ∧
      (∀ (m : ℕ) (hm : m < res.1.length), res.1[m].refsLt m) ∧
      res.2.length = idxs.length + Ls.length ∧
      (∀ idx ∈ res.2, idx < res.1.length) ∧
      (gs <+: res.1) ∧
      (∀ {R : Type*} [CommRing R] (x : Fin n → R) (j : ℕ) (hj : j < Ls.length),
        (slpScan (fun ws g => g.eval x ws) res.1 []).getD (res.2.getD (idxs.length + j) 0) 0 =
          ((Ls[j]'hj).map fun k => (t : R) - x k).prod)
  | [], gs, idxs, href, hidx => by
    refine ⟨by simp [emitBlockProdsAux], by simp [emitBlockProdsAux], href,
      by simp [emitBlockProdsAux], ?_, List.prefix_refl _, fun {_} _ _ j hj => by simp at hj⟩
    intro idx h; simp [emitBlockProdsAux] at h; exact hidx idx h
  | L :: Ls, gs, idxs, href, hidx => by
    set gL := emitLeafProd n t L gs.length
    set gs' := gs ++ gL
    have hgL_len : gL.length = 2 + 3 * L.length := length_emitLeafProd n t L gs.length
    have hgs'_len : gs'.length = gs.length + (2 + 3 * L.length) := by simp [gs', hgL_len]
    have href' : ∀ (m : ℕ) (hm : m < gs'.length), gs'[m].refsLt m := by
      intro m hm
      by_cases hmg : m < gs.length
      · rw [List.getElem_append_left hmg]; exact href m hmg
      · rw [List.getElem_append_right (by omega)]
        have h := refsLt_emitLeafProd n t L gs.length (m - gs.length)
          (by rw [length_emitLeafProd]; omega)
        simpa [Nat.add_sub_cancel' (by omega : gs.length ≤ m)] using h
    have hidx' : ∀ idx ∈ (gs'.length - 1) :: idxs, idx < gs'.length := by
      intro idx hi
      rcases List.mem_cons.1 hi with rfl | hi
      · omega
      · exact (hidx idx hi).trans_le (by omega)
    obtain ⟨hlen, hcb, href_out, hilen, hi_lt, hpref, heval⟩ :=
      emitBlockProdsAux_spec n t Ls gs' ((gs'.length - 1) :: idxs) href' hidx'
    have hrec_eq : emitBlockProdsAux n t (L :: Ls) gs idxs =
        emitBlockProdsAux n t Ls gs' ((gs'.length - 1) :: idxs) := rfl
    dsimp only
    rw [hrec_eq]
    refine ⟨?_, ?_, href_out, ?_, hi_lt, (List.prefix_append gs gL).trans hpref, ?_⟩
    · simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
    · have hcb' : (gs'.map SLPGate.constBits).sum =
          (gs.map SLPGate.constBits).sum + (bitLen t + bitLen 1) := by
        simp [gs', gL, constBits_emitLeafProd]
      rw [hcb, hcb', List.length_cons, Nat.succ_mul]; omega
    · simp only [List.length_cons] at hilen ⊢; omega
    · intro R _ x j hj
      cases j with
      | zero =>
        have hprefix_scan : ∀ (pref full : List (SLPGate n)), pref <+: full →
            ∀ (idx : ℕ), idx < pref.length →
              (slpScan (fun ws g => g.eval x ws) full []).getD idx 0 =
                (slpScan (fun ws g => g.eval x ws) pref []).getD idx 0 := by
          rintro pref full ⟨rest, rfl⟩ idx hi
          rw [slpScan_append']
          obtain ⟨ws, hws⟩ := prefix_slpScan (fun ws g => g.eval x ws) rest
            (slpScan (fun ws g => g.eval x ws) pref [])
          rw [← hws, List.getD_append _ _ _ _ (by rw [length_slpScan]; simpa using hi)]
        have hidx0 : (emitBlockProdsAux n t Ls gs' ((gs'.length - 1) :: idxs)).2.getD idxs.length 0 =
            gs'.length - 1 := by
          -- Inductively, `emitBlockProdsAux` reverses `idxs` onto the prefix of `.2`
          have hrev_pref : ∀ (M : List (List (Fin n))) (g0 : List (SLPGate n)) (is : List ℕ),
              is.reverse <+: (emitBlockProdsAux n t M g0 is).2 := by
            intro M; induction M with
            | nil => intro _ is; exact List.prefix_refl _
            | cons hd tl ihM =>
              intro g0 is
              have h1 := ihM (g0 ++ emitLeafProd n t hd g0.length) (((g0 ++ emitLeafProd n t hd g0.length).length - 1) :: is)
              have hp : is.reverse <+: (((g0 ++ emitLeafProd n t hd g0.length).length - 1) :: is).reverse := by
                simpa using List.prefix_append is.reverse [_]
              exact hp.trans h1
          obtain ⟨rest, hrest⟩ := hrev_pref Ls gs' ((gs'.length - 1) :: idxs)
          rw [← hrest, List.reverse_cons, List.append_assoc,
            List.getD_append_right _ _ _ _ (by simp)]
          simp
        rw [Nat.add_zero, hidx0]
        rw [hprefix_scan gs' _ hpref (gs'.length - 1) (by omega)]
        have hscan := scan_values_emitLeafProd x t L (slpScan (fun ws g => g.eval x ws) gs [])
        have hlen_gs : (slpScan (fun ws g => g.eval x ws) gs []).length = gs.length := by
          simp [length_slpScan]
        have hgs'_eq : slpScan (fun ws g => g.eval x ws) gs' [] =
            slpScan (fun ws g => g.eval x ws) (emitLeafProd n t L
              (slpScan (fun ws g => g.eval x ws) gs []).length)
              (slpScan (fun ws g => g.eval x ws) gs []) := by
          simp only [gs', gL, slpScan_append', hlen_gs]
        rw [hgs'_eq, show gs'.length - 1 = (slpScan (fun ws g => g.eval x ws)
            (emitLeafProd n t L (slpScan (fun ws g => g.eval x ws) gs []).length)
            (slpScan (fun ws g => g.eval x ws) gs [])).length - 1 by rw [hscan.1, hlen_gs, hgs'_len]]
        exact hscan.2
      | succ j' =>
        have hj' : j' < Ls.length := by simp at hj; omega
        have he := heval x j' hj'
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using he

theorem emitBlockProdsAux_degs_le (n : ℕ) (t : ℤ) :
    ∀ (Ls : List (List (Fin n))) (gs : List (SLPGate n)) (idxs : List ℕ) (M : ℕ),
      (slpScan (fun es g => g.deg es) gs []).foldr max 0 ≤ M →
      (∀ L ∈ Ls, 1 + 2 * L.length ≤ M) →
      (slpScan (fun es g => g.deg es) (emitBlockProdsAux n t Ls gs idxs).1 []).foldr max 0 ≤ M
  | [], _, _, _, hM, _ => hM
  | L :: Ls, gs, idxs, M, hM, hL => by
    simp only [emitBlockProdsAux]
    refine emitBlockProdsAux_degs_le n t Ls _ _ M ?_ (fun L' hL' => hL L' (by simp [hL']))
    rw [slpScan_append']
    set es := slpScan (fun es g => g.deg es) gs []
    have hes_len : es.length = gs.length := by simp [es, length_slpScan]
    rw [← hes_len]
    simp only [emitLeafProd, slpScan_append', slpScan_deg_const, slpScan_nil]
    have hLM : 1 + 2 * L.length ≤ M := hL L (by simp)
    have h := scan_degs_emitLeafProdAux es.length L ((es ++ [1]) ++ [1]) M
      (by simp) (by simp)
      (by rw [List.getD_append _ _ _ _ (by simp), List.getD_append_right _ _ _ _ le_rfl]; simp)
      (by simp only [foldr_max_append, List.foldr_cons, List.foldr_nil]; omega)
      (by
        have hsub0 : (es ++ [1] ++ [1]).length - 1 - (es ++ [1]).length = 0 := by simp
        rw [List.getD_append_right _ _ _ _ (by simp), hsub0, List.getD_cons_zero]
        omega)
    simpa using h

/-! ### Horner `hornerFromIdxs` -/

theorem length_hornerTailGates (i_c : ℕ) :
    ∀ (ridxs : List ℕ) (cur acc : ℕ), (hornerTailGates (n := n) i_c ridxs cur acc).length = 2 * ridxs.length
  | [], _, _ => rfl
  | _ :: rest, cur, acc => by simp [hornerTailGates, length_hornerTailGates i_c rest]; omega

theorem constBits_hornerTailGates (i_c : ℕ) :
    ∀ (ridxs : List ℕ) (cur acc : ℕ),
      ((hornerTailGates (n := n) i_c ridxs cur acc).map SLPGate.constBits).sum = 0
  | [], _, _ => rfl
  | _ :: rest, cur, acc => by simp [hornerTailGates, SLPGate.constBits, constBits_hornerTailGates]

theorem scan_values_hornerTailGates {R : Type*} [CommRing R] (x : Fin n → R) (c : R) (i_c : ℕ) :
    ∀ (ridxs : List ℕ) (vs : List R),
      0 < vs.length → i_c < vs.length → vs.getD i_c 0 = c →
      (∀ idx ∈ ridxs, idx < vs.length) →
      (slpScan (fun ws g => g.eval x ws) (hornerTailGates i_c ridxs vs.length (vs.length - 1)) vs).getD
        (vs.length + 2 * ridxs.length - 1) 0 =
        ridxs.foldl (fun acc idx => acc * c + vs.getD idx 0) (vs.getD (vs.length - 1) 0)
  | [], vs, _, _, _, _ => by simp [hornerTailGates]
  | idx :: rest, vs, hpos, hic, hvc, hlt => by
    simp only [hornerTailGates, slpScan_append', slpScan_eval_mul, slpScan_eval_add, slpScan_nil]
    set cur := vs.length
    set v1 := vs ++ [vs.getD (cur - 1) 0 * vs.getD i_c 0]
    set v2 := v1 ++ [v1.getD cur 0 + v1.getD idx 0]
    have hv1_len : v1.length = cur + 1 := by simp [v1, cur]
    have hv2_len : v2.length = cur + 2 := by simp [v2, hv1_len]
    have hv1_c : v1.getD i_c 0 = c := by rw [List.getD_append _ _ _ _ (by omega)]; exact hvc
    have hv1_mul : v1.getD cur 0 = vs.getD (cur - 1) 0 * c := by
      rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero, hvc]
    have hv1_idx : v1.getD idx 0 = vs.getD idx 0 :=
      List.getD_append _ _ _ _ (hlt idx (by simp))
    have hv2_c : v2.getD i_c 0 = c := by
      rw [List.getD_append _ _ _ _ (by omega), hv1_c]
    have hv2_last : v2.getD (cur + 1) 0 = vs.getD (cur - 1) 0 * c + vs.getD idx 0 := by
      rw [List.getD_append_right _ _ _ _ (by omega), show cur + 1 - v1.length = 0 by omega,
        List.getD_cons_zero, hv1_mul, hv1_idx]
    have hlt2 : ∀ j ∈ rest, j < v2.length := fun j hj => (hlt j (by simp [hj])).trans_le (by omega)
    have ih := scan_values_hornerTailGates x c i_c rest v2 (by omega) (by omega) hv2_c hlt2
    have hfold : rest.foldl (fun acc j => acc * c + v2.getD j 0) (v2.getD (v2.length - 1) 0) =
        (idx :: rest).foldl (fun acc j => acc * c + vs.getD j 0) (vs.getD (cur - 1) 0) := by
      rw [List.foldl_cons, hv2_len, show cur + 2 - 1 = cur + 1 by omega, hv2_last]
      have hcongr : ∀ (l : List ℕ) (a : R), (∀ j ∈ l, j < vs.length) →
          l.foldl (fun acc j => acc * c + v2.getD j 0) a =
            l.foldl (fun acc j => acc * c + vs.getD j 0) a := by
        intro l; induction l with
        | nil => intro _ _; rfl
        | cons j tl ihl =>
          intro a hl
          have hj : j < vs.length := hl j (by simp)
          have hv2j : v2.getD j 0 = vs.getD j 0 := by
            rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ hj]
          simp only [List.foldl_cons, hv2j]
          exact ihl _ fun k hk => hl k (by simp [hk])
      exact hcongr rest _ fun j hj => hlt j (by simp [hj])
    rw [hfold] at ih
    rw [hv2_len, show cur + 2 - 1 = cur + 1 by omega] at ih
    rw [show cur + 2 * (idx :: rest).length - 1 = cur + 2 + 2 * rest.length - 1 by simp; omega]
    exact ih

theorem hornerFromIdxs_eval {R : Type*} [CommRing R] (x : Fin n → R) (c : ℤ)
    (gs : List (SLPGate n)) (idxs : List ℕ) (hlt : ∀ idx ∈ idxs, idx < gs.length) :
    (hornerFromIdxs n c gs idxs).eval x =
      ∑ j : Fin idxs.length, (c : R) ^ j.1 *
        (slpScan (fun ws g => g.eval x ws) gs []).getD idxs[j] 0 := by
  set vs := slpScan (fun ws g => g.eval x ws) gs []
  have hvs_len : vs.length = gs.length := by simp [vs, length_slpScan]
  unfold hornerFromIdxs SLP.eval SLP.values
  rw [getLastD_eq_getD, slpScan_append', slpScan_append']
  simp only [slpScan_eval_const, slpScan_nil]
  set vs2 := (vs ++ [(c : R)]) ++ [((0 : ℤ) : R)]
  have hvs2_len : vs2.length = gs.length + 2 := by simp [vs2, hvs_len]
  have hvs2_c : vs2.getD gs.length 0 = (c : R) := by
    rw [List.getD_append _ _ _ _ (by simp [hvs_len]),
      List.getD_append_right _ _ _ _ (by omega)]; simp [hvs_len]
  have hvs2_0 : vs2.getD (gs.length + 1) 0 = (0 : R) := by
    rw [List.getD_append_right _ _ _ _ (by simp [hvs_len])]; simp [hvs_len]
  have hlt_rev : ∀ idx ∈ idxs.reverse, idx < vs2.length := fun idx hi =>
    (hlt idx (List.mem_reverse.1 hi)).trans_le (by omega)
  have h := scan_values_hornerTailGates x (c : R) gs.length idxs.reverse vs2
    (by omega) (by omega) hvs2_c hlt_rev
  rw [hvs2_len, show gs.length + 2 - 1 = gs.length + 1 by omega, hvs2_0] at h
  have hlen_tot : (slpScan (fun ws g => g.eval x ws)
      (hornerTailGates gs.length idxs.reverse (gs.length + 2) (gs.length + 1)) vs2).length =
      gs.length + 2 + 2 * idxs.reverse.length := by
    rw [length_slpScan, hvs2_len, length_hornerTailGates]
  rw [hlen_tot, h]
  have hvs2_get : ∀ idx ∈ idxs.reverse, vs2.getD idx 0 = vs.getD idx 0 := fun idx hi => by
    have hlti : idx < vs.length := by rw [hvs_len]; exact hlt idx (List.mem_reverse.1 hi)
    rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ hlti]
  -- Evaluate the Horner fold on `idxs.reverse` to `∑ j, c^j * vs.getD idxs[j] 0`
  have hhorner_sum : ∀ (l : List ℕ), (∀ idx ∈ l, idx < gs.length) →
      l.reverse.foldl (fun acc idx => acc * (c : R) + vs2.getD idx 0) (0 : R) =
        ∑ j : Fin l.length, (c : R) ^ j.1 * vs.getD l[j] 0 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a tl ihl =>
      intro hl
      rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ihl (fun idx hi => hl idx (by simp [hi]))]
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      have ha : vs2.getD a 0 = vs.getD a 0 := by
        have hlti : a < vs.length := by rw [hvs_len]; exact hl a (by simp)
        rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ hlti]
      rw [ha, Finset.sum_mul, add_comm]
      simp only [Fin.getElem_fin, Fin.val_zero, pow_zero, one_mul, List.getElem_cons_zero,
        Fin.val_succ, List.getElem_cons_succ, pow_succ]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
  exact hhorner_sum idxs hlt

theorem hornerFromIdxs_bounds (n : ℕ) (c : ℤ) (gs : List (SLPGate n)) (idxs : List ℕ)
    (href : ∀ (m : ℕ) (hm : m < gs.length), gs[m].refsLt m)
    (hlt : ∀ idx ∈ idxs, idx < gs.length) :
    (hornerFromIdxs n c gs idxs).WellFormed ∧
    (hornerFromIdxs n c gs idxs).gates.length = gs.length + 2 + 2 * idxs.length ∧
    (hornerFromIdxs n c gs idxs).deg ≤
      max ((slpScan (fun es g => g.deg es) gs []).foldr max 0) 1 + 2 * idxs.length ∧
    (hornerFromIdxs n c gs idxs).size =
      gs.length + 2 + 2 * idxs.length + (gs.map SLPGate.constBits).sum + bitLen c + bitLen 0 := by
  have hlen : (hornerFromIdxs n c gs idxs).gates.length = gs.length + 2 + 2 * idxs.length := by
    simp [hornerFromIdxs, length_hornerTailGates]; omega
  have hrefTail : ∀ (ridxs : List ℕ) (cur acc : ℕ),
      gs.length < cur → acc < cur → (∀ idx ∈ ridxs, idx < cur) →
      ∀ (m : ℕ) (hm : m < (hornerTailGates (n := n) gs.length ridxs cur acc).length),
        (hornerTailGates (n := n) gs.length ridxs cur acc)[m].refsLt (cur + m) := by
    intro ridxs; induction ridxs with
    | nil => intro _ _ _ _ _ m hm; simp [hornerTailGates] at hm
    | cons idx rest ih =>
      intro cur acc hgc hacc hlt' m hm
      simp only [hornerTailGates] at hm ⊢
      by_cases hm2 : m < 2
      · rw [List.getElem_append_left (by simp; omega)]
        rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
        · exact ⟨hacc, hgc⟩
        · exact ⟨by omega, (hlt' idx (by simp)).trans (by omega)⟩
      · rw [List.getElem_append_right (by simp; omega)]
        have hrec := ih (cur + 2) (cur + 1) (by omega) (by omega)
          (fun j hj => (hlt' j (by simp [hj])).trans (by omega)) (m - 2) (by simp at hm ⊢; omega)
        simpa [show cur + 2 + (m - 2) = cur + m by omega] using hrec
  have hdegTail : ∀ (ridxs : List ℕ) (es : List ℕ) (D : ℕ),
      0 < es.length → gs.length < es.length → es.getD gs.length 0 = 1 →
      es.foldr max 0 ≤ D →
      (slpScan (fun ds g => g.deg ds) (hornerTailGates (n := n) gs.length ridxs es.length (es.length - 1)) es).foldr max 0 ≤
        D + 2 * ridxs.length := by
    intro ridxs; induction ridxs with
    | nil => intro es D _ _ _ hD; simpa [hornerTailGates] using hD
    | cons idx rest ih =>
      intro es D hpos hgc hec hD
      simp only [hornerTailGates, slpScan_append', slpScan_deg_mul, slpScan_deg_add, slpScan_nil]
      set cur := es.length
      set e1 := es ++ [es.getD (cur - 1) 0 + es.getD gs.length 0]
      set e2 := e1 ++ [max (e1.getD cur 0) (e1.getD idx 0) + 1]
      have he1_len : e1.length = cur + 1 := by simp [e1, cur]
      have he2_len : e2.length = cur + 2 := by simp [e2, he1_len]
      have he1_c : e1.getD gs.length 0 = 1 := by rw [List.getD_append _ _ _ _ (by omega)]; exact hec
      have he2_c : e2.getD gs.length 0 = 1 := by rw [List.getD_append _ _ _ _ (by omega), he1_c]
      have hacc_le : es.getD (cur - 1) 0 ≤ D := (getD_le_foldr_max es _).trans hD
      have he1_max : e1.foldr max 0 ≤ D + 1 := by
        simp only [e1, foldr_max_append, List.foldr_cons, List.foldr_nil, hec]
        omega
      have he1_cur : e1.getD cur 0 ≤ D + 1 := (getD_le_foldr_max e1 cur).trans he1_max
      have he1_idx : e1.getD idx 0 ≤ D + 1 := (getD_le_foldr_max e1 idx).trans he1_max
      have he2_max : e2.foldr max 0 ≤ D + 2 := by
        simp only [e2, foldr_max_append, List.foldr_cons, List.foldr_nil]
        omega
      have hrec := ih e2 (D + 2) (by omega) (by omega) he2_c he2_max
      rw [he2_len, show cur + 2 - 1 = cur + 1 by omega] at hrec
      exact hrec.trans (le_of_eq (by simp; omega))
  refine ⟨?_, hlen, ?_, ?_⟩
  · refine ⟨by simp [hornerFromIdxs], fun m hm => ?_⟩
    simp only [hornerFromIdxs] at hm ⊢
    by_cases hmg : m < gs.length
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hmg]
      exact href m hmg
    · by_cases hm2 : m < gs.length + 2
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        rcases (by omega : m - gs.length = 0 ∨ m - gs.length = 1) with h0 | h1
        · simp [h0, SLPGate.refsLt]
        · simp [h1, SLPGate.refsLt]
      · rw [List.getElem_append_right (by simp; omega)]
        have hrec := hrefTail idxs.reverse (gs.length + 2) (gs.length + 1) (by omega) (by omega)
          (fun j hj => (hlt j (List.mem_reverse.1 hj)).trans (by omega))
          (m - (gs.length + 2)) (by simp at hm ⊢; omega)
        simpa [show gs.length + 2 + (m - (gs.length + 2)) = m by omega] using hrec
  · unfold hornerFromIdxs SLP.deg SLP.degs
    rw [slpScan_append', slpScan_append']
    set es := slpScan (fun es g => g.deg es) gs []
    have hes_len : es.length = gs.length := by simp [es, length_slpScan]
    simp only [slpScan_deg_const, slpScan_nil]
    set es2 := (es ++ [1]) ++ [1]
    have hes2_len : es2.length = gs.length + 2 := by simp [es2, hes_len]
    have hes2_c : es2.getD gs.length 0 = 1 := by
      rw [List.getD_append _ _ _ _ (by simp [hes_len]),
        List.getD_append_right _ _ _ _ (by omega)]; simp [hes_len]
    have hD : es2.foldr max 0 ≤ max (es.foldr max 0) 1 := by
      simp only [es2, foldr_max_append, List.foldr_cons, List.foldr_nil]; omega
    have h := hdegTail idxs.reverse es2 (max (es.foldr max 0) 1) (by omega) (by omega) hes2_c hD
    rw [hes2_len, show gs.length + 2 - 1 = gs.length + 1 by omega, List.length_reverse] at h
    exact h
  · unfold SLP.size
    rw [hlen]
    simp only [hornerFromIdxs, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, SLPGate.constBits, constBits_hornerTailGates]
    omega

/-! ### Vandermonde `vdmFromIdxs` -/

theorem length_orderedIndexPairs :
    ∀ idxs : List ℕ, 2 * (orderedIndexPairs idxs).length = idxs.length * (idxs.length - 1)
  | [] => rfl
  | _ :: tl => by
    have ih := length_orderedIndexPairs tl
    simp only [orderedIndexPairs, List.length_append, List.length_map, List.length_cons,
      Nat.add_sub_cancel]
    cases tl with
    | nil => simp [orderedIndexPairs]
    | cons _ _ =>
      simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
      nlinarith

theorem mem_orderedIndexPairs {idxs : List ℕ} {p : ℕ × ℕ} (hp : p ∈ orderedIndexPairs idxs) :
    p.1 ∈ idxs ∧ p.2 ∈ idxs := by
  induction idxs with
  | nil => simp [orderedIndexPairs] at hp
  | cons a tl ih =>
    simp only [orderedIndexPairs, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨b, hb, rfl⟩ | hp
    · exact ⟨by simp, by simp [hb]⟩
    · obtain ⟨h1, h2⟩ := ih hp; exact ⟨by simp [h1], by simp [h2]⟩

theorem length_vdmTailGates :
    ∀ (ps : List (ℕ × ℕ)) (cur acc : ℕ), (vdmTailGates (n := n) ps cur acc).length = 2 * ps.length
  | [], _, _ => rfl
  | (_, _) :: rest, cur, acc => by simp [vdmTailGates, length_vdmTailGates rest]; omega

theorem constBits_vdmTailGates :
    ∀ (ps : List (ℕ × ℕ)) (cur acc : ℕ),
      ((vdmTailGates (n := n) ps cur acc).map SLPGate.constBits).sum = 0
  | [], _, _ => rfl
  | (_, _) :: rest, cur, acc => by simp [vdmTailGates, SLPGate.constBits, constBits_vdmTailGates]

theorem scan_values_vdmTailGates {R : Type*} [CommRing R] (x : Fin n → R) :
    ∀ (ps : List (ℕ × ℕ)) (vs : List R),
      0 < vs.length → (∀ p ∈ ps, p.1 < vs.length ∧ p.2 < vs.length) →
      (slpScan (fun ws g => g.eval x ws) (vdmTailGates ps vs.length (vs.length - 1)) vs).getD
        (vs.length + 2 * ps.length - 1) 0 =
        vs.getD (vs.length - 1) 0 * (ps.map fun p => vs.getD p.2 0 - vs.getD p.1 0).prod
  | [], vs, _, _ => by simp [vdmTailGates]
  | (a, b) :: rest, vs, hpos, hlt => by
    simp only [vdmTailGates, slpScan_append', slpScan_eval_sub, slpScan_eval_mul, slpScan_nil]
    set cur := vs.length
    set v1 := vs ++ [vs.getD b 0 - vs.getD a 0]
    set v2 := v1 ++ [v1.getD (cur - 1) 0 * v1.getD cur 0]
    have hv1_len : v1.length = cur + 1 := by simp [v1, cur]
    have hv2_len : v2.length = cur + 2 := by simp [v2, hv1_len]
    have hv1_acc : v1.getD (cur - 1) 0 = vs.getD (cur - 1) 0 :=
      List.getD_append _ _ _ _ (by omega)
    have hv1_sub : v1.getD cur 0 = vs.getD b 0 - vs.getD a 0 := by
      rw [List.getD_append_right _ _ _ _ le_rfl]; simp
    have hv2_last : v2.getD (cur + 1) 0 = vs.getD (cur - 1) 0 * (vs.getD b 0 - vs.getD a 0) := by
      rw [List.getD_append_right _ _ _ _ (by omega), show cur + 1 - v1.length = 0 by omega,
        List.getD_cons_zero, hv1_acc, hv1_sub]
    have hlt2 : ∀ p ∈ rest, p.1 < v2.length ∧ p.2 < v2.length := fun p hp => by
      have ⟨h1, h2⟩ := hlt p (by simp [hp]); exact ⟨h1.trans_le (by omega), h2.trans_le (by omega)⟩
    have ih := scan_values_vdmTailGates x rest v2 (by omega) hlt2
    have hmap : rest.map (fun p => v2.getD p.2 0 - v2.getD p.1 0) =
        rest.map (fun p => vs.getD p.2 0 - vs.getD p.1 0) := by
      refine List.map_congr_left fun p hp => ?_
      have ⟨h1, h2⟩ := hlt p (by simp [hp])
      rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ h2,
        List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ h1]
    rw [hv2_len, show cur + 2 - 1 = cur + 1 by omega, hv2_last, hmap] at ih
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]
    rw [show cur + 2 * ((a, b) :: rest).length - 1 = cur + 2 + 2 * rest.length - 1 by simp; omega]
    exact ih

theorem vdmFromIdxs_eval {R : Type*} [CommRing R] (x : Fin n → R)
    (gs : List (SLPGate n)) (idxs : List ℕ) (hlt : ∀ idx ∈ idxs, idx < gs.length) :
    (vdmFromIdxs n gs idxs).eval x =
      ((orderedIndexPairs idxs).map fun p =>
        (slpScan (fun ws g => g.eval x ws) gs []).getD p.2 0 -
        (slpScan (fun ws g => g.eval x ws) gs []).getD p.1 0).prod := by
  set vs := slpScan (fun ws g => g.eval x ws) gs []
  have hvs_len : vs.length = gs.length := by simp [vs, length_slpScan]
  unfold vdmFromIdxs SLP.eval SLP.values
  rw [getLastD_eq_getD, slpScan_append', slpScan_append']
  simp only [slpScan_eval_const, slpScan_nil]
  set vs1 := vs ++ [((1 : ℤ) : R)]
  have hvs1_len : vs1.length = gs.length + 1 := by simp [vs1, hvs_len]
  have hvs1_last : vs1.getD gs.length 0 = 1 := by
    rw [List.getD_append_right _ _ _ _ (by omega)]; simp [hvs_len]
  have hltp : ∀ p ∈ orderedIndexPairs idxs, p.1 < vs1.length ∧ p.2 < vs1.length := fun p hp => by
    obtain ⟨h1, h2⟩ := mem_orderedIndexPairs hp
    exact ⟨(hlt _ h1).trans_le (by omega), (hlt _ h2).trans_le (by omega)⟩
  have h := scan_values_vdmTailGates x (orderedIndexPairs idxs) vs1 (by omega) hltp
  rw [hvs1_len, Nat.add_sub_cancel, hvs1_last, one_mul] at h
  have hlen_tot : (slpScan (fun ws g => g.eval x ws)
      (vdmTailGates (orderedIndexPairs idxs) (gs.length + 1) gs.length) vs1).length =
      gs.length + 1 + 2 * (orderedIndexPairs idxs).length := by
    rw [length_slpScan, hvs1_len, length_vdmTailGates]
  rw [hlen_tot, h]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  obtain ⟨h1, h2⟩ := mem_orderedIndexPairs hp
  rw [List.getD_append _ _ _ _ (by rw [hvs_len]; exact hlt _ h2),
    List.getD_append _ _ _ _ (by rw [hvs_len]; exact hlt _ h1)]

theorem vdmFromIdxs_bounds (n : ℕ) (gs : List (SLPGate n)) (idxs : List ℕ)
    (href : ∀ (m : ℕ) (hm : m < gs.length), gs[m].refsLt m)
    (hlt : ∀ idx ∈ idxs, idx < gs.length) :
    (vdmFromIdxs n gs idxs).WellFormed ∧
    (vdmFromIdxs n gs idxs).gates.length = gs.length + 1 + idxs.length * (idxs.length - 1) ∧
    (vdmFromIdxs n gs idxs).deg ≤
      max ((slpScan (fun es g => g.deg es) gs []).foldr max 0) 1 +
        (orderedIndexPairs idxs).length * (max ((slpScan (fun es g => g.deg es) gs []).foldr max 0) 1 + 1) ∧
    (vdmFromIdxs n gs idxs).size =
      gs.length + 1 + idxs.length * (idxs.length - 1) + (gs.map SLPGate.constBits).sum + bitLen 1 := by
  have hp2 := length_orderedIndexPairs idxs
  have hlen : (vdmFromIdxs n gs idxs).gates.length = gs.length + 1 + idxs.length * (idxs.length - 1) := by
    simp [vdmFromIdxs, length_vdmTailGates, hp2]; omega
  have hrefTail : ∀ (ps : List (ℕ × ℕ)) (cur acc : ℕ),
      acc < cur → (∀ p ∈ ps, p.1 < cur ∧ p.2 < cur) →
      ∀ (m : ℕ) (hm : m < (vdmTailGates (n := n) ps cur acc).length),
        (vdmTailGates (n := n) ps cur acc)[m].refsLt (cur + m) := by
    intro ps; induction ps with
    | nil => intro _ _ _ _ m hm; simp [vdmTailGates] at hm
    | cons p rest ih =>
      rcases p with ⟨a, b⟩
      intro cur acc hacc hlt' m hm
      simp only [vdmTailGates] at hm ⊢
      by_cases hm2 : m < 2
      · rw [List.getElem_append_left (by simp only [List.length_cons, List.length_nil]; omega)]
        rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
        · have ⟨ha, hb⟩ := hlt' (a, b) (by simp); exact ⟨hb, ha⟩
        · exact ⟨by omega, by omega⟩
      · rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
        have hrec := ih (cur + 2) (cur + 1) (by omega)
          (fun q hq => by have ⟨h1, h2⟩ := hlt' q (by simp [hq]); exact ⟨h1.trans (by omega), h2.trans (by omega)⟩)
          (m - 2) (by simp at hm ⊢; omega)
        simpa [show cur + 2 + (m - 2) = cur + m by omega] using hrec
  have hdegTail : ∀ (ps : List (ℕ × ℕ)) (es : List ℕ) (D : ℕ),
      0 < es.length →
      (∀ p ∈ ps, p.1 < es.length ∧ p.2 < es.length ∧ es.getD p.1 0 ≤ D ∧ es.getD p.2 0 ≤ D) →
      (slpScan (fun ds g => g.deg ds) (vdmTailGates (n := n) ps es.length (es.length - 1)) es).foldr max 0 ≤
        max (es.foldr max 0) (es.getD (es.length - 1) 0 + ps.length * (D + 1)) := by
    intro ps; induction ps with
    | nil => intro es D _ _; simp [vdmTailGates]
    | cons p rest ih =>
      rcases p with ⟨a, b⟩
      intro es D hpos hle
      simp only [vdmTailGates, slpScan_append', slpScan_deg_sub, slpScan_deg_mul, slpScan_nil]
      set cur := es.length
      set e1 := es ++ [max (es.getD b 0) (es.getD a 0) + 1]
      set e2 := e1 ++ [e1.getD (cur - 1) 0 + e1.getD cur 0]
      have he1_len : e1.length = cur + 1 := by simp [e1, cur]
      have he2_len : e2.length = cur + 2 := by simp [e2, he1_len]
      have ⟨_, _, ha, hb⟩ := hle (a, b) (by simp)
      dsimp only at ha hb
      have he1_acc : e1.getD (cur - 1) 0 = es.getD (cur - 1) 0 := List.getD_append _ _ _ _ (by omega)
      have he1_sub : e1.getD cur 0 = max (es.getD b 0) (es.getD a 0) + 1 := by
        rw [List.getD_append_right _ _ _ _ le_rfl]; simp
      have he2_last : e2.getD (cur + 1) 0 ≤ es.getD (cur - 1) 0 + (D + 1) := by
        rw [List.getD_append_right _ _ _ _ (by omega), show cur + 1 - e1.length = 0 by omega,
          List.getD_cons_zero, he1_acc, he1_sub]
        omega
      have hle2 : ∀ q ∈ rest, q.1 < e2.length ∧ q.2 < e2.length ∧ e2.getD q.1 0 ≤ D ∧ e2.getD q.2 0 ≤ D := by
        intro q hq
        have ⟨h1lt, h2lt, h1, h2⟩ := hle q (by simp [hq])
        have hget : ∀ k, k < cur → e2.getD k 0 = es.getD k 0 := fun k hk => by
          rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ hk]
        exact ⟨by omega, by omega, by rw [hget _ h1lt]; exact h1, by rw [hget _ h2lt]; exact h2⟩
      have he2_max : e2.foldr max 0 ≤ max (es.foldr max 0) (es.getD (cur - 1) 0 + (D + 1)) := by
        simp only [e2, e1, foldr_max_append, List.foldr_cons, List.foldr_nil, he1_acc, he1_sub]
        omega
      have ih' := ih e2 D (by omega) hle2
      rw [he2_len, show cur + 2 - 1 = cur + 1 by omega] at ih'
      refine ih'.trans ?_
      simp only [List.length_cons, Nat.succ_mul]
      omega
  refine ⟨?_, hlen, ?_, ?_⟩
  · refine ⟨by simp [vdmFromIdxs], fun m hm => ?_⟩
    simp only [vdmFromIdxs] at hm ⊢
    by_cases hmg : m < gs.length
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hmg]; exact href m hmg
    · by_cases hm1 : m = gs.length
      · subst hm1; rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]; simp [SLPGate.refsLt]
      · rw [List.getElem_append_right (by simp; omega)]
        have hrec := hrefTail (orderedIndexPairs idxs) (gs.length + 1) gs.length (by omega)
          (fun p hp => by obtain ⟨h1, h2⟩ := mem_orderedIndexPairs hp; exact ⟨(hlt _ h1).trans (by omega), (hlt _ h2).trans (by omega)⟩)
          (m - (gs.length + 1)) (by simp at hm ⊢; omega)
        simpa [show gs.length + 1 + (m - (gs.length + 1)) = m by omega] using hrec
  · unfold vdmFromIdxs SLP.deg SLP.degs
    rw [slpScan_append', slpScan_append']
    set es := slpScan (fun es g => g.deg es) gs []
    have hes_len : es.length = gs.length := by simp [es, length_slpScan]
    simp only [slpScan_deg_const, slpScan_nil]
    set es1 := es ++ [1]
    have hes1_len : es1.length = gs.length + 1 := by simp [es1, hes_len]
    have hes1_last : es1.getD gs.length 0 = 1 := by
      rw [List.getD_append_right _ _ _ _ (by omega)]; simp [hes_len]
    set D := max (es.foldr max 0) 1
    have hle1 : ∀ p ∈ orderedIndexPairs idxs,
        p.1 < es1.length ∧ p.2 < es1.length ∧ es1.getD p.1 0 ≤ D ∧ es1.getD p.2 0 ≤ D := by
      intro p hp
      obtain ⟨h1, h2⟩ := mem_orderedIndexPairs hp
      have h1lt : p.1 < es.length := by rw [hes_len]; exact hlt _ h1
      have h2lt : p.2 < es.length := by rw [hes_len]; exact hlt _ h2
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [List.getD_append _ _ _ _ h1lt]
        exact (getD_le_foldr_max es _).trans (le_max_left _ _)
      · rw [List.getD_append _ _ _ _ h2lt]
        exact (getD_le_foldr_max es _).trans (le_max_left _ _)
    have h := hdegTail (orderedIndexPairs idxs) es1 D (by omega) hle1
    rw [hes1_len, Nat.add_sub_cancel, hes1_last] at h
    have hes1_max : es1.foldr max 0 = D := by
      simp only [es1, D, foldr_max_append, List.foldr_cons, List.foldr_nil]; omega
    rw [hes1_max] at h
    refine h.trans ?_
    have h1D : 1 ≤ D := le_max_right _ _
    omega
  · unfold SLP.size
    rw [hlen]
    simp only [vdmFromIdxs, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, SLPGate.constBits, constBits_vdmTailGates]
    omega

/-! ### Shifted product `prodShiftSLP` -/

theorem length_prodShiftTail (i_t : ℕ) :
    ∀ (zs : List (SLP n)) (cur acc : ℕ),
      (prodShiftTail i_t zs cur acc).length = (zs.map fun z => z.gates.length + 2).sum
  | [], _, _ => rfl
  | z :: rest, cur, acc => by
    simp [prodShiftTail, length_prodShiftTail i_t rest]; omega

theorem constBits_prodShiftTail (i_t : ℕ) :
    ∀ (zs : List (SLP n)) (cur acc : ℕ),
      ((prodShiftTail i_t zs cur acc).map SLPGate.constBits).sum =
        (zs.map fun z => (z.gates.map SLPGate.constBits).sum).sum
  | [], _, _ => rfl
  | z :: rest, cur, acc => by
    have hcb : (z.gates.map (SLPGate.constBits ∘ SLPGate.shift cur)).sum =
        (z.gates.map SLPGate.constBits).sum := by
      congr 1; exact List.map_congr_left fun g _ => SLPGate.constBits_shift _ g
    simp [prodShiftTail, SLPGate.constBits, List.map_map, hcb, constBits_prodShiftTail i_t rest]

theorem scan_values_prodShiftTail {R : Type*} [CommRing R] (x : Fin n → R) (t : R) (i_t : ℕ) :
    ∀ (zs : List (SLP n)) (vs : List R),
      0 < vs.length → i_t < vs.length → vs.getD i_t 0 = t →
      (∀ z ∈ zs, z.WellFormed) →
      (slpScan (fun ws g => g.eval x ws) (prodShiftTail i_t zs vs.length (vs.length - 1)) vs).getD
        (vs.length + (zs.map fun z => z.gates.length + 2).sum - 1) 0 =
        vs.getD (vs.length - 1) 0 * (zs.map fun z => t - z.eval x).prod
  | [], vs, _, _, _, _ => by simp [prodShiftTail]
  | z :: rest, vs, hpos, hit, hvt, hW => by
    have hWz : z.WellFormed := hW z (by simp)
    have hzpos : 0 < z.gates.length := List.length_pos_iff.2 hWz.1
    simp only [prodShiftTail, slpScan_append', slpScan_eval_sub, slpScan_eval_mul, slpScan_nil]
    rw [slpScan_values_shift x vs hWz]
    set cur := vs.length
    set v1 := vs ++ z.values x
    set v2 := v1 ++ [v1.getD i_t 0 - v1.getD (cur + z.gates.length - 1) 0]
    set v3 := v2 ++ [v2.getD (cur - 1) 0 * v2.getD (cur + z.gates.length) 0]
    have hzv_len : (z.values x).length = z.gates.length := by simp [SLP.values, length_slpScan]
    have hv1_len : v1.length = cur + z.gates.length := by simp [v1, cur, hzv_len]
    have hv2_len : v2.length = cur + z.gates.length + 1 := by simp [v2, hv1_len]
    have hv3_len : v3.length = cur + z.gates.length + 2 := by simp [v3, hv2_len]
    have hv1_t : v1.getD i_t 0 = t := by rw [List.getD_append _ _ _ _ (by omega)]; exact hvt
    have hv1_z : v1.getD (cur + z.gates.length - 1) 0 = z.eval x := by
      rw [List.getD_append_right _ _ _ _ (by omega),
        show cur + z.gates.length - 1 - cur = (z.values x).length - 1 by omega, ← getLastD_eq_getD]
      rfl
    have hv2_sub : v2.getD (cur + z.gates.length) 0 = t - z.eval x := by
      rw [List.getD_append_right _ _ _ _ (by omega), show cur + z.gates.length - v1.length = 0 by omega,
        List.getD_cons_zero, hv1_t, hv1_z]
    have hv2_acc : v2.getD (cur - 1) 0 = vs.getD (cur - 1) 0 := by
      rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
    have hv3_t : v3.getD i_t 0 = t := by
      rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega), hv1_t]
    have hv3_last : v3.getD (cur + z.gates.length + 1) 0 = vs.getD (cur - 1) 0 * (t - z.eval x) := by
      rw [List.getD_append_right _ _ _ _ (by omega), show cur + z.gates.length + 1 - v2.length = 0 by omega,
        List.getD_cons_zero, hv2_acc, hv2_sub]
    have ih := scan_values_prodShiftTail x t i_t rest v3 (by omega) (by omega) hv3_t
      (fun w hw => hW w (by simp [hw]))
    rw [hv3_len, show cur + z.gates.length + 2 - 1 = cur + z.gates.length + 1 by omega, hv3_last] at ih
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    have hidx : cur + (z.gates.length + 2 + (rest.map fun w => w.gates.length + 2).sum) - 1 =
        cur + z.gates.length + 2 + (rest.map fun w => w.gates.length + 2).sum - 1 := by omega
    rw [hidx, ih, mul_assoc]

theorem prodShiftSLP_spec (n : ℕ) (t : ℤ) (zs : List (SLP n)) (hW : ∀ z ∈ zs, z.WellFormed) :
    (prodShiftSLP n t zs).WellFormed ∧
    (∀ {R : Type*} [CommRing R] (x : Fin n → R),
      (prodShiftSLP n t zs).eval x = (zs.map fun z => (t : R) - z.eval x).prod) ∧
    (prodShiftSLP n t zs).gates.length = 2 + (zs.map fun z => z.gates.length + 2).sum ∧
    (prodShiftSLP n t zs).deg ≤ 1 + (zs.map fun z => max z.deg 1 + 1).sum ∧
    (prodShiftSLP n t zs).size =
      2 + bitLen t + bitLen 1 + (zs.map fun z => z.size + 2).sum := by
  have hlen : (prodShiftSLP n t zs).gates.length = 2 + (zs.map fun z => z.gates.length + 2).sum := by
    simp [prodShiftSLP, length_prodShiftTail]; omega
  have hrefTail : ∀ (l : List (SLP n)) (cur acc : ℕ),
      0 < cur → acc < cur → (∀ z ∈ l, z.WellFormed) →
      ∀ (m : ℕ) (hm : m < (prodShiftTail (n := n) 0 l cur acc).length),
        (prodShiftTail (n := n) 0 l cur acc)[m].refsLt (cur + m) := by
    intro l; induction l with
    | nil => intro _ _ _ _ _ m hm; simp [prodShiftTail] at hm
    | cons z rest ih =>
      intro cur acc h0 hacc hWl m hm
      have hWz := hWl z (by simp)
      have hzpos : 0 < z.gates.length := List.length_pos_iff.2 hWz.1
      simp only [prodShiftTail] at hm ⊢
      by_cases hm1 : m < z.gates.length
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_map]
        have h := SLPGate.refsLt_shift cur m z.gates[m] (hWz.2 m hm1)
        simpa [Nat.add_comm] using h
      · by_cases hm2 : m < z.gates.length + 2
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
          rcases (by omega : m - z.gates.length = 0 ∨ m - z.gates.length = 1) with h0' | h1'
          · simp [h0', SLPGate.refsLt]; omega
          · simp [h1', SLPGate.refsLt]; omega
        · rw [List.getElem_append_right (by simp; omega)]
          have hrec := ih (cur + z.gates.length + 2) (cur + z.gates.length + 1) (by omega) (by omega)
            (fun w hw => hWl w (by simp [hw])) (m - (z.gates.length + 2))
            (by simp at hm ⊢; omega)
          simpa [show cur + z.gates.length + 2 + (m - (z.gates.length + 2)) = cur + m by omega] using hrec
  have hdegTail : ∀ (l : List (SLP n)) (es : List ℕ),
      0 < es.length → es.getD 0 0 = 1 → (∀ z ∈ l, z.WellFormed) →
      (slpScan (fun ds g => g.deg ds) (prodShiftTail (n := n) 0 l es.length (es.length - 1)) es).foldr max 0 ≤
        max (es.foldr max 0) (es.getD (es.length - 1) 0 + (l.map fun z => max z.deg 1 + 1).sum) := by
    intro l; induction l with
    | nil => intro es _ _ _; simp [prodShiftTail]
    | cons z rest ih =>
      intro es hpos he0 hWl
      have hWz := hWl z (by simp)
      have hzpos : 0 < z.gates.length := List.length_pos_iff.2 hWz.1
      simp only [prodShiftTail, slpScan_append', slpScan_deg_sub, slpScan_deg_mul, slpScan_nil]
      rw [slpScan_degs_shift es hWz]
      set cur := es.length
      set e1 := es ++ z.degs
      set e2 := e1 ++ [max (e1.getD 0 0) (e1.getD (cur + z.gates.length - 1) 0) + 1]
      set e3 := e2 ++ [e2.getD (cur - 1) 0 + e2.getD (cur + z.gates.length) 0]
      have hzd_len : z.degs.length = z.gates.length := by simp [SLP.degs, length_slpScan]
      have he1_len : e1.length = cur + z.gates.length := by simp [e1, cur, hzd_len]
      have he2_len : e2.length = cur + z.gates.length + 1 := by simp [e2, he1_len]
      have he3_len : e3.length = cur + z.gates.length + 2 := by simp [e3, he2_len]
      have he1_0 : e1.getD 0 0 = 1 := by rw [List.getD_append _ _ _ _ (by omega)]; exact he0
      have he1_z : e1.getD (cur + z.gates.length - 1) 0 ≤ z.deg := by
        rw [List.getD_append_right _ _ _ _ (by omega)]
        exact getD_le_foldr_max z.degs _
      have he2_sub : e2.getD (cur + z.gates.length) 0 ≤ max z.deg 1 + 1 := by
        rw [List.getD_append_right _ _ _ _ (by omega), show cur + z.gates.length - e1.length = 0 by omega,
          List.getD_cons_zero, he1_0]
        omega
      have he2_acc : e2.getD (cur - 1) 0 = es.getD (cur - 1) 0 := by
        rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
      have he3_0 : e3.getD 0 0 = 1 := by
        rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega), he1_0]
      have he3_last : e3.getD (cur + z.gates.length + 1) 0 ≤ es.getD (cur - 1) 0 + (max z.deg 1 + 1) := by
        rw [List.getD_append_right _ _ _ _ (by omega), show cur + z.gates.length + 1 - e2.length = 0 by omega,
          List.getD_cons_zero, he2_acc]
        omega
      have he3_max : e3.foldr max 0 ≤ max (es.foldr max 0) (es.getD (cur - 1) 0 + (max z.deg 1 + 1)) := by
        have h1_max : e1.foldr max 0 = max (es.foldr max 0) z.deg := by
          change (es ++ z.degs).foldr max 0 = max (es.foldr max 0) (z.degs.foldr max 0)
          exact foldr_max_append es z.degs
        have he2_max : e2.foldr max 0 ≤ max (es.foldr max 0) (max z.deg 1 + 1) := by
          simp only [e2, foldr_max_append, List.foldr_cons, List.foldr_nil, h1_max, he1_0]
          omega
        simp only [e3, foldr_max_append, List.foldr_cons, List.foldr_nil, he2_acc]
        omega
      have ih' := ih e3 (by omega) he3_0 (fun w hw => hWl w (by simp [hw]))
      rw [he3_len, show cur + z.gates.length + 2 - 1 = cur + z.gates.length + 1 by omega] at ih'
      refine ih'.trans ?_
      simp only [List.map_cons, List.sum_cons]
      omega
  refine ⟨?_, ?_, hlen, ?_, ?_⟩
  · refine ⟨by simp [prodShiftSLP], fun m hm => ?_⟩
    simp only [prodShiftSLP] at hm ⊢
    by_cases hm2 : m < 2
    · rw [List.getElem_append_left (by simp only [List.length_cons, List.length_nil]; omega)]
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> trivial
    · rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
      have hrec := hrefTail zs 2 1 (by omega) (by omega) hW (m - 2) (by simp at hm ⊢; omega)
      simpa [show 2 + (m - 2) = m by omega] using hrec
  · intro R _ x
    change (slpScan (fun ws g => g.eval x ws) ([.const t, .const 1] ++ prodShiftTail 0 zs 2 1) []).getLastD 0 = _
    rw [getLastD_eq_getD, slpScan_append']
    simp only [slpScan_eval_const, slpScan_nil]
    set vs2 : List R := ([] ++ [(t : R)]) ++ [((1 : ℤ) : R)]
    have h := scan_values_prodShiftTail x (t : R) 0 zs vs2 (by simp [vs2]) (by simp [vs2])
      (by simp [vs2]) hW
    have hlen_tot : (slpScan (fun ws g => g.eval x ws) (prodShiftTail 0 zs 2 1) vs2).length =
        2 + (zs.map fun z => z.gates.length + 2).sum := by
      rw [length_slpScan, length_prodShiftTail]; simp [vs2]
    rw [hlen_tot]
    simpa [vs2] using h
  · change (slpScan (fun ds g => g.deg ds) ([.const t, .const 1] ++ prodShiftTail 0 zs 2 1) []).foldr max 0 ≤ _
    rw [slpScan_append']
    simp only [slpScan_deg_const, slpScan_nil]
    have h := hdegTail zs (([] ++ [1]) ++ [1]) (by simp) (by simp) hW
    simpa [foldr_max_append] using h
  · change (prodShiftSLP n t zs).gates.length + ((prodShiftSLP n t zs).gates.map SLPGate.constBits).sum = _
    rw [hlen]
    simp only [prodShiftSLP, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, SLPGate.constBits, constBits_prodShiftTail]
    have hsum : (zs.map fun z => z.gates.length + 2).sum +
        (zs.map fun z => (z.gates.map SLPGate.constBits).sum).sum =
        (zs.map fun z => z.size + 2).sum := by
      induction zs with
      | nil => simp
      | cons z tl ih => simp [SLP.size]; omega
    omega

end SLPLemmas

end GaloisGroups.E2E.Primitive
