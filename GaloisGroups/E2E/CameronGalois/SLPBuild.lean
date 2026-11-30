import Mathlib
import GaloisGroups.E2E.Interface.SLP

/-!
# Expression trees compiled to straight-line programs

`SExpr n` is an expression tree over `ℤ` in the variables `X_0, …, X_{n-1}`; `SExpr.toSLP e` lists
its gates in post-order. The compiled program computes the value of the tree
(`SExpr.eval_toSLP`, `SExpr.toMvPolynomial_toSLP`), its size is the number of nodes plus the bit
sizes of the constants (`SExpr.size_toSLP`), and its degree bound is the degree bound of the tree
(`SExpr.deg_toSLP_le`: `1` at leaves, `max + 1` at sums and differences, the sum at products).

`sumE`, `prodE`, `powE`: sums and products of lists of trees and powers, with their values.
-/

namespace GaloisGroups.E2E

/-- Expression trees over `ℤ`. -/
inductive SExpr (n : ℕ) : Type
  | const (c : ℤ)
  | var (i : Fin n)
  | add (a b : SExpr n)
  | sub (a b : SExpr n)
  | mul (a b : SExpr n)

namespace SExpr

variable {n : ℕ}

/-- The value of a tree. -/
def eval {R : Type*} [CommRing R] (x : Fin n → R) : SExpr n → R
  | const c => (c : R)
  | var i => x i
  | add a b => a.eval x + b.eval x
  | sub a b => a.eval x - b.eval x
  | mul a b => a.eval x * b.eval x

/-- The number of nodes. -/
def nodes : SExpr n → ℕ
  | const _ => 1
  | var _ => 1
  | add a b => a.nodes + b.nodes + 1
  | sub a b => a.nodes + b.nodes + 1
  | mul a b => a.nodes + b.nodes + 1

/-- The bit sizes of the constants. -/
def cbits : SExpr n → ℕ
  | const c => bitLen c
  | var _ => 0
  | add a b => a.cbits + b.cbits
  | sub a b => a.cbits + b.cbits
  | mul a b => a.cbits + b.cbits

/-- The degree bound of a tree (the rule of `SLPGate.deg`). -/
def tdeg : SExpr n → ℕ
  | const _ => 1
  | var _ => 1
  | add a b => max a.tdeg b.tdeg + 1
  | sub a b => max a.tdeg b.tdeg + 1
  | mul a b => a.tdeg + b.tdeg

/-- The gates of a tree whose first gate is at position `off`. -/
def emit : SExpr n → ℕ → List (SLPGate n)
  | const c, _ => [.const c]
  | var i, _ => [.var i]
  | add a b, off =>
    let ga := a.emit off
    let gb := b.emit (off + ga.length)
    ga ++ gb ++ [.add (off + ga.length - 1) (off + ga.length + gb.length - 1)]
  | sub a b, off =>
    let ga := a.emit off
    let gb := b.emit (off + ga.length)
    ga ++ gb ++ [.sub (off + ga.length - 1) (off + ga.length + gb.length - 1)]
  | mul a b, off =>
    let ga := a.emit off
    let gb := b.emit (off + ga.length)
    ga ++ gb ++ [.mul (off + ga.length - 1) (off + ga.length + gb.length - 1)]

/-- The straight-line program of a tree. -/
def toSLP (e : SExpr n) : SLP n := ⟨e.emit 0⟩

theorem length_emit : ∀ (e : SExpr n) (off : ℕ), (e.emit off).length = e.nodes
  | const _, _ => rfl
  | var _, _ => rfl
  | add a b, off => by simp [emit, nodes, length_emit a, length_emit b]; omega
  | sub a b, off => by simp [emit, nodes, length_emit a, length_emit b]; omega
  | mul a b, off => by simp [emit, nodes, length_emit a, length_emit b]; omega

theorem nodes_pos (e : SExpr n) : 0 < e.nodes := by
  cases e <;> simp [nodes]

theorem constBits_emit : ∀ (e : SExpr n) (off : ℕ),
    ((e.emit off).map SLPGate.constBits).sum = e.cbits
  | const _, _ => by simp [emit, cbits, SLPGate.constBits]
  | var _, _ => by simp [emit, cbits, SLPGate.constBits]
  | add a b, off => by
    simp [emit, cbits, constBits_emit a, constBits_emit b, SLPGate.constBits]
  | sub a b, off => by
    simp [emit, cbits, constBits_emit a, constBits_emit b, SLPGate.constBits]
  | mul a b, off => by
    simp [emit, cbits, constBits_emit a, constBits_emit b, SLPGate.constBits]

/-- **Size of the compiled program.** -/
theorem size_toSLP (e : SExpr n) : e.toSLP.size = e.nodes + e.cbits := by
  rw [SLP.size, toSLP, length_emit, constBits_emit]

theorem slpScan_append {α : Type*} (step : List α → SLPGate n → α) :
    ∀ (gs hs : List (SLPGate n)) (acc : List α),
      slpScan step (gs ++ hs) acc = slpScan step hs (slpScan step gs acc)
  | [], hs, acc => rfl
  | g :: gs, hs, acc => by
    rw [List.cons_append, slpScan_cons, slpScan_cons, slpScan_append step gs hs]

theorem getD_append_last {α : Type*} (l w : List α) (d : α) (hw : w ≠ []) :
    (l ++ w).getD (l.length + w.length - 1) d = w.getLast hw := by
  have hlen : 0 < w.length := List.length_pos_iff.2 hw
  rw [List.getD_append_right _ _ _ _ (by omega)]
  rw [show l.length + w.length - 1 - l.length = w.length - 1 by omega, List.getLast_eq_getElem,
    List.getD_eq_getElem]

/-- **The scan of a compiled tree**, for a step function that reads earlier entries by position: the
entries appended are as many as the nodes, and the last one is the value of the tree under the
corresponding operations. -/
theorem scan_emit {α : Type*} (d : α) (step : List α → SLPGate n → α)
    (fc : ℤ → α) (fv : Fin n → α) (fa fs fm : α → α → α)
    (hc : ∀ acc c, step acc (.const c) = fc c) (hv : ∀ acc i, step acc (.var i) = fv i)
    (ha : ∀ acc j k, step acc (.add j k) = fa (acc.getD j d) (acc.getD k d))
    (hs : ∀ acc j k, step acc (.sub j k) = fs (acc.getD j d) (acc.getD k d))
    (hm : ∀ acc j k, step acc (.mul j k) = fm (acc.getD j d) (acc.getD k d))
    (sem : SExpr n → α)
    (hsc : ∀ c, sem (const c) = fc c) (hsv : ∀ i, sem (var i) = fv i)
    (hsa : ∀ a b, sem (add a b) = fa (sem a) (sem b))
    (hss : ∀ a b, sem (sub a b) = fs (sem a) (sem b))
    (hsm : ∀ a b, sem (mul a b) = fm (sem a) (sem b))
    (rel : α → α → Prop) (hrefl : ∀ x, rel x x)
    (hra : ∀ w x y, rel w x ∨ rel w y → rel w (fa x y))
    (hrs : ∀ w x y, rel w x ∨ rel w y → rel w (fs x y))
    (hrm : ∀ w x y, rel w x ∨ rel w y → rel w (fm x y)) :
    ∀ (e : SExpr n) (acc : List α), ∃ ws : List α, ∃ hw : ws ≠ [],
      slpScan step (e.emit acc.length) acc = acc ++ ws ∧ ws.length = e.nodes ∧
        ws.getLast hw = sem e ∧ ∀ w ∈ ws, rel w (sem e) := by
  intro e
  induction e with
  | const c =>
    intro acc
    exact ⟨[fc c], by simp, by simp [emit, hc], rfl, by simp [hsc], by simp [hsc, hrefl]⟩
  | var i =>
    intro acc
    exact ⟨[fv i], by simp, by simp [emit, hv], rfl, by simp [hsv], by simp [hsv, hrefl]⟩
  | add a b iha ihb =>
    intro acc
    obtain ⟨wa, hwa, hsa', hla, hlasta, hra'⟩ := iha acc
    obtain ⟨wb, hwb, hsb', hlb, hlastb, hrb'⟩ := ihb (acc ++ wa)
    refine ⟨wa ++ wb ++ [fa (sem a) (sem b)], by simp, ?_, by simp [nodes, hla, hlb]; omega,
      by simp [hsa], ?_⟩
    swap
    · intro w hw'
      rw [hsa]
      simp only [List.mem_append, List.mem_singleton] at hw'
      rcases hw' with (hw' | hw') | rfl
      · exact hra w _ _ (Or.inl (hra' w hw'))
      · exact hra w _ _ (Or.inr (hrb' w hw'))
      · exact hrefl _
    simp only [emit, slpScan_append, slpScan_cons, slpScan_nil, length_emit]
    rw [← hla, ← hlb, hsa']
    have hsb'' : slpScan step (b.emit (acc.length + wa.length)) (acc ++ wa) = acc ++ wa ++ wb := by
      simpa using hsb'
    rw [hsb'', ha]
    have h1 : (acc ++ wa ++ wb).getD (acc.length + wa.length - 1) d = sem a := by
      rw [List.getD_append _ _ _ _ (by
        simp only [List.length_append]
        have := List.length_pos_iff.2 hwa
        omega)]
      rw [getD_append_last acc wa d hwa, hlasta]
    have h2 : (acc ++ wa ++ wb).getD (acc.length + wa.length + wb.length - 1) d = sem b := by
      have := getD_append_last (acc ++ wa) wb d hwb
      simp only [List.length_append] at this
      rw [this, hlastb]
    rw [h1, h2]
    simp [List.append_assoc]
  | sub a b iha ihb =>
    intro acc
    obtain ⟨wa, hwa, hsa', hla, hlasta, hra'⟩ := iha acc
    obtain ⟨wb, hwb, hsb', hlb, hlastb, hrb'⟩ := ihb (acc ++ wa)
    refine ⟨wa ++ wb ++ [fs (sem a) (sem b)], by simp, ?_, by simp [nodes, hla, hlb]; omega,
      by simp [hss], ?_⟩
    swap
    · intro w hw'
      rw [hss]
      simp only [List.mem_append, List.mem_singleton] at hw'
      rcases hw' with (hw' | hw') | rfl
      · exact hrs w _ _ (Or.inl (hra' w hw'))
      · exact hrs w _ _ (Or.inr (hrb' w hw'))
      · exact hrefl _
    simp only [emit, slpScan_append, slpScan_cons, slpScan_nil, length_emit]
    rw [← hla, ← hlb, hsa']
    have hsb'' : slpScan step (b.emit (acc.length + wa.length)) (acc ++ wa) = acc ++ wa ++ wb := by
      simpa using hsb'
    rw [hsb'', hs]
    have h1 : (acc ++ wa ++ wb).getD (acc.length + wa.length - 1) d = sem a := by
      rw [List.getD_append _ _ _ _ (by
        simp only [List.length_append]
        have := List.length_pos_iff.2 hwa
        omega)]
      rw [getD_append_last acc wa d hwa, hlasta]
    have h2 : (acc ++ wa ++ wb).getD (acc.length + wa.length + wb.length - 1) d = sem b := by
      have := getD_append_last (acc ++ wa) wb d hwb
      simp only [List.length_append] at this
      rw [this, hlastb]
    rw [h1, h2]
    simp [List.append_assoc]
  | mul a b iha ihb =>
    intro acc
    obtain ⟨wa, hwa, hsa', hla, hlasta, hra'⟩ := iha acc
    obtain ⟨wb, hwb, hsb', hlb, hlastb, hrb'⟩ := ihb (acc ++ wa)
    refine ⟨wa ++ wb ++ [fm (sem a) (sem b)], by simp, ?_, by simp [nodes, hla, hlb]; omega,
      by simp [hsm], ?_⟩
    swap
    · intro w hw'
      rw [hsm]
      simp only [List.mem_append, List.mem_singleton] at hw'
      rcases hw' with (hw' | hw') | rfl
      · exact hrm w _ _ (Or.inl (hra' w hw'))
      · exact hrm w _ _ (Or.inr (hrb' w hw'))
      · exact hrefl _
    simp only [emit, slpScan_append, slpScan_cons, slpScan_nil, length_emit]
    rw [← hla, ← hlb, hsa']
    have hsb'' : slpScan step (b.emit (acc.length + wa.length)) (acc ++ wa) = acc ++ wa ++ wb := by
      simpa using hsb'
    rw [hsb'', hm]
    have h1 : (acc ++ wa ++ wb).getD (acc.length + wa.length - 1) d = sem a := by
      rw [List.getD_append _ _ _ _ (by
        simp only [List.length_append]
        have := List.length_pos_iff.2 hwa
        omega)]
      rw [getD_append_last acc wa d hwa, hlasta]
    have h2 : (acc ++ wa ++ wb).getD (acc.length + wa.length + wb.length - 1) d = sem b := by
      have := getD_append_last (acc ++ wa) wb d hwb
      simp only [List.length_append] at this
      rw [this, hlastb]
    rw [h1, h2]
    simp [List.append_assoc]

/-- **The compiled program computes the tree.** -/
theorem eval_toSLP {R : Type*} [CommRing R] (e : SExpr n) (x : Fin n → R) :
    e.toSLP.eval x = e.eval x := by
  obtain ⟨ws, hw, hscan, -, hlast, -⟩ := scan_emit (0 : R) (fun vs g => g.eval x vs)
    (fun c => (c : R)) x (· + ·) (· - ·) (· * ·) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (eval x)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) e []
  unfold SLP.eval SLP.values toSLP
  simp only [List.length_nil] at hscan
  rw [hscan, List.nil_append, List.getLastD_eq_getLast? , List.getLast?_eq_some_getLast hw, hlast]
  rfl

theorem toMvPolynomial_toSLP (e : SExpr n) : e.toSLP.toMvPolynomial = e.eval MvPolynomial.X := by
  rw [SLP.toMvPolynomial, eval_toSLP]

/-- **The degree bound of the compiled program** is that of the tree. -/
theorem deg_toSLP_le (e : SExpr n) : e.toSLP.deg ≤ e.tdeg := by
  obtain ⟨ws, hw, hscan, -, -, hle⟩ := scan_emit (0 : ℕ) (fun es g => g.deg es)
    (fun _ => 1) (fun _ => 1) (fun a b => max a b + 1) (fun a b => max a b + 1) (· + ·)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    tdeg (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (· ≤ ·) le_refl (fun w x y h => by rcases h with h | h <;> omega)
    (fun w x y h => by rcases h with h | h <;> omega) (fun w x y h => by rcases h with h | h <;> omega)
    e []
  unfold SLP.deg SLP.degs toSLP
  simp only [List.length_nil] at hscan
  rw [hscan, List.nil_append]
  clear hscan hw
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldr_cons]
    exact max_le (hle w List.mem_cons_self) (ih fun v hv => hle v (List.mem_cons_of_mem _ hv))

/-! ### Sums, products and powers -/

/-- The sum of a list of trees. -/
def sumE : List (SExpr n) → SExpr n
  | [] => const 0
  | e :: es => add e (sumE es)

/-- The product of a list of trees. -/
def prodE : List (SExpr n) → SExpr n
  | [] => const 1
  | e :: es => mul e (prodE es)

/-- The `j`-th power of a tree. -/
def powE (e : SExpr n) : ℕ → SExpr n
  | 0 => const 1
  | j + 1 => mul e (powE e j)

theorem eval_sumE {R : Type*} [CommRing R] (x : Fin n → R) (l : List (SExpr n)) :
    (sumE l).eval x = (l.map (eval x)).sum := by
  induction l with
  | nil => simp [sumE, eval]
  | cons e l ih => simp [sumE, eval, ih]

theorem eval_prodE {R : Type*} [CommRing R] (x : Fin n → R) (l : List (SExpr n)) :
    (prodE l).eval x = (l.map (eval x)).prod := by
  induction l with
  | nil => simp [prodE, eval]
  | cons e l ih => simp [prodE, eval, ih]

theorem eval_powE {R : Type*} [CommRing R] (x : Fin n → R) (e : SExpr n) (j : ℕ) :
    (powE e j).eval x = e.eval x ^ j := by
  induction j with
  | zero => simp [powE, eval]
  | succ j ih => simp [powE, eval, ih, pow_succ, mul_comm]

theorem nodes_sumE (l : List (SExpr n)) : (sumE l).nodes = (l.map fun e => e.nodes + 1).sum + 1 := by
  induction l with
  | nil => simp [sumE, nodes]
  | cons e l ih => simp [sumE, nodes, ih]; omega

theorem nodes_prodE (l : List (SExpr n)) :
    (prodE l).nodes = (l.map fun e => e.nodes + 1).sum + 1 := by
  induction l with
  | nil => simp [prodE, nodes]
  | cons e l ih => simp [prodE, nodes, ih]; omega

theorem nodes_powE (e : SExpr n) (j : ℕ) : (powE e j).nodes = j * (e.nodes + 1) + 1 := by
  induction j with
  | zero => simp [powE, nodes]
  | succ j ih => simp [powE, nodes, ih]; ring

theorem bitLen_zero : bitLen 0 = 1 := rfl

theorem bitLen_one : bitLen 1 = 2 := rfl

theorem cbits_sumE (l : List (SExpr n)) : (sumE l).cbits = (l.map cbits).sum + 1 := by
  induction l with
  | nil => simp [sumE, cbits, bitLen_zero]
  | cons e l ih => simp [sumE, cbits, ih]; omega

theorem cbits_prodE (l : List (SExpr n)) : (prodE l).cbits = (l.map cbits).sum + 2 := by
  induction l with
  | nil => simp [prodE, cbits, bitLen_one]
  | cons e l ih => simp [prodE, cbits, ih]; omega

theorem cbits_powE (e : SExpr n) (j : ℕ) : (powE e j).cbits = j * e.cbits + 2 := by
  induction j with
  | zero => simp [powE, cbits, bitLen_one]
  | succ j ih => simp [powE, cbits, ih]; ring

theorem tdeg_sumE_le (l : List (SExpr n)) (D : ℕ) (hD : ∀ e ∈ l, e.tdeg ≤ D) :
    (sumE l).tdeg ≤ D + l.length + 1 := by
  induction l with
  | nil => simp [sumE, tdeg]
  | cons e l ih =>
    simp only [sumE, tdeg, List.length_cons]
    have h1 := hD e List.mem_cons_self
    have h2 := ih fun e' he' => hD e' (List.mem_cons_of_mem _ he')
    omega

theorem tdeg_prodE (l : List (SExpr n)) : (prodE l).tdeg = (l.map tdeg).sum + 1 := by
  induction l with
  | nil => simp [prodE, tdeg]
  | cons e l ih => simp [prodE, tdeg, ih]; omega

theorem tdeg_powE (e : SExpr n) (j : ℕ) : (powE e j).tdeg = j * e.tdeg + 1 := by
  induction j with
  | zero => simp [powE, tdeg]
  | succ j ih => simp [powE, tdeg, ih]; ring

theorem sum_map_le {α : Type*} (l : List α) (g : α → ℕ) (B : ℕ) (h : ∀ a ∈ l, g a ≤ B) :
    (l.map g).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    omega

end SExpr

end GaloisGroups.E2E