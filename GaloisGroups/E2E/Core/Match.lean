import Mathlib
import GaloisGroups.E2E.Core.Approx

/-!
# Nearest-point search over primitive operations

* `ratSize_div_le`, `ratSize_mul_le`, `ratSize_add_le`, `ratSize_sub_le`, `ratSize_neg`: bit sizes
  of rational arithmetic.
* `distSq`, `distSqP`: the squared distance `|z - w|²` of two points of `ℚ(i)`, as a program of
  five primitive operations (`run_distSqP`, `allQ_distSqP`, `queries_distSqP`).
* `nearest`, `nearestP`: the first point of a list at minimal distance from `z`
  (`run_nearestP`, `nearest_mem`, `nearest_le`), with query counts and sizes.
-/

namespace GaloisGroups.E2E.Core

open Polynomial GaloisGroups GaloisGroups.E2E

noncomputable section

/-! ### Bit sizes of rational arithmetic -/

theorem bitLen_le_of_dvd {a b : ℤ} (h : a ∣ b) (hb : b ≠ 0) : bitLen a ≤ bitLen b := by
  unfold bitLen
  have := Nat.size_le_size (Int.natAbs_le_of_dvd_ne_zero h hb)
  omega

theorem bitLen_zero : bitLen 0 = 1 := by simp [bitLen]

theorem bitLen_neg (z : ℤ) : bitLen (-z) = bitLen z := by simp [bitLen]

theorem nat_size_add_le (m k : ℕ) : Nat.size (m + k) ≤ Nat.size m + Nat.size k + 1 := by
  rw [Nat.size_le]
  have h1 := Nat.lt_size_self m
  have h2 := Nat.lt_size_self k
  have h3 : 2 ^ Nat.size m ≤ 2 ^ (Nat.size m + Nat.size k) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ Nat.size k ≤ 2 ^ (Nat.size m + Nat.size k) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]
  omega

theorem bitLen_add_le (x y : ℤ) : bitLen (x + y) ≤ bitLen x + bitLen y := by
  unfold bitLen
  have h1 := Nat.size_le_size (Int.natAbs_add_le x y)
  have h2 := nat_size_add_le x.natAbs y.natAbs
  omega

theorem bitLen_sub_le (x y : ℤ) : bitLen (x - y) ≤ bitLen x + bitLen y := by
  rw [sub_eq_add_neg, ← bitLen_neg y]
  exact bitLen_add_le _ _

/-- `ratSize (n / d) ≤ bitLen n + bitLen d`. -/
theorem ratSize_div_le (n d : ℤ) (hd : d ≠ 0) : ratSize ((n : ℚ) / d) ≤ bitLen n + bitLen d := by
  have heq : ((n : ℚ) / d) = Rat.divInt n d := (Rat.divInt_eq_div n d).symm
  have hden : bitLen ((Rat.divInt n d).den : ℤ) ≤ bitLen d := bitLen_le_of_dvd (Rat.den_dvd n d) hd
  have hnum : bitLen (Rat.divInt n d).num ≤ bitLen n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · exact bitLen_le_of_dvd (Rat.num_dvd n hd) hn
  unfold ratSize
  rw [heq]
  omega

theorem ratSize_mul_le (x y : ℚ) : ratSize (x * y) ≤ ratSize x + ratSize y := by
  have hd : ((x.den : ℤ) * y.den) ≠ 0 := by positivity
  have heq : x * y = ((x.num * y.num : ℤ) : ℚ) / ((x.den * y.den : ℤ) : ℚ) := by
    rw [eq_div_iff (by push_cast; positivity)]
    push_cast
    rw [← Rat.mul_den_eq_num x, ← Rat.mul_den_eq_num y]
    ring
  rw [heq]
  refine (ratSize_div_le _ _ hd).trans ?_
  have h1 := bitLen_mul_le x.num y.num
  have h2 := bitLen_mul_le (x.den : ℤ) y.den
  unfold ratSize
  omega

theorem ratSize_add_le (x y : ℚ) : ratSize (x + y) ≤ 2 * (ratSize x + ratSize y) := by
  have hd : ((x.den : ℤ) * y.den) ≠ 0 := by positivity
  have heq : x + y = ((x.num * y.den + y.num * x.den : ℤ) : ℚ) / ((x.den * y.den : ℤ) : ℚ) := by
    rw [eq_div_iff (by push_cast; positivity)]
    push_cast
    rw [← Rat.mul_den_eq_num x, ← Rat.mul_den_eq_num y]
    ring
  rw [heq]
  refine (ratSize_div_le _ _ hd).trans ?_
  have h1 := bitLen_add_le (x.num * y.den) (y.num * x.den)
  have h2 := bitLen_mul_le x.num y.den
  have h3 := bitLen_mul_le y.num x.den
  have h4 := bitLen_mul_le (x.den : ℤ) y.den
  unfold ratSize
  omega

theorem ratSize_neg (x : ℚ) : ratSize (-x) = ratSize x := by
  simp [ratSize, bitLen_neg]

theorem ratSize_sub_le (x y : ℚ) : ratSize (x - y) ≤ 2 * (ratSize x + ratSize y) := by
  rw [sub_eq_add_neg, ← ratSize_neg y]
  exact ratSize_add_le _ _

/-! ### Typed primitive operations -/

/-- Rational subtraction.

Uncharged local steps: none (one query). -/
def qsubP (a b : ℚ) : GProg ℚ := primP (.qsub a b)
/-- Rational addition.

Uncharged local steps: none (one query). -/
def qaddP (a b : ℚ) : GProg ℚ := primP (.qadd a b)
/-- Rational multiplication.

Uncharged local steps: none (one query). -/
def qmulP (a b : ℚ) : GProg ℚ := primP (.qmul a b)
/-- Rational comparison `a ≤ b`.

Uncharged local steps: none (one query). -/
def qleP (a b : ℚ) : GProg Bool := primP (.qle a b)

section Typed

variable {O : GOracle} (hO : Level0Spec O)
include hO

@[simp] theorem run_qsubP (a b : ℚ) : (qsubP a b).run O = a - b := run_primP hO _
@[simp] theorem run_qaddP (a b : ℚ) : (qaddP a b).run O = a + b := run_primP hO _
@[simp] theorem run_qmulP (a b : ℚ) : (qmulP a b).run O = a * b := run_primP hO _
@[simp] theorem run_qleP (a b : ℚ) : (qleP a b).run O = decide (a ≤ b) := run_primP hO _

end Typed

section TypedCost

variable (O : GOracle)

@[simp] theorem queries_qsubP (a b : ℚ) : (qsubP a b).queries O = 1 := queries_primP O _
@[simp] theorem queries_qaddP (a b : ℚ) : (qaddP a b).queries O = 1 := queries_primP O _
@[simp] theorem queries_qmulP (a b : ℚ) : (qmulP a b).queries O = 1 := queries_primP O _
@[simp] theorem queries_qleP (a b : ℚ) : (qleP a b).queries O = 1 := queries_primP O _

@[simp] theorem allQ_qsubP {P : Query → Prop} (a b : ℚ) :
    (qsubP a b).AllQ O P ↔ P (.prim (.qsub a b)) := allQ_ask O _
@[simp] theorem allQ_qaddP {P : Query → Prop} (a b : ℚ) :
    (qaddP a b).AllQ O P ↔ P (.prim (.qadd a b)) := allQ_ask O _
@[simp] theorem allQ_qmulP {P : Query → Prop} (a b : ℚ) :
    (qmulP a b).AllQ O P ↔ P (.prim (.qmul a b)) := allQ_ask O _
@[simp] theorem allQ_qleP {P : Query → Prop} (a b : ℚ) :
    (qleP a b).AllQ O P ↔ P (.prim (.qle a b)) := allQ_ask O _

end TypedCost

/-! ### Squared distances -/

/-- `|z - w|²` for `z, w ∈ ℚ(i)`. -/
def distSq (z w : ℚ × ℚ) : ℚ := (z.1 - w.1) * (z.1 - w.1) + (z.2 - w.2) * (z.2 - w.2)

theorem distSq_cast (z w : ℚ × ℚ) : ((distSq z w : ℚ) : ℝ) = ‖toC z - toC w‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [distSq, toC]

theorem distSq_le_iff (z w w' : ℚ × ℚ) :
    distSq z w ≤ distSq z w' ↔ ‖toC z - toC w‖ ≤ ‖toC z - toC w'‖ := by
  rw [← Rat.cast_le (K := ℝ), distSq_cast, distSq_cast]
  exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)

/-- The squared distance as a program.

Uncharged local steps: constant-size bookkeeping only. -/
def distSqP (z w : ℚ × ℚ) : GProg ℚ := do
  let d₁ ← qsubP z.1 w.1
  let d₂ ← qsubP z.2 w.2
  let s₁ ← qmulP d₁ d₁
  let s₂ ← qmulP d₂ d₂
  qaddP s₁ s₂

variable {O : GOracle}

theorem run_distSqP (hO : Level0Spec O) (z w : ℚ × ℚ) : (distSqP z w).run O = distSq z w := by
  simp [distSqP, hO, distSq]

theorem queries_distSqP (z w : ℚ × ℚ) : (distSqP z w).queries O = 5 := by
  simp [distSqP]

theorem ratSize_distSq_le (z w : ℚ × ℚ) : ratSize (distSq z w) ≤ 8 * (approxSize z + approxSize w) := by
  unfold distSq approxSize
  have h1 := ratSize_sub_le z.1 w.1
  have h2 := ratSize_sub_le z.2 w.2
  have h3 := ratSize_mul_le (z.1 - w.1) (z.1 - w.1)
  have h4 := ratSize_mul_le (z.2 - w.2) (z.2 - w.2)
  have h5 := ratSize_add_le ((z.1 - w.1) * (z.1 - w.1)) ((z.2 - w.2) * (z.2 - w.2))
  omega

theorem allQ_distSqP (hO : Level0Spec O) (z w : ℚ × ℚ) :
    (distSqP z w).AllQ O fun q => q.size ≤ 8 * (approxSize z + approxSize w) := by
  have h1 := ratSize_sub_le z.1 w.1
  have h2 := ratSize_sub_le z.2 w.2
  have h3 := ratSize_mul_le (z.1 - w.1) (z.1 - w.1)
  have h4 := ratSize_mul_le (z.2 - w.2) (z.2 - w.2)
  simp only [distSqP, allQ_bind, allQ_qsubP, allQ_qmulP, allQ_qaddP, run_qsubP hO, run_qmulP hO,
    Query.size, PrimOp.size]
  unfold approxSize
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-! ### Nearest point -/

/-- One step of the search: keep the current best unless `w` is strictly closer. -/
def nearestStep (z : ℚ × ℚ) (st : (ℚ × ℚ) × ℚ) (w : ℚ × ℚ) : (ℚ × ℚ) × ℚ :=
  if st.2 ≤ distSq z w then st else (w, distSq z w)

/-- The first point of `l` at minimal distance from `z` (`(0, 0)` for the empty list). -/
def nearest (z : ℚ × ℚ) : List (ℚ × ℚ) → ℚ × ℚ
  | [] => (0, 0)
  | w :: ws => (ws.foldl (nearestStep z) (w, distSq z w)).1

/-- One step as a program.

Uncharged local steps: constant-size bookkeeping only. -/
def nearestStepP (z : ℚ × ℚ) (st : (ℚ × ℚ) × ℚ) (w : ℚ × ℚ) : GProg ((ℚ × ℚ) × ℚ) := do
  let d ← distSqP z w
  let c ← qleP st.2 d
  pure (if c then st else (w, d))

/-- The search as a program.

Uncharged local steps: constant-size bookkeeping per element; each element costs the queries of `nearestStepP`. -/
def nearestP (z : ℚ × ℚ) : List (ℚ × ℚ) → GProg (ℚ × ℚ)
  | [] => pure (0, 0)
  | w :: ws => do
    let d ← distSqP z w
    let r ← ws.foldlM (nearestStepP z) (w, d)
    pure r.1

theorem run_foldlM {α β : Type} (f : β → α → GProg β) (l : List α) (s : β) :
    (l.foldlM f s).run O = l.foldl (fun s x => (f s x).run O) s := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => simp [List.foldlM_cons, ih]

theorem run_nearestStepP (hO : Level0Spec O) (z : ℚ × ℚ) (st : (ℚ × ℚ) × ℚ) (w : ℚ × ℚ) :
    (nearestStepP z st w).run O = nearestStep z st w := by
  simp only [nearestStepP, Prog.run_bind, run_distSqP hO, run_qleP hO, Prog.run_pure', nearestStep,
    decide_eq_true_eq]

theorem run_nearestP (hO : Level0Spec O) (z : ℚ × ℚ) (l : List (ℚ × ℚ)) :
    (nearestP z l).run O = nearest z l := by
  cases l with
  | nil => rfl
  | cons w ws =>
    simp only [nearestP, Prog.run_bind, run_distSqP hO, run_foldlM, Prog.run_pure', nearest]
    congr 1
    congr 1
    funext s x
    exact run_nearestStepP hO z s x

/-- Invariant of the search. -/
theorem foldl_nearestStep (z : ℚ × ℚ) (ws : List (ℚ × ℚ)) (st : (ℚ × ℚ) × ℚ)
    (hst : st.2 = distSq z st.1) :
    let r := ws.foldl (nearestStep z) st
    r.2 = distSq z r.1 ∧ (r.1 = st.1 ∨ r.1 ∈ ws) ∧ r.2 ≤ st.2 ∧ ∀ w ∈ ws, r.2 ≤ distSq z w := by
  induction ws generalizing st with
  | nil => simp [hst]
  | cons w ws ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    by_cases h : st.2 ≤ distSq z w
    · have e : nearestStep z st w = st := by simp [nearestStep, h]
      rw [e]
      obtain ⟨h1, h2, h3, h4⟩ := ih st hst
      exact ⟨h1, h2.imp_right Or.inr, h3, h3.trans h, h4⟩
    · have e : nearestStep z st w = (w, distSq z w) := by simp [nearestStep, h]
      rw [e]
      obtain ⟨h1, h2, h3, h4⟩ := ih (w, distSq z w) rfl
      refine ⟨h1, Or.inr h2, h3.trans (le_of_lt (not_le.1 h)), h3, h4⟩

theorem nearest_mem (z w : ℚ × ℚ) (ws : List (ℚ × ℚ)) : nearest z (w :: ws) ∈ w :: ws := by
  obtain ⟨-, h2, -, -⟩ := foldl_nearestStep z ws (w, distSq z w) rfl
  rcases h2 with h | h
  · rw [nearest, h]; exact List.mem_cons_self
  · exact List.mem_cons_of_mem w h

theorem nearest_le (z : ℚ × ℚ) (l : List (ℚ × ℚ)) (w' : ℚ × ℚ) (hw' : w' ∈ l) :
    distSq z (nearest z l) ≤ distSq z w' := by
  cases l with
  | nil => simp at hw'
  | cons w ws =>
    obtain ⟨h1, -, h3, h4⟩ := foldl_nearestStep z ws (w, distSq z w) rfl
    simp only [nearest]
    rw [← h1]
    rcases List.mem_cons.1 hw' with rfl | hw'
    · exact h3
    · exact h4 w' hw'

/-! ### Cost of the search -/

theorem queries_nearestP (z : ℚ × ℚ) (l : List (ℚ × ℚ)) :
    (nearestP z l).queries O ≤ 6 * l.length := by
  cases l with
  | nil => simp [nearestP]
  | cons w ws =>
    simp only [nearestP, Prog.queries_bind, queries_distSqP, queries_pure', List.length_cons]
    have h := queries_foldlM_le O (nearestStepP z) ws (w, (distSqP z w).run O) (c := 6)
      fun s x _ => by simp [nearestStepP, queries_distSqP]
    omega

theorem allQ_foldlM_inv {α β : Type} {P : Query → Prop} (f : β → α → GProg β) (l : List α)
    (I : β → Prop) (s : β) (hs : I s) (hstep : ∀ s x, I s → x ∈ l → I ((f s x).run O))
    (h : ∀ s x, I s → x ∈ l → (f s x).AllQ O P) : (l.foldlM f s).AllQ O P := by
  induction l generalizing s with
  | nil => trivial
  | cons a l ih =>
    rw [List.foldlM_cons, allQ_bind]
    exact ⟨h s a hs List.mem_cons_self, ih _ (hstep s a hs List.mem_cons_self)
      (fun s x hs hx => hstep s x hs (List.mem_cons_of_mem a hx))
      (fun s x hs hx => h s x hs (List.mem_cons_of_mem a hx))⟩

theorem allQ_nearestP (hO : Level0Spec O) (z : ℚ × ℚ) (l : List (ℚ × ℚ)) {W : ℕ}
    (hW : ∀ w ∈ l, approxSize w ≤ W) :
    (nearestP z l).AllQ O fun q => q.size ≤ 16 * (approxSize z + W) := by
  have hd : ∀ w ∈ l, (distSqP z w).AllQ O fun q => q.size ≤ 16 * (approxSize z + W) :=
    fun w hw => allQ_mono O (fun q hq => by have := hW w hw; omega) _ (allQ_distSqP hO z w)
  cases l with
  | nil => trivial
  | cons w ws =>
    simp only [nearestP, allQ_bind, allQ_pure, and_true]
    refine ⟨hd w List.mem_cons_self, ?_⟩
    have hws : ∀ x ∈ ws, approxSize x ≤ W := fun x hx => hW x (List.mem_cons_of_mem w hx)
    refine allQ_foldlM_inv (nearestStepP z) ws
      (fun s => s.2 = distSq z s.1 ∧ approxSize s.1 ≤ W) _
      ⟨run_distSqP hO z w, hW w List.mem_cons_self⟩ ?_ ?_
    · rintro s x ⟨h1, h2⟩ hx
      rw [run_nearestStepP hO]
      unfold nearestStep
      split_ifs
      · exact ⟨h1, h2⟩
      · exact ⟨rfl, hws x hx⟩
    · rintro s x ⟨h1, h2⟩ hx
      simp only [nearestStepP, allQ_bind, allQ_qleP, allQ_pure, and_true, run_distSqP hO]
      refine ⟨allQ_mono O (fun q hq => by have := hws x hx; omega) _ (allQ_distSqP hO z x), ?_⟩
      simp only [Query.size, PrimOp.size, h1]
      have := ratSize_distSq_le z s.1
      have := ratSize_distSq_le z x
      have := hws x hx
      omega

end

end GaloisGroups.E2E.Core
