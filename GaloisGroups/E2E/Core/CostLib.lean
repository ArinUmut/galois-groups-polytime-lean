import Mathlib
import GaloisGroups.E2E.Interface.Contracts
import GaloisGroups.E2E.Interface.Contracts2
import GaloisGroups.E2E.Core.Monic

/-!
# Cost library for programs over the level-0 oracles

* The answer sizes `ansSize` and the hypothesis `AnsSizeBound` are those of
  `E2E.Interface.Contracts2` (WP-0b): `Level0Spec` bounds the cost of each query, not the size of its
  answer, and every cost clause of the contracts assumes `AnsSizeBound`.
* `Prog.allQ_mono`, `allQ_mapM`, `queries_mapM`, `allQ_foldlM`, `queries_foldlM_le`: query
  predicates and query counts through binds and loops.
* `cost_le_of_allQ_size`: if every query asked has size at most `S`, the cost is at most
  `#queries · K (S + 2)^K`.
* `primP`, `run_primP`: primitive operations, answered exactly under `Level0Spec`.
* `ratSize_le_of_dyadic`: a rational `z / 2^a` of absolute value at most `2^m` has bit size at
  most `m + 2a + 4`.
-/

namespace GaloisGroups.E2E.Core

open GaloisGroups.E2E Polynomial

noncomputable section

/-! ### Queries through binds and loops -/

variable {α β : Type} (O : GOracle)

theorem allQ_mono {P P' : Query → Prop} (h : ∀ q, P q → P' q) :
    ∀ p : GProg α, p.AllQ O P → p.AllQ O P'
  | .pure _, _ => trivial
  | .query q k, ⟨hq, hk⟩ => ⟨h q hq, allQ_mono h (k (O.ans q)) hk⟩

@[simp] theorem allQ_pure {P : Query → Prop} (a : α) :
    (Pure.pure a : GProg α).AllQ O P := trivial

@[simp] theorem queries_pure' (a : α) : (Pure.pure a : GProg α).queries O = 0 := rfl

@[simp] theorem allQ_ask {P : Query → Prop} (q : Query) : (ask q).AllQ O P ↔ P q := by
  change P q ∧ True ↔ P q
  simp

theorem allQ_bind {P : Query → Prop} (p : GProg α) (f : α → GProg β) :
    (p >>= f).AllQ O P ↔ p.AllQ O P ∧ (f (p.run O)).AllQ O P :=
  Prog.allQ_bind O p f

theorem allQ_mapM {P : Query → Prop} (f : α → GProg β) (l : List α) :
    (l.mapM f).AllQ O P ↔ ∀ x ∈ l, (f x).AllQ O P := by
  induction l with
  | nil => simp [List.mapM_nil]
  | cons a l ih =>
    simp only [List.mapM_cons, allQ_bind, allQ_pure, and_true, ih,
      List.mem_cons, forall_eq_or_imp]

theorem queries_mapM (f : α → GProg β) (l : List α) :
    (l.mapM f).queries O = (l.map fun x => (f x).queries O).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, ih]

theorem queries_mapM_le {c : ℕ} (f : α → GProg β) (l : List α)
    (h : ∀ x ∈ l, (f x).queries O ≤ c) : (l.mapM f).queries O ≤ l.length * c := by
  rw [queries_mapM]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    omega

theorem allQ_foldlM {P : Query → Prop} (f : β → α → GProg β) (l : List α) (s : β)
    (h : ∀ s, ∀ x ∈ l, (f s x).AllQ O P) : (l.foldlM f s).AllQ O P := by
  induction l generalizing s with
  | nil => trivial
  | cons a l ih =>
    rw [List.foldlM_cons, allQ_bind]
    exact ⟨h s a List.mem_cons_self, ih _ fun s x hx => h s x (List.mem_cons_of_mem a hx)⟩

theorem queries_foldlM_le {c : ℕ} (f : β → α → GProg β) (l : List α) (s : β)
    (h : ∀ s, ∀ x ∈ l, (f s x).queries O ≤ c) : (l.foldlM f s).queries O ≤ l.length * c := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    rw [List.foldlM_cons, Prog.queries_bind, List.length_cons, Nat.succ_mul]
    have h1 := h s a List.mem_cons_self
    have h2 := ih ((f s a).run O) fun s x hx => h s x (List.mem_cons_of_mem a hx)
    omega

/-- **Cost from query sizes.** -/
theorem cost_le_of_allQ_size {K : ℕ} (hK : ∀ q : Query, O.cost q ≤ K * (q.size + 2) ^ K)
    (p : GProg α) {S : ℕ} (hS : p.AllQ O fun q => q.size ≤ S) :
    p.cost O ≤ p.queries O * (K * (S + 2) ^ K) :=
  Prog.cost_le_of_query_le O p (allQ_mono O (fun q hq => (hK q).trans
    (Nat.mul_le_mul_left K (Nat.pow_le_pow_left (by omega) K))) p hS)

/-! ### Primitive operations -/

/-- A primitive operation as a program. -/
abbrev primP (o : PrimOp) : GProg o.Ans := ask (.prim o)

theorem run_primP {O : GOracle} (hO : Level0Spec O) (o : PrimOp) :
    (primP o).run O = o.eval := hO.prim o

@[simp] theorem queries_primP (o : PrimOp) : (primP o).queries O = 1 := Prog.queries_ask O _

/-- One unit of bookkeeping. -/
abbrev stepP : GProg Unit := primP .step

/-- `k` units of bookkeeping (charged for reading an input of size `k`).

Uncharged local steps: none; each unit is one `prim .step` query. -/
def stepsP : ℕ → GProg Unit
  | 0 => pure ()
  | k + 1 => do stepsP k; stepP

@[simp] theorem queries_stepP : stepP.queries O = 1 := rfl

theorem queries_stepsP (k : ℕ) : (stepsP k).queries O = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [stepsP, ih]

theorem allQ_stepsP (k : ℕ) : (stepsP k).AllQ O fun q => q.size ≤ 1 := by
  induction k with
  | zero => trivial
  | succ k ih =>
    simp only [stepsP, allQ_bind]
    exact ⟨ih, le_refl _, trivial⟩

/-! ### Bit sizes of dyadic rationals -/

theorem bitLen_le_of_natAbs_le {z : ℤ} {m : ℕ} (h : z.natAbs ≤ 2 ^ m) : bitLen z ≤ m + 2 := by
  unfold bitLen
  have : Nat.size z.natAbs ≤ m + 1 := by
    rw [Nat.size_le]
    calc z.natAbs ≤ 2 ^ m := h
      _ < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

/-- A rational `z / 2^a` with `|q| ≤ 2^m` has bit size at most `m + 2a + 4`. -/
theorem ratSize_le_of_dyadic (q : ℚ) (a m : ℕ) (hq : ∃ z : ℤ, q = z / 2 ^ a)
    (hm : |q| ≤ 2 ^ m) : ratSize q ≤ m + 2 * a + 4 := by
  obtain ⟨z, rfl⟩ := hq
  have hden : ((z / 2 ^ a : ℚ).den : ℤ) ∣ 2 ^ a := by
    have := Rat.den_dvd z (2 ^ a)
    rwa [Rat.divInt_eq_div, Int.cast_pow, Int.cast_ofNat] at this
  have hdenle : (z / 2 ^ a : ℚ).den ≤ 2 ^ a := by
    have h := Int.le_of_dvd (by positivity) hden
    exact_mod_cast h
  have hnum : ((z / 2 ^ a : ℚ).num.natAbs : ℚ) ≤ 2 ^ (m + a) := by
    have h1 : ((z / 2 ^ a : ℚ).num : ℚ) = (z / 2 ^ a : ℚ) * (z / 2 ^ a : ℚ).den :=
      (Rat.mul_den_eq_num _).symm
    rw [Nat.cast_natAbs, Int.cast_abs, h1, abs_mul, pow_add]
    gcongr
    · rw [abs_of_nonneg (by positivity)]
      exact_mod_cast hdenle
  have hnum' : (z / 2 ^ a : ℚ).num.natAbs ≤ 2 ^ (m + a) := by exact_mod_cast hnum
  unfold ratSize
  have h1 := bitLen_le_of_natAbs_le hnum'
  have h2 := bitLen_le_of_natAbs_le (z := ((z / 2 ^ a : ℚ).den : ℤ)) (m := a)
    (by rw [Int.natAbs_natCast]; exact hdenle)
  omega

end

theorem cost_stepsP {O : GOracle} {K₀ : ℕ} (hK₀ : ∀ q : Query, O.cost q ≤ K₀ * (q.size + 2) ^ K₀)
    (k : ℕ) : (stepsP k).cost O ≤ k * (K₀ * 3 ^ K₀) := by
  have := cost_le_of_allQ_size O hK₀ _ (allQ_stepsP O k)
  rwa [queries_stepsP] at this

end GaloisGroups.E2E.Core