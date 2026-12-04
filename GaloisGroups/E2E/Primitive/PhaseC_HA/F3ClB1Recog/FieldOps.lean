import Mathlib
import GaloisGroups.E2E.Interface.Computable

/-!
# Computable Finite-Field Operations and Incremental RREF (`F3ClB1Recog/FieldOps.lean`)

Foundational computable arithmetic and linear algebra over `FFOps q`:
* `FFOps`, `.sub`, `.div`, `.pow`, `checkFieldOps`, `zmod2Ops`;
* `FFCarrier`, `FFOps.toField`, `FFOps.pow_eq`, `exists_ringEquiv_galoisField`, `checkFieldOps_of_equiv`;
* incremental RREF `insertRREF`, `matRank`, `extractNullVec` with unified soundness, span
  preservation, subfield closure, and 1-D nullspace completeness.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open GaloisGroups GaloisGroups.E2E

/-! ### 1. Computable finite-field arithmetic -/

/-- Explicit finite-field arithmetic table on `Fin q`. -/
structure FFOps (q : ℕ) where
  zero : Fin q
  one  : Fin q
  add  : Fin q → Fin q → Fin q
  neg  : Fin q → Fin q
  mul  : Fin q → Fin q → Fin q
  inv  : Fin q → Fin q

/-- Subtraction from `FFOps`. -/
def FFOps.sub {q : ℕ} (ops : FFOps q) (x y : Fin q) : Fin q :=
  ops.add x (ops.neg y)

/-- Division from `FFOps`. -/
def FFOps.div {q : ℕ} (ops : FFOps q) (x y : Fin q) : Fin q :=
  ops.mul x (ops.inv y)

/-- Binary exponentiation in `FFOps`. -/
def FFOps.pow {q : ℕ} (ops : FFOps q) (x : Fin q) : ℕ → Fin q
  | 0 => ops.one
  | n + 1 =>
    let r := ops.pow (ops.mul x x) ((n + 1) / 2)
    if (n + 1) % 2 == 0 then r else ops.mul x r
termination_by n => n

/-- Exhaustive verification of the field axioms on `Fin q` for `ops : FFOps q`. -/
def checkFieldOps (q : ℕ) (ops : FFOps q) : Bool :=
  let elems := List.finRange q
  decide (ops.zero ≠ ops.one) &&
  elems.all (fun x =>
    ops.add ops.zero x == x &&
    ops.add x ops.zero == x &&
    ops.add x (ops.neg x) == ops.zero &&
    ops.mul ops.one x == x &&
    ops.mul x ops.one == x &&
    ops.mul x ops.zero == ops.zero &&
    ops.mul ops.zero x == ops.zero &&
    (x == ops.zero || ops.mul x (ops.inv x) == ops.one)) &&
  elems.all (fun x => elems.all (fun y =>
    ops.add x y == ops.add y x &&
    ops.mul x y == ops.mul y x)) &&
  elems.all (fun x => elems.all (fun y => elems.all (fun z =>
    ops.add (ops.add x y) z == ops.add x (ops.add y z) &&
    ops.mul (ops.mul x y) z == ops.mul x (ops.mul y z) &&
    ops.mul x (ops.add y z) == ops.add (ops.mul x y) (ops.mul x z))))

/-- Standard `𝔽₂` arithmetic on `Fin 2`. -/
def zmod2Ops : FFOps 2 where
  zero := 0
  one  := 1
  add  := fun x y => ⟨(x.1 + y.1) % 2, Nat.mod_lt _ (by omega)⟩
  neg  := id
  mul  := fun x y => ⟨(x.1 * y.1) % 2, Nat.mod_lt _ (by omega)⟩
  inv  := id

/-! ### 2. Incremental RREF linear solver over `FFOps q` -/

/-- Scale an array of field elements by `c`. -/
def ffScaleVec {q : ℕ} (ops : FFOps q) (c : Fin q) (v : Array (Fin q)) : Array (Fin q) :=
  v.map (ops.mul c)

/-- Compute `u - c • v` coordinatewise on `Fin M`. -/
def ffSubScaledVec {q : ℕ} (ops : FFOps q) (M : ℕ)
    (u : Array (Fin q)) (c : Fin q) (v : Array (Fin q)) : Array (Fin q) :=
  Array.ofFn fun k : Fin M =>
    ops.sub (u.getD k.1 ops.zero) (ops.mul c (v.getD k.1 ops.zero))

/-- Find the first index `< M` with nonzero entry. -/
def firstNonzeroCol {q : ℕ} (ops : FFOps q) (M : ℕ) (row : Array (Fin q)) : Option (Fin M) :=
  (List.finRange M).find? fun k => row.getD k.1 ops.zero != ops.zero

/-- Insert one equation row into reduced row echelon pivot list `pivs`. -/
def insertRREF {q : ℕ} (ops : FFOps q) (M : ℕ)
    (pivs : List (Fin M × Array (Fin q))) (row : Array (Fin q)) :
    List (Fin M × Array (Fin q)) :=
  let red := pivs.foldl (fun r (pCol, pRow) =>
    let factor := r.getD pCol.1 ops.zero
    if factor == ops.zero then r else ffSubScaledVec ops M r factor pRow) row
  match firstNonzeroCol ops M red with
  | none => pivs
  | some col =>
    let invPiv := ops.inv (red.getD col.1 ops.zero)
    let nRow := ffScaleVec ops invPiv red
    let pivs' := pivs.map fun (pCol, pRow) =>
      let factor := pRow.getD col.1 ops.zero
      if factor == ops.zero then (pCol, pRow)
      else (pCol, ffSubScaledVec ops M pRow factor nRow)
    (col, nRow) :: pivs'

/-- Rank of a list of rows in `M` variables via `insertRREF`. -/
def matRank {q : ℕ} (ops : FFOps q) (M : ℕ) (rows : List (Array (Fin q))) : ℕ :=
  (rows.foldl (insertRREF ops M) []).length

/-- Extract the unique nullspace basis vector when `pivs.length = M - 1`. -/
def extractNullVec {q : ℕ} (ops : FFOps q) (M : ℕ)
    (pivs : List (Fin M × Array (Fin q))) : Option (Array (Fin q)) :=
  let freeCols := (List.finRange M).filter fun c => !(pivs.any fun (p, _) => p == c)
  match freeCols with
  | [freeCol] =>
    let base := Array.replicate M ops.zero
    let withFree := base.set! freeCol.1 ops.one
    let full := pivs.foldl (fun vec (pCol, pRow) =>
      vec.set! pCol.1 (ops.neg (pRow.getD freeCol.1 ops.zero))) withFree
    some full
  | _ => none

#assert_computable FFOps.pow checkFieldOps zmod2Ops insertRREF matRank extractNullVec

noncomputable section

/-! ### 3. `FFCarrier` and `Field` bridge -/

/-- Carrier type on `Fin q` equipped with `ops : FFOps q` field structure (avoiding `Fin` ring
typeclass diamonds). -/
@[ext]
structure FFCarrier (q : ℕ) (_ops : FFOps q) where
  val : Fin q
  deriving DecidableEq

instance {q : ℕ} {ops : FFOps q} : Fintype (FFCarrier q ops) :=
  Fintype.ofEquiv (Fin q) ⟨FFCarrier.mk, FFCarrier.val, fun _ => rfl, fun _ => rfl⟩

theorem ff_val_eq {q : ℕ} {ops : FFOps q} {a b : Fin q}
    (h : (⟨a⟩ : FFCarrier q ops) = ⟨b⟩) : a = b :=
  congrArg FFCarrier.val h

/-- Build a `Field` instance on `FFCarrier q ops` from `checkFieldOps q ops = true`. -/
@[instance_reducible]
def FFOps.toField {q : ℕ} (ops : FFOps q) (h : checkFieldOps q ops = true) :
    Field (FFCarrier q ops) :=
  have hne : ops.zero ≠ ops.one := by
    unfold checkFieldOps at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1
  have h1 : ∀ x : Fin q,
      ops.add ops.zero x = x ∧ ops.add x ops.zero = x ∧ ops.add x (ops.neg x) = ops.zero ∧
      ops.mul ops.one x = x ∧ ops.mul x ops.one = x ∧ ops.mul x ops.zero = ops.zero ∧
      ops.mul ops.zero x = ops.zero ∧ (x = ops.zero ∨ ops.mul x (ops.inv x) = ops.one) := fun x => by
    unfold checkFieldOps at h
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true] at h
    have hx := h.1.1.2 x (List.mem_finRange x); tauto
  have h2 : ∀ x y : Fin q, ops.add x y = ops.add y x ∧ ops.mul x y = ops.mul y x := fun x y => by
    unfold checkFieldOps at h; simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    exact h.1.2 x (List.mem_finRange x) y (List.mem_finRange y)
  have h3 : ∀ x y z : Fin q,
      ops.add (ops.add x y) z = ops.add x (ops.add y z) ∧
      ops.mul (ops.mul x y) z = ops.mul x (ops.mul y z) ∧
      ops.mul x (ops.add y z) = ops.add (ops.mul x y) (ops.mul x z) := fun x y z => by
    unfold checkFieldOps at h; simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    have hz := h.2 x (List.mem_finRange x) y (List.mem_finRange y) z (List.mem_finRange z); tauto
  let _instAdd : Add (FFCarrier q ops) := ⟨fun a b => ⟨ops.add a.val b.val⟩⟩
  let _instZero : Zero (FFCarrier q ops) := ⟨⟨ops.zero⟩⟩
  let _instNeg : Neg (FFCarrier q ops) := ⟨fun a => ⟨ops.neg a.val⟩⟩
  let _instMul : Mul (FFCarrier q ops) := ⟨fun a b => ⟨ops.mul a.val b.val⟩⟩
  let _instOne : One (FFCarrier q ops) := ⟨⟨ops.one⟩⟩
  let _instInv : Inv (FFCarrier q ops) :=
    ⟨fun a => ⟨if a.val = ops.zero then ops.zero else ops.inv a.val⟩⟩
  let instCR : CommRing (FFCarrier q ops) :=
    { add := (· + ·), add_assoc := fun a b c => FFCarrier.ext (h3 a.val b.val c.val).1,
      zero := 0, zero_add := fun a => FFCarrier.ext (h1 a.val).1,
      add_zero := fun a => FFCarrier.ext (h1 a.val).2.1, nsmul := nsmulRec,
      neg := (-·), zsmul := zsmulRec,
      neg_add_cancel := fun a => FFCarrier.ext (by
        show ops.add (ops.neg a.val) a.val = ops.zero; rw [(h2 _ _).1]; exact (h1 a.val).2.2.1),
      add_comm := fun a b => FFCarrier.ext (h2 a.val b.val).1,
      mul := (· * ·), mul_assoc := fun a b c => FFCarrier.ext (h3 a.val b.val c.val).2.1,
      one := 1, one_mul := fun a => FFCarrier.ext (h1 a.val).2.2.2.1,
      mul_one := fun a => FFCarrier.ext (h1 a.val).2.2.2.2.1,
      left_distrib := fun a b c => FFCarrier.ext (h3 a.val b.val c.val).2.2,
      right_distrib := fun a b c => FFCarrier.ext (by
        show ops.mul (ops.add a.val b.val) c.val = ops.add (ops.mul a.val c.val) (ops.mul b.val c.val)
        rw [(h2 _ c.val).2, (h3 c.val a.val b.val).2.2, (h2 c.val a.val).2, (h2 c.val b.val).2]),
      zero_mul := fun a => FFCarrier.ext (h1 a.val).2.2.2.2.2.2.1,
      mul_zero := fun a => FFCarrier.ext (h1 a.val).2.2.2.2.2.1,
      mul_comm := fun a b => FFCarrier.ext (h2 a.val b.val).2 }
  { toCommRing := instCR, inv := (·⁻¹),
    exists_pair_ne := ⟨0, 1, fun heq => hne (congrArg FFCarrier.val heq)⟩,
    mul_inv_cancel := fun a ha => FFCarrier.ext (by
      have hav : a.val ≠ ops.zero := fun hv => ha (FFCarrier.ext hv)
      show ops.mul a.val (if a.val = ops.zero then ops.zero else ops.inv a.val) = ops.one
      simp only [hav, ↓reduceIte]; exact ((h1 a.val).2.2.2.2.2.2.2).resolve_left hav),
    inv_zero := FFCarrier.ext (by change (if ops.zero = ops.zero then ops.zero else ops.inv ops.zero) = ops.zero; simp),
    nnqsmul := _, nnqsmul_def := fun _ _ => rfl, qsmul := _, qsmul_def := fun _ _ => rfl }

/-- Binary exponentiation `ops.pow x m` computes `(⟨x⟩ : FFCarrier q ops) ^ m`. -/
theorem FFOps.pow_eq {q : ℕ} (ops : FFOps q) (hOps : checkFieldOps q ops = true) (m : ℕ) :
    let _ : Field (FFCarrier q ops) := ops.toField hOps
    ∀ x : Fin q, (⟨ops.pow x m⟩ : FFCarrier q ops) = (⟨x⟩ : FFCarrier q ops) ^ m := by
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  dsimp only
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x
    cases m with
    | zero => rw [FFOps.pow.eq_def]; simp; rfl
    | succ k =>
      rw [FFOps.pow.eq_def]; dsimp only
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by omega)
      have hr := ih ((k + 1) / 2) hlt (ops.mul x x)
      have hsq : (⟨ops.mul x x⟩ : FFCarrier q ops) = (⟨x⟩ : FFCarrier q ops) ^ 2 := by
        change (⟨x⟩ : FFCarrier q ops) * ⟨x⟩ = _; rw [sq]
      rw [hsq, ← pow_mul] at hr
      split_ifs with hev
      · have h2 : 2 * ((k + 1) / 2) = k + 1 := by have := beq_iff_eq.1 hev; omega
        rw [hr, h2]
      · change (⟨x⟩ : FFCarrier q ops) * ⟨ops.pow (ops.mul x x) ((k + 1) / 2)⟩ = _
        have h2 : 2 * ((k + 1) / 2) + 1 = k + 1 := by
          have : (k + 1) % 2 ≠ 0 := fun h0 => hev (beq_iff_eq.2 h0); omega
        rw [hr, ← pow_succ', h2]

theorem exists_ringEquiv_galoisField {p fDeg q : ℕ} [Fact p.Prime] (hf : 1 ≤ fDeg)
    (hq : q = p ^ fDeg) (ops : FFOps q) (hOps : checkFieldOps q ops = true) :
    let _ : Field (FFCarrier q ops) := ops.toField hOps
    Nonempty (FFCarrier q ops ≃+* GaloisField p fDeg) := by
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  let _ : Fintype (GaloisField p fDeg) := Fintype.ofFinite _
  have hcard : Fintype.card (FFCarrier q ops) = Fintype.card (GaloisField p fDeg) := by
    rw [Fintype.card_congr ⟨FFCarrier.val, FFCarrier.mk, fun _ => rfl, fun _ => rfl⟩,
      Fintype.card_fin, ← Nat.card_eq_fintype_card, GaloisField.card p fDeg (by omega), hq]
  exact ⟨FiniteField.ringEquivOfCardEq hcard⟩

/-- Build `checkFieldOps q ops = true` from a field embedding `e : Fin q → K`. -/
theorem checkFieldOps_of_equiv {q : ℕ} {K : Type*} [Field K] (ops : FFOps q)
    (e : Fin q → K) (heInj : Function.Injective e)
    (h0 : e ops.zero = 0) (h1 : e ops.one = 1)
    (hAdd : ∀ x y, e (ops.add x y) = e x + e y)
    (hNeg : ∀ x, e (ops.neg x) = -e x)
    (hMul : ∀ x y, e (ops.mul x y) = e x * e y)
    (hInv : ∀ x, x ≠ ops.zero → e (ops.inv x) = (e x)⁻¹) :
    checkFieldOps q ops = true := by
  unfold checkFieldOps
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq, Bool.or_eq_true]
  refine ⟨⟨⟨fun h => zero_ne_one (h0.symm.trans ((congrArg e h).trans h1)), fun x _ => ?_⟩,
    fun x _ y _ => ⟨heInj (by rw [hAdd, hAdd, add_comm]), heInj (by rw [hMul, hMul, mul_comm])⟩⟩,
    fun x _ y _ z _ => ⟨⟨heInj (by rw [hAdd, hAdd, hAdd, hAdd, add_assoc]),
      heInj (by rw [hMul, hMul, hMul, hMul, mul_assoc])⟩,
      heInj (by rw [hMul, hAdd, hAdd, hMul, hMul, mul_add])⟩⟩
  refine ⟨⟨⟨⟨⟨⟨⟨heInj (by rw [hAdd, h0, zero_add]), heInj (by rw [hAdd, h0, add_zero])⟩,
    heInj (by rw [hAdd, hNeg, add_neg_cancel, h0])⟩, heInj (by rw [hMul, h1, one_mul])⟩,
    heInj (by rw [hMul, h1, mul_one])⟩, heInj (by rw [hMul, h0, mul_zero])⟩,
    heInj (by rw [hMul, h0, zero_mul])⟩, ?_⟩
  by_cases hx : x = ops.zero
  · exact Or.inl hx
  · exact Or.inr (heInj (by
      rw [hMul, hInv x hx, h1, mul_inv_cancel₀ fun h => hx (heInj (h.trans h0.symm))]))

/-! ### 4. Array/list and RREF linear algebra theory -/

theorem getD_ofFn {α : Type*} {M : ℕ} (f : Fin M → α) (k : Fin M) (d : α) :
    (Array.ofFn f).getD k.1 d = f k := by
  simp [Array.getD]

theorem getD_set!_self {α : Type*} (a : Array α) (i : ℕ) (v d : α) (hi : i < a.size) :
    (a.set! i v).getD i d = v := by
  simp [Array.getD, hi]

theorem getD_set!_ne {α : Type*} (a : Array α) (i j : ℕ) (v d : α) (hne : i ≠ j) :
    (a.set! i v).getD j d = a.getD j d := by
  simp only [Array.set!, Array.setIfInBounds]
  split_ifs with hi
  · simp only [Array.getD, Array.size_set]
    split_ifs with hj
    · exact Array.getElem_set_ne hi hj hne
    · rfl
  · rfl

theorem findIdx_eq_of_nodup {α : Type*} (p : α → α → Bool)
    (hp : ∀ x y, p x y = true ↔ x = y) :
    ∀ (l : List α), l.Nodup → ∀ (idx : ℕ) (hidx : idx < l.length),
      l.findIdx (fun q => p q l[idx]) = idx := by
  intro l hnd; induction l with
  | nil => intro _ hidx; simp at hidx
  | cons a t ih =>
    intro idx hidx; rw [List.nodup_cons] at hnd
    cases idx with
    | zero => simp [List.findIdx_cons, (hp a a).2 rfl]
    | succ k =>
      have hk : k < t.length := by simpa using hidx
      have hne : p a t[k] = false := by
        cases h : p a t[k] with
        | false => rfl
        | true => exfalso; exact hnd.1 ((hp a t[k]).1 h ▸ List.getElem_mem hk)
      simp only [List.findIdx_cons, List.getElem_cons_succ, hne]
      exact congrArg (· + 1) (ih hnd.2 k hk)

theorem checkFieldOps_inv_ne {q : ℕ} {ops : FFOps q} (hOps : checkFieldOps q ops = true)
    {x : Fin q} (hx : x ≠ ops.zero) : ops.mul x (ops.inv x) = ops.one := by
  unfold checkFieldOps at hOps
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true] at hOps
  have hxx := hOps.1.1.2 x (List.mem_finRange x); tauto

theorem checkFieldOps_neg_eq {q : ℕ} {ops : FFOps q} (hOps : checkFieldOps q ops = true)
    (x : Fin q) :
    let _ : Field (FFCarrier q ops) := ops.toField hOps
    (⟨ops.neg x⟩ : FFCarrier q ops) = -(⟨x⟩ : FFCarrier q ops) := by
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  apply eq_neg_of_add_eq_zero_right; apply FFCarrier.ext
  unfold checkFieldOps at hOps
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hOps
  have hxx := hOps.1.1.2 x (List.mem_finRange x); tauto

/-- Unified RREF invariant: distinct pivot columns, reduced echelon identity columns,
and exact nullspace equivalence with `rowsList`. -/
def RREFState {q : ℕ} (ops : FFOps q) (hOps : checkFieldOps q ops = true)
    (M : ℕ) (rowsList : List (Array (Fin q))) (pivs : List (Fin M × Array (Fin q))) : Prop :=
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  (pivs.map Prod.fst).Nodup ∧
  (∀ (pCol : Fin M) (pRow : Array (Fin q)), (pCol, pRow) ∈ pivs →
    pRow.getD pCol.1 ops.zero = ops.one ∧
    (∀ (pCol' : Fin M) (pRow' : Array (Fin q)), (pCol', pRow') ∈ pivs → pCol' ≠ pCol →
      pRow.getD pCol'.1 ops.zero = ops.zero)) ∧
  ∀ w : Fin M → FFCarrier q ops,
    (∀ r ∈ rowsList, (∑ k : Fin M, (⟨r.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k) = 0) ↔
    (∀ pr ∈ pivs, (∑ k : Fin M, (⟨pr.2.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k) = 0)

private theorem rrefState_insert {q : ℕ} (ops : FFOps q) (hOps : checkFieldOps q ops = true)
    (M : ℕ) (rowsList : List (Array (Fin q))) {pivs : List (Fin M × Array (Fin q))}
    (hp : RREFState ops hOps M rowsList pivs) (row : Array (Fin q)) :
    RREFState ops hOps M (row :: rowsList) (insertRREF ops M pivs row) := by
  classical
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  have hZero : (0 : FFCarrier q ops) = ⟨ops.zero⟩ := rfl
  have hOne : (1 : FFCarrier q ops) = ⟨ops.one⟩ := rfl
  have hsub_val : ∀ a b : Fin q, (⟨ops.sub a b⟩ : FFCarrier q ops) = ⟨a⟩ - ⟨b⟩ := fun _ _ => rfl
  have hmul_val : ∀ a b : Fin q, (⟨ops.mul a b⟩ : FFCarrier q ops) = ⟨a⟩ * ⟨b⟩ := fun _ _ => rfl
  let stepFn : Array (Fin q) → (Fin M × Array (Fin q)) → Array (Fin q) := fun r (pCol, pRow) =>
    let factor := r.getD pCol.1 ops.zero
    if factor == ops.zero then r else ffSubScaledVec ops M r factor pRow
  have hdot_sub : ∀ (r0 pRow : Array (Fin q)) (c : Fin q) (w : Fin M → FFCarrier q ops),
      (∑ k : Fin M, (⟨(ffSubScaledVec ops M r0 c pRow).getD k.1 ops.zero⟩ : FFCarrier q ops) * w k) =
      (∑ k : Fin M, (⟨r0.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k) -
        (⟨c⟩ : FFCarrier q ops) * (∑ k : Fin M, (⟨pRow.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k) := by
    intro r0 pRow c w
    simp_rw [ffSubScaledVec, getD_ofFn, hsub_val, hmul_val, sub_mul, Finset.sum_sub_distrib,
      Finset.mul_sum, mul_assoc]
  have hred_prop : ∀ (l : List (Fin M × Array (Fin q))) (r0 : Array (Fin q)),
      (l.map Prod.fst).Nodup → (∀ pr ∈ l, pr ∈ pivs) →
      ∀ (done : List (Fin M × Array (Fin q))),
        (∀ p ∈ done, p ∈ pivs) → (∀ p ∈ done, ∀ q' ∈ l, p.1 ≠ q'.1) →
        (∀ p ∈ done, r0.getD p.1.1 ops.zero = ops.zero) →
        let res := l.foldl stepFn r0
        (∀ w : Fin M → FFCarrier q ops,
          (∀ pr ∈ pivs, ∑ k : Fin M, (⟨pr.2.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k = 0) →
          ∑ k : Fin M, (⟨res.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k =
            ∑ k : Fin M, (⟨r0.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k) ∧
        (∀ p ∈ done ++ l, res.getD p.1.1 ops.zero = ops.zero) := by
    intro l; induction l with
    | nil => intro r0 _ _ done _ _ hdone; exact ⟨fun _ _ => rfl, by simpa using hdone⟩
    | cons pr ts ih =>
      intro r0 hnod hmem done hdoneMem hdisj hdone0
      obtain ⟨pCol, pRow⟩ := pr
      have hnd_cons := List.nodup_cons.1 hnod
      have hpr : (pCol, pRow) ∈ pivs := hmem _ List.mem_cons_self
      obtain ⟨hp1, hp0⟩ := hp.2.1 pCol pRow hpr
      have hstep_dot : ∀ w : Fin M → FFCarrier q ops,
          (∀ q' ∈ pivs, ∑ k : Fin M, (⟨q'.2.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k = 0) →
          ∑ k : Fin M, (⟨(stepFn r0 (pCol, pRow)).getD k.1 ops.zero⟩ : FFCarrier q ops) * w k =
            ∑ k : Fin M, (⟨r0.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k := by
        intro w hw; dsimp only [stepFn]; split_ifs
        · rfl
        · rw [hdot_sub, hw _ hpr, mul_zero, sub_zero]
      have hstep_zero : ∀ p ∈ (pCol, pRow) :: done,
          (stepFn r0 (pCol, pRow)).getD p.1.1 ops.zero = ops.zero := by
        intro p hp'; dsimp only [stepFn]; split_ifs with hf
        · exact (List.mem_cons.1 hp').elim (· ▸ beq_iff_eq.1 hf) (hdone0 p)
        · rw [ffSubScaledVec, getD_ofFn]; apply ff_val_eq (ops := ops)
          change (⟨r0.getD p.1.1 ops.zero⟩ : FFCarrier q ops) -
            ⟨r0.getD pCol.1 ops.zero⟩ * ⟨pRow.getD p.1.1 ops.zero⟩ = ⟨ops.zero⟩
          rcases List.mem_cons.1 hp' with rfl | hpDone
          · rw [hp1, ← hOne, mul_one, sub_self, hZero]
          · rw [hdone0 p hpDone, hp0 p.1 p.2 (hdoneMem p hpDone)
              (hdisj p hpDone (pCol, pRow) List.mem_cons_self), ← hZero, mul_zero, sub_zero]
      have hih := ih (stepFn r0 (pCol, pRow)) hnd_cons.2
        (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) ((pCol, pRow) :: done)
        (fun p hp' => (List.mem_cons.1 hp').elim (· ▸ hpr) (hdoneMem p))
        (fun p hp' q' hq' => (List.mem_cons.1 hp').elim
          (fun hEq => fun h => hnd_cons.1 ((hEq ▸ h) ▸ List.mem_map.2 ⟨q', hq', rfl⟩))
          (fun hpDone => hdisj p hpDone q' (List.mem_cons_of_mem _ hq')))
        hstep_zero
      refine ⟨fun w hw => (hih.1 w hw).trans (hstep_dot w hw), fun p hpMem => hih.2 p ?_⟩
      simp only [List.mem_append, List.mem_cons] at hpMem ⊢; tauto
  obtain ⟨hredDot, hredZero⟩ := hred_prop pivs row hp.1 (fun _ hx => hx) []
    (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
    (fun _ h => absurd h List.not_mem_nil)
  dsimp only [insertRREF]
  set red := pivs.foldl stepFn row
  cases hfnz : firstNonzeroCol ops M red with
  | none =>
    refine ⟨hp.1, hp.2.1, fun w => ?_⟩
    have hred_all0 : ∀ k : Fin M, red.getD k.1 ops.zero = ops.zero := fun k => by
      simpa using List.find?_eq_none.1 hfnz k (List.mem_finRange k)
    constructor
    · intro hw; exact (hp.2.2 w).1 fun r hr => hw r (List.mem_cons_of_mem _ hr)
    · intro hw r hr
      rcases List.mem_cons.1 hr with rfl | hr'
      · rw [← hredDot w hw]
        exact Finset.sum_eq_zero fun k _ => by rw [hred_all0 k, ← hZero, zero_mul]
      · exact (hp.2.2 w).2 hw r hr'
  | some col =>
    have hred_col_ne : red.getD col.1 ops.zero ≠ ops.zero := by simpa using List.find?_some hfnz
    have hcol_fresh : col ∉ pivs.map Prod.fst := fun hmem => by
      obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hmem
      exact hred_col_ne (hredZero pr (List.mem_append.2 (Or.inr hpr)))
    set invPiv := ops.inv (red.getD col.1 ops.zero)
    set nRow := ffScaleVec ops invPiv red
    have hinv_ne : (⟨invPiv⟩ : FFCarrier q ops) ≠ 0 := fun h0 => by
      have h1 : (⟨red.getD col.1 ops.zero⟩ : FFCarrier q ops) * ⟨invPiv⟩ = 1 :=
        FFCarrier.ext (checkFieldOps_inv_ne hOps hred_col_ne)
      rw [h0, mul_zero] at h1; exact zero_ne_one h1
    have hnRow_get : ∀ k : Fin M, nRow.getD k.1 ops.zero = ops.mul invPiv (red.getD k.1 ops.zero) := fun k => by
      by_cases hlt : k.1 < red.size
      · simp [nRow, ffScaleVec, Array.getD, hlt]
      · simp [nRow, ffScaleVec, Array.getD, hlt]
        exact (congrArg FFCarrier.val (mul_zero (⟨invPiv⟩ : FFCarrier q ops))).symm
    have hnRow_col : nRow.getD col.1 ops.zero = ops.one := by
      rw [hnRow_get col]; apply ff_val_eq (ops := ops)
      change (⟨invPiv⟩ : FFCarrier q ops) * ⟨red.getD col.1 ops.zero⟩ = 1
      rw [mul_comm]; exact FFCarrier.ext (checkFieldOps_inv_ne hOps hred_col_ne)
    have hnRow_piv0 : ∀ pr ∈ pivs, nRow.getD pr.1.1 ops.zero = ops.zero := fun pr hpr => by
      rw [hnRow_get pr.1, hredZero pr (List.mem_append.2 (Or.inr hpr))]
      exact congrArg FFCarrier.val (mul_zero (⟨invPiv⟩ : FFCarrier q ops))
    have hnRow_dot : ∀ w : Fin M → FFCarrier q ops,
        (∑ k : Fin M, (⟨nRow.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k) =
        (⟨invPiv⟩ : FFCarrier q ops) * (∑ k : Fin M, (⟨red.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k) := fun w => by
      simp_rw [hnRow_get, hmul_val, mul_assoc, ← Finset.mul_sum]
    set pivs' := pivs.map fun (pCol, pRow) =>
      let factor := pRow.getD col.1 ops.zero
      if factor == ops.zero then (pCol, pRow) else (pCol, ffSubScaledVec ops M pRow factor nRow)
    refine ⟨?_, ?_, fun w => ?_⟩
    · have hmap : (pivs'.map Prod.fst) = pivs.map Prod.fst := by
        simp only [pivs', List.map_map]; congr 1; ext ⟨pCol, pRow⟩; dsimp; split_ifs <;> rfl
      rw [List.map_cons, List.nodup_cons, hmap]; exact ⟨hcol_fresh, hp.1⟩
    · intro qCol qRow hqMem
      rcases List.mem_cons.1 hqMem with hhead | htail
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hhead
        refine ⟨hnRow_col, fun pCol' pRow' hp' hne => ?_⟩
        rcases List.mem_cons.1 hp' with h' | h'
        · exact absurd (Prod.mk.inj h').1 hne
        · obtain ⟨⟨aCol, aRow⟩, haMem, haEq⟩ := List.mem_map.1 h'
          have : aCol = pCol' := by dsimp at haEq; split_ifs at haEq <;> exact (Prod.mk.inj haEq).1
          subst this; exact hnRow_piv0 (aCol, aRow) haMem
      · obtain ⟨⟨pCol, pRow⟩, hprMem, hpEq⟩ := List.mem_map.1 htail
        obtain ⟨hp1, hp0⟩ := hp.2.1 pCol pRow hprMem
        have : pCol = qCol := by dsimp at hpEq; split_ifs at hpEq <;> exact (Prod.mk.inj hpEq).1
        subst this
        have hqRow_val : ∀ k : Fin M, qRow.getD k.1 ops.zero =
            if pRow.getD col.1 ops.zero == ops.zero then pRow.getD k.1 ops.zero
            else ops.sub (pRow.getD k.1 ops.zero) (ops.mul (pRow.getD col.1 ops.zero) (nRow.getD k.1 ops.zero)) := fun k => by
          dsimp at hpEq; split_ifs at hpEq with hf
          · rw [← (Prod.mk.inj hpEq).2, ite_eq_left hf]
          · rw [← (Prod.mk.inj hpEq).2, ite_eq_right hf]; unfold ffSubScaledVec; rw [getD_ofFn]
        refine ⟨?_, fun pCol' pRow' hp' hne => ?_⟩
        · rw [hqRow_val pCol]; split_ifs
          · exact hp1
          · apply ff_val_eq (ops := ops)
            change (⟨pRow.getD pCol.1 ops.zero⟩ : FFCarrier q ops) -
              ⟨pRow.getD col.1 ops.zero⟩ * ⟨nRow.getD pCol.1 ops.zero⟩ = 1
            rw [hp1, hnRow_piv0 (pCol, pRow) hprMem, ← hZero, mul_zero, sub_zero, hOne]
        · rcases List.mem_cons.1 hp' with h' | h'
          · obtain ⟨rfl, _⟩ := Prod.mk.inj h'
            rw [hqRow_val pCol']; split_ifs with hf
            · exact beq_iff_eq.1 hf
            · apply ff_val_eq (ops := ops)
              change (⟨pRow.getD pCol'.1 ops.zero⟩ : FFCarrier q ops) -
                ⟨pRow.getD pCol'.1 ops.zero⟩ * ⟨nRow.getD pCol'.1 ops.zero⟩ = 0
              rw [hnRow_col, ← hOne, mul_one, sub_self, hZero]
          · obtain ⟨⟨aCol, aRow⟩, haMem, haEq⟩ := List.mem_map.1 h'
            have : aCol = pCol' := by dsimp at haEq; split_ifs at haEq <;> exact (Prod.mk.inj haEq).1
            subst this; rw [hqRow_val aCol]; split_ifs
            · exact hp0 aCol aRow haMem hne
            · apply ff_val_eq (ops := ops)
              change (⟨pRow.getD aCol.1 ops.zero⟩ : FFCarrier q ops) -
                ⟨pRow.getD col.1 ops.zero⟩ * ⟨nRow.getD aCol.1 ops.zero⟩ = 0
              rw [hp0 aCol aRow haMem hne, hnRow_piv0 (aCol, aRow) haMem, ← hZero, mul_zero, sub_zero]
    · constructor
      · intro hw
        have hwp : ∀ pr ∈ pivs, ∑ k : Fin M, (⟨pr.2.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k = 0 :=
          (hp.2.2 w).1 fun r hr => hw r (List.mem_cons_of_mem _ hr)
        have hn0 : ∑ k : Fin M, (⟨nRow.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k = 0 := by
          rw [hnRow_dot, hredDot w hwp, hw row List.mem_cons_self, mul_zero]
        intro pr hpr
        rcases List.mem_cons.1 hpr with rfl | htail
        · exact hn0
        · obtain ⟨⟨pCol, pRow⟩, hmem, rfl⟩ := List.mem_map.1 htail
          dsimp only; split_ifs
          · exact hwp (pCol, pRow) hmem
          · rw [hdot_sub, hwp (pCol, pRow) hmem, hn0, mul_zero, sub_zero]
      · intro hw
        have hn0 : ∑ k : Fin M, (⟨nRow.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k = 0 :=
          hw (col, nRow) List.mem_cons_self
        have hwp : ∀ pr ∈ pivs, ∑ k : Fin M, (⟨pr.2.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k = 0 := by
          intro ⟨pCol, pRow⟩ hmem
          have hmem' := hw _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hmem))
          dsimp only at hmem'; split_ifs at hmem'
          · exact hmem'
          · rw [hdot_sub, hn0, mul_zero, sub_zero] at hmem'; exact hmem'
        intro r hr
        rcases List.mem_cons.1 hr with rfl | hr'
        · rw [← hredDot w hwp]
          exact mul_left_cancel₀ hinv_ne (by rw [mul_zero, ← hnRow_dot, hn0])
        · exact (hp.2.2 w).2 hwp r hr'

theorem rrefState_foldl {q : ℕ} (ops : FFOps q) (hOps : checkFieldOps q ops = true)
    (M : ℕ) (rowsList : List (Array (Fin q))) :
    RREFState ops hOps M rowsList (rowsList.foldl (insertRREF ops M) []) := by
  have hgen : ∀ (l accRows : List (Array (Fin q))) (acc : List (Fin M × Array (Fin q))),
      RREFState ops hOps M accRows acc →
      RREFState ops hOps M (l.reverse ++ accRows) (l.foldl (insertRREF ops M) acc) := by
    intro l; induction l with
    | nil => intro accRows acc h; simpa using h
    | cons r ts ih =>
      intro accRows acc h
      have h1 := ih (r :: accRows) (insertRREF ops M acc r) (rrefState_insert ops hOps M accRows h r)
      simpa [List.reverse_cons, List.append_assoc] using h1
  have h0 : RREFState ops hOps M [] [] :=
    ⟨List.nodup_nil, fun _ _ h => absurd h List.not_mem_nil,
      fun _ => ⟨fun _ _ h => absurd h List.not_mem_nil, fun _ _ h => absurd h List.not_mem_nil⟩⟩
  have hres := hgen rowsList [] [] h0
  refine ⟨hres.1, hres.2.1, fun w => ?_⟩
  rw [← hres.2.2 w]; simp

/-- Subfield closure of `insertRREF`: if all entries of input rows lie in a subfield predicate `P`,
so do all entries of all pivot rows. -/
theorem rref_subfield_closed {q : ℕ} (ops : FFOps q) (M : ℕ) (P : Fin q → Prop)
    (hP0 : P ops.zero) (hPadd : ∀ a b, P a → P b → P (ops.add a b))
    (hPneg : ∀ a, P a → P (ops.neg a)) (hPmul : ∀ a b, P a → P b → P (ops.mul a b))
    (hPinv : ∀ a, a ≠ ops.zero → P a → P (ops.inv a))
    (rowsList : List (Array (Fin q)))
    (hrows : ∀ r ∈ rowsList, ∀ k : Fin M, P (r.getD k.1 ops.zero)) :
    ∀ pr ∈ rowsList.foldl (insertRREF ops M) [], ∀ k : Fin M, P (pr.2.getD k.1 ops.zero) := by
  have hPsub : ∀ a b, P a → P b → P (ops.sub a b) := fun a b ha hb => hPadd a (ops.neg b) ha (hPneg b hb)
  have hstep : ∀ (pivs : List (Fin M × Array (Fin q))) (row : Array (Fin q)),
      (∀ pr ∈ pivs, ∀ k : Fin M, P (pr.2.getD k.1 ops.zero)) →
      (∀ k : Fin M, P (row.getD k.1 ops.zero)) →
      ∀ pr ∈ insertRREF ops M pivs row, ∀ k : Fin M, P (pr.2.getD k.1 ops.zero) := by
    intro pivs row hp hrow
    have hredP : ∀ (l : List (Fin M × Array (Fin q))) (r0 : Array (Fin q)),
        (∀ pr ∈ l, ∀ k : Fin M, P (pr.2.getD k.1 ops.zero)) →
        (∀ k : Fin M, P (r0.getD k.1 ops.zero)) →
        ∀ k : Fin M, P ((l.foldl (fun r (pCol, pRow) =>
          let factor := r.getD pCol.1 ops.zero
          if factor == ops.zero then r else ffSubScaledVec ops M r factor pRow) r0).getD k.1 ops.zero) := by
      intro l; induction l with
      | nil => intro r0 _ hr0; exact hr0
      | cons pr ts ih =>
        intro r0 hl hr0
        refine ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx)) fun k => ?_
        dsimp only; split_ifs
        · exact hr0 k
        · rw [ffSubScaledVec, getD_ofFn]
          exact hPsub _ _ (hr0 k) (hPmul _ _ (hr0 pr.1) (hl pr List.mem_cons_self k))
    have hred := hredP pivs row hp hrow
    dsimp only [insertRREF]
    set red := pivs.foldl _ row
    cases hfnz : firstNonzeroCol ops M red with
    | none => exact hp
    | some col =>
      have hcol_ne : red.getD col.1 ops.zero ≠ ops.zero := by simpa using List.find?_some hfnz
      have hnRowP : ∀ k : Fin M, P ((ffScaleVec ops (ops.inv (red.getD col.1 ops.zero)) red).getD k.1 ops.zero) := fun k => by
        by_cases hlt : k.1 < red.size
        · have hget : (ffScaleVec ops (ops.inv (red.getD col.1 ops.zero)) red).getD k.1 ops.zero =
              ops.mul (ops.inv (red.getD col.1 ops.zero)) (red.getD k.1 ops.zero) := by
            simp [ffScaleVec, Array.getD, hlt]
          rw [hget]
          exact hPmul _ _ (hPinv _ hcol_ne (hred col)) (hred k)
        · simp only [ffScaleVec, Array.getD, Array.size_map, hlt, ↓reduceDIte]; exact hP0
      intro pr hpr k
      rcases List.mem_cons.1 hpr with rfl | htail
      · exact hnRowP k
      · obtain ⟨⟨pCol, pRow⟩, hmem, rfl⟩ := List.mem_map.1 htail
        dsimp only; split_ifs
        · exact hp (pCol, pRow) hmem k
        · rw [ffSubScaledVec, getD_ofFn]
          exact hPsub _ _ (hp (pCol, pRow) hmem k) (hPmul _ _ (hp (pCol, pRow) hmem col) (hnRowP k))
  have hgen : ∀ (l : List (Array (Fin q))) (acc : List (Fin M × Array (Fin q))),
      (∀ pr ∈ acc, ∀ k : Fin M, P (pr.2.getD k.1 ops.zero)) →
      (∀ r ∈ l, ∀ k : Fin M, P (r.getD k.1 ops.zero)) →
      ∀ pr ∈ l.foldl (insertRREF ops M) acc, ∀ k : Fin M, P (pr.2.getD k.1 ops.zero) := by
    intro l; induction l with
    | nil => intro acc ha _; exact ha
    | cons r ts ih =>
      intro acc ha hl
      exact ih _ (hstep acc r ha (hl r List.mem_cons_self)) fun x hx => hl x (List.mem_cons_of_mem _ hx)
  exact hgen rowsList [] (fun _ h => absurd h List.not_mem_nil) hrows

/-- Canonical nullspace vector associated to a free column `fc` of a reduced pivot list. -/
def freeColVec {q M : ℕ} (ops : FFOps q) (pivs : List (Fin M × Array (Fin q)))
    (fc : Fin M) : Fin M → Fin q := fun k =>
  if k == fc then ops.one
  else match pivs.find? fun pr => pr.1 == k with
    | some (_, pRow) => ops.neg (pRow.getD fc.1 ops.zero)
    | none => ops.zero

theorem freeColVec_null {q M : ℕ} (ops : FFOps q) (hOps : checkFieldOps q ops = true)
    {rowsList : List (Array (Fin q))} {pivs : List (Fin M × Array (Fin q))}
    (hp : RREFState ops hOps M rowsList pivs) {fc : Fin M} (hfc : fc ∉ pivs.map Prod.fst) :
    let _ : Field (FFCarrier q ops) := ops.toField hOps
    (⟨freeColVec ops pivs fc fc⟩ : FFCarrier q ops) = 1 ∧
    (∀ c : Fin M, c ∉ pivs.map Prod.fst → c ≠ fc → (⟨freeColVec ops pivs fc c⟩ : FFCarrier q ops) = 0) ∧
    (∀ r ∈ rowsList, ∑ k : Fin M, (⟨r.getD k.1 ops.zero⟩ : FFCarrier q ops) * ⟨freeColVec ops pivs fc k⟩ = 0) := by
  classical
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  have hfc_val : freeColVec ops pivs fc fc = ops.one := by simp [freeColVec]
  have hfree_val : ∀ c : Fin M, c ∉ pivs.map Prod.fst → c ≠ fc → freeColVec ops pivs fc c = ops.zero := by
    intro c hc hne
    have hnone : (pivs.find? fun pr => pr.1 == c) = none := List.find?_eq_none.2 fun pr hpr => by
      simp only [beq_iff_eq]; exact fun h => hc (h ▸ List.mem_map_of_mem hpr)
    simp [freeColVec, beq_false_of_ne hne, hnone]
  have hpiv_val : ∀ pCol pRow, (pCol, pRow) ∈ pivs →
      freeColVec ops pivs fc pCol = ops.neg (pRow.getD fc.1 ops.zero) := by
    intro pCol pRow hmem
    have hne : pCol ≠ fc := fun h => hfc (h ▸ List.mem_map_of_mem (f := Prod.fst) hmem)
    cases hf : pivs.find? fun pr => pr.1 == pCol with
    | none => have := List.find?_eq_none.1 hf (pCol, pRow) hmem; simp at this
    | some pr =>
      have hpr_mem := List.mem_of_find?_eq_some hf
      have hpr_eq : pr.1 = pCol := by simpa using List.find?_some hf
      have hsame : pr = (pCol, pRow) := by
        obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hpr_mem
        obtain ⟨j, hj, hpj⟩ := List.getElem_of_mem hmem
        have hi' : i < (pivs.map Prod.fst).length := by simpa using hi
        have hj' : j < (pivs.map Prod.fst).length := by simpa using hj
        have hij : i = j := hp.1.getElem_inj_iff (hi := hi') (hj := hj') |>.1 (by
          rw [List.getElem_map, List.getElem_map, hpi, hpj, hpr_eq])
        subst hij; rw [← hpi, hpj]
      rw [freeColVec, ite_eq_right (fun h => absurd (beq_iff_eq.1 h) hne), hf, hsame]
  refine ⟨FFCarrier.ext hfc_val, fun c hc hne => FFCarrier.ext (hfree_val c hc hne), (hp.2.2 _).2 ?_⟩
  rintro ⟨pCol, pRow⟩ hmem
  obtain ⟨hp1, hp0⟩ := hp.2.1 pCol pRow hmem
  have hne : pCol ≠ fc := fun h => hfc (h ▸ List.mem_map_of_mem (f := Prod.fst) hmem)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ pCol),
    ← Finset.add_sum_erase (Finset.univ.erase pCol) _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ fc⟩)]
  have hrest : ∑ k ∈ (Finset.univ.erase pCol).erase fc,
      (⟨pRow.getD k.1 ops.zero⟩ : FFCarrier q ops) * ⟨freeColVec ops pivs fc k⟩ = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkf : k ≠ fc := (Finset.mem_erase.1 hk).1
    have hkp : k ≠ pCol := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
    by_cases hkpiv : k ∈ pivs.map Prod.fst
    · obtain ⟨⟨k', kRow⟩, hkmem, rfl⟩ := List.mem_map.1 hkpiv
      rw [hp0 k' kRow hkmem hkp]; change (0 : FFCarrier q ops) * _ = 0; exact zero_mul _
    · rw [hfree_val k hkpiv hkf]; change _ * (0 : FFCarrier q ops) = 0; exact mul_zero _
  rw [hrest, add_zero, hp1, hpiv_val pCol pRow hmem, hfc_val]
  change (1 : FFCarrier q ops) * ⟨ops.neg (pRow.getD fc.1 ops.zero)⟩ +
    ⟨pRow.getD fc.1 ops.zero⟩ * 1 = 0
  rw [one_mul, mul_one, checkFieldOps_neg_eq hOps, neg_add_cancel]

theorem extractNullVec_spec {q M : ℕ} (ops : FFOps q) (hOps : checkFieldOps q ops = true)
    {rowsList : List (Array (Fin q))} {pivs : List (Fin M × Array (Fin q))}
    (hp : RREFState ops hOps M rowsList pivs) {cVec : Array (Fin q)}
    (hext : extractNullVec ops M pivs = some cVec) :
    let _ : Field (FFCarrier q ops) := ops.toField hOps
    (∃ freeCol : Fin M, freeCol ∉ pivs.map Prod.fst ∧
      ∀ k : Fin M, cVec.getD k.1 ops.zero = freeColVec ops pivs freeCol k) ∧
    (∀ w : Fin M → FFCarrier q ops,
      (∀ r ∈ rowsList, ∑ k : Fin M, (⟨r.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k = 0) →
      ∃ s : FFCarrier q ops, ∀ k : Fin M, w k = s * ⟨cVec.getD k.1 ops.zero⟩) := by
  classical
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  unfold extractNullVec at hext
  set freeCols := (List.finRange M).filter fun c => !(pivs.any fun (p, _) => p == c)
  cases hfc : freeCols with
  | nil => simp [hfc] at hext
  | cons freeCol rest =>
    cases rest with
    | cons _ _ => simp [hfc] at hext
    | nil =>
      simp only [hfc, Option.some.injEq] at hext
      have hcov : ∀ k : Fin M, k = freeCol ∨ ∃ pRow, (k, pRow) ∈ pivs := fun k => by
        by_cases hk : pivs.any fun (p, _) => p == k
        · obtain ⟨⟨p, pRow⟩, hmem, heq⟩ := List.any_eq_true.1 hk
          rw [beq_iff_eq] at heq; subst heq; exact Or.inr ⟨pRow, hmem⟩
        · have hmem : k ∈ freeCols := by
            simp only [freeCols, List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true']
            cases h : (pivs.any fun (p, _) => p == k) <;> first | rfl | exact absurd h hk
          rw [hfc, List.mem_singleton] at hmem; exact Or.inl hmem
      have hfc_not_piv : freeCol ∉ pivs.map Prod.fst := by
        intro hmem; obtain ⟨pr, hpr, heq⟩ := List.mem_map.1 hmem
        have hm : freeCol ∈ freeCols := by rw [hfc]; exact List.mem_singleton_self _
        simp only [freeCols, List.mem_filter, List.mem_finRange, true_and,
          Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hm
        exact hm pr hpr heq
      let stepVec : Array (Fin q) → (Fin M × Array (Fin q)) → Array (Fin q) :=
        fun vec (pCol, pRow) => vec.set! pCol.1 (ops.neg (pRow.getD freeCol.1 ops.zero))
      have hfold_spec : ∀ (l : List (Fin M × Array (Fin q))) (vec0 : Array (Fin q)),
          (l.map Prod.fst).Nodup → vec0.size = M →
          let res := l.foldl stepVec vec0
          res.size = M ∧
          (∀ pCol pRow, (pCol, pRow) ∈ l → res.getD pCol.1 ops.zero = ops.neg (pRow.getD freeCol.1 ops.zero)) ∧
          (∀ j : Fin M, (∀ pr ∈ l, pr.1 ≠ j) → res.getD j.1 ops.zero = vec0.getD j.1 ops.zero) := by
        intro l; induction l with
        | nil => intro vec0 _ hsz; exact ⟨hsz, fun _ _ h => absurd h List.not_mem_nil, fun _ _ => rfl⟩
        | cons pr ts ih =>
          intro vec0 hnd hsz; obtain ⟨pCol, pRow⟩ := pr; have hnd' := List.nodup_cons.1 hnd
          have hih := ih (stepVec vec0 (pCol, pRow)) hnd'.2 (by simp [stepVec, hsz])
          refine ⟨hih.1, fun qCol qRow hq => ?_, fun j hj => ?_⟩
          · rcases List.mem_cons.1 hq with h' | h'
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
              rw [List.foldl_cons, hih.2.2 qCol (fun r hr heq => hnd'.1 (heq ▸ List.mem_map.2 ⟨r, hr, rfl⟩))]
              exact getD_set!_self vec0 qCol.1 _ ops.zero (hsz ▸ qCol.2)
            · exact hih.2.1 qCol qRow h'
          · rw [List.foldl_cons, hih.2.2 j (fun r hr => hj r (List.mem_cons_of_mem _ hr))]
            exact getD_set!_ne vec0 pCol.1 j.1 _ ops.zero (Fin.val_ne_of_ne (hj _ List.mem_cons_self))
      have hcVec := hfold_spec pivs ((Array.replicate M ops.zero).set! freeCol.1 ops.one) hp.1 (by simp)
      rw [hext] at hcVec
      have hc_free : cVec.getD freeCol.1 ops.zero = ops.one := by
        rw [hcVec.2.2 freeCol (fun pr hpr heq => hfc_not_piv (heq ▸ List.mem_map_of_mem hpr))]
        exact getD_set!_self (Array.replicate M ops.zero) freeCol.1 ops.one ops.zero (by simp)
      refine ⟨⟨freeCol, hfc_not_piv, fun k => ?_⟩, fun w hw => ?_⟩
      · rcases hcov k with rfl | ⟨pRow, hpr⟩
        · rw [hc_free]; simp [freeColVec]
        · rw [hcVec.2.1 k pRow hpr]
          have hne : k ≠ freeCol := fun h => hfc_not_piv (h ▸ List.mem_map_of_mem (f := Prod.fst) hpr)
          cases hf : pivs.find? fun pr => pr.1 == k with
          | none => have := List.find?_eq_none.1 hf (k, pRow) hpr; simp at this
          | some pr =>
            obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some hf)
            obtain ⟨j, hj, hpj⟩ := List.getElem_of_mem hpr
            have h1 : pr.1 = k := by simpa using List.find?_some hf
            have hi' : i < (pivs.map Prod.fst).length := by simpa using hi
            have hj' : j < (pivs.map Prod.fst).length := by simpa using hj
            have hij : i = j := hp.1.getElem_inj_iff (hi := hi') (hj := hj') |>.1 (by
              rw [List.getElem_map, List.getElem_map, hpi, hpj, h1])
            have hsame : pr = (k, pRow) := by subst hij; rw [← hpi, hpj]
            rw [freeColVec, ite_eq_right (fun h => absurd (beq_iff_eq.1 h) hne), hf, hsame]
      · refine ⟨w freeCol, fun k => ?_⟩
        rcases hcov k with rfl | ⟨pRow, hpr⟩
        · rw [hc_free]; change w k = w k * 1; rw [mul_one]
        · rw [hcVec.2.1 k pRow hpr]
          obtain ⟨hp1, hp0⟩ := hp.2.1 k pRow hpr
          have hsum := (hp.2.2 w).1 hw (k, pRow) hpr
          have hne_kf : k ≠ freeCol := fun h => hfc_not_piv (h ▸ List.mem_map_of_mem (f := Prod.fst) hpr)
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
            ← Finset.add_sum_erase (Finset.univ.erase k) _
              (Finset.mem_erase.2 ⟨hne_kf.symm, Finset.mem_univ freeCol⟩)] at hsum
          have hzero_rest : ∑ j ∈ (Finset.univ.erase k).erase freeCol,
              (⟨pRow.getD j.1 ops.zero⟩ : FFCarrier q ops) * w j = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hjf : j ≠ freeCol := (Finset.mem_erase.1 hj).1
            have hjk : j ≠ k := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
            rcases hcov j with rfl | ⟨pRow', hp'⟩
            · exact absurd rfl hjf
            · rw [hp0 j pRow' hp' hjk]; change (0 : FFCarrier q ops) * w j = 0; exact zero_mul _
          rw [hzero_rest, add_zero, hp1] at hsum
          change (1 : FFCarrier q ops) * w k +
            (⟨pRow.getD freeCol.1 ops.zero⟩ : FFCarrier q ops) * w freeCol = 0 at hsum
          rw [one_mul] at hsum
          rw [eq_neg_of_add_eq_zero_left hsum, checkFieldOps_neg_eq hOps]; ring

theorem matRank_full_iff {q M : ℕ} (ops : FFOps q) (hOps : checkFieldOps q ops = true)
    (rowsList : List (Array (Fin q))) :
    let _ : Field (FFCarrier q ops) := ops.toField hOps
    matRank ops M rowsList = M ↔
      ∀ w : Fin M → FFCarrier q ops,
        (∀ r ∈ rowsList, (∑ k : Fin M, (⟨r.getD k.1 ops.zero⟩ : FFCarrier q ops) * w k) = 0) →
        w = 0 := by
  classical
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  set pivs := rowsList.foldl (insertRREF ops M) []
  have hp := rrefState_foldl ops hOps M rowsList
  have hle : pivs.length ≤ M := by
    calc pivs.length = (pivs.map Prod.fst).length := (List.length_map _).symm
      _ = (pivs.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hp.1).symm
      _ ≤ Fintype.card (Fin M) := Finset.card_le_univ _
      _ = M := Fintype.card_fin M
  constructor
  · intro hrank w hw
    have hpM : pivs.length = M := hrank
    have hsurj : ∀ k : Fin M, k ∈ pivs.map Prod.fst := by
      have hcard : (pivs.map Prod.fst).toFinset.card = Fintype.card (Fin M) := by
        rw [List.toFinset_card_of_nodup hp.1, List.length_map, hpM, Fintype.card_fin]
      intro k; rw [← List.mem_toFinset, Finset.eq_univ_of_card _ hcard]; exact Finset.mem_univ k
    funext k
    obtain ⟨⟨p, pRow⟩, hmem, hpEq⟩ := List.mem_map.1 (hsurj k); subst hpEq
    obtain ⟨hp1, hp0⟩ := hp.2.1 p pRow hmem
    have hsum := (hp.2.2 w).1 hw (p, pRow) hmem
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)] at hsum
    have hzero : ∑ j ∈ Finset.univ.erase p,
        (⟨pRow.getD j.1 ops.zero⟩ : FFCarrier q ops) * w j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      obtain ⟨⟨p', pRow'⟩, hmem', hpEq'⟩ := List.mem_map.1 (hsurj j); subst hpEq'
      rw [hp0 p' pRow' hmem' (Finset.mem_erase.1 hj).1]
      change (0 : FFCarrier q ops) * w p' = 0; exact zero_mul _
    rw [hzero, add_zero, hp1] at hsum; change (1 : FFCarrier q ops) * w p = 0 at hsum
    rwa [one_mul] at hsum
  · intro htriv
    by_contra hne
    have hlt : pivs.length < M := lt_of_le_of_ne hle hne
    have hex : ∃ fc : Fin M, fc ∉ pivs.map Prod.fst := by
      by_contra hall; push Not at hall
      have htop : (pivs.map Prod.fst).toFinset = Finset.univ := by ext k; simp [hall k]
      have hcard : pivs.length = M := by
        calc pivs.length = (pivs.map Prod.fst).length := (List.length_map _).symm
          _ = (pivs.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hp.1).symm
          _ = M := by rw [htop, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨fc, hfc⟩ := hex
    obtain ⟨h1, _, hnull⟩ := freeColVec_null ops hOps hp hfc
    have hw0 := htriv _ hnull
    have hfc0 : (⟨freeColVec ops pivs fc fc⟩ : FFCarrier q ops) = 0 := congrFun hw0 fc
    exact one_ne_zero (h1.symm.trans hfc0)

/-- When the nullspace of `rowsList` is 1-dimensional (over a subfield predicate `P` containing all
row entries), `insertRREF` finds rank `M - 1` and `extractNullVec` succeeds. -/
theorem rref_complete_dim_one {q M : ℕ} (ops : FFOps q) (hOps : checkFieldOps q ops = true)
    (hM : 1 ≤ M) (P : Fin q → Prop)
    (hP0 : P ops.zero) (hP1 : P ops.one)
    (hPadd : ∀ a b, P a → P b → P (ops.add a b)) (hPneg : ∀ a, P a → P (ops.neg a))
    (hPmul : ∀ a b, P a → P b → P (ops.mul a b)) (hPinv : ∀ a, a ≠ ops.zero → P a → P (ops.inv a))
    (rowsList : List (Array (Fin q)))
    (hrowsP : ∀ r ∈ rowsList, ∀ k : Fin M, P (r.getD k.1 ops.zero))
    (hEx : let _ : Field (FFCarrier q ops) := ops.toField hOps
      ∃ w₀ : Fin M → FFCarrier q ops, w₀ ≠ 0 ∧
        ∀ r ∈ rowsList, ∑ k : Fin M, (⟨r.getD k.1 ops.zero⟩ : FFCarrier q ops) * w₀ k = 0)
    (hUniq : let _ : Field (FFCarrier q ops) := ops.toField hOps
      ∀ w₁ w₂ : Fin M → FFCarrier q ops,
        (∀ k, P (w₁ k).val) → (∀ k, P (w₂ k).val) →
        (∀ r ∈ rowsList, ∑ k : Fin M, (⟨r.getD k.1 ops.zero⟩ : FFCarrier q ops) * w₁ k = 0) →
        (∀ r ∈ rowsList, ∑ k : Fin M, (⟨r.getD k.1 ops.zero⟩ : FFCarrier q ops) * w₂ k = 0) →
        w₂ ≠ 0 → ∃ c : FFCarrier q ops, ∀ k, w₁ k = c * w₂ k) :
    let pivs := rowsList.foldl (insertRREF ops M) []
    pivs.length = M - 1 ∧
    ∃ cVec, extractNullVec ops M pivs = some cVec ∧
      (∃ k < M, cVec.getD k ops.zero ≠ ops.zero) ∧
      (∀ k < M, P (cVec.getD k ops.zero)) ∧
      let _ : Field (FFCarrier q ops) := ops.toField hOps
      (∀ r ∈ rowsList, ∑ k : Fin M, (⟨r.getD k.1 ops.zero⟩ : FFCarrier q ops) * ⟨cVec.getD k.1 ops.zero⟩ = 0) := by
  classical
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  set pivs := rowsList.foldl (insertRREF ops M) []
  have hp := rrefState_foldl ops hOps M rowsList
  have hpP := rref_subfield_closed ops M P hP0 hPadd hPneg hPmul hPinv rowsList hrowsP
  set freeCols := (List.finRange M).filter fun c => !(pivs.any fun (p, _) => p == c)
  have hfc_nd : freeCols.Nodup := (List.nodup_finRange M).filter _
  have hfc_mem : ∀ c : Fin M, c ∈ freeCols ↔ c ∉ pivs.map Prod.fst := fun c => by
    simp only [freeCols, List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true',
      List.any_eq_false, beq_iff_eq, List.mem_map, not_exists, not_and]
  have hfc_len : freeCols.length + pivs.length = M := by
    have hdisj : Disjoint freeCols.toFinset (pivs.map Prod.fst).toFinset := by
      rw [Finset.disjoint_left]; intro c hc1 hc2
      exact (hfc_mem c).1 (List.mem_toFinset.1 hc1) (List.mem_toFinset.1 hc2)
    have hunion : freeCols.toFinset ∪ (pivs.map Prod.fst).toFinset = Finset.univ := by
      ext c; simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_univ, iff_true, hfc_mem]
      exact (em (c ∈ pivs.map Prod.fst)).symm
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, List.toFinset_card_of_nodup hfc_nd,
      List.toFinset_card_of_nodup hp.1, List.length_map] at hcard
    exact hcard.symm
  have hfc_pos : 1 ≤ freeCols.length := by
    by_contra h0
    have hpM : matRank ops M rowsList = M := by show pivs.length = M; omega
    obtain ⟨w₀, hw₀ne, hw₀null⟩ := hEx
    exact hw₀ne ((matRank_full_iff ops hOps rowsList).1 hpM w₀ hw₀null)
  have hfreeP : ∀ fc : Fin M, ∀ k : Fin M, P (freeColVec ops pivs fc k) := fun fc k => by
    unfold freeColVec; split_ifs
    · exact hP1
    · cases hf : pivs.find? fun pr => pr.1 == k with
      | none => exact hP0
      | some pr => exact hPneg _ (hpP pr (List.mem_of_find?_eq_some hf) fc)
  have hfc_le1 : freeCols.length ≤ 1 := by
    by_contra hgt
    cases hfcEq : freeCols with
    | nil => simp [hfcEq] at hgt
    | cons c₁ rest =>
      cases rest with
      | nil => simp [hfcEq] at hgt
      | cons c₂ _ =>
        have hc1_mem : c₁ ∈ freeCols := by rw [hfcEq]; simp
        have hc2_mem : c₂ ∈ freeCols := by rw [hfcEq]; simp
        have hc12 : c₁ ≠ c₂ := fun h => by
          rw [hfcEq, List.nodup_cons] at hfc_nd; exact hfc_nd.1 (h ▸ List.mem_cons_self)
        obtain ⟨h1a, _, h1null⟩ := freeColVec_null ops hOps hp ((hfc_mem c₁).1 hc1_mem)
        obtain ⟨h2a, h2b, h2null⟩ := freeColVec_null ops hOps hp ((hfc_mem c₂).1 hc2_mem)
        have hw2ne : (fun k : Fin M => (⟨freeColVec ops pivs c₂ k⟩ : FFCarrier q ops)) ≠ 0 :=
          fun h0 => one_ne_zero (h2a.symm.trans (congrFun h0 c₂))
        obtain ⟨s, hs⟩ := hUniq _ _ (hfreeP c₁) (hfreeP c₂) h1null h2null hw2ne
        have hsc1 : (⟨freeColVec ops pivs c₁ c₁⟩ : FFCarrier q ops) =
            s * ⟨freeColVec ops pivs c₂ c₁⟩ := hs c₁
        rw [h1a, h2b c₁ ((hfc_mem c₁).1 hc1_mem) hc12, mul_zero] at hsc1
        exact one_ne_zero hsc1
  have hfc1 : freeCols.length = 1 := le_antisymm hfc_le1 hfc_pos
  have hpLen : pivs.length = M - 1 := by omega
  cases hfcEq : freeCols with
  | nil => simp [hfcEq] at hfc1
  | cons fc rest =>
    cases rest with
    | cons _ _ => simp [hfcEq] at hfc1
    | nil =>
      have hext : ∃ cVec, extractNullVec ops M pivs = some cVec := by
        unfold extractNullVec; change ∃ cVec, (match freeCols with | [_] => _ | _ => none) = some cVec
        rw [hfcEq]; exact ⟨_, rfl⟩
      obtain ⟨cVec, hcVec⟩ := hext
      obtain ⟨⟨fc', hfc'not, hcVec_eq⟩, _⟩ := extractNullVec_spec ops hOps hp hcVec
      obtain ⟨h1, _, hnull⟩ := freeColVec_null ops hOps hp hfc'not
      refine ⟨hpLen, cVec, hcVec, ⟨fc'.1, fc'.2, fun h0 => one_ne_zero (h1.symm.trans (FFCarrier.ext (by
        rw [← hcVec_eq fc', h0]; rfl)))⟩, fun k hk => by rw [hcVec_eq ⟨k, hk⟩]; exact hfreeP fc' ⟨k, hk⟩,
        fun r hr => ?_⟩
      simpa [hcVec_eq] using hnull r hr

end

end GaloisGroups.E2E.Primitive.PhaseC_HA
