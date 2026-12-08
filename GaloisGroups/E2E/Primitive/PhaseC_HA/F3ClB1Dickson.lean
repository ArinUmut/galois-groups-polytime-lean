import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.GeomForm
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1OuterBase

/-!
# Model-to-`Orth2fGeomInput` Construction for the Dickson Program (`PhaseC_HA/F3ClB1Dickson.lean`)

Computable construction `orthGeomOfModel?` of the geometric input `Orth2fGeomInput` of the
`K_{SN}` bridge from an even-characteristic orthogonal `F3ClB1Model`:

* `f2qCheckB`, `f2qOpsOfCheck`: the `F2qOps` view of the model's `FFOps` table; the axioms are
  checked by `checkFieldOps` on `safeOps ops`, plus `x + x = 0`;
* `modelGram`: the Gram matrix on `Fin (2 * (a0 / 2))`, obtained from `qMat` by the index cast
  and zeroed below the diagonal, so that `evalQuadF2q` equals the model's `evalQuadMat`;
* `sReps := enumSVecs`, the canonical singular representatives; `ε` is chosen by comparing the
  count with `orthSCard`.

Well-formedness: `f2qCheckB_of_valid` (the check holds for a valid model of characteristic `2`),
`orthGeomOfModel?_isSome`, and `orthGeomBuild_wf`, which gives the components of
`ValidOrth2fQuad` that depend only on the dimensions, the operations and `sReps`.
-/

set_option autoImplicit false

open Polynomial
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive Equiv
open GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN
open GaloisGroups.E2E.Primitive.Omega2fSLP

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

/-! ## 1. The `F2qOps` view of an `FFOps` table -/

/-- Check that `ops` satisfies the `F2qOps` axioms: the field axioms of `checkFieldOps` for
`safeOps ops` (additive and multiplicative inverses computed by search) and `x + x = 0`. -/
def f2qCheckB {q : ℕ} (ops : FFOps q) : Bool :=
  checkFieldOps q (safeOps ops) && (List.finRange q).all fun x => ops.add x x == ops.zero

theorem f2qCheckB_split {q : ℕ} {ops : FFOps q} (h : f2qCheckB ops = true) :
    checkFieldOps q (safeOps ops) = true ∧ ∀ x : Fin q, ops.add x x = ops.zero := by
  unfold f2qCheckB at h
  simpa only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.mem_finRange,
    true_implies] using h

/-- The axioms of `checkFieldOps`, as propositions (right-nested conjunctions). -/
theorem checkFieldOps_facts {q : ℕ} {ops : FFOps q} (h : checkFieldOps q ops = true) :
    ops.zero ≠ ops.one ∧
    (∀ x : Fin q, ops.add ops.zero x = x ∧ ops.add x ops.zero = x ∧
      ops.add x (ops.neg x) = ops.zero ∧ ops.mul ops.one x = x ∧ ops.mul x ops.one = x ∧
      ops.mul x ops.zero = ops.zero ∧ ops.mul ops.zero x = ops.zero ∧
      (x = ops.zero ∨ ops.mul x (ops.inv x) = ops.one)) ∧
    (∀ x y : Fin q, ops.add x y = ops.add y x ∧ ops.mul x y = ops.mul y x) ∧
    (∀ x y z : Fin q, ops.add (ops.add x y) z = ops.add x (ops.add y z) ∧
      ops.mul (ops.mul x y) z = ops.mul x (ops.mul y z) ∧
      ops.mul x (ops.add y z) = ops.add (ops.mul x y) (ops.mul x z)) := by
  unfold checkFieldOps at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq, Bool.or_eq_true,
    List.mem_finRange, true_implies, and_assoc] at h
  exact h

/-- The `F2qOps` structure on `ops` under `f2qCheckB ops = true`; its inverse is `ffInv ops`. -/
def f2qOpsOfCheck {q : ℕ} (ops : FFOps q) (h : f2qCheckB ops = true) : F2qOps q where
  zero := ops.zero
  one := ops.one
  add := ops.add
  mul := ops.mul
  inv := ffInv ops
  add_comm x y := ((checkFieldOps_facts (f2qCheckB_split h).1).2.2.1 x y).1
  add_assoc x y z := ((checkFieldOps_facts (f2qCheckB_split h).1).2.2.2 x y z).1
  add_zero x := ((checkFieldOps_facts (f2qCheckB_split h).1).2.1 x).2.1
  add_self x := (f2qCheckB_split h).2 x
  mul_comm x y := ((checkFieldOps_facts (f2qCheckB_split h).1).2.2.1 x y).2
  mul_assoc x y z := ((checkFieldOps_facts (f2qCheckB_split h).1).2.2.2 x y z).2.1
  mul_one x := ((checkFieldOps_facts (f2qCheckB_split h).1).2.1 x).2.2.2.2.1
  mul_zero x := ((checkFieldOps_facts (f2qCheckB_split h).1).2.1 x).2.2.2.2.2.1
  left_distrib x y z := ((checkFieldOps_facts (f2qCheckB_split h).1).2.2.2 x y z).2.2
  zero_ne_one := (checkFieldOps_facts (f2qCheckB_split h).1).1

theorem f2qOpsOfCheck_add {q : ℕ} (ops : FFOps q) (h : f2qCheckB ops = true) :
    (f2qOpsOfCheck ops h).add = ops.add := rfl

theorem f2qOpsOfCheck_mul {q : ℕ} (ops : FFOps q) (h : f2qCheckB ops = true) :
    (f2qOpsOfCheck ops h).mul = ops.mul := rfl

theorem f2qOpsOfCheck_zero {q : ℕ} (ops : FFOps q) (h : f2qCheckB ops = true) :
    (f2qOpsOfCheck ops h).zero = ops.zero := rfl

theorem f2qOpsOfCheck_one {q : ℕ} (ops : FFOps q) (h : f2qCheckB ops = true) :
    (f2qOpsOfCheck ops h).one = ops.one := rfl

/-- The inverse check `checkF2qOps` of `Orth2fKSN` holds for `f2qOpsOfCheck`. -/
theorem checkF2qOps_f2qOpsOfCheck {q : ℕ} (ops : FFOps q) (h : f2qCheckB ops = true) :
    checkF2qOps (f2qOpsOfCheck ops h) = true := by
  have hinv : ∀ x : Fin q, x = ops.zero ∨ ops.mul x (ffInv ops x) = ops.one := fun x =>
    ((checkFieldOps_facts (f2qCheckB_split h).1).2.1 x).2.2.2.2.2.2.2
  show (List.finRange q).all (fun x => decide (x = ops.zero) ||
    decide (ops.mul x (ffInv ops x) = ops.one)) = true
  rw [List.all_eq_true]
  intro x _
  rcases hinv x with hx | hx
  · simp [hx]
  · simp [hx]

/-! ## 2. The Gram matrix and the geometric input -/

/-- Gram matrix of the model's quadratic form on `Fin (2 * (a0 / 2))`: the index cast of `qMat`,
zeroed strictly below the diagonal (`evalQuadMat` sums over `i ≤ j` only). -/
def modelGram {n : ℕ} (M : F3ClB1Model n) (hm : 2 * (M.a0 / 2) = M.a0) :
    Fin (2 * (M.a0 / 2)) → Fin (2 * (M.a0 / 2)) → Fin M.q :=
  fun i j => if i.1 ≤ j.1 then M.qMat (Fin.cast hm i) (Fin.cast hm j) else M.ops.zero

/-- The geometric input of the `K_{SN}` bridge for a model with even `a0`, given the check
`f2qCheckB M.ops = true`. The sign `ε` is `1` exactly when the number of singular points equals
`orthSCard m₀ q 1`; otherwise it is `-1`, and the builder then rejects the input unless the count
matches `orthSCard m₀ q (-1)`. -/
def orthGeomBuild {n : ℕ} (M : F3ClB1Model n) (hm : 2 * (M.a0 / 2) = M.a0)
    (hc : f2qCheckB M.ops = true) : Orth2fGeomInput where
  m₀ := M.a0 / 2
  q := M.q
  ε := if ((enumSVecs (f2qOpsOfCheck M.ops hc) (modelGram M hm)).length : ℤ) =
      orthSCard (M.a0 / 2) M.q 1 then 1 else -1
  ops := f2qOpsOfCheck M.ops hc
  qMat := modelGram M hm
  sReps := enumSVecs (f2qOpsOfCheck M.ops hc) (modelGram M hm)

/-- Computable constructor `Option Orth2fGeomInput` for an orthogonal model: `none` when `a0` is
odd or the `F2qOps` check fails. -/
def orthGeomOfModel? {n : ℕ} (M : F3ClB1Model n) : Option Orth2fGeomInput :=
  if hm : 2 * (M.a0 / 2) = M.a0 then
    if hc : f2qCheckB M.ops = true then some (orthGeomBuild M hm hc) else none
  else none

#assert_computable f2qCheckB f2qOpsOfCheck modelGram orthGeomBuild orthGeomOfModel?

theorem orthGeomBuild_m₀ {n : ℕ} (M : F3ClB1Model n) (hm : 2 * (M.a0 / 2) = M.a0)
    (hc : f2qCheckB M.ops = true) : (orthGeomBuild M hm hc).m₀ = M.a0 / 2 := rfl

theorem orthGeomBuild_q {n : ℕ} (M : F3ClB1Model n) (hm : 2 * (M.a0 / 2) = M.a0)
    (hc : f2qCheckB M.ops = true) : (orthGeomBuild M hm hc).q = M.q := rfl

theorem orthGeomBuild_ε_mem {n : ℕ} (M : F3ClB1Model n) (hm : 2 * (M.a0 / 2) = M.a0)
    (hc : f2qCheckB M.ops = true) :
    (orthGeomBuild M hm hc).ε = 1 ∨ (orthGeomBuild M hm hc).ε = -1 := by
  dsimp only [orthGeomBuild]
  split_ifs <;> simp

/-- Unpacking of a successful `orthGeomOfModel?` call. -/
theorem orthGeomOfModel?_eq {n : ℕ} {M : F3ClB1Model n} {inp : Orth2fGeomInput}
    (h : orthGeomOfModel? M = some inp) :
    ∃ (hm : 2 * (M.a0 / 2) = M.a0) (hc : f2qCheckB M.ops = true),
      orthGeomBuild M hm hc = inp := by
  unfold orthGeomOfModel? at h
  split at h
  · rename_i hm
    split at h
    · rename_i hc
      exact ⟨hm, hc, Option.some.inj h⟩
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-! ## 3. Well-formedness: the `F2qOps` check holds for valid models -/

/-- A nonzero canonical projective representative has a nonzero coordinate. -/
theorem isProjCanon_exists_ne {q n : ℕ} (ops : F2qOps q) {v : Fin n → Fin q}
    (h : isProjCanon ops v = true) : ∃ i, v i ≠ ops.zero := by
  unfold isProjCanon at h
  cases hf : (List.finRange n).find? (fun i => decide (v i ≠ ops.zero)) with
  | none => rw [hf] at h; simp at h
  | some i =>
    refine ⟨i, ?_⟩
    have := List.find?_some hf
    simpa using this

/-- Finite search for a witness: an element satisfying a decidable predicate yields a successful
`find?`. -/
private theorem find_some_of_exists {q : ℕ} (p : Fin q → Bool) {y : Fin q} (hy : p y = true) :
    ∃ z, (List.finRange q).find? p = some z :=
  Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨y, List.mem_finRange y, hy⟩)

/-- The `2 = 0` consequence of characteristic `p = 2`. -/
theorem two_eq_zero_of_charP {K : Type*} [Field K] {p : ℕ} [CharP K p] (hp : p = 2) :
    (2 : K) = 0 := by
  subst hp
  exact_mod_cast CharP.cast_eq_zero K 2

/-- The `F2qOps` check for an `FFOps` table isomorphic to a field of characteristic `2`. -/
theorem f2qCheckB_of_equiv {q : ℕ} {K : Type*} [Field K] (ops : FFOps q) (e : Fin q ≃ K)
    (h0 : e ops.zero = 0) (h1 : e ops.one = 1)
    (hAdd : ∀ x y, e (ops.add x y) = e x + e y)
    (hMul : ∀ x y, e (ops.mul x y) = e x * e y) (h2 : (2 : K) = 0) :
    f2qCheckB ops = true := by
  have hNeg : ∀ x, e (ffNeg ops x) = -e x := by
    intro x
    obtain ⟨z, hz⟩ := find_some_of_exists (fun y => ops.add x y == ops.zero)
      (y := e.symm (-e x)) (by
        simp only [beq_iff_eq]
        apply e.injective
        rw [hAdd, h0, Equiv.apply_symm_apply, add_neg_cancel])
    have hz0 : ops.add x z = ops.zero := by simpa using List.find?_some hz
    have hff : ffNeg ops x = z := by
      unfold ffNeg
      rw [hz]
      rfl
    rw [hff]
    have hsum : e x + e z = 0 := by rw [← hAdd, hz0, h0]
    linear_combination hsum
  have hInv : ∀ x, x ≠ ops.zero → e (ffInv ops x) = (e x)⁻¹ := by
    intro x hx
    have hne : e x ≠ 0 := fun h => hx (e.injective (h.trans h0.symm))
    obtain ⟨z, hz⟩ := find_some_of_exists (fun y => ops.mul x y == ops.one)
      (y := e.symm (e x)⁻¹) (by
        simp only [beq_iff_eq]
        apply e.injective
        rw [hMul, Equiv.apply_symm_apply, h1, mul_inv_cancel₀ hne])
    have hz1 : ops.mul x z = ops.one := by simpa using List.find?_some hz
    have hff : ffInv ops x = z := by
      unfold ffInv
      rw [hz]
      rfl
    rw [hff]
    have hprod : e x * e z = 1 := by rw [← hMul, hz1, h1]
    exact eq_inv_of_mul_eq_one_right hprod
  have hself : ∀ x, ops.add x x = ops.zero := fun x =>
    e.injective (by rw [hAdd, h0, ← two_mul, h2, zero_mul])
  unfold f2qCheckB
  rw [Bool.and_eq_true]
  refine ⟨checkFieldOps_of_equiv (safeOps ops) e e.injective h0 h1 hAdd hNeg hMul hInv, ?_⟩
  exact List.all_eq_true.2 fun x _ => beq_iff_eq.2 (hself x)

/-- A valid `F3ClB1Model` of characteristic `2` passes the `F2qOps` check. -/
theorem f2qCheckB_of_valid {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree}
    (hV : F3ClB1Model.Valid f ℓ M) (hp2 : M.p = 2) : f2qCheckB M.ops = true := by
  obtain ⟨_, _, _, _, _, hFact, ρ, h0, h1, hAdd, hMul, _⟩ := hV
  exact f2qCheckB_of_equiv M.ops ρ h0 h1 hAdd hMul (two_eq_zero_of_charP hp2)

/-- A valid orthogonal model of characteristic `2` with even `a0` yields a geometric input. -/
theorem orthGeomOfModel?_isSome {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree}
    (hV : F3ClB1Model.Valid f ℓ M) (hp2 : M.p = 2) (ha : M.a0 % 2 = 0) :
    (orthGeomOfModel? M).isSome = true := by
  have hm : 2 * (M.a0 / 2) = M.a0 := by omega
  simp only [orthGeomOfModel?, hm, f2qCheckB_of_valid hV hp2, dite_true, Option.isSome_some]

/-! ## 4. Well-formedness of `orthGeomBuild` -/

/-- `invSafe` fixes `1` over `f2qOpsOfCheck`. -/
theorem invSafe_one_f2q {q : ℕ} (ops : FFOps q) (h : f2qCheckB ops = true) :
    invSafe (f2qOpsOfCheck ops h) (f2qOpsOfCheck ops h).one = (f2qOpsOfCheck ops h).one := by
  have hf := checkFieldOps_facts (f2qCheckB_split h).1
  have hne : ops.one ≠ ops.zero := fun e => hf.1 e.symm
  have hinv1 : ops.mul ops.one (ffInv ops ops.one) = ops.one :=
    ((hf.2.1 ops.one).2.2.2.2.2.2.2).resolve_left hne
  have hi : ffInv ops ops.one = ops.one :=
    ((hf.2.1 (ffInv ops ops.one)).2.2.2.1).symm.trans hinv1
  have hmo : ops.mul ops.one ops.one = ops.one := (hf.2.1 ops.one).2.2.2.1
  dsimp only [invSafe, f2qOpsOfCheck]
  simp only [hne, hi, hmo, ↓reduceIte]

/-- `projNormVec` fixes a canonical projective representative. -/
theorem projNormVec_of_canon {q n : ℕ} (ops : F2qOps q) (h1 : invSafe ops ops.one = ops.one)
    (hone : ∀ x, ops.mul ops.one x = x) {v : Fin n → Fin q} (hv : isProjCanon ops v = true) :
    projNormVec ops v = v := by
  unfold isProjCanon at hv
  unfold projNormVec
  cases hf : (List.finRange n).find? (fun i => decide (v i ≠ ops.zero)) with
  | none => rfl
  | some i =>
    rw [hf] at hv
    have hvi : v i = ops.one := by simpa using hv
    dsimp only
    funext j
    simp only [hvi, h1, hone]

/-- Distinct canonical representatives in `sReps` are not projectively equal. -/
theorem orthGeomBuild_pair_nonprop {n : ℕ} (M : F3ClB1Model n) (hm : 2 * (M.a0 / 2) = M.a0)
    (hc : f2qCheckB M.ops = true) (hq0 : 0 < M.q) :
    ∀ i j : Fin (orthGeomBuild M hm hc).sReps.length, i ≠ j →
      projEqB (orthGeomBuild M hm hc).ops ((orthGeomBuild M hm hc).sReps[i])
        ((orthGeomBuild M hm hc).sReps[j]) = false := by
  intro i j hij
  have hnd : (enumSVecs (f2qOpsOfCheck M.ops hc) (modelGram M hm)).Nodup :=
    (allVecs_nodup _ _).filter _
  have hmem : ∀ k : Fin (orthGeomBuild M hm hc).sReps.length,
      isProjCanon (f2qOpsOfCheck M.ops hc) ((orthGeomBuild M hm hc).sReps[k]) = true := by
    intro k
    have hk : (orthGeomBuild M hm hc).sReps[k] ∈ enumSVecs (f2qOpsOfCheck M.ops hc)
        (modelGram M hm) := List.getElem_mem _
    exact ((mem_enumSVecs_iff (f2qOpsOfCheck M.ops hc) hq0).1 hk).1
  have hone : ∀ x, (f2qOpsOfCheck M.ops hc).mul (f2qOpsOfCheck M.ops hc).one x = x :=
    fun x => ((checkFieldOps_facts (f2qCheckB_split hc).1).2.1 x).2.2.2.1
  unfold projEqB
  show decide (projNormVec (f2qOpsOfCheck M.ops hc) ((orthGeomBuild M hm hc).sReps[i]) =
    projNormVec (f2qOpsOfCheck M.ops hc) ((orthGeomBuild M hm hc).sReps[j])) = false
  rw [projNormVec_of_canon _ (invSafe_one_f2q M.ops hc) hone (hmem i),
    projNormVec_of_canon _ (invSafe_one_f2q M.ops hc) hone (hmem j)]
  rw [decide_eq_false_iff_not]
  intro heq
  exact hij ((List.nodup_iff_injective_get.1 hnd) heq)

/-- Components of `ValidOrth2fQuad` for `orthGeomBuild` that depend only on the dimensions, the
operations and `sReps`. The hypotheses `15 ≤ a0` (orthogonal kind) and `a0` even are those of
the even-orthogonal case; `hm` encodes the evenness. -/
theorem orthGeomBuild_wf {n : ℕ} (M : F3ClB1Model n) (hm : 2 * (M.a0 / 2) = M.a0)
    (hc : f2qCheckB M.ops = true) (h15 : 15 ≤ M.a0) (hp2 : M.p = 2)
    (hq : M.q = M.p ^ M.fDeg) (hfd : 1 ≤ M.fDeg) :
    2 ≤ (orthGeomBuild M hm hc).m₀ ∧ 2 ≤ (orthGeomBuild M hm hc).q ∧
    2 ∣ (orthGeomBuild M hm hc).q ∧
    ((orthGeomBuild M hm hc).ε = 1 ∨ (orthGeomBuild M hm hc).ε = -1) ∧
    checkF2qOps (orthGeomBuild M hm hc).ops = true ∧
    (orthGeomBuild M hm hc).sReps.Nodup ∧
    (∀ s ∈ (orthGeomBuild M hm hc).sReps,
      evalQuadF2q (orthGeomBuild M hm hc).ops (orthGeomBuild M hm hc).qMat s =
        (orthGeomBuild M hm hc).ops.zero) ∧
    (∀ s ∈ (orthGeomBuild M hm hc).sReps, ∃ i, s i ≠ (orthGeomBuild M hm hc).ops.zero) := by
  have hq2 : 2 ≤ M.q := by
    rw [hq, hp2]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ M.fDeg := Nat.pow_le_pow_right (by norm_num) hfd
  have hq0 : 0 < M.q := by omega
  refine ⟨?_, hq2, ?_, orthGeomBuild_ε_mem M hm hc, checkF2qOps_f2qOpsOfCheck M.ops hc,
    ?_, ?_, ?_⟩
  · show 2 ≤ M.a0 / 2
    omega
  · show 2 ∣ M.q
    rw [hq, hp2]
    exact dvd_pow_self 2 (by omega)
  · show (enumSVecs (f2qOpsOfCheck M.ops hc) (modelGram M hm)).Nodup
    exact (allVecs_nodup _ _).filter _
  · intro s hs
    have hs' : s ∈ enumSVecs (f2qOpsOfCheck M.ops hc) (modelGram M hm) := hs
    exact ((mem_enumSVecs_iff (f2qOpsOfCheck M.ops hc) hq0).1 hs').2
  · intro s hs
    have hs' : s ∈ enumSVecs (f2qOpsOfCheck M.ops hc) (modelGram M hm) := hs
    exact isProjCanon_exists_ne _ ((mem_enumSVecs_iff (f2qOpsOfCheck M.ops hc) hq0).1 hs').1

end GaloisGroups.E2E.Primitive.PhaseC_HA
