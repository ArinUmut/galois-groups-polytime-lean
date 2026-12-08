import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.GeomEThetaBase

/-!
# Shared Even-Characteristic Orthogonal `K_{SN}` Bridge: `E_θ` Idempotent & `W_θ` Involution
(`OuterShared.Orth2fKSN.GeomETheta`)

This module proves the full cyclotomic Bose–Mesner projector and Dickson involution theorem on
`ValidOrth2fQuad` inputs:
1. `eThetaCMat`, `eThetaCMat_symm`, `eThetaCMat_trace`: symmetry and trace `d₀ * C_θ`
   (`C_θ = q^{m₀ - 1} (q + 1)`) of `buildEThetaInt` specialized at any root `α` of `Φ_{p₀}`.
2. `eThetaCMat_sq_eq`: exact idempotent equation `E_θ^2 = C_θ • E_θ` for all `m₀ ≥ 2`, even
   `q ≥ 2`, `ε ∈ {1, -1}`.
3. `buildWThetaBlock_spec`: exact dimension `d₀`, linear independence, and `span = range E_θ`
   for `buildWThetaBlock`.
4. `transvN1Perm` and `wTheta_involution_det`: every transvection `t_{w₀}` (`w₀ ∈ N₁`) acts on
   `W_θ` as an involution with `det = -1`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups.E2E.Primitive.OuterShared

section N1Equivalence

/-- Vector representation of entry `i` in `enumN1Vecs inp.ops inp.qMat`. -/
def n1VecAt (inp : Orth2fGeomInput) (i : Fin (enumN1Vecs inp.ops inp.qMat).length) :
    Fin (2 * inp.m₀) → F2qCarrier inp.ops :=
  fun k => ⟨(enumN1Vecs inp.ops inp.qMat)[i] k⟩

/-- Equivalence between `Fin (enumN1Vecs inp.ops inp.qMat).length` and `{v : V // Q v = 1}`. -/
noncomputable def n1Equiv {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] :
    Fin (enumN1Vecs inp.ops inp.qMat).length ≃
      {v : Fin (2 * inp.m₀) → F2qCarrier inp.ops //
        (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).Q v = 1} :=
  have hq_pos : 0 < inp.q := by have := hv.hq_ge2; omega
  { toFun := fun i =>
      ⟨n1VecAt inp i, (toChar2QuadSpace_Q_eq_one_iff hv.hops hF _).2
        ((mem_enumN1Vecs_iff inp.ops hq_pos).1 (List.getElem_mem i.2))⟩
    invFun := fun ⟨v, hv1⟩ =>
      let v0 : Fin (2 * inp.m₀) → Fin inp.q := fun k => (v k).val
      have hmem : v0 ∈ enumN1Vecs inp.ops inp.qMat :=
        (mem_enumN1Vecs_iff inp.ops hq_pos).2 ((toChar2QuadSpace_Q_eq_one_iff hv.hops hF v0).1 hv1)
      let idx := (enumN1Vecs inp.ops inp.qMat).idxOf v0
      ⟨idx, List.idxOf_lt_length_of_mem hmem⟩
    left_inv := fun i => Fin.ext (by
      dsimp only
      change (enumN1Vecs inp.ops inp.qMat).idxOf (enumN1Vecs inp.ops inp.qMat)[i.1] = i.1
      exact (enumN1Vecs_nodup inp.ops inp.qMat).idxOf_getElem i.1 i.2)
    right_inv := fun ⟨v, hv1⟩ => Subtype.ext (funext fun k => by
      dsimp only [n1VecAt]
      let v0 : Fin (2 * inp.m₀) → Fin inp.q := fun k => (v k).val
      have hmem : v0 ∈ enumN1Vecs inp.ops inp.qMat :=
        (mem_enumN1Vecs_iff inp.ops hq_pos).2 ((toChar2QuadSpace_Q_eq_one_iff hv.hops hF v0).1 hv1)
      have hget : (enumN1Vecs inp.ops inp.qMat)[(enumN1Vecs inp.ops inp.qMat).idxOf v0]'(
          List.idxOf_lt_length_of_mem hmem) = v0 :=
        List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)
      exact F2qCarrier.ext (congrFun hget k)) }

theorem n1Equiv_apply_val {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (i : Fin (enumN1Vecs inp.ops inp.qMat).length) :
    (n1Equiv hv hF i).1 = n1VecAt inp i := rfl

end N1Equivalence

section EThetaMatrix

/-- Cyclotomic specialization of `buildEThetaInt inp` at `α : ℂ`. -/
noncomputable def eThetaCMat (inp : Orth2fGeomInput) (α : ℂ) :
    Matrix (Fin (enumN1Vecs inp.ops inp.qMat).length)
      (Fin (enumN1Vecs inp.ops inp.qMat).length) ℂ :=
  match buildEThetaInt inp with
  | none => 0
  | some E => Matrix.of fun i j => polyEvalC (((E.getD i.1 []).getD j.1 []).map fun z : ℤ => (z : ℚ)) α

def muC0 {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp) : Fin inp.q :=
  (findIrredC0 inp.ops).get (findIrredC0_isSome inp.ops hv.hops)

def muG {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp) : Fin inp.q × Fin inp.q :=
  (findMuGenerator inp.ops (muC0 hv)).get
    (findMuGenerator_isSome inp.ops hv.hops (muC0 hv) (Option.some_get (findIrredC0_isSome inp.ops hv.hops)).symm)

private def gPow {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp) (m : ℕ) :
    ASExt (⟨muC0 hv⟩ : F2qCarrier inp.ops) :=
  toASExt inp.ops (muC0 hv) (f2q2Pow inp.ops (muC0 hv) (muG hv) m)

/-- Exact entry evaluation helper for `E_θ`. -/
noncomputable def eThetaVal (inp : Orth2fGeomInput) (hv : ValidOrth2fQuad inp) (α : ℂ)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    (k : F2qCarrier inp.ops) : ℂ :=
  let tbl := buildThetaTable inp.ops (muC0 hv) (muG hv) (inp.q + 1)
  have _ := hF
  if k = 0 then -(inp.ε : ℂ)
  else match findThetaIdx? inp.ops tbl k.val with
    | some m => -(inp.ε : ℂ) * (α ^ m + α ^ (inp.q + 1 - m))
    | none => 0

theorem buildEThetaInt_eq_some {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp) :
    buildEThetaInt inp = some (
      let p₀ := smallestOddPrimeDiv (inp.q + 1)
      let n1Vecs := enumN1Vecs inp.ops inp.qMat
      let tbl := buildThetaTable inp.ops (muC0 hv) (muG hv) (inp.q + 1)
      let dθ : ℤ := (inp.q : ℤ) ^ (inp.m₀ - 1) - inp.ε
      let idxs := List.finRange n1Vecs.length
      idxs.map fun i' => idxs.map fun j' =>
        buildEThetaEntry inp.ops p₀ tbl dθ inp.ε inp.qMat
          (n1Vecs.getD i'.1 (fun _ => inp.ops.zero))
          (n1Vecs.getD j'.1 (fun _ => inp.ops.zero))
          (i' == j')) := by
  have hc_eq : findIrredC0 inp.ops = some (muC0 hv) :=
    (Option.some_get (findIrredC0_isSome inp.ops hv.hops)).symm
  have hg_eq : findMuGenerator inp.ops (muC0 hv) = some (muG hv) :=
    (Option.some_get (findMuGenerator_isSome inp.ops hv.hops (muC0 hv) hc_eq)).symm
  unfold buildEThetaInt
  rw [hc_eq]; dsimp only; rw [hg_eq]

theorem buildEThetaInt_entry_eq {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime := smallestOddPrimeDiv_prime
      (by have := three_le_smallestOddPrimeDiv_add_one hv.hq_ge2 hv.hq_even; omega))
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (i j : Fin (enumN1Vecs inp.ops inp.qMat).length) :
    let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops hF
    eThetaCMat inp α i j =
      if i = j then ((inp.q : ℂ) ^ (inp.m₀ - 1) - (inp.ε : ℂ))
      else eThetaVal inp hv α hF (qs.B (n1VecAt inp i) (n1VecAt inp j)) := by
  intro qs
  have hp3 : 3 ≤ smallestOddPrimeDiv (inp.q + 1) :=
    three_le_smallestOddPrimeDiv_add_one hv.hq_ge2 hv.hq_even
  have hr1 : 1 ≤ smallestOddPrimeDiv (inp.q + 1) - 1 := by omega
  simp only [eThetaCMat, buildEThetaInt_eq_some hv, Matrix.of_apply]
  have hget : (((let p₀ := smallestOddPrimeDiv (inp.q + 1)
      let n1Vecs := enumN1Vecs inp.ops inp.qMat
      let tbl := buildThetaTable inp.ops (muC0 hv) (muG hv) (inp.q + 1)
      let dθ : ℤ := (inp.q : ℤ) ^ (inp.m₀ - 1) - inp.ε
      let idxs := List.finRange n1Vecs.length
      idxs.map fun i' => idxs.map fun j' =>
        buildEThetaEntry inp.ops p₀ tbl dθ inp.ε inp.qMat
          (n1Vecs.getD i'.1 (fun _ => inp.ops.zero))
          (n1Vecs.getD j'.1 (fun _ => inp.ops.zero))
          (i' == j')).getD i.1 []).getD j.1 []) =
      buildEThetaEntry inp.ops (smallestOddPrimeDiv (inp.q + 1))
        (buildThetaTable inp.ops (muC0 hv) (muG hv) (inp.q + 1))
        ((inp.q : ℤ) ^ (inp.m₀ - 1) - inp.ε) inp.ε inp.qMat
        (enumN1Vecs inp.ops inp.qMat)[i] (enumN1Vecs inp.ops inp.qMat)[j] (i == j) := by
    simp only [List.getD_eq_getElem, List.length_map, List.length_finRange, i.2, j.2,
      List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]
    rfl
  rw [hget]
  unfold buildEThetaEntry
  dsimp only
  by_cases hij : i = j
  · simp only [hij, beq_self_eq_true, ↓reduceIte]
    rw [polyEvalC_cycScale, polyEvalC_cycOne hr1, mul_one]
    push_cast; rfl
  · have hbeq : (i == j) = false := beq_false_of_ne hij
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hij]
    have hB_eq : qs.B (n1VecAt inp i) (n1VecAt inp j) =
        (⟨evalPolarF2q inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)[i]
          (enumN1Vecs inp.ops inp.qMat)[j]⟩ : F2qCarrier inp.ops) := by
      subst hF; rfl
    have hz : (0 : F2qCarrier inp.ops) = ⟨inp.ops.zero⟩ := f2q_zero_def' hv.hops hF
    rw [hB_eq]
    unfold eThetaVal
    dsimp only
    by_cases hk0 : (⟨evalPolarF2q inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)[i]
        (enumN1Vecs inp.ops inp.qMat)[j]⟩ : F2qCarrier inp.ops) = 0
    · have hk0' : evalPolarF2q inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)[i]
          (enumN1Vecs inp.ops inp.qMat)[j] = inp.ops.zero :=
        congrArg F2qCarrier.val (hk0.trans hz)
      rw [ite_eq_left hk0, hk0', beq_self_eq_true, ite_eq_left rfl]
      rw [polyEvalC_cycScale, polyEvalC_cycOne hr1, mul_one]
      simp
    · have hk0' : evalPolarF2q inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)[i]
          (enumN1Vecs inp.ops inp.qMat)[j] ≠ inp.ops.zero := fun h0 =>
        hk0 (by rw [hz]; exact F2qCarrier.ext h0)
      simp only [hk0, ↓reduceIte, beq_iff_eq, hk0']
      change polyEvalC ((match findThetaIdx? inp.ops
          (buildThetaTable inp.ops (muC0 hv) (muG hv) (inp.q + 1)) _ with
        | some m => cycScale (-inp.ε) (cycAdd (cycPowVec (smallestOddPrimeDiv (inp.q + 1)) m)
            (cycPowVec (smallestOddPrimeDiv (inp.q + 1)) (inp.q + 1 - m)))
        | none => cycZero (smallestOddPrimeDiv (inp.q + 1) - 1)).map fun z : ℤ => (z : ℚ)) α = _
      cases hidx : findThetaIdx? inp.ops (buildThetaTable inp.ops (muC0 hv) (muG hv) (inp.q + 1))
          (evalPolarF2q inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)[i]
            (enumN1Vecs inp.ops inp.qMat)[j]) with
      | none => exact polyEvalC_cycZero _ α
      | some m =>
        dsimp only
        rw [polyEvalC_cycScale, polyEvalC_cycAdd _ _ (by rw [cycPowVec_length, cycPowVec_length]),
          polyEvalC_cycPowVec hp₀ hα m, polyEvalC_cycPowVec hp₀ hα (inp.q + 1 - m)]
        simp

theorem eThetaCMat_symm {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime := smallestOddPrimeDiv_prime
      (by have := three_le_smallestOddPrimeDiv_add_one hv.hq_ge2 hv.hq_even; omega))
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0) :
    (eThetaCMat inp α)ᵀ = eThetaCMat inp α := by
  let _instF : Field (F2qCarrier inp.ops) := F2qOps.toField inp.ops hv.hops
  have _instC : CharP (F2qCarrier inp.ops) 2 := f2qCarrier_charP inp.ops hv.hops rfl
  let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops rfl
  ext i j
  rw [Matrix.transpose_apply, buildEThetaInt_entry_eq hv rfl hp₀ hα j i,
    buildEThetaInt_entry_eq hv rfl hp₀ hα i j]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    rw [ite_eq_right hji, ite_eq_right hij,
      (toChar2QuadSpace inp.ops inp.qMat hv.hops rfl).B_symm]

theorem eThetaCMat_trace {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime := smallestOddPrimeDiv_prime
      (by have := three_le_smallestOddPrimeDiv_add_one hv.hq_ge2 hv.hq_even; omega))
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0) :
    (eThetaCMat inp α).trace =
      ((orthD0 inp.m₀ inp.q inp.ε).toNat : ℂ) * ((inp.q : ℂ) ^ (inp.m₀ - 1) * ((inp.q : ℂ) + 1)) := by
  let _instF : Field (F2qCarrier inp.ops) := F2qOps.toField inp.ops hv.hops
  have _instC : CharP (F2qCarrier inp.ops) 2 := f2qCarrier_charP inp.ops hv.hops rfl
  have hdiag : ∀ i, eThetaCMat inp α i i = (inp.q : ℂ) ^ (inp.m₀ - 1) - (inp.ε : ℂ) := fun i => by
    rw [buildEThetaInt_entry_eq hv rfl hp₀ hα i i]
    simp
  simp only [Matrix.trace, Matrix.diag_apply, hdiag, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hN1 := hv.n1Vecs_length_eq
  have hD0_mul := orthD0_mul_add_one inp.m₀ inp.q inp.ε hv.hε (by have := hv.hm_ge2; omega)
  have hD0_nn : 0 ≤ orthD0 inp.m₀ inp.q inp.ε := by
    have hq1 : 1 ≤ inp.q := by have := hv.hq_ge2; omega
    have hm1 : 1 ≤ (inp.q : ℤ) ^ (inp.m₀ - 1) := one_le_pow₀ (by omega)
    have hm0 : 1 ≤ (inp.q : ℤ) ^ inp.m₀ := one_le_pow₀ (by omega)
    have hprod : 0 ≤ ((inp.q : ℤ) ^ inp.m₀ - inp.ε) * ((inp.q : ℤ) ^ (inp.m₀ - 1) - inp.ε) := by
      rcases hv.hε with h | h <;> rw [h] <;> nlinarith
    nlinarith [show (0 : ℤ) < inp.q + 1 by omega]
  have hcastD : ((orthD0 inp.m₀ inp.q inp.ε).toNat : ℤ) = orthD0 inp.m₀ inp.q inp.ε :=
    Int.toNat_of_nonneg hD0_nn
  have hZ : ((enumN1Vecs inp.ops inp.qMat).length : ℤ) * ((inp.q : ℤ) ^ (inp.m₀ - 1) - inp.ε) =
      ((orthD0 inp.m₀ inp.q inp.ε).toNat : ℤ) * ((inp.q : ℤ) ^ (inp.m₀ - 1) * ((inp.q : ℤ) + 1)) := by
    rw [hN1, orthN1Card, hcastD]
    calc (inp.q : ℤ) ^ (inp.m₀ - 1) * ((inp.q : ℤ) ^ inp.m₀ - inp.ε) * ((inp.q : ℤ) ^ (inp.m₀ - 1) - inp.ε)
        = (inp.q : ℤ) ^ (inp.m₀ - 1) * (((inp.q : ℤ) ^ inp.m₀ - inp.ε) * ((inp.q : ℤ) ^ (inp.m₀ - 1) - inp.ε)) := by ring
      _ = (inp.q : ℤ) ^ (inp.m₀ - 1) * (orthD0 inp.m₀ inp.q inp.ε * ((inp.q : ℤ) + 1)) := by rw [← hD0_mul]
      _ = orthD0 inp.m₀ inp.q inp.ε * ((inp.q : ℤ) ^ (inp.m₀ - 1) * ((inp.q : ℤ) + 1)) := by ring
  exact_mod_cast hZ

end EThetaMatrix

section EThetaMuBridge

private theorem findThetaIdx_spec_mem {q : ℕ} (ops : F2qOps q) (c₀ : Fin q) (g : Fin q × Fin q)
    (k : Fin q) (m : ℕ)
    (hfind : findThetaIdx? ops (buildThetaTable ops c₀ g (q + 1)) k = some m) :
    1 ≤ m ∧ m < q + 1 ∧ (f2q2Pow ops c₀ g m).2 = k := by
  unfold findThetaIdx? at hfind
  rw [buildThetaTable_length, show q + 1 - 1 = q by omega, List.findSome?_eq_some_iff] at hfind
  obtain ⟨l₁, idx, l₂, hrange, hmatch, _⟩ := hfind
  have hmem : idx ∈ List.range q := by rw [hrange]; simp
  have hlt : idx < q := List.mem_range.1 hmem
  dsimp only at hmatch
  split_ifs at hmatch with hb
  · rw [Option.some.injEq] at hmatch
    subst hmatch
    have hm_lt : idx + 1 < q + 1 := by omega
    have hget : (buildThetaTable ops c₀ g (q + 1)).getD (idx + 1) (ops.zero, ops.zero) =
        f2q2Pow ops c₀ g (idx + 1) := by
      rw [List.getD_eq_getElem _ _ (by rw [buildThetaTable_length]; exact hm_lt),
        ← List.getD_eq_getElem _ (f2q2One ops) (by rw [buildThetaTable_length]; exact hm_lt)]
      exact buildThetaTable_getD ops hm_lt
    rw [hget] at hb
    exact ⟨by omega, hm_lt, beq_iff_eq.1 hb⟩

private theorem findThetaIdx_none_mem {q : ℕ} (ops : F2qOps q) (c₀ : Fin q) (g : Fin q × Fin q)
    (k : Fin q)
    (hnone : findThetaIdx? ops (buildThetaTable ops c₀ g (q + 1)) k = none) :
    ∀ m : ℕ, 1 ≤ m → m < q + 1 → (f2q2Pow ops c₀ g m).2 ≠ k := by
  intro m hm1 hmq heq
  unfold findThetaIdx? at hnone
  rw [buildThetaTable_length, show q + 1 - 1 = q by omega, List.findSome?_eq_none_iff] at hnone
  have hres := hnone (m - 1) (List.mem_range.2 (by omega))
  dsimp only at hres
  have hget : (buildThetaTable ops c₀ g (q + 1)).getD m (ops.zero, ops.zero) = f2q2Pow ops c₀ g m := by
    rw [List.getD_eq_getElem _ _ (by rw [buildThetaTable_length]; exact hmq),
      ← List.getD_eq_getElem _ (f2q2One ops) (by rw [buildThetaTable_length]; exact hmq)]
    exact buildThetaTable_getD ops hmq
  rw [show m - 1 + 1 = m by omega, hget, heq, beq_self_eq_true] at hres
  simp at hres

private theorem mu_c0_irred {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops) :
    ∀ u : F2qCarrier inp.ops, u ^ 2 + u + ⟨muC0 hv⟩ ≠ 0 :=
  findIrredC0_carrier_spec inp.ops hv.hops hF
    (Option.some_get (findIrredC0_isSome inp.ops hv.hops)).symm

private theorem gPow_props {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] :
    let hc₀ := mu_c0_irred hv hF
    let _instAS : Field (ASExt (⟨muC0 hv⟩ : F2qCarrier inp.ops)) := asExtField hc₀
    (∀ m : ℕ, gPow hv m = (gPow hv 1) ^ m) ∧
    (gPow hv 0 = 1) ∧
    (gPow hv (inp.q + 1) = 1) ∧
    (∀ m, 0 < m → m < inp.q + 1 → gPow hv m ≠ 1) ∧
    (∀ m : ℕ, normAS (⟨muC0 hv⟩ : F2qCarrier inp.ops) ((gPow hv m).fst, (gPow hv m).snd) = 1) ∧
    (∀ a b : Fin (inp.q + 1), gPow hv a.1 = gPow hv b.1 → a = b) ∧
    (∀ m : Fin (inp.q + 1), (gPow hv m.1)⁻¹ = gPow hv (if m.1 = 0 then 0 else inp.q + 1 - m.1)) := by
  intro hc₀ _instAS
  have hmul : ∀ a b : ASExt (⟨muC0 hv⟩ : F2qCarrier inp.ops), a * b = asMul a b := fun _ _ => rfl
  have hone : (1 : ASExt (⟨muC0 hv⟩ : F2qCarrier inp.ops)) = ⟨1, 0⟩ := rfl
  have hg_spec := findMuGenerator_spec inp.ops
    (Option.some_get (findMuGenerator_isSome inp.ops hv.hops (muC0 hv)
      (Option.some_get (findIrredC0_isSome inp.ops hv.hops)).symm)).symm
  have hpow0 : ∀ m : ℕ, gPow hv m = (toASExt inp.ops (muC0 hv) (muG hv)) ^ m := fun m =>
    toASExt_pow hv.hops hF (muC0 hv) hc₀ hmul hone (muG hv) m
  have h1_eq : gPow hv 1 = toASExt inp.ops (muC0 hv) (muG hv) := by rw [hpow0 1, pow_one]
  have hpow : ∀ m : ℕ, gPow hv m = (gPow hv 1) ^ m := fun m => by rw [h1_eq]; exact hpow0 m
  have hg0 : gPow hv 0 = 1 := by rw [hpow 0, pow_zero]
  have hq1 : gPow hv (inp.q + 1) = 1 := by
    unfold gPow muG
    rw [hg_spec.1, toASExt_one hv.hops hF (muC0 hv), ← hone]
  have hmin : ∀ m, 0 < m → m < inp.q + 1 → gPow hv m ≠ 1 := fun m hm0 hmq h1 => by
    apply hg_spec.2 m hm0 hmq
    have h1' : toASExt inp.ops (muC0 hv) (f2q2Pow inp.ops (muC0 hv) (muG hv) m) =
        toASExt inp.ops (muC0 hv) (f2q2One inp.ops) := by
      rw [← gPow, h1, toASExt_one hv.hops hF (muC0 hv), ← hone]
    exact Prod.ext (congrArg (fun z : ASExt _ => z.fst.val) h1')
      (congrArg (fun z : ASExt _ => z.snd.val) h1')
  have hg_ne0 : gPow hv 1 ≠ 0 := fun h0 => by
    have : gPow hv (inp.q + 1) = 0 := by rw [hpow (inp.q + 1), h0, zero_pow (by omega)]
    rw [hq1] at this; exact one_ne_zero this
  let gU : (ASExt (⟨muC0 hv⟩ : F2qCarrier inp.ops))ˣ := Units.mk0 (gPow hv 1) hg_ne0
  have hgU_pow : ∀ m, (gU ^ m).1 = gPow hv m := fun m => by rw [hpow m, Units.val_pow_eq_pow_val]; rfl
  have hord : orderOf gU = inp.q + 1 := by
    rw [orderOf_eq_iff (by omega)]
    refine ⟨Units.ext (by rw [hgU_pow, hq1]; rfl), fun m hm_lt hm0 h => ?_⟩
    exact hmin m hm0 hm_lt (by rw [← hgU_pow, h, Units.val_one])
  have hg_nm : normAS (⟨muC0 hv⟩ : F2qCarrier inp.ops) ((gPow hv 1).fst, (gPow hv 1).snd) = 1 :=
    norm_eq_one_of_pow_add_one hv.hops hv.hq_even hv.hq_ge2 hF hc₀ rfl gU
      (Units.ext (by rw [hgU_pow, hq1]; rfl))
  have hm_nm : ∀ m : ℕ, normAS (⟨muC0 hv⟩ : F2qCarrier inp.ops) ((gPow hv m).fst, (gPow hv m).snd) = 1 := by
    intro m; induction m with
    | zero => rw [hg0, hone]; simp [normAS]
    | succ m ih =>
      rw [hpow (m + 1), pow_succ, ← hpow m]
      change normAS _ (let z := asMul (gPow hv m) (gPow hv 1); (z.fst, z.snd)) = 1
      rw [normAS_asMul, ih, hg_nm, mul_one]
  have hinj : ∀ a b : Fin (inp.q + 1), gPow hv a.1 = gPow hv b.1 → a = b := fun a b hab => by
    have hU : gU ^ a.1 = gU ^ b.1 := Units.ext (by rw [hgU_pow, hgU_pow]; exact hab)
    have hle_case : ∀ x y : Fin (inp.q + 1), x.1 ≤ y.1 → gU ^ x.1 = gU ^ y.1 → x = y := by
      intro x y hxy hpow_xy
      have hdiff : gU ^ (y.1 - x.1) = 1 := by
        apply mul_left_cancel (a := gU ^ x.1)
        rw [← pow_add, show x.1 + (y.1 - x.1) = y.1 by omega, mul_one, hpow_xy]
      have hdvd : orderOf gU ∣ y.1 - x.1 := orderOf_dvd_iff_pow_eq_one.2 hdiff
      rw [hord] at hdvd
      rcases Nat.eq_zero_or_pos (y.1 - x.1) with h0 | hpos
      · exact Fin.ext (by omega)
      · exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
    rcases le_total a.1 b.1 with h1 | h1
    · exact hle_case a b h1 hU
    · exact (hle_case b a h1 hU.symm).symm
  have hinv : ∀ m : Fin (inp.q + 1), (gPow hv m.1)⁻¹ = gPow hv (if m.1 = 0 then 0 else inp.q + 1 - m.1) := by
    intro m
    by_cases hm0 : m.1 = 0
    · simp [hm0, hg0]
    · simp only [hm0, ↓reduceIte]
      apply inv_eq_of_mul_eq_one_right
      rw [hpow m.1, hpow (inp.q + 1 - m.1), ← pow_add, ← hpow (m.1 + (inp.q + 1 - m.1)),
        show m.1 + (inp.q + 1 - m.1) = inp.q + 1 by omega, hq1]
  exact ⟨hpow, hg0, hq1, hmin, hm_nm, hinj, hinv⟩

private theorem eVal_at_gPow {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (m : Fin (inp.q + 1)) :
    eThetaVal inp hv α hF (gPow hv m.1).snd =
      if m.1 = 0 then -(inp.ε : ℂ) else -(inp.ε : ℂ) * (α ^ m.1 + α ^ (inp.q + 1 - m.1)) := by
  let hc₀ := mu_c0_irred hv hF
  let _instAS : Field (ASExt (⟨muC0 hv⟩ : F2qCarrier inp.ops)) := asExtField hc₀
  have hone : (1 : ASExt (⟨muC0 hv⟩ : F2qCarrier inp.ops)) = ⟨1, 0⟩ := rfl
  obtain ⟨hpow, hg0, hq1, hmin, hm_nm, hinj, hinv⟩ := gPow_props hv hF
  have hp3 := three_le_smallestOddPrimeDiv_add_one hv.hq_ge2 hv.hq_even
  have hdvd := smallestOddPrimeDiv_dvd (by omega : 2 < smallestOddPrimeDiv (inp.q + 1))
  obtain ⟨hqpow, _, _, _, _⟩ := prim_root_sum_mod_eq_zero hp₀ hp3 hdvd hα
  unfold eThetaVal
  dsimp only
  by_cases hm0 : m.1 = 0
  · simp only [hm0, ↓reduceIte, hg0, hone]
  · simp only [hm0, ↓reduceIte]
    have hm_pos : 0 < m.1 := Nat.pos_of_ne_zero hm0
    have hsnd_ne : (gPow hv m.1).snd ≠ 0 := by
      intro hs0
      have h1_nm : normAS (⟨muC0 hv⟩ : F2qCarrier inp.ops)
          ((1 : ASExt (⟨muC0 hv⟩ : F2qCarrier inp.ops)).fst,
           (1 : ASExt (⟨muC0 hv⟩ : F2qCarrier inp.ops)).snd) = 1 := by
        rw [hone]; simp [normAS]
      have hs_eq : (gPow hv m.1).snd = (1 : ASExt (⟨muC0 hv⟩ : F2qCarrier inp.ops)).snd := by
        rw [hs0, hone]
      rcases (asExt_snd_eq_iff hc₀ rfl _ _ (hm_nm m.1) h1_nm).1 hs_eq with h1 | h1
      · exact hmin m.1 hm_pos m.2 h1
      · rw [inv_one] at h1; exact hmin m.1 hm_pos m.2 h1
    rw [ite_eq_right_iff.2 fun h => absurd h hsnd_ne]
    cases hidx : findThetaIdx? inp.ops (buildThetaTable inp.ops (muC0 hv) (muG hv) (inp.q + 1))
        (gPow hv m.1).snd.val with
    | none =>
      exfalso
      apply findThetaIdx_none_mem inp.ops (muC0 hv) (muG hv) _ hidx m.1 hm_pos m.2
      rfl
    | some k1 =>
      dsimp only
      obtain ⟨hk1_1, hk1_lt, hk1_snd⟩ := findThetaIdx_spec_mem inp.ops (muC0 hv) (muG hv) _ k1 hidx
      have hk1_snd' : (gPow hv k1).snd = (gPow hv m.1).snd := F2qCarrier.ext hk1_snd
      rcases (asExt_snd_eq_iff hc₀ rfl _ _ (hm_nm k1) (hm_nm m.1)).1 hk1_snd' with h1 | h1
      · have hkeq : k1 = m.1 := congrArg Fin.val (hinj ⟨k1, hk1_lt⟩ m h1)
        rw [hkeq]
      · rw [hinv m, ite_eq_right hm0] at h1
        have hkeq : k1 = inp.q + 1 - m.1 := congrArg Fin.val (hinj ⟨k1, hk1_lt⟩ ⟨inp.q + 1 - m.1, by omega⟩ h1)
        rw [hkeq, show inp.q + 1 - (inp.q + 1 - m.1) = m.1 by omega, add_comm]

theorem eVal_mu_sum {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    {α : ℂ} (_hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (_hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (G : F2qCarrier inp.ops → ℂ) :
    (∑ k : F2qCarrier inp.ops, eThetaVal inp hv α hF k * G k) =
      ∑ m : Fin (inp.q + 1), (-(inp.ε : ℂ) * α ^ m.1) * G (gPow hv m.1).snd := by
  let hc₀ := mu_c0_irred hv hF
  let _instAS : Field (ASExt (⟨muC0 hv⟩ : F2qCarrier inp.ops)) := asExtField hc₀
  have hone : (1 : ASExt (⟨muC0 hv⟩ : F2qCarrier inp.ops)) = ⟨1, 0⟩ := rfl
  obtain ⟨_, hg0, _, _, hm_nm, hinj, hinv⟩ := gPow_props hv hF
  have hfib := Finset.sum_fiberwise (Finset.univ : Finset (Fin (inp.q + 1)))
    (fun m : Fin (inp.q + 1) => (gPow hv m.1).snd)
    (fun m => (-(inp.ε : ℂ) * α ^ m.1) * G (gPow hv m.1).snd)
  rw [← hfib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcongr : (∑ m ∈ Finset.univ.filter (fun m : Fin (inp.q + 1) => (gPow hv m.1).snd = k),
      (-(inp.ε : ℂ) * α ^ m.1) * G (gPow hv m.1).snd) =
      (∑ m ∈ Finset.univ.filter (fun m : Fin (inp.q + 1) => (gPow hv m.1).snd = k),
        -(inp.ε : ℂ) * α ^ m.1) * G k := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun m hm => by rw [(Finset.mem_filter.1 hm).2]
  rw [hcongr]
  congr 1
  unfold eThetaVal
  dsimp only
  by_cases hk0 : k = 0
  · subst hk0
    rw [ite_eq_left_iff.2 fun h => absurd rfl h]
    have hfilt : (Finset.univ.filter fun m : Fin (inp.q + 1) => (gPow hv m.1).snd = 0) = {0} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hs0
        have heq1 : (gPow hv m.1).snd = (1 : ASExt (⟨muC0 hv⟩ : F2qCarrier inp.ops)).snd := by rw [hs0, hone]
        have hnm1 : normAS (⟨muC0 hv⟩ : F2qCarrier inp.ops)
            ((1 : ASExt (⟨muC0 hv⟩ : F2qCarrier inp.ops)).fst,
             (1 : ASExt (⟨muC0 hv⟩ : F2qCarrier inp.ops)).snd) = 1 := by
          rw [hone]; simp [normAS]
        rcases (asExt_snd_eq_iff hc₀ rfl _ _ (hm_nm m.1) hnm1).1 heq1 with h1 | h1
        · exact hinj m 0 (by simpa [hg0] using h1)
        · rw [inv_one] at h1; exact hinj m 0 (by simpa [hg0] using h1)
      · rintro rfl; simp [hg0, hone]
    rw [hfilt, Finset.sum_singleton, Fin.val_zero, pow_zero, mul_one]
  · rw [ite_eq_right_iff.2 fun h => absurd h hk0]
    cases hidx : findThetaIdx? inp.ops (buildThetaTable inp.ops (muC0 hv) (muG hv) (inp.q + 1)) k.val with
    | some m0 =>
      dsimp only
      obtain ⟨hm0_1, hm0_lt, hm0_snd⟩ := findThetaIdx_spec_mem inp.ops (muC0 hv) (muG hv) k.val m0 hidx
      have hm0_snd' : (gPow hv m0).snd = k := F2qCarrier.ext hm0_snd
      let f1 : Fin (inp.q + 1) := ⟨m0, hm0_lt⟩
      let f2 : Fin (inp.q + 1) := ⟨inp.q + 1 - m0, by omega⟩
      have hf12 : f1 ≠ f2 := fun heq => by
        have h1 : m0 = inp.q + 1 - m0 := congrArg Fin.val heq
        have heven : 2 ∣ inp.q := hv.hq_even
        omega
      have hfilt : (Finset.univ.filter fun m : Fin (inp.q + 1) => (gPow hv m.1).snd = k) = {f1, f2} := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hs
          have heq_snd : (gPow hv m.1).snd = (gPow hv m0).snd := hs.trans hm0_snd'.symm
          rcases (asExt_snd_eq_iff hc₀ rfl _ _ (hm_nm m.1) (hm_nm m0)).1 heq_snd with h1 | h1
          · exact Or.inl (hinj m f1 h1)
          · rw [hinv f1, ite_eq_right (by dsimp [f1]; omega)] at h1
            exact Or.inr (hinj m f2 h1)
        · rintro (rfl | rfl)
          · exact hm0_snd'
          · have hinvf1 : (gPow hv f1.1)⁻¹ = gPow hv f2.1 := by
              rw [hinv f1, ite_eq_right (by dsimp [f1]; omega)]
            rw [← hm0_snd', show m0 = f1.1 from rfl, ← hinvf1,
              asExt_inv_of_norm_one hc₀ rfl _ (hm_nm f1.1)]
      rw [hfilt, Finset.sum_pair hf12]
      dsimp only [f1, f2]
      ring
    | none =>
      dsimp only
      have hempty : (Finset.univ.filter fun m : Fin (inp.q + 1) => (gPow hv m.1).snd = k) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro m _ heq_snd
        rcases Nat.eq_zero_or_pos m.1 with hm0 | hmpos
        · have h1 : (gPow hv m.1).snd = 0 := by rw [hm0, hg0, hone]
          exact hk0 (heq_snd.symm.trans h1)
        · exact findThetaIdx_none_mem inp.ops (muC0 hv) (muG hv) k.val hidx m.1 hmpos m.2
            (congrArg F2qCarrier.val heq_snd)
      rw [hempty, Finset.sum_empty]

theorem eVal_sum_eq_zero {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0) :
    ∑ k : F2qCarrier inp.ops, eThetaVal inp hv α hF k = 0 := by
  have h1 := eVal_mu_sum hv hF hp₀ hα (fun _ => (1 : ℂ))
  simp only [mul_one] at h1
  rw [h1, ← Finset.mul_sum]
  have hp3 := three_le_smallestOddPrimeDiv_add_one hv.hq_ge2 hv.hq_even
  have hdvd := smallestOddPrimeDiv_dvd (by omega : 2 < smallestOddPrimeDiv (inp.q + 1))
  rw [(prim_root_sum_mod_eq_zero hp₀ hp3 hdvd hα).2.2.2.1, mul_zero]

theorem eVal_sq_sum {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0) :
    ∑ k : F2qCarrier inp.ops, (eThetaVal inp hv α hF k) ^ 2 = (inp.q : ℂ) := by
  simp_rw [sq]
  rw [eVal_mu_sum hv hF hp₀ hα (eThetaVal inp hv α hF)]
  have hp3 := three_le_smallestOddPrimeDiv_add_one hv.hq_ge2 hv.hq_even
  have hdvd := smallestOddPrimeDiv_dvd (by omega : 2 < smallestOddPrimeDiv (inp.q + 1))
  obtain ⟨hqpow, _, _, _, hsum2⟩ := prim_root_sum_mod_eq_zero hp₀ hp3 hdvd hα
  have hε2 : (inp.ε : ℂ) * (inp.ε : ℂ) = 1 := by rcases hv.hε with h | h <;> simp [h]
  have hterm : ∀ m : Fin (inp.q + 1),
      (-(inp.ε : ℂ) * α ^ m.1) * eThetaVal inp hv α hF (gPow hv m.1).snd =
        (α ^ 2) ^ m.1 + (if m = 0 then (0 : ℂ) else 1) := fun m => by
    rw [eVal_at_gPow hv hF hp₀ hα m]
    by_cases hm0 : m = 0
    · subst hm0; simp; linear_combination hε2
    · have hm0' : m.1 ≠ 0 := fun h => hm0 (Fin.ext h)
      simp only [hm0, hm0', ↓reduceIte]
      have hpow_m : α ^ m.1 * α ^ (inp.q + 1 - m.1) = 1 := by
        rw [← pow_add, show m.1 + (inp.q + 1 - m.1) = inp.q + 1 by omega, hqpow]
      calc (-(inp.ε : ℂ) * α ^ m.1) * (-(inp.ε : ℂ) * (α ^ m.1 + α ^ (inp.q + 1 - m.1)))
          = ((inp.ε : ℂ) * (inp.ε : ℂ)) * ((α ^ m.1) ^ 2 + α ^ m.1 * α ^ (inp.q + 1 - m.1)) := by ring
        _ = 1 * ((α ^ 2) ^ m.1 + 1) := by rw [hε2, hpow_m, ← pow_mul, mul_comm m.1 2, pow_mul]
        _ = (α ^ 2) ^ m.1 + 1 := one_mul _
  simp_rw [hterm, Finset.sum_add_distrib, hsum2, zero_add]
  have hif : (∑ m : Fin (inp.q + 1), if m = 0 then (0 : ℂ) else 1) =
      ((Finset.univ.erase (0 : Fin (inp.q + 1))).card : ℂ) := by
    have hif_swap : ∀ m : Fin (inp.q + 1),
        (if m = 0 then (0 : ℂ) else 1) = (if m ≠ 0 then (1 : ℂ) else 0) := fun m => by
      by_cases h : m = 0 <;> simp [h]
    simp_rw [hif_swap, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext m; simp
  rw [hif, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  simp

theorem eVal_ne_zero_imp_tr {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (α : ℂ) {k : F2qCarrier inp.ops} (hk0 : k ≠ 0)
    (hne : eThetaVal inp hv α hF k ≠ 0) :
    charTwoSign (asTrace (F2qCarrier inp.ops)) k⁻¹ = -1 := by
  let hc₀ := mu_c0_irred hv hF
  let _instAS : Field (ASExt (⟨muC0 hv⟩ : F2qCarrier inp.ops)) := asExtField hc₀
  obtain ⟨_, _, _, _, hm_nm, _, _⟩ := gPow_props hv hF
  unfold eThetaVal at hne
  dsimp only at hne
  rw [ite_eq_right_iff.2 fun h => absurd h hk0] at hne
  cases hidx : findThetaIdx? inp.ops (buildThetaTable inp.ops (muC0 hv) (muG hv) (inp.q + 1)) k.val with
  | none =>
    rw [hidx] at hne
    exact absurd rfl hne
  | some m =>
    obtain ⟨hm1, hmlt, hmsnd⟩ := findThetaIdx_spec_mem inp.ops (muC0 hv) (muG hv) k.val m hidx
    have hx_ne : gPow hv m ≠ 1 := (gPow_props hv hF).2.2.2.1 m hm1 hmlt
    have htr : k ≠ 0 ∧ asTrace (F2qCarrier inp.ops) k⁻¹ ≠ 0 :=
      (asTrace_inv_eq_one_iff_mem_mu hc₀ rfl k).2 ⟨gPow hv m, hm_nm m, hx_ne, F2qCarrier.ext hmsnd⟩
    simp [charTwoSign, htr.2]

theorem eVal_conv_sum {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    {c : F2qCarrier inp.ops} (hc : c ≠ 0) :
    (∑ k₁ : F2qCarrier inp.ops, ∑ k₂ : F2qCarrier inp.ops,
        if k₁ ^ 2 + c * k₁ * k₂ + k₂ ^ 2 = c ^ 2 then
          eThetaVal inp hv α hF k₁ * eThetaVal inp hv α hF k₂
        else 0) =
      (inp.ε : ℂ) * (charTwoSign (asTrace (F2qCarrier inp.ops)) c⁻¹ : ℂ) *
        ((inp.q : ℂ) - 1) * eThetaVal inp hv α hF c := by
  let hc₀ := mu_c0_irred hv hF
  let _instAS : Field (ASExt (⟨muC0 hv⟩ : F2qCarrier inp.ops)) := asExtField hc₀
  have hone : (1 : ASExt (⟨muC0 hv⟩ : F2qCarrier inp.ops)) = ⟨1, 0⟩ := rfl
  obtain ⟨hpow, hg0, hq1, hmin, hm_nm, hinj, hinv⟩ := gPow_props hv hF
  have hp3 := three_le_smallestOddPrimeDiv_add_one hv.hq_ge2 hv.hq_even
  have hdvd := smallestOddPrimeDiv_dvd (by omega : 2 < smallestOddPrimeDiv (inp.q + 1))
  obtain ⟨hqpow, _, _, hsum1, hsum2⟩ := prim_root_sum_mod_eq_zero hp₀ hp3 hdvd hα
  have hε2 : (inp.ε : ℂ) * (inp.ε : ℂ) = 1 := by rcases hv.hε with h | h <;> simp [h]
  have h1 := Finset.sum_congr rfl fun k₁ (_ : k₁ ∈ Finset.univ) =>
    eVal_mu_sum hv hF hp₀ hα (fun k₂ =>
      if k₁ ^ 2 + c * k₁ * k₂ + k₂ ^ 2 = c ^ 2 then eThetaVal inp hv α hF k₁ else 0)
  have hlhs : (∑ k₁ : F2qCarrier inp.ops, ∑ k₂ : F2qCarrier inp.ops,
        if k₁ ^ 2 + c * k₁ * k₂ + k₂ ^ 2 = c ^ 2 then
          eThetaVal inp hv α hF k₁ * eThetaVal inp hv α hF k₂
        else 0) =
      ∑ m₁ : Fin (inp.q + 1), ∑ m₂ : Fin (inp.q + 1),
        if (gPow hv m₁.1).snd ^ 2 + c * (gPow hv m₁.1).snd * (gPow hv m₂.1).snd +
            (gPow hv m₂.1).snd ^ 2 = c ^ 2 then
          ((inp.ε : ℂ) * (inp.ε : ℂ)) * (α ^ m₁.1 * α ^ m₂.1)
        else 0 := by
    have hstep1 : ∀ k₁, (∑ k₂ : F2qCarrier inp.ops,
        if k₁ ^ 2 + c * k₁ * k₂ + k₂ ^ 2 = c ^ 2 then
          eThetaVal inp hv α hF k₁ * eThetaVal inp hv α hF k₂ else 0) =
        ∑ m₂ : Fin (inp.q + 1), (-(inp.ε : ℂ) * α ^ m₂.1) *
          (if k₁ ^ 2 + c * k₁ * (gPow hv m₂.1).snd + (gPow hv m₂.1).snd ^ 2 = c ^ 2 then
            eThetaVal inp hv α hF k₁ else 0) := fun k₁ => by
      have hs := eVal_mu_sum hv hF hp₀ hα (fun k₂ =>
        if k₁ ^ 2 + c * k₁ * k₂ + k₂ ^ 2 = c ^ 2 then eThetaVal inp hv α hF k₁ else 0)
      rw [← hs]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      split_ifs <;> ring
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    have hstep2 : ∀ m₂ : Fin (inp.q + 1), (∑ k₁ : F2qCarrier inp.ops,
        (-(inp.ε : ℂ) * α ^ m₂.1) *
          (if k₁ ^ 2 + c * k₁ * (gPow hv m₂.1).snd + (gPow hv m₂.1).snd ^ 2 = c ^ 2 then
            eThetaVal inp hv α hF k₁ else 0)) =
        ∑ m₁ : Fin (inp.q + 1),
          if (gPow hv m₁.1).snd ^ 2 + c * (gPow hv m₁.1).snd * (gPow hv m₂.1).snd +
              (gPow hv m₂.1).snd ^ 2 = c ^ 2 then
            ((inp.ε : ℂ) * (inp.ε : ℂ)) * (α ^ m₁.1 * α ^ m₂.1)
          else 0 := fun m₂ => by
      have hs := eVal_mu_sum hv hF hp₀ hα (fun k₁ =>
        if k₁ ^ 2 + c * k₁ * (gPow hv m₂.1).snd + (gPow hv m₂.1).snd ^ 2 = c ^ 2 then
          -(inp.ε : ℂ) * α ^ m₂.1 else 0)
      calc (∑ k₁, (-(inp.ε : ℂ) * α ^ m₂.1) * _) =
            ∑ k₁, eThetaVal inp hv α hF k₁ *
              (if k₁ ^ 2 + c * k₁ * (gPow hv m₂.1).snd + (gPow hv m₂.1).snd ^ 2 = c ^ 2 then
                -(inp.ε : ℂ) * α ^ m₂.1 else 0) :=
              Finset.sum_congr rfl fun k₁ _ => by split_ifs <;> ring
        _ = ∑ m₁ : Fin (inp.q + 1), (-(inp.ε : ℂ) * α ^ m₁.1) * _ := hs
        _ = _ := Finset.sum_congr rfl fun m₁ _ => by split_ifs <;> ring
    simp_rw [hstep2]
    exact Finset.sum_comm
  rw [hlhs]
  have hiff : ∀ m₁ m₂ : Fin (inp.q + 1),
      ((gPow hv m₁.1).snd ^ 2 + c * (gPow hv m₁.1).snd * (gPow hv m₂.1).snd +
          (gPow hv m₂.1).snd ^ 2 = c ^ 2) ↔
        ((gPow hv m₁.1 * gPow hv m₂.1).snd = c ∨ (gPow hv m₁.1 * (gPow hv m₂.1)⁻¹).snd = c) := by
    intro m₁ m₂
    have hid := mu_trace_identity hc₀ rfl (gPow hv m₁.1) (gPow hv m₂.1) (hm_nm m₁.1) (hm_nm m₂.1) c
    have hadd_eq0 : ∀ u v : F2qCarrier inp.ops, u + v = 0 ↔ u = v := fun u v =>
      ⟨fun h => by
        calc u = u + (v + v) := by rw [CharTwo.add_self_eq_zero, add_zero]
          _ = (u + v) + v := by ring
          _ = 0 + v := by rw [h]
          _ = v := zero_add v,
       fun h => by rw [h, CharTwo.add_self_eq_zero]⟩
    have h0 : ((gPow hv m₁.1).snd ^ 2 + c * (gPow hv m₁.1).snd * (gPow hv m₂.1).snd +
        (gPow hv m₂.1).snd ^ 2 = c ^ 2) ↔
        ((gPow hv m₁.1).snd ^ 2 + c * (gPow hv m₁.1).snd * (gPow hv m₂.1).snd +
          (gPow hv m₂.1).snd ^ 2 + c ^ 2 = 0) :=
      (hadd_eq0 _ _).symm
    rw [h0, hid, mul_eq_zero, hadd_eq0, hadd_eq0]
  simp_rw [hiff, hε2, one_mul]
  by_cases hctr : asTrace (F2qCarrier inp.ops) c⁻¹ = 0
  · have hno_x : ∀ x : ASExt (⟨muC0 hv⟩ : F2qCarrier inp.ops),
        normAS (⟨muC0 hv⟩ : F2qCarrier inp.ops) (x.fst, x.snd) = 1 → x.snd ≠ c := by
      intro x hx_nm hxs
      have hx1 : x ≠ 1 := fun h1 => hc (by rw [← hxs, h1, hone])
      exact ((asTrace_inv_eq_one_iff_mem_mu hc₀ rfl c).2 ⟨x, hx_nm, hx1, hxs⟩).2 hctr
    have hleft0 : ∀ m₁ m₂ : Fin (inp.q + 1),
        ¬ ((gPow hv m₁.1 * gPow hv m₂.1).snd = c ∨
           (gPow hv m₁.1 * (gPow hv m₂.1)⁻¹).snd = c) := fun m₁ m₂ h => by
      have hnm_mul : ∀ a b : ASExt (⟨muC0 hv⟩ : F2qCarrier inp.ops),
          normAS _ (a.fst, a.snd) = 1 → normAS _ (b.fst, b.snd) = 1 →
            normAS _ ((a * b).fst, (a * b).snd) = 1 := fun a b ha hb => by
        change normAS _ (let z := asMul a b; (z.fst, z.snd)) = 1
        rw [normAS_asMul, ha, hb, mul_one]
      have hnm_inv : ∀ a : ASExt (⟨muC0 hv⟩ : F2qCarrier inp.ops),
          normAS _ (a.fst, a.snd) = 1 → normAS _ (a⁻¹.fst, a⁻¹.snd) = 1 := fun a ha => by
        have ha' : a.fst ^ 2 + a.fst * a.snd + ⟨muC0 hv⟩ * a.snd ^ 2 = 1 := ha
        rw [asExt_inv_of_norm_one hc₀ rfl a ha]
        simp only [normAS]
        have h2 : (2 : F2qCarrier inp.ops) = 0 := by rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
        calc (a.fst + a.snd) ^ 2 + (a.fst + a.snd) * a.snd + ⟨muC0 hv⟩ * a.snd ^ 2
            = (a.fst ^ 2 + a.fst * a.snd + ⟨muC0 hv⟩ * a.snd ^ 2) +
                (a.snd ^ 2 + a.snd ^ 2) + (2 : F2qCarrier inp.ops) * (a.fst * a.snd) := by ring
          _ = 1 + 0 + 0 * (a.fst * a.snd) := by rw [ha', CharTwo.add_self_eq_zero, h2]
          _ = 1 := by simp
      rcases h with h1 | h1
      · exact hno_x _ (hnm_mul _ _ (hm_nm m₁.1) (hm_nm m₂.1)) h1
      · exact hno_x _ (hnm_mul _ _ (hm_nm m₁.1) (hnm_inv _ (hm_nm m₂.1))) h1
    have hsum0 : (∑ m₁ : Fin (inp.q + 1), ∑ m₂ : Fin (inp.q + 1),
        if (gPow hv m₁.1 * gPow hv m₂.1).snd = c ∨ (gPow hv m₁.1 * (gPow hv m₂.1)⁻¹).snd = c then
          α ^ m₁.1 * α ^ m₂.1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun m₁ _ => Finset.sum_eq_zero fun m₂ _ => ?_
      rw [ite_eq_right_iff.2 fun h => absurd h (hleft0 m₁ m₂)]
    have heVal0 : eThetaVal inp hv α hF c = 0 := by
      unfold eThetaVal; dsimp only
      rw [ite_eq_right_iff.2 fun h => absurd h hc]
      cases hidx : findThetaIdx? inp.ops (buildThetaTable inp.ops (muC0 hv) (muG hv) (inp.q + 1)) c.val with
      | none => rfl
      | some m0 =>
        exfalso
        obtain ⟨_, _, hmsnd⟩ := findThetaIdx_spec_mem inp.ops (muC0 hv) (muG hv) c.val m0 hidx
        exact hno_x (gPow hv m0) (hm_nm m0) (F2qCarrier.ext hmsnd)
    rw [hsum0, heVal0, mul_zero]
  · have hsign : charTwoSign (asTrace (F2qCarrier inp.ops)) c⁻¹ = -1 := by simp [charTwoSign, hctr]
    rw [hsign, Int.cast_neg, Int.cast_one]
    obtain ⟨x₀, hx₀_nm, hx₀_ne, hx₀_snd⟩ := (asTrace_inv_eq_one_iff_mem_mu hc₀ rfl c).1 ⟨hc, hctr⟩
    have hx₀_pow : ∃ m₀ : Fin (inp.q + 1), m₀ ≠ 0 ∧ gPow hv m₀.1 = x₀ := by
      -- Since `x₀ ∈ μ_{q+1}` and `gPow` enumerates `μ_{q+1}` (order `q + 1`),
      -- actually `findThetaIdx?` on `c` directly finds `m₀`? Wait: `c` might have `findThetaIdx? = none`?
      -- No! `findThetaIdx?` only checks `m ∈ {1..q}`, wait does `gPow` hit EVERY `x` in `μ_{q+1}`?
      -- Yes! Because `|ker normHom| = q + 1` (`FieldGauss.lean`) and `orderOf gU = q + 1`!
      have hAS0 : (0 : ASExt (⟨muC0 hv⟩ : F2qCarrier inp.ops)) = ⟨0, 0⟩ := rfl
      have hg_nm := hm_nm 1
      have hg_ne0 : gPow hv 1 ≠ 0 := fun h0 => by
        have hnm1 := hm_nm 1
        rw [h0, hAS0] at hnm1
        simp [normAS] at hnm1
      let gU : (ASExt (⟨muC0 hv⟩ : F2qCarrier inp.ops))ˣ := Units.mk0 (gPow hv 1) hg_ne0
      let normHom : (ASExt (⟨muC0 hv⟩ : F2qCarrier inp.ops))ˣ →* (F2qCarrier inp.ops)ˣ :=
        { toFun := fun x => Units.mk0 (normAS (⟨muC0 hv⟩ : F2qCarrier inp.ops) (x.1.fst, x.1.snd))
            (fun h0 => by
              obtain ⟨h1, h2⟩ := Prod.mk.inj ((normAS_eq_zero_iff hc₀ _).1 h0)
              exact x.ne_zero (ASExt.ext h1 h2))
          map_one' := Units.ext (by change normAS _ ((1 : ASExt _).fst, (1 : ASExt _).snd) = 1; rw [hone]; simp [normAS])
          map_mul' := fun a b => Units.ext (by
            change normAS _ (let z := asMul a.1 b.1; (z.fst, z.snd)) =
              normAS _ (a.1.fst, a.1.snd) * normAS _ (b.1.fst, b.1.snd)
            exact normAS_asMul (⟨muC0 hv⟩ : F2qCarrier inp.ops) a.1 b.1) }
      have hker_card : Nat.card normHom.ker = inp.q + 1 := by
        rw [Nat.card_eq_fintype_card]
        have hbij : Fintype.card normHom.ker =
            Fintype.card {p : F2qCarrier inp.ops × F2qCarrier inp.ops // normAS (⟨muC0 hv⟩ : F2qCarrier inp.ops) p = 1} :=
          Fintype.card_congr
            ⟨fun x => ⟨(x.1.1.fst, x.1.1.snd), congrArg Units.val x.2⟩,
             fun p => ⟨Units.mk0 ⟨p.1.1, p.1.2⟩ (fun h0 => by
                have hp1 := p.2
                have hp0 : p.1 = (0, 0) :=
                  have h0' : (⟨p.1.1, p.1.2⟩ : ASExt _) = ⟨0, 0⟩ := h0.trans hAS0
                  Prod.ext (congrArg ASExt.fst h0') (congrArg ASExt.snd h0')
                rw [hp0] at hp1; simp [normAS] at hp1), Units.ext p.2⟩,
             fun ⟨_, _⟩ => Subtype.ext (Units.ext (ASExt.ext rfl rfl)),
             fun ⟨_, _⟩ => Subtype.ext (Prod.ext rfl rfl)⟩
        have hcf := card_normAS_fiber hc₀ one_ne_zero
        rw [f2qCarrier_card] at hcf
        rw [hbij, Fintype.card_subtype]
        convert hcf using 2
        ext p; simp
      have hx₀_ne0 : x₀ ≠ 0 := fun h0 => by
        rw [h0, hAS0] at hx₀_nm
        simp [normAS] at hx₀_nm
      let xU : normHom.ker := ⟨Units.mk0 x₀ hx₀_ne0, Units.ext hx₀_nm⟩
      let gK : normHom.ker := ⟨gU, Units.ext hg_nm⟩
      have hsub_card : Nat.card (Subgroup.zpowers gK) = inp.q + 1 := by
        rw [Nat.card_zpowers, show orderOf gK = inp.q + 1 by
          rw [orderOf_eq_iff (by omega)]
          refine ⟨Subtype.ext (Units.ext (by
            change (gPow hv 1) ^ (inp.q + 1) = 1
            rw [← hpow (inp.q + 1), hq1])), fun m hmlt hm0 heq => ?_⟩
          have h1 : gPow hv m = 1 := by
            have := congrArg (fun z : normHom.ker => z.1.1) heq
            simpa [gK, gU, ← hpow] using this
          exact hmin m hm0 hmlt h1]
      have htop : Subgroup.zpowers gK = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (hsub_card.trans hker_card.symm)
      have hx_mem : xU ∈ Subgroup.zpowers gK := by rw [htop]; trivial
      obtain ⟨kZ, hkZ⟩ := hx_mem
      change gK ^ kZ = xU at hkZ
      let m0 := (kZ % (inp.q + 1 : ℤ)).toNat
      have hm0_lt : m0 < inp.q + 1 := by
        have hm0_le : (0 : ℤ) ≤ kZ % (inp.q + 1 : ℤ) := Int.emod_nonneg _ (by omega)
        have hm0_up : kZ % (inp.q + 1 : ℤ) < inp.q + 1 := Int.emod_lt_of_pos _ (by omega)
        omega
      have hk_eq : gK ^ (m0 : ℕ) = xU := by
        have hqK_nat : gK ^ (inp.q + 1) = 1 :=
          Subtype.ext (Units.ext (by
            change (gPow hv 1) ^ (inp.q + 1) = 1
            rw [← hpow (inp.q + 1), hq1]))
        have hqK : gK ^ (inp.q + 1 : ℤ) = 1 := by
          rw [show (inp.q + 1 : ℤ) = ((inp.q + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, hqK_nat]
        have hdiv : (inp.q + 1 : ℤ) * (kZ / (inp.q + 1 : ℤ)) + kZ % (inp.q + 1 : ℤ) = kZ :=
          Int.mul_ediv_add_emod kZ (inp.q + 1 : ℤ)
        have h1 : gK ^ kZ = gK ^ (kZ % (inp.q + 1 : ℤ)) := by
          conv_lhs => rw [← hdiv]
          rw [_root_.zpow_add, _root_.zpow_mul, hqK, _root_.one_zpow, one_mul]
        rw [← hkZ, h1]
        have hnn : (m0 : ℤ) = kZ % (inp.q + 1 : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
        rw [← hnn, zpow_natCast]
      have hx_eq : gPow hv m0 = x₀ := by
        have := congrArg (fun z : normHom.ker => z.1.1) hk_eq
        simpa [gK, gU, xU, ← hpow] using this
      refine ⟨⟨m0, hm0_lt⟩, fun hm0 => hx₀_ne ?_, hx_eq⟩
      have hm00 : m0 = 0 := congrArg Fin.val hm0
      rw [← hx_eq, hm00, hg0]
    obtain ⟨m₀, hm₀_ne, hm₀_eq⟩ := hx₀_pow
    have hm₀_snd : (gPow hv m₀.1).snd = c := by rw [hm₀_eq, hx₀_snd]
    have hm₀_val_ne : m₀.1 ≠ 0 := fun h => hm₀_ne (Fin.ext h)
    have heVal_c : eThetaVal inp hv α hF c = -(inp.ε : ℂ) * (α ^ m₀.1 + α ^ (inp.q + 1 - m₀.1)) := by
      rw [← hm₀_snd, eVal_at_gPow hv hF hp₀ hα m₀, ite_eq_right hm₀_val_ne]
    rw [heVal_c]
    have hm₀_val_lt : inp.q + 1 - m₀.1 < inp.q + 1 := by omega
    let m₀' : Fin (inp.q + 1) := ⟨inp.q + 1 - m₀.1, hm₀_val_lt⟩
    have hm₀_ne' : m₀ ≠ m₀' := fun heq => by
      have h1 : m₀.1 = inp.q + 1 - m₀.1 := congrArg Fin.val heq
      have heven : 2 ∣ inp.q := hv.hq_even; omega
    have hinv_m₀ : (gPow hv m₀.1)⁻¹ = gPow hv m₀'.1 := by
      rw [hinv m₀, ite_eq_right hm₀_val_ne]
    have hmul_pow : ∀ a b : Fin (inp.q + 1),
        gPow hv a.1 * gPow hv b.1 = gPow hv ((a.1 + b.1) % (inp.q + 1)) := fun a b => by
      rw [hpow a.1, hpow b.1, ← pow_add, ← hpow (a.1 + b.1)]
      conv_lhs => rw [← Nat.div_add_mod (a.1 + b.1) (inp.q + 1), hpow, pow_add, pow_mul, ← hpow (inp.q + 1),
        hq1, one_pow, one_mul, ← hpow]
    have hP1 : ∀ m₁ m₂ : Fin (inp.q + 1),
        (gPow hv m₁.1 * gPow hv m₂.1).snd = c ↔
          (m₁ + m₂ = m₀ ∨ m₁ + m₂ = m₀') := fun m₁ m₂ => by
      have hm12 : (gPow hv m₁.1 * gPow hv m₂.1) = gPow hv ((m₁ + m₂).1) := by
        simpa [Fin.val_add] using hmul_pow m₁ m₂
      have hnm12 : normAS (⟨muC0 hv⟩ : F2qCarrier inp.ops)
          ((gPow hv m₁.1 * gPow hv m₂.1).fst, (gPow hv m₁.1 * gPow hv m₂.1).snd) = 1 := by
        rw [hm12]; exact hm_nm _
      rw [← hm₀_snd, asExt_snd_eq_iff hc₀ rfl _ _ hnm12 (hm_nm m₀.1), hm12, hinv_m₀]
      exact ⟨fun h => h.imp (hinj _ _) (hinj _ _),
        fun h => h.imp (fun heq => by rw [heq]) (fun heq => by rw [heq])⟩
    have hP2 : ∀ m₁ m₂ : Fin (inp.q + 1),
        (gPow hv m₁.1 * (gPow hv m₂.1)⁻¹).snd = c ↔
          (m₁ - m₂ = m₀ ∨ m₁ - m₂ = m₀') := fun m₁ m₂ => by
      let m₂' : Fin (inp.q + 1) := -m₂
      have hm₂'_eq : (gPow hv m₂.1)⁻¹ = gPow hv m₂'.1 := by
        rw [hinv m₂]
        by_cases h0 : m₂.1 = 0
        · have hz : m₂ = 0 := Fin.ext h0; subst hz; simp [m₂']
        · have hm₂_ne : m₂ ≠ 0 := fun h => h0 (congrArg Fin.val h)
          have hm₂'_val : (-m₂).1 = inp.q + 1 - m₂.1 := by
            rw [Fin.val_neg, ite_eq_right hm₂_ne]
          simp [h0, m₂', hm₂'_val]
      have hadd_sub : m₁ + m₂' = m₁ - m₂ := sub_eq_add_neg m₁ m₂ |>.symm
      rw [hm₂'_eq, ← hadd_sub]
      exact hP1 m₁ m₂'
    simp_rw [hP1, hP2]
    have hsplit : ∀ m₁ m₂ : Fin (inp.q + 1),
        (if (m₁ + m₂ = m₀ ∨ m₁ + m₂ = m₀') ∨ (m₁ - m₂ = m₀ ∨ m₁ - m₂ = m₀') then α ^ m₁.1 * α ^ m₂.1 else 0) =
        (if m₁ + m₂ = m₀ then α ^ m₁.1 * α ^ m₂.1 else 0) +
        (if m₁ + m₂ = m₀' then α ^ m₁.1 * α ^ m₂.1 else 0) +
        (if m₁ - m₂ = m₀ then α ^ m₁.1 * α ^ m₂.1 else 0) +
        (if m₁ - m₂ = m₀' then α ^ m₁.1 * α ^ m₂.1 else 0) -
        (if (m₁ + m₂ = m₀ ∨ m₁ + m₂ = m₀') ∧ (m₁ - m₂ = m₀ ∨ m₁ - m₂ = m₀') then α ^ m₁.1 * α ^ m₂.1 else 0) := by
      intro m₁ m₂
      have hdisj1 : ¬ (m₁ + m₂ = m₀ ∧ m₁ + m₂ = m₀') := fun ⟨h1, h2⟩ => hm₀_ne' (h1.symm.trans h2)
      have hdisj2 : ¬ (m₁ - m₂ = m₀ ∧ m₁ - m₂ = m₀') := fun ⟨h1, h2⟩ => hm₀_ne' (h1.symm.trans h2)
      have h_ie : ∀ (A B : Prop) [Decidable A] [Decidable B] (v : ℂ),
          (if A ∨ B then v else 0) = (if A then v else 0) + (if B then v else 0) - (if A ∧ B then v else 0) :=
        fun A B _ _ v => by by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]
      have h12 := h_ie (m₁ + m₂ = m₀ ∨ m₁ + m₂ = m₀') (m₁ - m₂ = m₀ ∨ m₁ - m₂ = m₀') (α ^ m₁.1 * α ^ m₂.1)
      have hA := h_ie (m₁ + m₂ = m₀) (m₁ + m₂ = m₀') (α ^ m₁.1 * α ^ m₂.1)
      have hB := h_ie (m₁ - m₂ = m₀) (m₁ - m₂ = m₀') (α ^ m₁.1 * α ^ m₂.1)
      have hA0 : (if m₁ + m₂ = m₀ ∧ m₁ + m₂ = m₀' then α ^ m₁.1 * α ^ m₂.1 else 0) = 0 :=
        ite_eq_right hdisj1
      have hB0 : (if m₁ - m₂ = m₀ ∧ m₁ - m₂ = m₀' then α ^ m₁.1 * α ^ m₂.1 else 0) = 0 :=
        ite_eq_right hdisj2
      rw [h12, hA, hB, hA0, hB0]
      ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hα_add : ∀ x y : Fin (inp.q + 1), α ^ x.1 * α ^ y.1 = α ^ (x + y).1 := fun x y => by
      have h1 : (x + y).1 = (x.1 + y.1) % (inp.q + 1) := Fin.val_add x y
      rw [← pow_add, h1]
      conv_lhs => rw [← Nat.div_add_mod (x.1 + y.1) (inp.q + 1), pow_add, pow_mul, hqpow, one_pow, one_mul]
    have hsum_A : ∀ target : Fin (inp.q + 1),
        (∑ m₁ : Fin (inp.q + 1), ∑ m₂ : Fin (inp.q + 1),
          if m₁ + m₂ = target then α ^ m₁.1 * α ^ m₂.1 else 0) =
          ((inp.q : ℂ) + 1) * α ^ target.1 := fun target => by
      have h1 : ∀ m₁ : Fin (inp.q + 1),
          (∑ m₂ : Fin (inp.q + 1), if m₁ + m₂ = target then α ^ m₁.1 * α ^ m₂.1 else 0) =
            α ^ target.1 := fun m₁ => by
        rw [Finset.sum_eq_single (target - m₁)]
        · simp [add_sub_cancel, hα_add]
        · intro m₂ _ hne; exact ite_eq_right fun heq => hne (by rw [← heq]; abel)
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      simp_rw [h1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      push_cast; ring
    have hsum_B : ∀ target : Fin (inp.q + 1),
        (∑ m₁ : Fin (inp.q + 1), ∑ m₂ : Fin (inp.q + 1),
          if m₁ - m₂ = target then α ^ m₁.1 * α ^ m₂.1 else 0) = 0 := fun target => by
      have h1 : ∀ m₁ : Fin (inp.q + 1),
          (∑ m₂ : Fin (inp.q + 1), if m₁ - m₂ = target then α ^ m₁.1 * α ^ m₂.1 else 0) =
            (α ^ 2) ^ m₁.1 * α ^ (-target).1 := fun m₁ => by
        rw [Finset.sum_eq_single (m₁ - target)]
        · simp only [sub_sub_cancel, ↓reduceIte]
          calc α ^ m₁.1 * α ^ (m₁ - target).1
              = α ^ (m₁ + (m₁ - target)).1 := hα_add m₁ (m₁ - target)
            _ = α ^ ((m₁ + m₁) + (-target)).1 := by
                  rw [show m₁ + (m₁ - target) = (m₁ + m₁) + (-target) by abel]
            _ = (α ^ m₁.1 * α ^ m₁.1) * α ^ (-target).1 := by rw [← hα_add, ← hα_add]
            _ = (α ^ 2) ^ m₁.1 * α ^ (-target).1 := by
                  rw [← sq, ← pow_mul, mul_comm m₁.1 2, pow_mul]
        · intro m₂ _ hne; exact ite_eq_right fun heq => hne (by rw [← heq]; abel)
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      simp_rw [h1, ← Finset.sum_mul, hsum2, zero_mul]
    have hm₀'_neg : m₀' = -m₀ := Fin.ext (by
      rw [Fin.val_neg, ite_eq_right hm₀_ne])
    have h2_inj : ∀ a b : Fin (inp.q + 1), a + a = b + b → a = b := fun a b hab => by
      let c := a - b
      have hc2 : c + c = 0 := by
        calc (a - b) + (a - b) = (a + a) - (b + b) := by abel
          _ = (b + b) - (b + b) := by rw [hab]
          _ = 0 := sub_self _
      have hcval : (c.1 + c.1) % (inp.q + 1) = 0 := by
        simpa [Fin.val_add] using congrArg Fin.val hc2
      have hlt : c.1 + c.1 < 2 * (inp.q + 1) := by omega
      have hdiv : c.1 + c.1 = 0 ∨ c.1 + c.1 = inp.q + 1 := by
        rcases Nat.lt_or_ge (c.1 + c.1) (inp.q + 1) with h1 | h1
        · left; rwa [Nat.mod_eq_of_lt h1] at hcval
        · right
          have h2 : c.1 + c.1 - (inp.q + 1) < inp.q + 1 := by omega
          rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt h2] at hcval
          omega
      rcases hdiv with h0 | h1
      · have hc0 : c = 0 := Fin.ext (show c.1 = 0 by omega)
        exact sub_eq_zero.1 hc0
      · exfalso
        have heven := hv.hq_even
        omega
    let S_ov : Finset (Fin (inp.q + 1) × Fin (inp.q + 1)) :=
      {(m₀, 0), (m₀', 0), (0, m₀), (0, m₀')}
    have hiff_ov : ∀ p : Fin (inp.q + 1) × Fin (inp.q + 1),
        ((p.1 + p.2 = m₀ ∨ p.1 + p.2 = m₀') ∧ (p.1 - p.2 = m₀ ∨ p.1 - p.2 = m₀')) ↔ p ∈ S_ov := by
      intro p
      simp only [S_ov, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      constructor
      · rintro ⟨ha | ha, hb | hb⟩
        · have h2p : p.1 + p.1 = m₀ + m₀ := by
            calc p.1 + p.1 = (p.1 + p.2) + (p.1 - p.2) := by abel
              _ = m₀ + m₀ := by rw [ha, hb]
          have hp1 := h2_inj p.1 m₀ h2p
          have hp2 : p.2 = 0 := by
            calc p.2 = (p.1 + p.2) - p.1 := by abel
              _ = m₀ - m₀ := by rw [ha, hp1]
              _ = 0 := sub_self _
          exact Or.inl ⟨hp1, hp2⟩
        · rw [hm₀'_neg] at hb
          have h2p : p.1 + p.1 = 0 + 0 := by
            calc p.1 + p.1 = (p.1 + p.2) + (p.1 - p.2) := by abel
              _ = m₀ + -m₀ := by rw [ha, hb]
              _ = 0 + 0 := by abel
          have hp1 := h2_inj p.1 0 h2p
          have hp2 : p.2 = m₀ := by
            calc p.2 = (p.1 + p.2) - p.1 := by abel
              _ = m₀ - 0 := by rw [ha, hp1]
              _ = m₀ := sub_zero _
          exact Or.inr (Or.inr (Or.inl ⟨hp1, hp2⟩))
        · rw [hm₀'_neg] at ha
          have h2p : p.1 + p.1 = 0 + 0 := by
            calc p.1 + p.1 = (p.1 + p.2) + (p.1 - p.2) := by abel
              _ = -m₀ + m₀ := by rw [ha, hb]
              _ = 0 + 0 := by abel
          have hp1 := h2_inj p.1 0 h2p
          have hp2 : p.2 = m₀' := by
            rw [hm₀'_neg]
            calc p.2 = p.1 - (p.1 - p.2) := by abel
              _ = 0 - m₀ := by rw [hb, hp1]
              _ = -m₀ := zero_sub _
          exact Or.inr (Or.inr (Or.inr ⟨hp1, hp2⟩))
        · have h2p : p.1 + p.1 = m₀' + m₀' := by
            calc p.1 + p.1 = (p.1 + p.2) + (p.1 - p.2) := by abel
              _ = m₀' + m₀' := by rw [ha, hb]
          have hp1 := h2_inj p.1 m₀' h2p
          have hp2 : p.2 = 0 := by
            calc p.2 = (p.1 + p.2) - p.1 := by abel
              _ = m₀' - m₀' := by rw [ha, hp1]
              _ = 0 := sub_self _
          exact Or.inr (Or.inl ⟨hp1, hp2⟩)
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> (rw [h1, h2]; simp [hm₀'_neg])
    have hsum_AB : (∑ m₁ : Fin (inp.q + 1), ∑ m₂ : Fin (inp.q + 1),
        if (m₁ + m₂ = m₀ ∨ m₁ + m₂ = m₀') ∧ (m₁ - m₂ = m₀ ∨ m₁ - m₂ = m₀') then
          α ^ m₁.1 * α ^ m₂.1 else 0) = 2 * (α ^ m₀.1 + α ^ (inp.q + 1 - m₀.1)) := by
      rw [← Fintype.sum_prod_type']
      have hfilt : (∑ p : Fin (inp.q + 1) × Fin (inp.q + 1),
          if (p.1 + p.2 = m₀ ∨ p.1 + p.2 = m₀') ∧ (p.1 - p.2 = m₀ ∨ p.1 - p.2 = m₀') then
            α ^ p.1.1 * α ^ p.2.1 else 0) =
          ∑ p ∈ S_ov, α ^ p.1.1 * α ^ p.2.1 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext p; simp [hiff_ov p]) fun _ _ => rfl
      rw [hfilt]
      have hm₀'_ne0 : m₀' ≠ 0 := by rw [hm₀'_neg]; exact neg_ne_zero.2 hm₀_ne
      have hd1 : (m₀, (0 : Fin (inp.q + 1))) ∉ ({(m₀', 0), (0, m₀), (0, m₀')} : Finset _) := by
        simp [hm₀_ne, hm₀_ne']
      have hd2 : (m₀', (0 : Fin (inp.q + 1))) ∉ ({(0, m₀), (0, m₀')} : Finset _) := by
        simp [hm₀'_ne0]
      have hd3 : ((0 : Fin (inp.q + 1)), m₀) ∉ ({(0, m₀')} : Finset _) := by simp [hm₀_ne']
      simp only [S_ov]
      rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3, Finset.sum_singleton]
      simp only [Fin.val_zero, pow_zero, mul_one, one_mul]
      dsimp only [m₀']
      ring
    rw [hsum_A m₀, hsum_A m₀', hsum_B m₀, hsum_B m₀', hsum_AB]
    have hm₀'_val : m₀'.1 = inp.q + 1 - m₀.1 := rfl
    rw [hm₀'_val]
    calc ((inp.q : ℂ) + 1) * α ^ m₀.1 + ((inp.q : ℂ) + 1) * α ^ (inp.q + 1 - m₀.1) + 0 + 0 -
          2 * (α ^ m₀.1 + α ^ (inp.q + 1 - m₀.1))
        = ((inp.q : ℂ) - 1) * (α ^ m₀.1 + α ^ (inp.q + 1 - m₀.1)) * 1 := by ring
      _ = ((inp.q : ℂ) - 1) * (α ^ m₀.1 + α ^ (inp.q + 1 - m₀.1)) * ((inp.ε : ℂ) * (inp.ε : ℂ)) := by
            rw [hε2]
      _ = (inp.ε : ℂ) * -1 * ((inp.q : ℂ) - 1) * (-(inp.ε : ℂ) * (α ^ m₀.1 + α ^ (inp.q + 1 - m₀.1))) := by
            ring

end EThetaMuBridge

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN
