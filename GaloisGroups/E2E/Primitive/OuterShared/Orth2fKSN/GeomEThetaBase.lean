import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.GeomSRG

/-!
# Shared Even-Characteristic Orthogonal `K_{SN}` Bridge: `μ_{q+1}` Extension & Fiber Counting
(`OuterShared.Orth2fKSN.GeomEThetaBase`)

This module proves the witness-existence, cyclotomic root-sum, Artin–Schreier norm-one
group `μ_{q+1}`, and characteristic-`2` fiber-counting primitives needed for `E_θ`:
1. `findIrredC0_isSome`, `findMuGenerator_isSome`, `buildEThetaInt_isSome`, `buildWThetaBlock_isSome`
2. `polyEvalC_cycPowVec`, `prim_root_sum_mod_eq_zero`, `norm_eq_one_of_pow_add_one`
3. `card_quad_fiber_of_Q0`, `card_N1_B_fiber`
4. `mu_trace_identity`, `asTrace_inv_eq_one_iff_mem_mu`
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups.E2E.Primitive.OuterShared

section WitnessBuilders

theorem f2q_one_def' {q : ℕ} {ops : F2qOps q} (h : checkF2qOps ops = true)
    [instF : Field (F2qCarrier ops)] (hF : instF = F2qOps.toField ops h) :
    (1 : F2qCarrier ops) = ⟨ops.one⟩ := by subst hF; rfl

/-- Over `F2qCarrier ops`, `findIrredC0 ops` always returns `some c₀`. -/
theorem findIrredC0_isSome {q : ℕ} (ops : F2qOps q) (h : checkF2qOps ops = true) :
    (findIrredC0 ops).isSome = true := by
  let _instF : Field (F2qCarrier ops) := F2qOps.toField ops h
  have _instC : CharP (F2qCarrier ops) 2 := f2qCarrier_charP ops h rfl
  obtain ⟨c₀, hc₀⟩ := exists_irred_as_c0 (F := F2qCarrier ops)
  have hall : ∀ x : Fin q, ops.add (ops.mul x x) (ops.add x c₀.val) ≠ ops.zero := by
    intro x heq
    apply hc₀ ⟨x⟩
    have h0 : (0 : F2qCarrier ops) = ⟨ops.zero⟩ := f2q_zero_def' h rfl
    have hval : (⟨x⟩ : F2qCarrier ops) ^ 2 + ⟨x⟩ + c₀ =
        ⟨ops.add (ops.mul x x) (ops.add x c₀.val)⟩ := by
      rw [sq, f2q_mul_def' h rfl, add_assoc, show c₀ = ⟨c₀.val⟩ from rfl,
        f2q_add_def' h rfl, f2q_add_def' h rfl]
    rw [hval, heq, ← h0]
  have hge : ∀ k : ℕ, c₀.val.1 + 1 ≤ k → (findIrredC0From ops k).isSome = true := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro hk
      rw [findIrredC0From_succ]
      by_cases hkc : k = c₀.val.1
      · subst hkc
        simp [c₀.val.2, hall]
      · have hk1 : c₀.val.1 + 1 ≤ k := by omega
        split_ifs with hlt hall'
        · simp
        · exact ih hk1
        · exact ih hk1
  exact hge q c₀.val.2

def toASExt {q : ℕ} (ops : F2qOps q) (c₀ : Fin q) (p : Fin q × Fin q) :
    ASExt (⟨c₀⟩ : F2qCarrier ops) :=
  ⟨⟨p.1⟩, ⟨p.2⟩⟩

theorem toASExt_one {q : ℕ} {ops : F2qOps q} (h : checkF2qOps ops = true)
    [instF : Field (F2qCarrier ops)] (hF : instF = F2qOps.toField ops h) (c₀ : Fin q) :
    toASExt ops c₀ (f2q2One ops) = ⟨1, 0⟩ := by
  have hz : (0 : F2qCarrier ops) = ⟨ops.zero⟩ := f2q_zero_def' h hF
  have ho : (1 : F2qCarrier ops) = ⟨ops.one⟩ := f2q_one_def' h hF
  simp [toASExt, f2q2One, hz, ho]

theorem toASExt_mul {q : ℕ} {ops : F2qOps q} (h : checkF2qOps ops = true)
    [instF : Field (F2qCarrier ops)] (hF : instF = F2qOps.toField ops h) (c₀ : Fin q)
    (x y : Fin q × Fin q) :
    toASExt ops c₀ (f2q2Mul ops c₀ x y) = asMul (toASExt ops c₀ x) (toASExt ops c₀ y) := by
  simp only [toASExt, f2q2Mul, asMul]
  apply ASExt.ext
  · have hadd : ∀ a b : Fin q, (⟨ops.add a b⟩ : F2qCarrier ops) = ⟨a⟩ + ⟨b⟩ := fun a b =>
      (f2q_add_def' h hF a b).symm
    have hmul : ∀ a b : Fin q, (⟨ops.mul a b⟩ : F2qCarrier ops) = ⟨a⟩ * ⟨b⟩ := fun a b =>
      (f2q_mul_def' h hF a b).symm
    simp only [hadd, hmul]
    rw [mul_comm (⟨c₀⟩ : F2qCarrier ops)]
  · simp [f2q_add_def' h hF, f2q_mul_def' h hF]

theorem toASExt_pow {q : ℕ} {ops : F2qOps q} (h : checkF2qOps ops = true)
    [instF : Field (F2qCarrier ops)] (hF : instF = F2qOps.toField ops h) (c₀ : Fin q)
    (hc₀ : ∀ u : F2qCarrier ops, u ^ 2 + u + ⟨c₀⟩ ≠ 0)
    [Field (ASExt (⟨c₀⟩ : F2qCarrier ops))]
    (hmul : ∀ a b : ASExt (⟨c₀⟩ : F2qCarrier ops), a * b = asMul a b)
    (hone : (1 : ASExt (⟨c₀⟩ : F2qCarrier ops)) = ⟨1, 0⟩)
    (x : Fin q × Fin q) (n : ℕ) :
    toASExt ops c₀ (f2q2Pow ops c₀ x n) = (toASExt ops c₀ x) ^ n := by
  let _ := hc₀
  induction n with
  | zero => rw [f2q2Pow, toASExt_one h hF, ← hone, pow_zero]
  | succ n ih => rw [f2q2Pow_succ, toASExt_mul h hF, ih, ← hmul, pow_succ]

private theorem findMuGeneratorFrom_isSome {q : ℕ} (ops : F2qOps q) (c₀ : Fin q)
    (l : List (Fin q × Fin q)) (hx : ∃ x ∈ l, muTest ops c₀ x = true) :
    (findMuGeneratorFrom ops c₀ l).isSome = true := by
  induction l with
  | nil => obtain ⟨_, hmem, _⟩ := hx; simp at hmem
  | cons y ys ih =>
    simp only [findMuGeneratorFrom]
    split_ifs with hy
    · simp
    · apply ih
      obtain ⟨x, hmem, htest⟩ := hx
      rcases List.mem_cons.1 hmem with rfl | hmem'
      · exact absurd htest (by simp [hy])
      · exact ⟨x, hmem', htest⟩

theorem findIrredC0_carrier_spec {q : ℕ} (ops : F2qOps q) (h : checkF2qOps ops = true)
    [instF : Field (F2qCarrier ops)] (hF : instF = F2qOps.toField ops h)
    {c₀ : Fin q} (hspec : findIrredC0 ops = some c₀) :
    ∀ u : F2qCarrier ops, u ^ 2 + u + ⟨c₀⟩ ≠ 0 := by
  intro u heq
  apply findIrredC0_spec ops hspec u.val
  have hz : (0 : F2qCarrier ops) = ⟨ops.zero⟩ := f2q_zero_def' h hF
  have hval : u ^ 2 + u + ⟨c₀⟩ = ⟨ops.add (ops.mul u.val u.val) (ops.add u.val c₀)⟩ := by
    rw [sq, f2q_mul_def' h hF, add_assoc, show u = ⟨u.val⟩ from rfl,
      f2q_add_def' h hF, f2q_add_def' h hF]
  rw [hval] at heq
  exact congrArg F2qCarrier.val (heq.trans hz)

/-- Over `F2qCarrier ops`, `findMuGenerator ops c₀` returns `some g` whenever `t² + t + c₀` is
irreducible. -/
theorem findMuGenerator_isSome {q : ℕ} (ops : F2qOps q) (h : checkF2qOps ops = true)
    (c₀ : Fin q) (hspec : findIrredC0 ops = some c₀) :
    (findMuGenerator ops c₀).isSome = true := by
  let _instF : Field (F2qCarrier ops) := F2qOps.toField ops h
  have _instC : CharP (F2qCarrier ops) 2 := f2qCarrier_charP ops h rfl
  have hc₀ := findIrredC0_carrier_spec ops h rfl hspec
  let _instAS : Field (ASExt (⟨c₀⟩ : F2qCarrier ops)) := asExtField hc₀
  have hmul : ∀ a b : ASExt (⟨c₀⟩ : F2qCarrier ops), a * b = asMul a b := fun _ _ => rfl
  have hone : (1 : ASExt (⟨c₀⟩ : F2qCarrier ops)) = ⟨1, 0⟩ := rfl
  obtain ⟨g, _, hord⟩ := exists_primitive_mu (F := F2qCarrier ops) hc₀
  have hqcard : Fintype.card (F2qCarrier ops) = q := f2qCarrier_card ops
  rw [hqcard] at hord
  let x : Fin q × Fin q := (g.1.fst.val, g.1.snd.val)
  have hx_as : toASExt ops c₀ x = g.1 := ASExt.ext rfl rfl
  have hpow : f2q2Pow ops c₀ x (q + 1) = f2q2One ops := by
    have h1 := toASExt_pow h rfl c₀ hc₀ hmul hone x (q + 1)
    rw [hx_as, ← Units.val_pow_eq_pow_val,
      show g ^ (q + 1) = 1 from hord ▸ pow_orderOf_eq_one g,
      Units.val_one, hone, ← toASExt_one h rfl c₀] at h1
    exact Prod.ext (congrArg (fun z : ASExt _ => z.fst.val) h1)
      (congrArg (fun z : ASExt _ => z.snd.val) h1)
  have hmin : ∀ m, 0 < m → m < q + 1 → f2q2Pow ops c₀ x m ≠ f2q2One ops := fun m hm0 hmq heq => by
    have h1 := congrArg (toASExt ops c₀) heq
    rw [toASExt_pow h rfl c₀ hc₀ hmul hone, hx_as, ← Units.val_pow_eq_pow_val,
      toASExt_one h rfl c₀, ← hone] at h1
    have hpow1 : g ^ m = 1 := Units.ext h1
    have hdvd : q + 1 ∣ m := hord ▸ orderOf_dvd_iff_pow_eq_one.2 hpow1
    exact absurd (Nat.le_of_dvd hm0 hdvd) (by omega)
  have htest : muTest ops c₀ x = true := by
    rw [muTest, Bool.and_eq_true_iff]
    refine ⟨decide_eq_true hpow, List.all_eq_true.2 fun m hm => ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp
    · simp [hmin m hm0 (List.mem_range.1 hm)]
  refine findMuGeneratorFrom_isSome ops c₀ _ ⟨x, ?_, htest⟩
  exact List.mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩

/-- `buildEThetaInt inp` succeeds on every `ValidOrth2fQuad` input. -/
theorem buildEThetaInt_isSome {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp) :
    (buildEThetaInt inp).isSome = true := by
  unfold buildEThetaInt
  cases hc : findIrredC0 inp.ops with
  | none =>
    exfalso
    have := findIrredC0_isSome inp.ops hv.hops
    simp [hc] at this
  | some c₀ =>
    cases hg : findMuGenerator inp.ops c₀ with
    | none =>
      exfalso
      have := findMuGenerator_isSome inp.ops hv.hops c₀ hc
      simp [hg] at this
    | some g => simp [hg]

/-- `buildWThetaBlock inp` succeeds on every `ValidOrth2fQuad` input. -/
theorem buildWThetaBlock_isSome {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp) :
    (buildWThetaBlock inp).isSome = true := by
  unfold buildWThetaBlock
  cases hE : buildEThetaInt inp with
  | none =>
    exfalso
    have := buildEThetaInt_isSome hv
    simp [hE] at this
  | some E => simp

end WitnessBuilders

section MUExtensionAndCharacters

/-- Cyclotomic power vector `cycPowVec p₀ m` evaluates to `α ^ m` at any root `α` of `Φ_{p₀}`. -/
theorem polyEvalC_cycPowVec {p₀ : ℕ} (hp : p₀.Prime) {α : ℂ}
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi p₀)) = 0) (m : ℕ) :
    polyEvalC ((cycPowVec p₀ m).map fun z : ℤ => (z : ℚ)) α = α ^ m := by
  have hp0 : p₀ ≠ 0 := hp.ne_zero
  have _ : NeZero p₀ := ⟨hp.ne_zero⟩
  have _ : Fact p₀.Prime := ⟨hp⟩
  have hcyc : Polynomial.aeval α (Polynomial.cyclotomic p₀ ℚ) = 0 := by
    rw [← Polynomial.map_cyclotomic_int, ← monicPolyOfList_cycPsi hp, Polynomial.aeval_def,
      Polynomial.eval₂_map,
      show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from RingHom.ext_int _ _]
    exact hα
  have hprim : IsPrimitiveRoot α p₀ := by
    rw [← Polynomial.isRoot_cyclotomic_iff (n := p₀), Polynomial.IsRoot.def,
      ← Polynomial.map_cyclotomic p₀ (algebraMap ℚ ℂ), Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hcyc
  have hpow : α ^ p₀ = 1 := hprim.pow_eq_one
  have hsum0 : ∑ k ∈ Finset.range p₀, α ^ k = 0 := by
    have := congrArg (Polynomial.aeval α) (Polynomial.cyclotomic_prime ℚ p₀)
    rw [hcyc, map_sum] at this
    simpa only [map_pow, Polynomial.aeval_X] using this.symm
  have hsum_step : ∑ k : Fin (p₀ - 1), α ^ k.1 = -α ^ (p₀ - 1) := by
    have hsplit : ∑ k ∈ Finset.range p₀, α ^ k =
        (∑ k ∈ Finset.range (p₀ - 1), α ^ k) + α ^ (p₀ - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hp.one_le]
      rw [Finset.sum_range_succ]
    rw [hsum0] at hsplit
    rw [Fin.sum_univ_eq_sum_range]
    exact eq_neg_of_add_eq_zero_left hsplit.symm
  have hpoly : polyEvalC ((cycPowVec p₀ m).map fun z : ℤ => (z : ℚ)) α =
      ∑ k : Fin (p₀ - 1), (((cycPowVec p₀ m).getD k.1 0 : ℤ) : ℂ) * α ^ k.1 := by
    have hgen : ∀ (l : List ℤ),
        polyEvalC (l.map fun z : ℤ => (z : ℚ)) α =
          ∑ k : Fin l.length, ((l[k] : ℤ) : ℂ) * α ^ k.1 := by
      intro l
      induction l with
      | nil => simp [polyEvalC]
      | cons a t ih =>
        simp only [List.map_cons, polyEvalC_cons, List.length_cons, Fin.sum_univ_succ,
          Fin.getElem_fin, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, ih, Finset.mul_sum,
          Rat.cast_intCast]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [List.getElem_cons_succ, pow_succ]
        ring
    rw [hgen]
    refine Finset.sum_bij (fun k _ => ⟨k.1, cycPowVec_length p₀ m ▸ k.2⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun k _ => ⟨⟨k.1, (cycPowVec_length p₀ m).symm ▸ k.2⟩, Finset.mem_univ _, rfl⟩)
      fun k _ => ?_
    simp only [Fin.getElem_fin]
    rw [List.getD_eq_getElem _ _ k.2]
  have hmod : α ^ m = α ^ (m % p₀) := by
    conv_lhs => rw [← Nat.div_add_mod m p₀, pow_add, pow_mul, hpow, one_pow, one_mul]
  rw [hpoly, hmod]
  by_cases hrem : m % p₀ = p₀ - 1
  · rw [hrem, ← neg_neg (α ^ (p₀ - 1)), ← hsum_step, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : k.1 < (cycPowVec p₀ m).length := by rw [cycPowVec_length]; exact k.2
    rw [List.getD_eq_getElem _ _ hk]
    simp [cycPowVec, hp0, hrem]
  · have hlt : m % p₀ < p₀ - 1 := by have := Nat.mod_lt m hp.pos; omega
    rw [Finset.sum_eq_single ⟨m % p₀, hlt⟩]
    · have hk : m % p₀ < (cycPowVec p₀ m).length := by rw [cycPowVec_length]; exact hlt
      rw [List.getD_eq_getElem _ _ hk]
      simp [cycPowVec, hp0, hrem]
    · intro k _ hk_ne
      have hk : k.1 < (cycPowVec p₀ m).length := by rw [cycPowVec_length]; exact k.2
      have hne : k.1 ≠ m % p₀ := fun h => hk_ne (Fin.ext h)
      rw [List.getD_eq_getElem _ _ hk]
      simp [cycPowVec, hp0, hrem, hne]
    · intro hmem; exact absurd (Finset.mem_univ (⟨m % p₀, hlt⟩ : Fin (p₀ - 1))) hmem

/-- `polyEvalC` of `cycAdd` of two equal-length integer coefficient lists. -/
theorem polyEvalC_cycAdd (u v : List ℤ) (hlen : u.length = v.length) (α : ℂ) :
    polyEvalC ((cycAdd u v).map fun z : ℤ => (z : ℚ)) α =
      polyEvalC (u.map fun z : ℤ => (z : ℚ)) α + polyEvalC (v.map fun z : ℤ => (z : ℚ)) α := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [cycAdd, polyEvalC]
    | cons _ _ => simp at hlen
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [cycAdd, List.zipWith_cons_cons, List.map_cons, polyEvalC_cons, Int.cast_add,
        Rat.cast_add, Rat.cast_intCast]
      rw [← cycAdd, ih v hlen]
      ring

/-- `polyEvalC` of `cycScale c v`. -/
theorem polyEvalC_cycScale (c : ℤ) (v : List ℤ) (α : ℂ) :
    polyEvalC ((cycScale c v).map fun z : ℤ => (z : ℚ)) α =
      (c : ℂ) * polyEvalC (v.map fun z : ℤ => (z : ℚ)) α := by
  induction v with
  | nil => simp [cycScale, polyEvalC]
  | cons a t ih =>
    simp only [cycScale, List.map_cons, polyEvalC_cons, Int.cast_mul, Rat.cast_mul, Rat.cast_intCast]
    change (c : ℂ) * (a : ℂ) + α * polyEvalC ((cycScale c t).map fun z : ℤ => (z : ℚ)) α =
      (c : ℂ) * ((a : ℂ) + α * polyEvalC (t.map fun z : ℤ => (z : ℚ)) α)
    rw [ih]
    ring

/-- `polyEvalC` of `cycOne r` (`1 ≤ r`). -/
theorem polyEvalC_cycOne {r : ℕ} (hr : 1 ≤ r) (α : ℂ) :
    polyEvalC ((cycOne r).map fun z : ℤ => (z : ℚ)) α = 1 := by
  cases r with
  | zero => omega
  | succ r =>
    have hzero : ∀ k : ℕ, polyEvalC ((List.replicate k (0 : ℤ)).map fun z : ℤ => (z : ℚ)) α = 0 := by
      intro k
      induction k with
      | zero => simp [polyEvalC]
      | succ k ih =>
        simp only [List.replicate_succ, List.map_cons, polyEvalC_cons, Int.cast_zero, Rat.cast_zero,
          zero_add, ih, mul_zero]
    simp only [cycOne, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.map_cons,
      polyEvalC_cons, Int.cast_one, Rat.cast_one, hzero, mul_zero, add_zero]

/-- `polyEvalC` of `cycZero r`. -/
theorem polyEvalC_cycZero (r : ℕ) (α : ℂ) :
    polyEvalC ((cycZero r).map fun z : ℤ => (z : ℚ)) α = 0 := by
  induction r with
  | zero => simp [cycZero, polyEvalC]
  | succ r ih =>
    simp only [cycZero, List.replicate_succ, List.map_cons, polyEvalC_cons, Int.cast_zero,
      Rat.cast_zero, zero_add]
    rw [cycZero] at ih
    rw [ih, mul_zero]

/-- An odd-prime-order root `α` (`p₀ ∣ q + 1`, `3 ≤ p₀`) has `α ^ (q + 1) = 1` and vanishing
sum and square-sum over `Fin (q + 1)`. -/
theorem prim_root_sum_mod_eq_zero {p₀ q : ℕ} (hp : p₀.Prime) (hp3 : 3 ≤ p₀) (hdvd : p₀ ∣ q + 1)
    {α : ℂ} (hα : Polynomial.aeval α (monicPolyOfList (cycPsi p₀)) = 0) :
    α ^ (q + 1) = 1 ∧ α ≠ 1 ∧ α ^ 2 ≠ 1 ∧
      ∑ m : Fin (q + 1), α ^ m.1 = 0 ∧ ∑ m : Fin (q + 1), (α ^ 2) ^ m.1 = 0 := by
  have _ : NeZero p₀ := ⟨hp.ne_zero⟩
  have hcyc : Polynomial.aeval α (Polynomial.cyclotomic p₀ ℚ) = 0 := by
    rw [← Polynomial.map_cyclotomic_int, ← monicPolyOfList_cycPsi hp, Polynomial.aeval_def,
      Polynomial.eval₂_map,
      show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from RingHom.ext_int _ _]
    exact hα
  have hprim : IsPrimitiveRoot α p₀ := by
    rw [← Polynomial.isRoot_cyclotomic_iff (n := p₀), Polynomial.IsRoot.def,
      ← Polynomial.map_cyclotomic p₀ (algebraMap ℚ ℂ), Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hcyc
  have hqpow : α ^ (q + 1) = 1 := by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, pow_mul, hprim.pow_eq_one, one_pow]
  have hne1 : α ≠ 1 := hprim.ne_one hp.one_lt
  have hne2 : α ^ 2 ≠ 1 := fun h => by
    have hdvd2 : p₀ ∣ 2 := hprim.dvd_of_pow_eq_one 2 h
    have hle : p₀ ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    omega
  have hsum1 : ∑ m : Fin (q + 1), α ^ m.1 = 0 := by
    have hmul : (α - 1) * ∑ m : Fin (q + 1), α ^ m.1 = α ^ (q + 1) - 1 := by
      rw [Fin.sum_univ_eq_sum_range]
      exact mul_geom_sum α (q + 1)
    rw [hqpow, sub_self, mul_eq_zero] at hmul
    exact hmul.resolve_left (sub_ne_zero.2 hne1)
  have hsum2 : ∑ m : Fin (q + 1), (α ^ 2) ^ m.1 = 0 := by
    have hqpow2 : (α ^ 2) ^ (q + 1) = 1 := by rw [← pow_mul, mul_comm, pow_mul, hqpow, one_pow]
    have hmul : (α ^ 2 - 1) * ∑ m : Fin (q + 1), (α ^ 2) ^ m.1 = (α ^ 2) ^ (q + 1) - 1 := by
      rw [Fin.sum_univ_eq_sum_range]
      exact mul_geom_sum (α ^ 2) (q + 1)
    rw [hqpow2, sub_self, mul_eq_zero] at hmul
    exact hmul.resolve_left (sub_ne_zero.2 hne2)
  exact ⟨hqpow, hne1, hne2, hsum1, hsum2⟩

theorem norm_eq_one_of_pow_add_one {q : ℕ} {ops : F2qOps q}
    (h : checkF2qOps ops = true) (_hq_even : 2 ∣ q) (_hq2 : 2 ≤ q)
    [instF : Field (F2qCarrier ops)] (_hF : instF = F2qOps.toField ops h)
    [CharP (F2qCarrier ops) 2] {c₀ : F2qCarrier ops} (hc₀ : ∀ u, u ^ 2 + u + c₀ ≠ 0)
    [instAS : Field (ASExt c₀)] (hAS : instAS = asExtField hc₀)
    (g : (ASExt c₀)ˣ) (hg : g ^ (q + 1) = 1) :
    normAS c₀ (g.1.fst, g.1.snd) = 1 := by
  have hmul : ∀ a b : ASExt c₀, a * b = asMul a b := by subst hAS; intro _ _; rfl
  have hone : (1 : ASExt c₀) = ⟨1, 0⟩ := by subst hAS; rfl
  have hqcard : Fintype.card (F2qCarrier ops) = q := f2qCarrier_card ops
  have hzero : (0 : ASExt c₀) = ⟨0, 0⟩ := by subst hAS; rfl
  let nm : (F2qCarrier ops)ˣ := Units.mk0 (normAS c₀ (g.1.fst, g.1.snd)) (fun h0 => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj ((normAS_eq_zero_iff hc₀ (g.1.fst, g.1.snd)).1 h0)
    exact g.ne_zero (hzero ▸ ASExt.ext h1 h2))
  have hm_pow : ∀ (x : (ASExt c₀)ˣ) (n : ℕ),
      normAS c₀ ((x ^ n).1.fst, (x ^ n).1.snd) = (normAS c₀ (x.1.fst, x.1.snd)) ^ n := by
    intro x n
    induction n with
    | zero => simp [normAS, hone]
    | succ n ih =>
      rw [pow_succ, Units.val_mul, hmul]
      exact (normAS_asMul (c₀ := c₀) (x ^ n).1 x.1).trans (by rw [ih, pow_succ])
  have h1 : nm ^ (q + 1) = 1 := Units.ext (by
    change (normAS c₀ (g.1.fst, g.1.snd)) ^ (q + 1) = 1
    rw [← hm_pow g (q + 1), hg, Units.val_one, hone]
    simp [normAS])
  have h2 : nm ^ (q - 1) = 1 := by
    have hcard_u : Fintype.card (F2qCarrier ops)ˣ = q - 1 := by
      rw [Fintype.card_units, hqcard]
    rw [← hcard_u]
    exact pow_card_eq_one
  have hsq : nm ^ 2 = 1 := by
    have hpow : q + 1 = (q - 1) + 2 := by omega
    rw [hpow, pow_add, h2, one_mul] at h1
    exact h1
  have hval : (nm.1 - 1) ^ 2 = 0 := by
    have h2_0 : (2 : F2qCarrier ops) = 0 := by rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
    calc (nm.1 - 1) ^ 2 = nm.1 ^ 2 - (2 : F2qCarrier ops) * nm.1 + 1 := by ring
      _ = nm.1 ^ 2 - 0 * nm.1 + 1 := by rw [h2_0]
      _ = 1 + 1 := by
        have hv2 : nm.1 ^ 2 = 1 := congrArg Units.val hsq
        rw [hv2]; ring
      _ = 0 := CharTwo.add_self_eq_zero 1
  exact sub_eq_zero.1 (sq_eq_zero_iff.1 hval)

/-- Norm-one conjugate inverse formula in `ASExt c₀`: `x⁻¹ = ⟨x.fst + x.snd, x.snd⟩`. -/
theorem asExt_inv_of_norm_one {F : Type*} [Field F] [Fintype F] [CharP F 2] {c₀ : F}
    (hc₀ : ∀ u : F, u ^ 2 + u + c₀ ≠ 0) [instAS : Field (ASExt c₀)]
    (hAS : instAS = asExtField hc₀) (x : ASExt c₀) (hnm : normAS c₀ (x.fst, x.snd) = 1) :
    x⁻¹ = ⟨x.fst + x.snd, x.snd⟩ := by
  subst hAS
  change asInv x = ⟨x.fst + x.snd, x.snd⟩
  simp [asInv, hnm]

/-- Key characteristic-`2` trace factorization identity on `μ_{q+1}`:
`x.snd^2 + c * x.snd * y.snd + y.snd^2 + c^2 = ((x * y).snd + c) * ((x * y⁻¹).snd + c)`. -/
theorem mu_trace_identity {F : Type*} [Field F] [Fintype F] [CharP F 2] {c₀ : F}
    (hc₀ : ∀ u : F, u ^ 2 + u + c₀ ≠ 0) [instAS : Field (ASExt c₀)]
    (hAS : instAS = asExtField hc₀) (x y : ASExt c₀)
    (hx : normAS c₀ (x.fst, x.snd) = 1) (hy : normAS c₀ (y.fst, y.snd) = 1) (c : F) :
    x.snd ^ 2 + c * x.snd * y.snd + y.snd ^ 2 + c ^ 2 =
      ((x * y).snd + c) * ((x * y⁻¹).snd + c) := by
  have hinv_y : y⁻¹ = ⟨y.fst + y.snd, y.snd⟩ := asExt_inv_of_norm_one hc₀ hAS y hy
  have hmul : ∀ a b : ASExt c₀, (a * b).snd = a.fst * b.snd + a.snd * b.fst + a.snd * b.snd := by
    subst hAS; intro a b; rfl
  have hs1 : (x * y).snd = x.fst * y.snd + x.snd * y.fst + x.snd * y.snd := hmul x y
  have hs2 : (x * y⁻¹).snd = x.fst * y.snd + x.snd * y.fst := by
    rw [hmul x y⁻¹, hinv_y]
    dsimp only
    calc x.fst * y.snd + x.snd * (y.fst + y.snd) + x.snd * y.snd
        = x.fst * y.snd + x.snd * y.fst + (x.snd * y.snd + x.snd * y.snd) := by ring
      _ = x.fst * y.snd + x.snd * y.fst + 0 := by rw [CharTwo.add_self_eq_zero]
      _ = x.fst * y.snd + x.snd * y.fst := add_zero _
  have hx' : x.fst ^ 2 + x.fst * x.snd = 1 + c₀ * x.snd ^ 2 := by
    have h1 : normAS c₀ (x.fst, x.snd) = 1 := hx
    simp only [normAS] at h1
    calc x.fst ^ 2 + x.fst * x.snd
        = (x.fst ^ 2 + x.fst * x.snd + c₀ * x.snd ^ 2) + c₀ * x.snd ^ 2 := by
            rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = 1 + c₀ * x.snd ^ 2 := by rw [h1]
  have hy' : y.fst ^ 2 + y.fst * y.snd = 1 + c₀ * y.snd ^ 2 := by
    have h1 : normAS c₀ (y.fst, y.snd) = 1 := hy
    simp only [normAS] at h1
    calc y.fst ^ 2 + y.fst * y.snd
        = (y.fst ^ 2 + y.fst * y.snd + c₀ * y.snd ^ 2) + c₀ * y.snd ^ 2 := by
            rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = 1 + c₀ * y.snd ^ 2 := by rw [h1]
  have h2 : (2 : F) = 0 := by rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
  have hadd : (x * y).snd + (x * y⁻¹).snd = x.snd * y.snd := by
    rw [hs1, hs2]
    calc x.fst * y.snd + x.snd * y.fst + x.snd * y.snd + (x.fst * y.snd + x.snd * y.fst)
        = (x.fst * y.snd + x.fst * y.snd) + (x.snd * y.fst + x.snd * y.fst) + x.snd * y.snd := by ring
      _ = 0 + 0 + x.snd * y.snd := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero]
      _ = x.snd * y.snd := by simp
  have hprod : (x * y).snd * (x * y⁻¹).snd = x.snd ^ 2 + y.snd ^ 2 := by
    rw [hs1, hs2]
    calc (x.fst * y.snd + x.snd * y.fst + x.snd * y.snd) * (x.fst * y.snd + x.snd * y.fst)
        = (x.fst ^ 2 + x.fst * x.snd) * y.snd ^ 2 + (y.fst ^ 2 + y.fst * y.snd) * x.snd ^ 2 +
            (2 : F) * (x.fst * x.snd * y.fst * y.snd) := by ring
      _ = (1 + c₀ * x.snd ^ 2) * y.snd ^ 2 + (1 + c₀ * y.snd ^ 2) * x.snd ^ 2 +
            0 * (x.fst * x.snd * y.fst * y.snd) := by rw [hx', hy', h2]
      _ = (y.snd ^ 2 + x.snd ^ 2) + (c₀ * x.snd ^ 2 * y.snd ^ 2 + c₀ * x.snd ^ 2 * y.snd ^ 2) := by ring
      _ = x.snd ^ 2 + y.snd ^ 2 := by rw [CharTwo.add_self_eq_zero, add_zero, add_comm]
  exact (calc ((x * y).snd + c) * ((x * y⁻¹).snd + c)
      = (x * y).snd * (x * y⁻¹).snd + c * ((x * y).snd + (x * y⁻¹).snd) + c ^ 2 := by ring
    _ = (x.snd ^ 2 + y.snd ^ 2) + c * (x.snd * y.snd) + c ^ 2 := by rw [hprod, hadd]
    _ = x.snd ^ 2 + c * x.snd * y.snd + y.snd ^ 2 + c ^ 2 := by ring).symm

/-- Two norm-one elements in `ASExt c₀` have equal `snd` coordinate iff they are equal or
inverses. -/
theorem asExt_snd_eq_iff {F : Type*} [Field F] [Fintype F] [CharP F 2] {c₀ : F}
    (hc₀ : ∀ u : F, u ^ 2 + u + c₀ ≠ 0) [instAS : Field (ASExt c₀)]
    (hAS : instAS = asExtField hc₀) (x y : ASExt c₀)
    (hx : normAS c₀ (x.fst, x.snd) = 1) (hy : normAS c₀ (y.fst, y.snd) = 1) :
    x.snd = y.snd ↔ x = y ∨ x = y⁻¹ := by
  have hinv_y : y⁻¹ = ⟨y.fst + y.snd, y.snd⟩ := asExt_inv_of_norm_one hc₀ hAS y hy
  constructor
  · intro hs
    have h1 : normAS c₀ (x.fst, y.snd) = normAS c₀ (y.fst, y.snd) := by
      calc normAS c₀ (x.fst, y.snd) = normAS c₀ (x.fst, x.snd) := by rw [hs]
        _ = 1 := hx
        _ = normAS c₀ (y.fst, y.snd) := hy.symm
    simp only [normAS] at h1
    have h0 : (x.fst + y.fst) * (x.fst + y.fst + y.snd) = 0 := by
      have h2 : (2 : F) = 0 := by rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
      calc (x.fst + y.fst) * (x.fst + y.fst + y.snd)
          = (x.fst ^ 2 + x.fst * y.snd + c₀ * y.snd ^ 2) + (y.fst ^ 2 + y.fst * y.snd + c₀ * y.snd ^ 2) +
              (2 : F) * (x.fst * y.fst - c₀ * y.snd ^ 2) := by ring
        _ = (y.fst ^ 2 + y.fst * y.snd + c₀ * y.snd ^ 2) + (y.fst ^ 2 + y.fst * y.snd + c₀ * y.snd ^ 2) +
              0 * (x.fst * y.fst - c₀ * y.snd ^ 2) := by rw [h1, h2]
        _ = 0 := by rw [CharTwo.add_self_eq_zero, zero_mul, add_zero]
    rcases mul_eq_zero.1 h0 with ha | hb
    · left
      refine ASExt.ext ?_ hs
      calc x.fst = (x.fst + y.fst) + y.fst := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        _ = 0 + y.fst := by rw [ha]
        _ = y.fst := zero_add _
    · right
      rw [hinv_y]
      refine ASExt.ext ?_ hs
      calc x.fst = (x.fst + y.fst + y.snd) + (y.fst + y.snd) := by
            calc x.fst = x.fst + ((y.fst + y.fst) + (y.snd + y.snd)) := by
                  rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, add_zero]
              _ = (x.fst + y.fst + y.snd) + (y.fst + y.snd) := by ring
        _ = 0 + (y.fst + y.snd) := by rw [hb]
        _ = y.fst + y.snd := zero_add _
  · rintro (rfl | rfl)
    · rfl
    · rw [hinv_y]

/-- Characterization of `k ∈ (μ_{q+1} \ {1}).snd` via `asTrace F k⁻¹ = 1`. -/
theorem asTrace_inv_eq_one_iff_mem_mu {F : Type*} [Field F] [Fintype F] [CharP F 2] {c₀ : F}
    (hc₀ : ∀ u : F, u ^ 2 + u + c₀ ≠ 0) [instAS : Field (ASExt c₀)]
    (hAS : instAS = asExtField hc₀) (k : F) :
    (k ≠ 0 ∧ asTrace F k⁻¹ ≠ 0) ↔
      ∃ x : ASExt c₀, normAS c₀ (x.fst, x.snd) = 1 ∧ x ≠ 1 ∧ x.snd = k := by
  have hc₀_tr : asTrace F c₀ ≠ 0 := fun h0 => by
    obtain ⟨u, hu⟩ := (asTrace_eq_zero_iff c₀).1 h0
    exact hc₀ u (by rw [hu, CharTwo.add_self_eq_zero])
  have hZ2 : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a + b = 0 := by decide
  constructor
  · rintro ⟨hk0, hktr⟩
    have hsq_tr : asTrace F (k⁻¹ ^ 2) ≠ 0 := by rwa [asTrace_sq]
    have hsum_tr : asTrace F (k⁻¹ ^ 2 + c₀) = 0 := by
      rw [map_add]
      exact hZ2 _ _ hsq_tr hc₀_tr
    obtain ⟨u, hu⟩ := (asTrace_eq_zero_iff _).1 hsum_tr
    let x : ASExt c₀ := ⟨u * k, k⟩
    refine ⟨x, ?_, fun hx1 => ?_, rfl⟩
    · simp only [normAS, x]
      calc (u * k) ^ 2 + (u * k) * k + c₀ * k ^ 2
          = k ^ 2 * (u ^ 2 + u + c₀) := by ring
        _ = k ^ 2 * (k⁻¹ ^ 2 + c₀ + c₀) := by rw [hu]
        _ = k ^ 2 * (k⁻¹ ^ 2 + 0) := by rw [add_assoc, CharTwo.add_self_eq_zero]
        _ = (k * k⁻¹) ^ 2 := by ring
        _ = 1 ^ 2 := by rw [mul_inv_cancel₀ hk0]
        _ = 1 := one_pow 2
    · have h1 : (1 : ASExt c₀) = ⟨1, 0⟩ := by subst hAS; rfl
      rw [h1] at hx1
      exact hk0 (congrArg ASExt.snd hx1)
  · rintro ⟨x, hx_nm, hx1, rfl⟩
    have hk0 : x.snd ≠ 0 := fun hs0 => by
      have hx2 : x.fst ^ 2 = 1 := by
        have h := hx_nm
        simp only [normAS, hs0] at h
        simpa using h
      have hfst1 : x.fst = 1 := by
        have hsq0 : (x.fst - 1) ^ 2 = 0 := by
          have h2 : (2 : F) = 0 := by rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
          calc (x.fst - 1) ^ 2 = x.fst ^ 2 - (2 : F) * x.fst + 1 := by ring
            _ = x.fst ^ 2 - 0 * x.fst + 1 := by rw [h2]
            _ = 1 + 1 := by rw [hx2]; ring
            _ = 0 := CharTwo.add_self_eq_zero 1
        exact sub_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
      have h1 : (1 : ASExt c₀) = ⟨1, 0⟩ := by subst hAS; rfl
      exact hx1 (by rw [h1]; exact ASExt.ext hfst1 hs0)
    refine ⟨hk0, fun h0 => ?_⟩
    have hu : (x.fst / x.snd) ^ 2 + (x.fst / x.snd) = x.snd⁻¹ ^ 2 + c₀ := by
      have h := hx_nm
      simp only [normAS] at h
      have hdiv : (x.fst ^ 2 + x.fst * x.snd + c₀ * x.snd ^ 2) / x.snd ^ 2 = 1 / x.snd ^ 2 :=
        congrArg (· / x.snd ^ 2) h
      have hq : (x.fst / x.snd) ^ 2 + (x.fst / x.snd) + c₀ = x.snd⁻¹ ^ 2 := by
        field_simp [hk0] at hdiv ⊢
        exact hdiv
      calc (x.fst / x.snd) ^ 2 + x.fst / x.snd
          = ((x.fst / x.snd) ^ 2 + x.fst / x.snd + c₀) + c₀ := by
              rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        _ = x.snd⁻¹ ^ 2 + c₀ := by rw [hq]
    have htr0 : asTrace F (x.snd⁻¹ ^ 2 + c₀) = 0 := (asTrace_eq_zero_iff _).2 ⟨x.fst / x.snd, hu⟩
    rw [map_add, asTrace_sq, h0, zero_add] at htr0
    exact hc₀_tr htr0

end MUExtensionAndCharacters

section FibersAndAlgebraicIdentities

/-- Orthogonal complement decomposition along a non-isotropic pair `(e, f)` with `Q(e) = 1`
and `B(e, f) = 1`: `V ≃ₗ[F] (F × F) × perpSubmodule qs e f`. -/
noncomputable def anisoSplitEquiv {F V : Type*} [Field F] [CharP F 2]
    [AddCommGroup V] [Module F V] (qs : Char2QuadSpace F V) (e f : V)
    (hef : qs.B e f = 1) :
    V ≃ₗ[F] (F × F) × perpSubmodule qs e f :=
  let projPerp : V →ₗ[F] V :=
    { toFun := fun v => v + qs.B f v • e + qs.B e v • f
      map_add' := fun u v => by simp only [qs.B_add_right, add_smul]; module
      map_smul' := fun c v => by simp only [qs.B_smul_right, smul_add, smul_smul, RingHom.id_apply] }
  have hmem : ∀ v, projPerp v ∈ perpSubmodule qs e f := fun v => by
    refine ⟨?_, ?_⟩
    · change qs.B e (v + qs.B f v • e + qs.B e v • f) = 0
      simp only [qs.B_add_right, qs.B_smul_right, qs.B_self, hef, mul_zero, mul_one, add_zero]
      exact CharTwo.add_self_eq_zero _
    · change qs.B f (v + qs.B f v • e + qs.B e v • f) = 0
      have hfe : qs.B f e = 1 := by rw [qs.B_symm, hef]
      simp only [qs.B_add_right, qs.B_smul_right, qs.B_self, hfe, mul_zero, mul_one, add_zero]
      exact CharTwo.add_self_eq_zero _
  { toFun := fun v => ((qs.B f v, qs.B e v), ⟨projPerp v, hmem v⟩)
    invFun := fun p => p.1.1 • e + p.1.2 • f + p.2.1
    map_add' := fun u v =>
      Prod.ext (Prod.ext (qs.B_add_right _ _ _) (qs.B_add_right _ _ _)) (Subtype.ext (projPerp.map_add u v))
    map_smul' := fun c v =>
      Prod.ext (Prod.ext (qs.B_smul_right _ _ _) (qs.B_smul_right _ _ _))
        (Subtype.ext (by simp only [RingHom.id_apply]; exact projPerp.map_smul c v))
    left_inv := fun v => by
      dsimp only [projPerp, LinearMap.coe_mk, AddHom.coe_mk]
      have h2F : (2 : F) = 0 := by rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
      calc qs.B f v • e + qs.B e v • f + (v + qs.B f v • e + qs.B e v • f)
          = v + ((qs.B f v • e + qs.B f v • e) + (qs.B e v • f + qs.B e v • f)) := by module
        _ = v + (0 + 0) := by
            rw [← two_smul F, ← two_smul F, smul_smul, smul_smul, h2F, zero_mul, zero_mul, zero_smul, zero_smul]
        _ = v := by simp
    right_inv := fun ⟨⟨a, b⟩, ⟨v', hv'e, hv'f⟩⟩ => by
      have hv'e' : qs.B e v' = 0 := hv'e
      have hv'f' : qs.B f v' = 0 := hv'f
      have hfe : qs.B f e = 1 := by rw [qs.B_symm, hef]
      ext <;> dsimp only [projPerp, LinearMap.coe_mk, AddHom.coe_mk]
      · simp [qs.B_add_right, qs.B_smul_right, qs.B_self, hfe, hv'f']
      · simp [qs.B_add_right, qs.B_smul_right, qs.B_self, hef, hv'e']
      · have hBf : qs.B f (a • e + b • f + v') = a := by
          simp [qs.B_add_right, qs.B_smul_right, qs.B_self, hfe, hv'f']
        have hBe : qs.B e (a • e + b • f + v') = b := by
          simp [qs.B_add_right, qs.B_smul_right, qs.B_self, hef, hv'e']
        rw [hBf, hBe]
        calc a • e + b • f + v' + a • e + b • f
            = v' + ((a • e + a • e) + (b • f + b • f)) := by module
          _ = v' + (0 + 0) := by
              rw [← add_smul, ← add_smul, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero,
                zero_smul, zero_smul]
          _ = v' := by simp }

theorem anisoSplitEquiv_Q {F V : Type*} [Field F] [CharP F 2]
    [AddCommGroup V] [Module F V] (qs : Char2QuadSpace F V) (e f : V)
    (heQ : qs.Q e = 1) (hef : qs.B e f = 1) (a b : F) (v' : perpSubmodule qs e f) :
    qs.Q (a • e + b • f + v'.1) = a ^ 2 + a * b + qs.Q f * b ^ 2 + qs.Q v'.1 := by
  rw [qs.polar, qs.polar, qs.Q_smul, qs.Q_smul, heQ, mul_one, qs.B_smul_left, qs.B_smul_right,
    hef, mul_one, qs.B_add_left, qs.B_smul_left, qs.B_smul_left, v'.2.1, v'.2.2, mul_zero, mul_zero,
    add_zero, add_zero]
  ring

theorem anisoSplitEquiv_nondeg {F V : Type*} [Field F] [CharP F 2]
    [AddCommGroup V] [Module F V] (qs : Char2QuadSpace F V)
    (hB : ∀ u, (∀ v, qs.B u v = 0) → u = 0) (e f : V) (hef : qs.B e f = 1) :
    ∀ u : perpSubmodule qs e f, (∀ v : perpSubmodule qs e f, (restrictQuadSpace qs _).B u v = 0) →
      u = 0 := by
  intro u hu
  apply Subtype.ext
  apply hB u.1
  intro v
  let split := anisoSplitEquiv qs e f hef
  have hv_eq : v = (split v).1.1 • e + (split v).1.2 • f + (split v).2.1 := (split.left_inv v).symm
  rw [hv_eq, qs.B_add_right, qs.B_add_right, qs.B_smul_right, qs.B_smul_right]
  have h1 : qs.B u.1 e = 0 := by rw [qs.B_symm]; exact u.2.1
  have h2 : qs.B u.1 f = 0 := by rw [qs.B_symm]; exact u.2.2
  rw [h1, h2, mul_zero, mul_zero, zero_add, zero_add]
  exact hu (split v).2

/-- Non-zero fiber cardinality `|{v : V // Q v = d}| = q^{2n-1} - ε q^{n-1}` from the
`Q = 0` count on any `2n`-dimensional `Char2QuadSpace`. -/
theorem card_quad_fiber_of_Q0 {F V : Type*} [Field F] [CharP F 2] [Fintype F]
    [AddCommGroup V] [Module F V] [Finite V]
    (qs : Char2QuadSpace F V) {n : ℕ} (hn : 1 ≤ n) (hdim : Module.finrank F V = 2 * n)
    {ε : ℤ} (hQ0 : (Nat.card {v : V // qs.Q v = 0} : ℤ) =
      (Fintype.card F : ℤ) ^ (2 * n - 1) + ε * ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (n - 1))
    {d : F} (hd : d ≠ 0) :
    (Nat.card {v : V // qs.Q v = d} : ℤ) =
      (Fintype.card F : ℤ) ^ (2 * n - 1) - ε * (Fintype.card F : ℤ) ^ (n - 1) := by
  let _instFV : Fintype V := Fintype.ofFinite V
  have hscale : ∀ c : F, c ≠ 0 →
      Nat.card {v : V // qs.Q v = c} = Nat.card {v : V // qs.Q v = d} := by
    intro c hc
    obtain ⟨a₀, ha₀⟩ := (sq_bijective_char2 (F := F)).2 (c / d)
    dsimp only at ha₀
    have ha₀_ne : a₀ ≠ 0 := fun h0 => hc (by
      have hcd : c / d = 0 := by rw [← ha₀, h0, zero_pow (by decide)]
      exact (div_eq_zero_iff.1 hcd).resolve_right hd)
    refine Nat.card_congr
      { toFun := fun ⟨v, hv⟩ => ⟨a₀⁻¹ • v, by
          rw [qs.Q_smul, hv, inv_pow, ha₀]
          calc (c / d)⁻¹ * c = d * (c⁻¹ * c) := by rw [inv_div, div_eq_mul_inv]; ring
            _ = d * 1 := by rw [inv_mul_cancel₀ hc]
            _ = d := mul_one d⟩
        invFun := fun ⟨v, hv⟩ => ⟨a₀ • v, by
          rw [qs.Q_smul, hv, ha₀, div_mul_cancel₀ _ hd]⟩
        left_inv := fun ⟨v, _⟩ => Subtype.ext (by dsimp only; rw [smul_smul, mul_inv_cancel₀ ha₀_ne, one_smul])
        right_inv := fun ⟨v, _⟩ => Subtype.ext (by dsimp only; rw [smul_smul, inv_mul_cancel₀ ha₀_ne, one_smul]) }
  have hpart : V ≃ {v : V // qs.Q v = 0} ⊕ Σ c : {c : F // c ≠ 0}, {v : V // qs.Q v = c.1} :=
    { toFun := fun v => if h0 : qs.Q v = 0 then .inl ⟨v, h0⟩ else .inr ⟨⟨qs.Q v, h0⟩, ⟨v, rfl⟩⟩
      invFun := fun x => match x with
        | .inl ⟨v, _⟩ => v
        | .inr ⟨_, ⟨v, _⟩⟩ => v
      left_inv := fun v => by by_cases h0 : qs.Q v = 0 <;> simp [h0]
      right_inv := fun x => by
        rcases x with ⟨v, hv⟩ | ⟨⟨c, hc⟩, ⟨v, hv⟩⟩
        · simp [hv]
        · have hne : qs.Q v ≠ 0 := hv ▸ hc
          dsimp only
          rw [dite_eq_right hne]
          exact congrArg Sum.inr (Sigma.ext (Subtype.ext hv)
            ((Subtype.heq_iff_coe_eq (fun w => by simp [hv])).2 rfl)) }
  have hcard := Fintype.card_congr hpart
  rw [Fintype.card_sum, Fintype.card_sigma, Module.card_eq_pow_finrank (K := F) (V := V), hdim] at hcard
  have hsum : (∑ c : {c : F // c ≠ 0}, Fintype.card {v : V // qs.Q v = c.1}) =
      (Fintype.card F - 1) * Fintype.card {v : V // qs.Q v = d} := by
    have hconst : ∀ c : {c : F // c ≠ 0},
        Fintype.card {v : V // qs.Q v = c.1} = Fintype.card {v : V // qs.Q v = d} := fun c => by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact hscale c.1 c.2
    simp_rw [hconst, Finset.sum_const, smul_eq_mul]
    congr 1
    simp
  rw [hsum, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hcard
  have hZ := congrArg (Nat.cast (R := ℤ)) hcard
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.cast_pow, Nat.cast_add, Nat.cast_mul,
    Nat.cast_sub hq1, Nat.cast_one] at hZ
  rw [Nat.card_eq_fintype_card] at hQ0 ⊢
  rw [hQ0] at hZ
  have hpow : (Fintype.card F : ℤ) ^ (2 * n) =
      (Fintype.card F : ℤ) * (Fintype.card F : ℤ) ^ (2 * n - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [hpow] at hZ
  have hq_ne : (Fintype.card F : ℤ) - 1 ≠ 0 := by
    have := Fintype.one_lt_card (α := F); omega
  exact mul_left_cancel₀ hq_ne (by linarith)

/-- `Q = 0` cardinality on `V' = perpSubmodule qs e f` when `Q(e) = 1, B(e, f) = 1`. -/
theorem aniso_perp_Q0_card {F V : Type*} [Field F] [CharP F 2] [Fintype F]
    [AddCommGroup V] [Module F V] [Finite V]
    (qs : Char2QuadSpace F V) {n : ℕ} (hn : 1 ≤ n) (hdim : Module.finrank F V = 2 * n)
    {ε : ℤ} (hQ0 : (Nat.card {v : V // qs.Q v = 0} : ℤ) =
      (Fintype.card F : ℤ) ^ (2 * n - 1) + ε * ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (n - 1))
    (e f : V) (huQ : qs.Q e = 1) (hef : qs.B e f = 1) :
    let V' := perpSubmodule qs e f
    let qs' := restrictQuadSpace qs V'
    Module.finrank F V' = 2 * n - 2 ∧
      (if _hn1 : n = 1 then
        (Nat.card {v' : V' // qs'.Q v' = 0} : ℤ) = 1 ∧ ε = charTwoSign (asTrace F) (qs.Q f)
       else
        (Nat.card {v' : V' // qs'.Q v' = 0} : ℤ) =
          (Fintype.card F : ℤ) ^ (2 * (n - 1) - 1) +
            (ε * charTwoSign (asTrace F) (qs.Q f)) * ((Fintype.card F : ℤ) - 1) *
              (Fintype.card F : ℤ) ^ ((n - 1) - 1)) := by
  intro V' qs'
  let _instFV : Fintype V := Fintype.ofFinite V
  let split := anisoSplitEquiv qs e f hef
  have hdimV' : Module.finrank F V' = 2 * n - 2 := by
    have h1 : Module.finrank F ((F × F) × V') = Module.finrank F V := by
      simpa using (LinearEquiv.finrank_eq split).symm
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, hdim] at h1
    omega
  refine ⟨hdimV', ?_⟩
  let c := qs.Q f
  let tr := asTrace F
  have hhyper_case : ∀ α : F, α ^ 2 + α = c →
      let f' := f + α • e
      let e' := e + f'
      qs.Q e' = 0 ∧ qs.Q f' = 0 ∧ qs.B e' f' = 1 ∧ perpSubmodule qs e' f' = V' := by
    intro α hα
    dsimp only
    have hf'Q : qs.Q (f + α • e) = 0 := by
      rw [qs.polar, qs.Q_smul, huQ, mul_one, qs.B_smul_right, qs.B_symm f e, hef, mul_one,
        add_assoc, hα, CharTwo.add_self_eq_zero]
    have hef' : qs.B e (f + α • e) = 1 := by
      rw [qs.B_add_right, qs.B_smul_right, qs.B_self, mul_zero, add_zero, hef]
    have he'Q : qs.Q (e + (f + α • e)) = 0 := by
      rw [qs.polar, huQ, hf'Q, add_zero, hef']
      exact CharTwo.add_self_eq_zero 1
    have he'f' : qs.B (e + (f + α • e)) (f + α • e) = 1 := by
      rw [qs.B_add_left, hef', qs.B_self, add_zero]
    refine ⟨he'Q, hf'Q, he'f', ?_⟩
    ext v
    change (qs.B (e + (f + α • e)) v = 0 ∧ qs.B (f + α • e) v = 0) ↔ (qs.B e v = 0 ∧ qs.B f v = 0)
    have hBf' : qs.B (f + α • e) v = qs.B f v + α * qs.B e v := by
      rw [qs.B_add_left, qs.B_smul_left]
    have hBe' : qs.B (e + (f + α • e)) v = qs.B e v + qs.B (f + α • e) v :=
      qs.B_add_left _ _ _
    constructor
    · rintro ⟨h1, h2⟩
      have hBe : qs.B e v = 0 := by rw [h2, add_zero] at hBe'; exact hBe' ▸ h1
      have hBf : qs.B f v = 0 := by rw [hBe, mul_zero, add_zero] at hBf'; exact hBf' ▸ h2
      exact ⟨hBe, hBf⟩
    · rintro ⟨hBe, hBf⟩
      have hBf'0 : qs.B (f + α • e) v = 0 := by rw [hBf', hBe, hBf, mul_zero, add_zero]
      exact ⟨by rw [hBe', hBe, hBf'0, add_zero], hBf'0⟩
  by_cases hn1 : n = 1
  · subst hn1
    rw [dite_eq_left rfl]
    have hV'_triv : Fintype.card V' = 1 := by
      rw [Module.card_eq_pow_finrank (K := F) (V := V'), hdimV', show 2 * 1 - 2 = 0 by rfl, pow_zero]
    have hsub : Subsingleton V' := Fintype.card_le_one_iff_subsingleton.mp (by rw [hV'_triv])
    have heqU : {v' : V' // qs'.Q v' = 0} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun () => ⟨0, by simpa using qs'.Q_smul 0 0⟩
        left_inv := fun ⟨_, _⟩ => Subtype.ext (Subsingleton.elim _ _)
        right_inv := fun () => rfl }
    have hcard1 : (Nat.card {v' : V' // qs'.Q v' = 0} : ℤ) = 1 := by
      rw [Nat.card_congr heqU, (Nat.card_unique : Nat.card Unit = 1), Nat.cast_one]
    refine ⟨hcard1, ?_⟩
    by_cases hc_tr : tr c = 0
    · have hsign : charTwoSign tr c = 1 := by simp [charTwoSign, hc_tr]
      rw [hsign]
      obtain ⟨α, hα⟩ := (asTrace_eq_zero_iff c).1 hc_tr
      obtain ⟨he'Q, hf'Q, he'f', hperp⟩ := hhyper_case α hα
      let f' := f + α • e
      let e' := e + f'
      have hhyp := hyperbolicPerp_Q0_card qs (le_refl 1) hdim e' f' he'Q hf'Q he'f'
      have hsub_p : Fintype.card (perpSubmodule qs e' f') = 1 := by
        rw [Module.card_eq_pow_finrank (K := F), hhyp.1, show 2 * 1 - 2 = 0 by rfl, pow_zero]
      have hsub' : Subsingleton (perpSubmodule qs e' f') :=
        Fintype.card_le_one_iff_subsingleton.mp (by rw [hsub_p])
      have heqU' : {v' : perpSubmodule qs e' f' // qs.Q v'.1 = 0} ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun () => ⟨0, by simpa using qs.Q_smul 0 0⟩
          left_inv := fun ⟨_, _⟩ => Subtype.ext (Subsingleton.elim _ _)
          right_inv := fun () => rfl }
      have hc1 : (Nat.card {v' : perpSubmodule qs e' f' // qs.Q v'.1 = 0} : ℤ) = 1 := by
        rw [Nat.card_congr heqU', (Nat.card_unique : Nat.card Unit = 1), Nat.cast_one]
      have hQ0_1 : (Nat.card {v : V // qs.Q v = 0} : ℤ) =
          (Fintype.card F : ℤ) + ε * ((Fintype.card F : ℤ) - 1) := by
        simpa only [show 2 * 1 - 1 = 1 by rfl, pow_one, Nat.sub_self, pow_zero, mul_one] using hQ0
      have hQ0_2 : (Nat.card {v : V // qs.Q v = 0} : ℤ) =
          (Fintype.card F : ℤ) + ((Fintype.card F : ℤ) - 1) := by
        have := hhyp.2
        rw [hc1, mul_one, show 2 * 1 - 2 = 0 by rfl, pow_zero, mul_one] at this
        exact this
      have hq_ne : (Fintype.card F : ℤ) - 1 ≠ 0 := by
        have := Fintype.one_lt_card (α := F); omega
      exact sub_eq_zero.1 ((mul_eq_zero.1 (by linarith)).resolve_right hq_ne)
    · have hsign : charTwoSign tr c = -1 := by simp [charTwoSign, hc_tr]
      rw [hsign]
      have hc_irred : ∀ x : F, x ^ 2 + x + c ≠ 0 := fun x hx => hc_tr ((asTrace_eq_zero_iff c).2
        ⟨x, by
          calc x ^ 2 + x = (x ^ 2 + x) + (c + c) := by rw [CharTwo.add_self_eq_zero, add_zero]
            _ = (x ^ 2 + x + c) + c := by ring
            _ = 0 + c := by rw [hx]
            _ = c := zero_add c⟩)
      have hbij0 : {v : V // qs.Q v = 0} ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun () => ⟨0, by simpa using qs.Q_smul 0 0⟩
          left_inv := fun ⟨v, hvQ⟩ => Subtype.ext (by
            have hsp : v = (split v).1.1 • e + (split v).1.2 • f + (split v).2.1 := (split.left_inv v).symm
            have hv'0 : (split v).2 = 0 := Subsingleton.elim _ _
            have hQ := anisoSplitEquiv_Q qs e f huQ hef (split v).1.1 (split v).1.2 (split v).2
            rw [← hsp, hvQ, hv'0, ZeroMemClass.coe_zero, show qs.Q (0 : V) = 0 by simpa using qs.Q_smul 0 0,
              add_zero] at hQ
            have hnm : normAS c ((split v).1.1, (split v).1.2) = 0 := by simpa [normAS, c] using hQ.symm
            have hp0 : ((split v).1.1, (split v).1.2) = (0, 0) := (normAS_eq_zero_iff hc_irred _).1 hnm
            have hp1 : (split v).1.1 = 0 := congrArg Prod.fst hp0
            have hp2 : (split v).1.2 = 0 := congrArg Prod.snd hp0
            dsimp only
            rw [hsp, hp1, hp2, hv'0]; simp)
          right_inv := fun () => rfl }
      have hQ0_eq1 : (Nat.card {v : V // qs.Q v = 0} : ℤ) = 1 := by
        rw [Nat.card_congr hbij0, (Nat.card_unique : Nat.card Unit = 1), Nat.cast_one]
      have hQ0_1 : (Nat.card {v : V // qs.Q v = 0} : ℤ) =
          (Fintype.card F : ℤ) + ε * ((Fintype.card F : ℤ) - 1) := by
        simpa only [show 2 * 1 - 1 = 1 by rfl, pow_one, Nat.sub_self, pow_zero, mul_one] using hQ0
      have hq_ne : (Fintype.card F : ℤ) - 1 ≠ 0 := by
        have := Fintype.one_lt_card (α := F); omega
      have hmul : (ε + 1) * ((Fintype.card F : ℤ) - 1) = 0 := by linarith
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 hmul).resolve_right hq_ne)
  · rw [dite_eq_right hn1]
    have hn2 : 2 ≤ n := by omega
    by_cases hc_tr : tr c = 0
    · have hsign : charTwoSign tr c = 1 := by simp [charTwoSign, hc_tr]
      rw [hsign, mul_one]
      obtain ⟨α, hα⟩ := (asTrace_eq_zero_iff c).1 hc_tr
      obtain ⟨he'Q, hf'Q, he'f', hperp⟩ := hhyper_case α hα
      let f' := f + α • e
      let e' := e + f'
      have heqv_p : {v' : perpSubmodule qs e' f' // qs.Q v'.1 = 0} ≃ {v' : V' // qs'.Q v' = 0} :=
        { toFun := fun ⟨v', hv'⟩ => ⟨⟨v'.1, hperp ▸ v'.2⟩, hv'⟩
          invFun := fun ⟨v', hv'⟩ => ⟨⟨v'.1, hperp.symm ▸ v'.2⟩, hv'⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      have hhyp := hyperbolicPerp_Q0_card qs (by omega) hdim e' f' he'Q hf'Q he'f'
      rw [← Nat.card_congr heqv_p]
      have hq0 : (Fintype.card F : ℤ) ≠ 0 := by
        have := Fintype.one_lt_card (α := F); omega
      have h1 : (Fintype.card F : ℤ) ^ (2 * n - 1) =
          (Fintype.card F : ℤ) * (Fintype.card F : ℤ) ^ (2 * n - 2) := by
        rw [← pow_succ']; congr 1; omega
      have h2 : (Fintype.card F : ℤ) ^ (2 * n - 2) =
          (Fintype.card F : ℤ) * (Fintype.card F : ℤ) ^ (2 * (n - 1) - 1) := by
        rw [← pow_succ']; congr 1; omega
      have h3 : (Fintype.card F : ℤ) ^ (n - 1) =
          (Fintype.card F : ℤ) * (Fintype.card F : ℤ) ^ ((n - 1) - 1) := by
        rw [← pow_succ']; congr 1; omega
      apply mul_left_cancel₀ hq0
      have hmul_eq := hhyp.2
      rw [hQ0, h1, h2, h3] at hmul_eq
      linarith
    · have hsign : charTwoSign tr c = -1 := by simp [charTwoSign, hc_tr]
      rw [hsign, mul_neg_one]
      have hc_irred : ∀ x : F, x ^ 2 + x + c ≠ 0 := fun x hx => hc_tr ((asTrace_eq_zero_iff c).2
        ⟨x, by
          calc x ^ 2 + x = (x ^ 2 + x) + (c + c) := by rw [CharTwo.add_self_eq_zero, add_zero]
            _ = (x ^ 2 + x + c) + c := by ring
            _ = 0 + c := by rw [hx]
            _ = c := zero_add c⟩)
      have hpart0 : {v : V // qs.Q v = 0} ≃
          {v' : V' // qs'.Q v' = 0} ⊕
            Σ r : {r : F // r ≠ 0}, {p : F × F // normAS c p = r.1} × {v' : V' // qs'.Q v' = r.1} :=
        { toFun := fun ⟨v, hvQ⟩ =>
            let p := (split v).1
            let v' := (split v).2
            have hsp : v = p.1 • e + p.2 • f + v'.1 := (split.left_inv v).symm
            have hQ : normAS c p + qs'.Q v' = 0 := by
              have := anisoSplitEquiv_Q qs e f huQ hef p.1 p.2 v'
              rw [← hsp, hvQ] at this
              simpa [normAS, c, qs', restrictQuadSpace] using this.symm
            if h0 : normAS c p = 0 then
              .inl ⟨v', by rw [h0, zero_add] at hQ; exact hQ⟩
            else
              .inr ⟨⟨normAS c p, h0⟩, ⟨p, rfl⟩, ⟨v', by
                calc qs'.Q v' = normAS c p + (normAS c p + qs'.Q v') := by
                      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
                  _ = normAS c p + 0 := by rw [hQ]
                  _ = normAS c p := add_zero _⟩⟩
          invFun := fun x => match x with
            | .inl ⟨v', hv'⟩ => ⟨v'.1, show qs.Q v'.1 = 0 from hv'⟩
            | .inr ⟨⟨_, _⟩, ⟨p, hp⟩, ⟨v', hv'⟩⟩ =>
              ⟨p.1 • e + p.2 • f + v'.1, by
                rw [anisoSplitEquiv_Q qs e f huQ hef p.1 p.2 v']
                change normAS c p + qs'.Q v' = 0
                rw [hp, hv', CharTwo.add_self_eq_zero]⟩
          left_inv := fun ⟨v, _⟩ => Subtype.ext (by
            dsimp only
            by_cases h0 : normAS c (split v).1 = 0
            · simp only [h0, ↓reduceDIte]
              have hp0 : (split v).1 = (0, 0) := (normAS_eq_zero_iff hc_irred _).1 h0
              have hp1 : (split v).1.1 = 0 := congrArg Prod.fst hp0
              have hp2 : (split v).1.2 = 0 := congrArg Prod.snd hp0
              have hsp : v = (split v).1.1 • e + (split v).1.2 • f + (split v).2.1 :=
                (split.left_inv v).symm
              conv_rhs => rw [hsp, hp1, hp2]
              simp
            · simp only [h0, ↓reduceDIte]
              exact split.left_inv v)
          right_inv := fun x => by
            rcases x with ⟨v', hv'⟩ | ⟨⟨r, hr⟩, ⟨p, hp⟩, ⟨v', hv'⟩⟩
            · have hsp0 : split v'.1 = ((0, 0), v') := by
                have h0v : v'.1 = (0 : F) • e + (0 : F) • f + v'.1 := by simp
                conv_lhs => rw [h0v]
                exact split.right_inv ((0, 0), v')
              have hnm0 : normAS c (split v'.1).1 = 0 := by rw [hsp0]; simp [normAS]
              dsimp only
              rw [dite_eq_left hnm0]
              exact congrArg Sum.inl (Subtype.ext (show (split v'.1).2 = v' by rw [hsp0]))
            · have hsp : split (p.1 • e + p.2 • f + v'.1) = (p, v') :=
                split.right_inv (p, v')
              have hnm : normAS c (split (p.1 • e + p.2 • f + v'.1)).1 ≠ 0 := by
                rw [hsp, hp]; exact hr
              dsimp only
              rw [dite_eq_right hnm]
              have h_sigma_eq : ∀ {r' : F} (hr' : r' ≠ 0) (hr_eq : r' = r) {p' : F × F}
                  (hp' : normAS c p' = r') {v'' : V'} (hv'' : qs'.Q v'' = r'),
                  p' = p → v'' = v' →
                  (⟨⟨r', hr'⟩, (⟨p', hp'⟩, ⟨v'', hv''⟩)⟩ :
                    Σ s : {s : F // s ≠ 0}, {q : F × F // normAS c q = s.1} × {w' : V' // qs'.Q w' = s.1}) =
                    ⟨⟨r, hr⟩, (⟨p, hp⟩, ⟨v', hv'⟩)⟩ := by
                rintro _ _ rfl _ hp' _ hv'' rfl rfl; rfl
              exact congrArg Sum.inr (h_sigma_eq hnm (by rw [hsp, hp]) _ _ (by rw [hsp]) (by rw [hsp])) }
      let _instFV' : Fintype V' := Fintype.ofFinite V'
      have hc_p := Fintype.card_congr hpart0
      rw [Fintype.card_sum, Fintype.card_sigma] at hc_p
      have hsum_r : (∑ r : {r : F // r ≠ 0},
          Fintype.card ({p : F × F // normAS c p = r.1} × {v' : V' // qs'.Q v' = r.1})) =
          (Fintype.card F + 1) * (Fintype.card F ^ (2 * n - 2) - Fintype.card {v' : V' // qs'.Q v' = 0}) := by
        have hfib : ∀ r : {r : F // r ≠ 0},
            Fintype.card ({p : F × F // normAS c p = r.1} × {v' : V' // qs'.Q v' = r.1}) =
              (Fintype.card F + 1) * Fintype.card {v' : V' // qs'.Q v' = r.1} := fun r => by
          rw [Fintype.card_prod]
          congr 1
          rw [Fintype.card_subtype]
          exact card_normAS_fiber hc_irred r.2
        simp_rw [hfib, ← Finset.mul_sum]
        congr 1
        have hpart_V' : V' ≃ {v' : V' // qs'.Q v' = 0} ⊕ Σ r : {r : F // r ≠ 0},
            {v' : V' // qs'.Q v' = r.1} :=
          { toFun := fun v' => if h0 : qs'.Q v' = 0 then .inl ⟨v', h0⟩ else .inr ⟨⟨qs'.Q v', h0⟩, ⟨v', rfl⟩⟩
            invFun := fun x => match x with
              | .inl ⟨v', _⟩ => v'
              | .inr ⟨_, ⟨v', _⟩⟩ => v'
            left_inv := fun v' => by by_cases h0 : qs'.Q v' = 0 <;> simp [h0]
            right_inv := fun x => by
              rcases x with ⟨v', hv'⟩ | ⟨⟨r, hr⟩, ⟨v', hv'⟩⟩
              · simp [hv']
              · have hne : qs'.Q v' ≠ 0 := hv' ▸ hr
                dsimp only
                rw [dite_eq_right hne]
                exact congrArg Sum.inr (Sigma.ext (Subtype.ext hv')
                  ((Subtype.heq_iff_coe_eq fun _ => by simp [hv']).2 rfl)) }
        have hcV' := Fintype.card_congr hpart_V'
        rw [Fintype.card_sum, Fintype.card_sigma, Module.card_eq_pow_finrank (K := F) (V := V'),
          hdimV'] at hcV'
        omega
      rw [hsum_r, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hc_p
      have hle_V' : Nat.card {v' : V' // qs'.Q v' = 0} ≤ Fintype.card F ^ (2 * n - 2) := by
        rw [Nat.card_eq_fintype_card, ← hdimV', ← Module.card_eq_pow_finrank (K := F) (V := V')]
        exact Fintype.card_subtype_le _
      have hZ := congrArg (Nat.cast (R := ℤ)) hc_p
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hle_V',
        Nat.cast_pow, hQ0] at hZ
      have hq0 : (Fintype.card F : ℤ) ≠ 0 := by
        have := Fintype.one_lt_card (α := F); omega
      have h1 : (Fintype.card F : ℤ) ^ (2 * n - 1) =
          (Fintype.card F : ℤ) * (Fintype.card F : ℤ) ^ (2 * n - 2) := by
        rw [← pow_succ']; congr 1; omega
      have h2 : (Fintype.card F : ℤ) ^ (2 * n - 2) =
          (Fintype.card F : ℤ) * (Fintype.card F : ℤ) ^ (2 * (n - 1) - 1) := by
        rw [← pow_succ']; congr 1; omega
      have h3 : (Fintype.card F : ℤ) ^ (n - 1) =
          (Fintype.card F : ℤ) * (Fintype.card F : ℤ) ^ ((n - 1) - 1) := by
        rw [← pow_succ']; congr 1; omega
      apply mul_left_cancel₀ hq0
      rw [h1, h2, h3] at hZ
      linarith

/-- Gauss-sum evaluation of `restrictQuadSpace qs (perpSubmodule qs e f)` directly from
`aniso_perp_Q0_card`. -/
theorem aniso_perp_sign_sum {F V : Type*} [Field F] [CharP F 2] [Fintype F]
    [AddCommGroup V] [Module F V] [Finite V]
    (qs : Char2QuadSpace F V) {n : ℕ} (hn : 1 ≤ n) (hdim : Module.finrank F V = 2 * n)
    {ε : ℤ} (hQ0 : (Nat.card {v : V // qs.Q v = 0} : ℤ) =
      (Fintype.card F : ℤ) ^ (2 * n - 1) + ε * ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (n - 1))
    (e f : V) (huQ : qs.Q e = 1) (hef : qs.B e f = 1) {a : F} (ha : a ≠ 0) :
    let V' := perpSubmodule qs e f
    let qs' := restrictQuadSpace qs V'
    let _instFV' : Fintype V' := Fintype.ofFinite V'
    ∑ v' : V', charTwoSign (asTrace F) (a * qs'.Q v') =
      ε * charTwoSign (asTrace F) (qs.Q f) * (Fintype.card F : ℤ) ^ (n - 1) := by
  intro V' qs' _instFV'
  obtain ⟨hdimV', hV'_Q0⟩ := aniso_perp_Q0_card qs hn hdim hQ0 e f huQ hef
  let tr := asTrace F
  by_cases hn1 : n = 1
  · subst hn1
    rw [dite_eq_left rfl] at hV'_Q0
    have hV'_triv : Fintype.card V' = 1 := by
      rw [Module.card_eq_pow_finrank (K := F) (V := V'), hdimV', show 2 * 1 - 2 = 0 by rfl, pow_zero]
    have hsub : Subsingleton V' := Fintype.card_le_one_iff_subsingleton.mp (by rw [hV'_triv])
    rw [Finset.sum_eq_single (0 : V')]
    · rw [show qs'.Q (0 : V') = 0 by simpa using qs'.Q_smul 0 0, mul_zero, charTwoSign_zero,
        hV'_Q0.2, show (1 : ℕ) - 1 = 0 by rfl, pow_zero, mul_one]
      unfold charTwoSign; split_ifs <;> ring
    · intro x _ hx; exact absurd (Subsingleton.elim x 0) hx
    · intro h0; exact absurd (Finset.mem_univ (0 : V')) h0
  · rw [dite_eq_right hn1] at hV'_Q0
    have hn2 : 2 ≤ n := by omega
    have hfib := Finset.sum_fiberwise (Finset.univ : Finset V') qs'.Q
      (fun v' => charTwoSign tr (a * qs'.Q v'))
    have hfib' : (∑ v' : V', charTwoSign tr (a * qs'.Q v')) =
        ∑ r : F, ((Finset.univ.filter fun v' : V' => qs'.Q v' = r).card : ℤ) *
          charTwoSign tr (a * r) := by
      rw [← hfib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_congr rfl fun v' hv' => by rw [(Finset.mem_filter.1 hv').2],
        Finset.sum_const, nsmul_eq_mul]
    rw [hfib', ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F)), mul_zero,
      charTwoSign_zero, mul_one]
    have h0_eq : ((Finset.univ.filter fun v' : V' => qs'.Q v' = 0).card : ℤ) =
        (Nat.card {v' : V' // qs'.Q v' = 0} : ℤ) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hr_eq : ∀ r ∈ Finset.univ.erase (0 : F),
        ((Finset.univ.filter fun v' : V' => qs'.Q v' = r).card : ℤ) =
          (Fintype.card F : ℤ) ^ (2 * (n - 1) - 1) -
            (ε * charTwoSign tr (qs.Q f)) * (Fintype.card F : ℤ) ^ ((n - 1) - 1) := fun r hr => by
      have hr0 := Finset.ne_of_mem_erase hr
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact card_quad_fiber_of_Q0 qs' (by omega)
        (by rw [hdimV']; omega) hV'_Q0 hr0
    have hsum_nz : ∑ r ∈ Finset.univ.erase (0 : F), charTwoSign tr (a * r) = -1 := by
      have htot := sum_charTwoSign_mul_eq_zero tr asTrace_surjective ha
      rw [← Finset.add_sum_erase Finset.univ (fun r => charTwoSign tr (a * r)) (Finset.mem_univ (0 : F)),
        mul_zero, charTwoSign_zero] at htot
      linarith
    have hsum_er : (∑ r ∈ Finset.univ.erase (0 : F),
        ((Finset.univ.filter fun v' : V' => qs'.Q v' = r).card : ℤ) * charTwoSign tr (a * r)) =
        ((Fintype.card F : ℤ) ^ (2 * (n - 1) - 1) -
          (ε * charTwoSign tr (qs.Q f)) * (Fintype.card F : ℤ) ^ ((n - 1) - 1)) * (-1) := by
      rw [← hsum_nz, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [hr_eq r hr]
    rw [h0_eq, hV'_Q0, hsum_er]
    have hpow : (Fintype.card F : ℤ) ^ (n - 1) =
        (Fintype.card F : ℤ) * (Fintype.card F : ℤ) ^ ((n - 1) - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hpow]; ring

theorem quad_B_add_right {F V : Type*} [Field F] [CharP F 2]
    [AddCommGroup V] [Module F V] (qs : Char2QuadSpace F V) (x y z : V) :
    qs.B x (y + z) = qs.B x y + qs.B x z := by
  rw [qs.B_symm, qs.B_add_left, qs.B_symm y x, qs.B_symm z x]

/-- Fiber count `|{w : V // Q w = 1 ∧ B u w = k}|` for `Q(u) = 1`: equals `q^{2n-2}` when
`k = 0`, and `q^{2n-2} + ε * charTwoSign (asTrace F) k⁻¹ * q^{n-1}` when `k ≠ 0`. -/
theorem card_N1_B_fiber {F V : Type*} [Field F] [CharP F 2] [Fintype F]
    [AddCommGroup V] [Module F V] [Finite V]
    (qs : Char2QuadSpace F V) (hB : ∀ u, (∀ v, qs.B u v = 0) → u = 0)
    {n : ℕ} (hn : 1 ≤ n) (hdim : Module.finrank F V = 2 * n)
    {ε : ℤ} (hQ0 : (Nat.card {v : V // qs.Q v = 0} : ℤ) =
      (Fintype.card F : ℤ) ^ (2 * n - 1) + ε * ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (n - 1))
    {u : V} (huQ : qs.Q u = 1) (k : F) :
    (Nat.card {w : V // qs.Q w = 1 ∧ qs.B u w = k} : ℤ) =
      if k = 0 then (Fintype.card F : ℤ) ^ (2 * n - 2)
      else (Fintype.card F : ℤ) ^ (2 * n - 2) +
        ε * charTwoSign (asTrace F) k⁻¹ * (Fintype.card F : ℤ) ^ (n - 1) := by
  let _instFV : Fintype V := Fintype.ofFinite V
  have hu_ne : u ≠ 0 := fun h0 => by
    have hq0 : qs.Q u = 0 := by rw [h0]; simpa using qs.Q_smul 0 0
    rw [huQ] at hq0; exact one_ne_zero hq0
  have hnot0 : ¬ (∀ v, qs.B u v = 0) := fun h => hu_ne (hB u h)
  push Not at hnot0
  obtain ⟨f₀, hf₀⟩ := hnot0
  let f : V := (qs.B u f₀)⁻¹ • f₀
  have hef : qs.B u f = 1 := by
    change qs.B u ((qs.B u f₀)⁻¹ • f₀) = 1
    rw [qs.B_smul_right, inv_mul_cancel₀ hf₀]
  let split := anisoSplitEquiv qs u f hef
  let V' := perpSubmodule qs u f
  have hdimV' : Module.finrank F V' = 2 * n - 2 :=
    (aniso_perp_Q0_card qs hn hdim hQ0 u f huQ hef).1
  by_cases hk0 : k = 0
  · subst hk0
    rw [ite_eq_left_iff.2 fun h => absurd rfl h]
    have heqv : {w : V // qs.Q w = 1 ∧ qs.B u w = 0} ≃ V' :=
      { toFun := fun ⟨w, _, _⟩ => (split w).2
        invFun := fun v' =>
          let a := Classical.choose ((sq_bijective_char2 (F := F)).2 (1 + qs.Q v'.1))
          have ha : a ^ 2 = 1 + qs.Q v'.1 :=
            Classical.choose_spec ((sq_bijective_char2 (F := F)).2 (1 + qs.Q v'.1))
          ⟨a • u + (0 : F) • f + v'.1, by
            rw [anisoSplitEquiv_Q qs u f huQ hef, ha, mul_zero, add_zero, zero_pow (by decide),
              mul_zero, add_zero, add_assoc, CharTwo.add_self_eq_zero, add_zero],
           by
            rw [quad_B_add_right qs, quad_B_add_right qs, qs.B_smul_right, qs.B_smul_right,
              qs.B_self, hef, v'.2.1]
            simp⟩
        left_inv := fun ⟨w, hwQ, hwB⟩ => Subtype.ext (by
          dsimp only
          let v' := (split w).2
          have ha : (Classical.choose ((sq_bijective_char2 (F := F)).2 (1 + qs.Q v'.1))) ^ 2 =
              1 + qs.Q v'.1 :=
            Classical.choose_spec ((sq_bijective_char2 (F := F)).2 (1 + qs.Q v'.1))
          have hw_eq : w = (split w).1.1 • u + (split w).1.2 • f + v'.1 := (split.left_inv w).symm
          have hwb : (split w).1.2 = 0 := hwB
          have hwQ' : (split w).1.1 ^ 2 + qs.Q v'.1 = 1 := by
            have hQ := anisoSplitEquiv_Q qs u f huQ hef (split w).1.1 (split w).1.2 v'
            rw [← hw_eq, hwQ, hwb, mul_zero, zero_pow (by decide), mul_zero, add_zero, add_zero] at hQ
            exact hQ.symm
          have ha_sq : (split w).1.1 ^ 2 = 1 + qs.Q v'.1 := by
            calc (split w).1.1 ^ 2 = (split w).1.1 ^ 2 + (qs.Q v'.1 + qs.Q v'.1) := by
                  rw [CharTwo.add_self_eq_zero, add_zero]
              _ = ((split w).1.1 ^ 2 + qs.Q v'.1) + qs.Q v'.1 := by ring
              _ = 1 + qs.Q v'.1 := by rw [hwQ']
          have ha_eq : Classical.choose ((sq_bijective_char2 (F := F)).2 (1 + qs.Q v'.1)) =
              (split w).1.1 :=
            (sq_bijective_char2 (F := F)).1 (ha.trans ha_sq.symm)
          rw [ha_eq]
          rw [hwb] at hw_eq
          exact hw_eq.symm)
        right_inv := fun v' => Subtype.ext (by
          dsimp only
          let a := Classical.choose ((sq_bijective_char2 (F := F)).2 (1 + qs.Q v'.1))
          have hsp := split.right_inv ((a, 0), v')
          exact congrArg (fun p : (F × F) × V' => p.2.1) hsp) }
    rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := V'),
      hdimV', Nat.cast_pow]
  · rw [ite_eq_right_iff.2 fun h => absurd h hk0]
    let qs' := restrictQuadSpace qs V'
    let tr := asTrace F
    have hbij_fib : {w : V // qs.Q w = 1 ∧ qs.B u w = k} ≃
        Σ v' : V', {t : F // t ^ 2 + t = qs.Q f + k⁻¹ ^ 2 + k⁻¹ ^ 2 * qs'.Q v'} :=
      { toFun := fun ⟨w, hwQ, hwB⟩ =>
          let a := (split w).1.1
          let v' := (split w).2
          have hw_eq : w = a • u + (split w).1.2 • f + v'.1 := (split.left_inv w).symm
          have hwb : (split w).1.2 = k := hwB
          have hQ : a ^ 2 + a * k + qs.Q f * k ^ 2 + qs'.Q v' = 1 := by
            have := anisoSplitEquiv_Q qs u f huQ hef a (split w).1.2 v'
            rw [← hw_eq, hwQ, hwb] at this
            exact this.symm
          ⟨v', ⟨a / k, by
            field_simp [hk0]
            have hQ' : (a ^ 2 + a * k + qs.Q f * k ^ 2 + qs'.Q v') + 1 = 0 := by
              rw [hQ, CharTwo.add_self_eq_zero]
            calc a * (a + k) = (a ^ 2 + a * k + qs.Q f * k ^ 2 + qs'.Q v' + 1) +
                    (k ^ 2 * qs.Q f + 1 + qs'.Q v') := by
                  calc a * (a + k) = (a ^ 2 + a * k) + ((qs.Q f * k ^ 2 + qs.Q f * k ^ 2) +
                          (qs'.Q v' + qs'.Q v') + ((1 : F) + 1)) := by
                        have h11 : (1 : F) + 1 = 0 := CharTwo.add_self_eq_zero 1
                        rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, h11]
                        simp; ring
                    _ = _ := by ring
              _ = 0 + (k ^ 2 * qs.Q f + 1 + qs'.Q v') := by rw [hQ']
              _ = k ^ 2 * qs.Q f + 1 + qs'.Q v' := zero_add _⟩⟩
        invFun := fun ⟨v', ⟨t, ht⟩⟩ =>
          ⟨(k * t) • u + k • f + v'.1, by
            rw [anisoSplitEquiv_Q qs u f huQ hef]
            have ht' : (k * t) ^ 2 + (k * t) * k + qs.Q f * k ^ 2 + qs'.Q v' = 1 := by
              have hm : k ^ 2 * (t ^ 2 + t) = k ^ 2 * (qs.Q f + k⁻¹ ^ 2 + k⁻¹ ^ 2 * qs'.Q v') :=
                congrArg (k ^ 2 * ·) ht
              have hl : k ^ 2 * (t ^ 2 + t) = (k * t) ^ 2 + (k * t) * k := by ring
              have hr : k ^ 2 * (qs.Q f + k⁻¹ ^ 2 + k⁻¹ ^ 2 * qs'.Q v') =
                  qs.Q f * k ^ 2 + 1 + qs'.Q v' := by
                calc k ^ 2 * (qs.Q f + k⁻¹ ^ 2 + k⁻¹ ^ 2 * qs'.Q v')
                    = qs.Q f * k ^ 2 + (k * k⁻¹) ^ 2 + (k * k⁻¹) ^ 2 * qs'.Q v' := by ring
                  _ = qs.Q f * k ^ 2 + 1 + qs'.Q v' := by rw [mul_inv_cancel₀ hk0, one_pow, one_mul]
              rw [hl, hr] at hm
              calc (k * t) ^ 2 + (k * t) * k + qs.Q f * k ^ 2 + qs'.Q v'
                  = (qs.Q f * k ^ 2 + 1 + qs'.Q v') + (qs.Q f * k ^ 2 + qs'.Q v') := by
                      rw [← hm]; ring
                _ = 1 + ((qs.Q f * k ^ 2 + qs.Q f * k ^ 2) + (qs'.Q v' + qs'.Q v')) := by ring
                _ = 1 + (0 + 0) := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero]
                _ = 1 := by simp
            exact ht',
           by
            rw [quad_B_add_right qs, quad_B_add_right qs, qs.B_smul_right, qs.B_smul_right,
              qs.B_self, hef, v'.2.1]
            simp⟩
        left_inv := fun ⟨w, _, hwB⟩ => Subtype.ext (by
          dsimp only
          have hwb : (split w).1.2 = k := hwB
          have hsp : w = (split w).1.1 • u + (split w).1.2 • f + (split w).2.1 := (split.left_inv w).symm
          rw [mul_div_cancel₀ _ hk0, ← hwb]
          exact hsp.symm)
        right_inv := fun ⟨v', ⟨t, _⟩⟩ => by
          have hsp : split ((k * t) • u + k • f + v'.1) = ((k * t, k), v') :=
            split.right_inv ((k * t, k), v')
          refine Sigma.ext (by dsimp only; rw [hsp]) ?_
          refine (Subtype.heq_iff_coe_eq fun _ => by simp [hsp]).2 ?_
          simp [hsp, mul_div_cancel_left₀ _ hk0] }
    let _instFV' : Fintype V' := Fintype.ofFinite V'
    have hcard := Fintype.card_congr hbij_fib
    rw [Fintype.card_sigma, ← Nat.card_eq_fintype_card] at hcard
    have hfib_t : ∀ d : F,
        (Fintype.card {t : F // t ^ 2 + t = d} : ℤ) = 1 + charTwoSign tr d := fun d => by
      by_cases hd0 : tr d = 0
      · have hsign : charTwoSign tr d = 1 := by simp [charTwoSign, hd0]
        rw [hsign]
        obtain ⟨t₀, ht₀⟩ := (asTrace_eq_zero_iff d).1 hd0
        have heq2 : {t : F // t ^ 2 + t = d} ≃ Bool :=
          { toFun := fun ⟨t, _⟩ => decide (t = t₀)
            invFun := fun b => if b then ⟨t₀, ht₀⟩ else ⟨t₀ + 1, by
              have h2 : (2 : F) = 0 := by rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
              calc (t₀ + 1) ^ 2 + (t₀ + 1)
                  = (t₀ ^ 2 + t₀) + (1 + 1) + (2 : F) * t₀ := by ring
                _ = d + 0 + 0 * t₀ := by rw [ht₀, CharTwo.add_self_eq_zero, h2]
                _ = d := by simp⟩
            left_inv := fun ⟨t, ht⟩ => Subtype.ext (by
              by_cases h : t = t₀
              · simp [h]
              · simp only [decide_eq_false_iff_not.2 h, Bool.false_eq_true, ↓reduceIte]
                have hendo : asEndo F (t + t₀) = 0 := by
                  change (t + t₀) ^ 2 + (t + t₀) = 0
                  have h2 : (2 : F) = 0 := by rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
                  calc (t + t₀) ^ 2 + (t + t₀)
                      = (t ^ 2 + t) + (t₀ ^ 2 + t₀) + (2 : F) * (t * t₀) := by ring
                    _ = d + d + 0 * (t * t₀) := by rw [ht, ht₀, h2]
                    _ = 0 := by rw [CharTwo.add_self_eq_zero, zero_mul, add_zero]
                rcases (asEndo_eq_zero_iff (t + t₀)).1 hendo with h0 | h1
                · exfalso; apply h
                  calc t = (t + t₀) + t₀ := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
                    _ = t₀ := by rw [h0, zero_add]
                · calc t₀ + 1 = (t + t₀) + t₀ := by rw [h1, add_comm]
                    _ = t := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero])
            right_inv := fun b => by
              cases b
              · simp [show t₀ + 1 ≠ t₀ from fun h => one_ne_zero (by
                  calc (1 : F) = (t₀ + 1) + t₀ := by rw [add_comm, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
                    _ = t₀ + t₀ := by rw [h]
                    _ = 0 := CharTwo.add_self_eq_zero _)]
              · simp }
        rw [Fintype.card_congr heq2, Fintype.card_bool]; norm_num
      · have hsign : charTwoSign tr d = -1 := by simp [charTwoSign, hd0]
        rw [hsign]
        have hempty : IsEmpty {t : F // t ^ 2 + t = d} :=
          ⟨fun ⟨t, ht⟩ => hd0 ((asTrace_eq_zero_iff d).2 ⟨t, ht⟩)⟩
        rw [Fintype.card_eq_zero]; norm_num
    have hZ := congrArg (Nat.cast (R := ℤ)) hcard
    rw [Nat.cast_sum] at hZ
    simp_rw [hfib_t, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Module.card_eq_pow_finrank (K := F) (V := V'), hdimV', nsmul_eq_mul, mul_one, Nat.cast_pow] at hZ
    have hsplit_tr : ∀ v' : V',
        charTwoSign tr (qs.Q f + k⁻¹ ^ 2 + k⁻¹ ^ 2 * qs'.Q v') =
          (charTwoSign tr (qs.Q f) * charTwoSign tr k⁻¹) * charTwoSign tr (k⁻¹ ^ 2 * qs'.Q v') :=
      fun v' => by
        rw [charTwoSign_add, charTwoSign_add]
        have hsq : charTwoSign tr (k⁻¹ ^ 2) = charTwoSign tr k⁻¹ := by
          simp only [charTwoSign, tr, asTrace_sq]
        rw [hsq]
    simp_rw [hsplit_tr, ← Finset.mul_sum] at hZ
    have hsign_sum := aniso_perp_sign_sum qs hn hdim hQ0 u f huQ hef
      (pow_ne_zero 2 (inv_ne_zero hk0))
    have hsign_sum' : (∑ i : V', charTwoSign tr (k⁻¹ ^ 2 * qs'.Q i)) =
        ε * charTwoSign tr (qs.Q f) * (Fintype.card F : ℤ) ^ (n - 1) := by
      convert hsign_sum
    rw [hsign_sum'] at hZ
    have hc2 : charTwoSign tr (qs.Q f) * charTwoSign tr (qs.Q f) = 1 := by
      unfold charTwoSign; split_ifs <;> ring
    rw [hZ]
    calc (Fintype.card F : ℤ) ^ (2 * n - 2) +
          charTwoSign tr (qs.Q f) * charTwoSign tr k⁻¹ *
            (ε * charTwoSign tr (qs.Q f) * (Fintype.card F : ℤ) ^ (n - 1))
        = (Fintype.card F : ℤ) ^ (2 * n - 2) +
            (charTwoSign tr (qs.Q f) * charTwoSign tr (qs.Q f)) *
              (ε * charTwoSign tr k⁻¹ * (Fintype.card F : ℤ) ^ (n - 1)) := by ring
      _ = (Fintype.card F : ℤ) ^ (2 * n - 2) +
            ε * charTwoSign tr k⁻¹ * (Fintype.card F : ℤ) ^ (n - 1) := by rw [hc2, one_mul]

end FibersAndAlgebraicIdentities

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN
