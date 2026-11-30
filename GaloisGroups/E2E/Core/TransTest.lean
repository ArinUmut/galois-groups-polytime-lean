import Mathlib
import GaloisGroups.E2E.Core.PairCheck
import GaloisGroups.E2E.Core.TupleExpr
import GaloisGroups.E2E.Core.Enum
import GaloisGroups.E2E.Core.TupleSLP

/-!
# Deciding `t`-transitivity (Lemma 2.3, Theorem 2.4)

`transP f a t` decides whether `G = GalLab f ℓ` is `t`-transitive (`t ≤ n`): for
`c = 1, 2, …, t |Ω|² + 1` (`Ω` the injective `t`-tuples) it checks numerically whether
`x ↦ Σ_i c^i α_{x_i}` is injective on `Ω` (`pairCheckP`, exact by `stable_sep`), takes the first
such `c`, computes the resolvent `R_c = ∏_x (X - Σ_i c^i α_{x_i}) ∈ ℤ[X]` by `symPolyP`, factors
it over `ℚ` and answers whether there is a single factor (`transP_spec`): by
`irreducible_iff_transitive` this is transitivity on `Ω`.
-/

namespace GaloisGroups.E2E.Core

open Polynomial GaloisGroups GaloisGroups.E2E

noncomputable section

variable {O : GOracle}

/-- Factoring over `ℚ` as a program.

Uncharged local steps: none (one query). -/
def factorQP (R : ℤ[X]) : GProg (List ℤ[X]) := ask (.factorQ R)

@[simp] theorem run_factorQP (R : ℤ[X]) : (factorQP R).run O = ansFactorQ O R := rfl


/-- Parameters of the test for the constant `c`. -/
def tV (f : ℤ[X]) (t c : ℕ) : ℕ := t * bitLen (c : ℤ) + polySize f + t
def tK (f : ℤ[X]) (t N c : ℕ) : ℕ := (tV f t c + 2) * (N ^ 2 + 1) ^ 2 + 1
def tM (t c : ℕ) : ℕ := t * (t * bitLen (c : ℤ) + 3) + 1
def tP (f : ℤ[X]) (t N c : ℕ) : ℕ := tK f t N c + 2 + tΔ t c * (polySize f + 4)

/-- Approximate values of straight-line expressions at the labelled approximations to `P` bits.

Uncharged local steps:
* `SLP.evalApprox P` of each expression: one rounded complex operation per gate, charged by
  `stepsP (Σ size)`. -/
def valsS (f : ℤ[X]) (a : List (ℚ × ℚ)) (P : ℕ) (E : List (SLP f.natDegree)) :
    GProg (List (ℚ × ℚ)) := do
  let c ← labApproxP f a P
  stepsP (E.map SLP.size).sum
  pure (E.map fun Q => Q.evalApprox P fun i => c.getD i (0, 0))

theorem run_valsS (f : ℤ[X]) (a : List (ℚ × ℚ)) (P : ℕ) (E : List (SLP f.natDegree)) :
    (valsS f a P E).run O = E.map fun Q => Q.evalApprox P (labPts O f a P) := by
  simp only [valsS, Prog.run_bind, Prog.run_pure']
  rfl

/-- The injectivity check for the constant `c`.

Uncharged local steps: constant-size bookkeeping only (the values are computed by `valsS`). -/
def injCheckP (f : ℤ[X]) (a : List (ℚ × ℚ)) (t c : ℕ) : GProg Bool := do
  let N := (tupleList t f.natDegree).length
  let θ ← powQP (1 / 4) (tK f t N c)
  let vals ← valsS f a (tP f t N c) ((tupleList t f.natDegree).map (tupleSLP c))
  pairCheckP θ vals

/-- The search for a separating constant.

Uncharged local steps: forming the pairs `(k + 1, b)`, constant work per iteration. -/
def candsP (f : ℤ[X]) (a : List (ℚ × ℚ)) (t : ℕ) : GProg (List (ℕ × Bool)) :=
  (List.range (t * (tupleList t f.natDegree).length ^ 2 + 1)).mapM fun k => do
    let b ← injCheckP f a t (k + 1)
    pure (k + 1, b)

/-- The resolvent part of the test for the constant `c`.

Uncharged local steps: building the `|Ω|` tuple programs `tupleSLP c x` (`4t + 1` gates each, charged
by the `stepsP (N (t + 1))` of `transP`) and the length test of the factor list (constant). -/
def resolventTestP (f : ℤ[X]) (a : List (ℚ × ℚ)) (t c : ℕ) : GProg Bool := do
  let R ← symPolySLPP f a ((tupleList t f.natDegree).map (tupleSLP c))
  let F ← factorQP R
  pure (lengthOne F)

/-- **The transitivity test.**

Uncharged local steps:
* `tupleList t n`: the `N ≤ n^t` injective tuples, `O(N t)` list operations, charged by
  `stepsP (N (t + 1))`;
* `cands.find?`: a scan of `t N² + 1` pairs, charged by `stepsP (t N² + 1)`. -/
def transP (f : ℤ[X]) (a : List (ℚ × ℚ)) (t : ℕ) : GProg Bool := do
  let N := (tupleList t f.natDegree).length
  stepsP (N * (t + 1))
  let cands ← candsP f a t
  stepsP (t * N ^ 2 + 1)
  match cands.find? (·.2) with
  | none => pure false
  | some p => resolventTestP f a t p.1

/-! ### Bounds on the values -/

theorem nat_le_two_pow_bitLen (c : ℕ) : (c : ℝ) ≤ 2 ^ bitLen (c : ℤ) := by
  have h := abs_int_le_two_pow_bitLen (c : ℤ)
  simpa using h

theorem norm_tupleVal_le {f : ℤ[X]} (hm : f.Monic) (ℓ : Labelling f) {t : ℕ} (c : ℕ) (hc : 1 ≤ c)
    (x : Fin t ↪ Fin f.natDegree) : ‖exprVal ℓ (tupleExpr c x)‖ ≤ 2 ^ tV f t c := by
  rw [exprVal_tupleExpr]
  refine (norm_sum_le _ _).trans ?_
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hterm : ∀ i : Fin t, ‖(c : ℂ) ^ (i : ℕ) * (ℓ (x i) : ℂ)‖ ≤
      2 ^ (t * bitLen (c : ℤ)) * 2 ^ polySize f := by
    intro i
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    refine mul_le_mul ?_ (norm_root_le hm (ℓ (x i)).2) (norm_nonneg _) (by positivity)
    calc (c : ℝ) ^ (i : ℕ) ≤ (c : ℝ) ^ t := pow_le_pow_right₀ hc' i.2.le
      _ ≤ (2 ^ bitLen (c : ℤ)) ^ t := pow_le_pow_left₀ (by positivity) (nat_le_two_pow_bitLen c) t
      _ = 2 ^ (t * bitLen (c : ℤ)) := by rw [← pow_mul, mul_comm]
  refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have ht : (t : ℝ) ≤ 2 ^ t := by exact_mod_cast Nat.lt_two_pow_self.le
  calc (t : ℝ) * (2 ^ (t * bitLen (c : ℤ)) * 2 ^ polySize f) ≤
      2 ^ t * (2 ^ (t * bitLen (c : ℤ)) * 2 ^ polySize f) :=
        mul_le_mul_of_nonneg_right ht (by positivity)
    _ = 2 ^ tV f t c := by unfold tV; rw [← pow_add, ← pow_add]; ring_nf

/-- **Accuracy of the approximate tuple values.** -/
theorem tupleVal_err (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) {t : ℕ} (c : ℕ) (x : Fin t ↪ Fin f.natDegree) {P : ℕ}
    (hP : tΔ t c * (polySize f + 4) ≤ P) :
    ‖toC ((tupleSLP c x).evalApprox P (labPts O f a P)) - exprVal ℓ (tupleExpr c x)‖ ≤
      ((2 : ℝ) ^ P)⁻¹ * 2 ^ (tΔ t c * (polySize f + 4)) := by
  have hm := hg.1
  obtain ⟨-, hc⟩ := labApprox_spec hO hg P
  have hroot : ∀ k, ‖(ℓ k : ℂ)‖ ≤ 2 ^ polySize f := fun k => norm_root_le hm (ℓ k).2
  have hxy : ∀ k, ‖toC (labPts O f a P k) - (ℓ k : ℂ)‖ ≤ ((2 : ℝ) ^ P)⁻¹ := fun k => by
    have := (hc k).le
    rwa [zpow_neg, zpow_natCast] at this
  have hΔ := slpΔ_tupleSLP_le c x
  have h := slp_err (tupleSLP c x) (fun k => (ℓ k : ℂ)) (labPts O f a P) hroot hxy
    ((Nat.mul_le_mul_right _ hΔ).trans hP)
  rw [show (tupleSLP c x).eval (fun k => (ℓ k : ℂ)) = exprVal ℓ (tupleExpr c x) from
    slpVal_tupleSLP ℓ c x] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
    (Nat.mul_le_mul_right _ hΔ)) (by positivity))

/-- **Separation of injective tuple values**: `|θ_x - θ_y| ≥ 2 · 2^{-K}` for `x ≠ y`,
`K = tK f t N c`. -/
theorem tuple_sep {f : ℤ[X]} (hm : f.Monic) (ℓ : Labelling f) {t c : ℕ} (hc : 1 ≤ c)
    (hinj : Function.Injective fun x : Fin t ↪ Fin f.natDegree => exprVal ℓ (tupleExpr c x))
    {x y : Fin t ↪ Fin f.natDegree} (hxy : x ≠ y) :
    2 * ((2 : ℝ) ^ tK f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c)⁻¹ ≤
      ‖exprVal ℓ (tupleExpr c x) - exprVal ℓ (tupleExpr c y)‖ := by
  classical
  set N := Fintype.card (Fin t ↪ Fin f.natDegree)
  set K := tK f t N c
  set v : (Fin t ↪ Fin f.natDegree) → ℂ := fun x => exprVal ℓ (tupleExpr c x)
  have hvxy : v x - v y ≠ 0 := sub_ne_zero.2 fun h => hxy (hinj h)
  let F : (Fin t ↪ Fin f.natDegree) × (Fin t ↪ Fin f.natDegree) →
      MvPolynomial (Fin f.natDegree) ℤ := fun p => tupleExpr c p.1 - tupleExpr c p.2
  have hFv : ∀ p, exprVal ℓ (F p) = v p.1 - v p.2 := fun p => by
    simp [F, v, exprVal, map_sub]
  have hFst : ∀ π ∈ GalLab f ℓ, ∀ p, ∃ q,
      exprVal ℓ (MvPolynomial.rename π (F p)) = exprVal ℓ (F q) := by
    intro π hπ p
    refine ⟨(tupleAct π p.1, tupleAct π p.2), ?_⟩
    have h := tupleExpr_equivariant ℓ t c π hπ
    simp only [F, map_sub]
    rw [show exprVal ℓ (MvPolynomial.rename π (tupleExpr c p.1) -
        MvPolynomial.rename π (tupleExpr c p.2)) =
        exprVal ℓ (MvPolynomial.rename π (tupleExpr c p.1)) -
        exprVal ℓ (MvPolynomial.rename π (tupleExpr c p.2)) by simp [exprVal], h, h]
    simp [exprVal]
  have hB1 : (1 : ℝ) ≤ 2 ^ (tV f t c + 1) := one_le_pow₀ (by norm_num)
  have hFB : ∀ p, ‖exprVal ℓ (F p)‖ ≤ 2 ^ (tV f t c + 1) := by
    intro p
    rw [hFv, pow_succ]
    have := norm_tupleVal_le hm ℓ c hc p.1
    have := norm_tupleVal_le hm ℓ c hc p.2
    linarith [norm_sub_le (v p.1) (v p.2)]
  have hsep := stable_sep hm ℓ F hFst hB1 hFB (x, y) (by rw [hFv]; exact hvxy)
  rw [hFv, Fintype.card_prod] at hsep
  have hK : ((2 * 2 ^ (tV f t c + 1) : ℝ) ^ ((N * N + 1) ^ 2))⁻¹ = 2 * ((2 : ℝ) ^ K)⁻¹ := by
    have : (2 * 2 ^ (tV f t c + 1) : ℝ) ^ ((N * N + 1) ^ 2) = 2 ^ (K - 1) := by
      rw [← pow_succ', ← pow_mul]; congr 1; simp only [K, tK]; ring_nf; omega
    rw [this]
    have hK1 : (2 : ℝ) ^ K = 2 ^ (K - 1) * 2 := by
      rw [← pow_succ]; congr 1
    rw [hK1, mul_inv]
    field_simp
  rw [hK] at hsep
  exact hsep

/-- **Injectivity is decided by the numerical check.** -/
theorem injCheck_spec (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (t c : ℕ) (hc : 1 ≤ c) :
    (injCheckP f a t c).run O = true ↔
      Function.Injective fun x : Fin t ↪ Fin f.natDegree => exprVal ℓ (tupleExpr c x) := by
  classical
  have ⟨hm, _, _, _⟩ := hg
  set N := Fintype.card (Fin t ↪ Fin f.natDegree)
  set Ωl := tupleList t f.natDegree
  have hnd : Ωl.Nodup := nodup_tupleList _ _
  have hlen : Ωl.length = N := length_tupleList _ _
  set K := tK f t N c
  set v : (Fin t ↪ Fin f.natDegree) → ℂ := fun x => exprVal ℓ (tupleExpr c x)
  set vals := Ωl.map fun x => (tupleSLP c x).evalApprox (tP f t N c) (labPts O f a (tP f t N c))
  have hrun : (injCheckP f a t c).run O = (pairCheckP ((1 / 4) ^ K) vals).run O := by
    simp only [injCheckP, Prog.run_bind, run_powQP hO, run_valsS, List.map_map, length_tupleList]
    rfl
  rw [hrun, run_pairCheckP hO]
  have hvlen : vals.length = N := by simp [vals, hlen]
  -- errors of the approximations
  have hε : ∀ i (hi : i < N), ‖toC (vals.getD i (0, 0)) - v (Ωl[i]'(by omega))‖ ≤
      ((2 : ℝ) ^ K)⁻¹ / 4 := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem_map]
    refine (tupleVal_err hO hg c _ (by simp only [tP]; omega)).trans (le_of_eq ?_)
    simp only [tP]
    rw [pow_add, pow_add, mul_inv, mul_inv]
    field_simp
    ring
  have hθ : (((1 / 4 : ℚ) ^ K : ℚ) : ℝ) = (((2 : ℝ) ^ K)⁻¹) ^ 2 := by
    push_cast; rw [inv_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
    rw [one_div, inv_pow]
  constructor
  · -- the check implies injectivity
    intro hok x y hxy
    by_contra hne
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (show x ∈ Ωl from
      mem_tupleList x)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 (show y ∈ Ωl from
      mem_tupleList y)
    have hij : i ≠ j := fun h => hne (by subst h; rfl)
    have h1 := hok i j (by omega) (by omega) hij
    rw [← Rat.cast_lt (K := ℝ), distSq_cast, hθ] at h1
    have e1 := hε i (by omega)
    have e2 := hε j (by omega)
    have hv : v Ωl[i] = v Ωl[j] := hxy
    have : ‖toC (vals.getD i (0, 0)) - toC (vals.getD j (0, 0))‖ ≤ ((2 : ℝ) ^ K)⁻¹ / 2 := by
      have := norm_sub_le_norm_sub_add_norm_sub (toC (vals.getD i (0, 0))) (v Ωl[j])
        (toC (vals.getD j (0, 0)))
      rw [norm_sub_rev (v Ωl[j])] at this
      rw [hv] at e1
      linarith
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ K)⁻¹ := by positivity
    have := pow_le_pow_left₀ (norm_nonneg _) this 2
    nlinarith
  · -- injectivity implies the check
    intro hinj i j hi hj hij
    rw [hvlen] at hi hj
    set x := Ωl[i]'(by omega)
    set y := Ωl[j]'(by omega)
    have hxy : x ≠ y := fun h => hij ((List.Nodup.getElem_inj_iff hnd).1 h)
    have hsep := tuple_sep hm ℓ hc hinj hxy
    have e1 := hε i hi
    have e2 := hε j hj
    have h3 : 3 * ((2 : ℝ) ^ K)⁻¹ / 2 ≤ ‖toC (vals.getD i (0, 0)) - toC (vals.getD j (0, 0))‖ := by
      have hsep' : 2 * ((2 : ℝ) ^ K)⁻¹ ≤ ‖v x - v y‖ := hsep
      have e1' : ‖toC (vals.getD i (0, 0)) - v x‖ ≤ ((2 : ℝ) ^ K)⁻¹ / 4 := e1
      have e2' : ‖toC (vals.getD j (0, 0)) - v y‖ ≤ ((2 : ℝ) ^ K)⁻¹ / 4 := e2
      have tri : ‖v x - v y‖ ≤ ‖v x - toC (vals.getD i (0, 0))‖ +
          ‖toC (vals.getD i (0, 0)) - toC (vals.getD j (0, 0))‖ +
          ‖toC (vals.getD j (0, 0)) - v y‖ := by
        calc ‖v x - v y‖ = ‖(v x - toC (vals.getD i (0, 0))) +
              (toC (vals.getD i (0, 0)) - toC (vals.getD j (0, 0))) +
              (toC (vals.getD j (0, 0)) - v y)‖ := by congr 1; ring
          _ ≤ _ := norm_add₃_le
      rw [norm_sub_rev (v x) (toC (vals.getD i (0, 0)))] at tri
      linarith
    rw [← Rat.cast_lt (K := ℝ), distSq_cast, hθ]
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ K)⁻¹ := by positivity
    have h5 := pow_le_pow_left₀ (by positivity) h3 2
    nlinarith

/-! ### Correctness of the test -/

/-- The action on tuples as a permutation. -/
def tupleActEquiv {n t : ℕ} (π : Equiv.Perm (Fin n)) : (Fin t ↪ Fin n) ≃ (Fin t ↪ Fin n) where
  toFun := tupleAct π
  invFun := tupleAct π⁻¹
  left_inv x := by ext i; simp [tupleAct]
  right_inv x := by ext i; simp [tupleAct]

theorem tuple_stable {f : ℤ[X]} (ℓ : Labelling f) (t c : ℕ) :
    ∀ π ∈ GalLab f ℓ,
      (((tupleList t f.natDegree).map (tupleExpr c)).map
          (fun Ej => exprVal ℓ (MvPolynomial.rename π Ej)) : Multiset ℂ) =
        (((tupleList t f.natDegree).map (tupleExpr c)).map (exprVal ℓ) : Multiset ℂ) := by
  intro π hπ
  rw [List.map_map, List.map_map]
  have h : ((fun Ej => exprVal ℓ (MvPolynomial.rename π Ej)) ∘ tupleExpr (t := t) c) =
      (exprVal ℓ ∘ tupleExpr (t := t) c) ∘ tupleActEquiv (t := t) π := by
    funext x
    exact tupleExpr_equivariant ℓ t c π hπ x
  rw [h]
  have hu : Finset.univ.val.map (tupleActEquiv (t := t) π) = Finset.univ.val := by
    have := congrArg Finset.val (Finset.map_univ_equiv (tupleActEquiv (t := t) π))
    simpa [Finset.map_val] using this
  set g := exprVal ℓ ∘ tupleExpr (t := t) c
  calc (((tupleList t f.natDegree).map (g ∘ tupleActEquiv π)) : Multiset ℂ) =
        Finset.univ.val.map (g ∘ tupleActEquiv π) := by
          rw [← Multiset.map_coe, coe_tupleList]
    _ = (Finset.univ.val.map (tupleActEquiv π)).map g := (Multiset.map_map _ _ _).symm
    _ = Finset.univ.val.map g := by rw [hu]
    _ = (((tupleList t f.natDegree).map g) : Multiset ℂ) := by
          rw [← Multiset.map_coe, coe_tupleList]
theorem prod_tupleList {f : ℤ[X]} (ℓ : Labelling f) (t c : ℕ) :
    (((tupleList t f.natDegree).map (tupleExpr c)).map fun Ej => X - C (exprVal ℓ Ej)).prod =
      ∏ x : Fin t ↪ Fin f.natDegree, (X - C (exprVal ℓ (tupleExpr c x))) := by
  rw [List.map_map, prod_map_tupleList]
  rfl

theorem tuple_stable_slp {f : ℤ[X]} (ℓ : Labelling f) (t c : ℕ) :
    ∀ π ∈ GalLab f ℓ,
      (((tupleList t f.natDegree).map (tupleSLP c)).map
          (fun P => slpVal ℓ (P.relabel π)) : Multiset ℂ) =
        (((tupleList t f.natDegree).map (tupleSLP c)).map (slpVal ℓ) : Multiset ℂ) := by
  intro π hπ
  have h := tuple_stable ℓ t c π hπ
  rw [List.map_map, List.map_map] at h ⊢
  have e1 : ((fun P => slpVal ℓ (P.relabel π)) ∘ tupleSLP (t := t) c) =
      ((fun Ej => exprVal ℓ (MvPolynomial.rename π Ej)) ∘ tupleExpr (t := t) c) := by
    funext x
    simp only [Function.comp, slpVal_relabel_tupleSLP, slpVal_tupleSLP]
    exact (tupleExpr_equivariant ℓ t c π hπ x).symm
  have e2 : (slpVal ℓ ∘ tupleSLP (t := t) c) = (exprVal ℓ ∘ tupleExpr (t := t) c) := by
    funext x
    exact slpVal_tupleSLP ℓ c x
  rw [e1, e2]
  exact h

theorem prod_tupleList_slp {f : ℤ[X]} (ℓ : Labelling f) (t c : ℕ) :
    (((tupleList t f.natDegree).map (tupleSLP c)).map fun P => X - C (slpVal ℓ P)).prod =
      ∏ x : Fin t ↪ Fin f.natDegree, (X - C (exprVal ℓ (tupleExpr c x))) := by
  rw [List.map_map, prod_map_tupleList]
  refine Finset.prod_congr rfl fun x _ => ?_
  simp [slpVal_tupleSLP]

/-- **Correctness of the resolvent part.** -/
theorem resolventTest_spec (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) {t c : ℕ} (ht : t ≤ f.natDegree)
    (hinj : Function.Injective fun x : Fin t ↪ Fin f.natDegree => exprVal ℓ (tupleExpr c x)) :
    (resolventTestP f a t c).run O = true ↔
      MulAction.IsMultiplyPretransitive (GalLab f ℓ) (Fin f.natDegree) t := by
  have ⟨hm, _, _, _⟩ := hg
  set R := (symPolySLPP f a ((tupleList t f.natDegree).map (tupleSLP c))).run O
  have hR := symPolySLP_spec hO hg _ (tuple_stable_slp ℓ t c)
  rw [prod_tupleList_slp] at hR
  have hRm : R.Monic := by
    refine monic_of_injective (Int.castRingHom ℂ).injective_int ?_
    rw [hR]
    exact monic_prod_of_monic _ _ fun x _ => monic_X_sub_C _
  obtain ⟨hF1, hF2⟩ := hO.lll R hRm
  have hrun : (resolventTestP f a t c).run O = lengthOne (ansFactorQ O R) := by
    simp only [resolventTestP, Prog.run_bind, run_factorQP, Prog.run_pure']
    rfl
  rw [hrun, lengthOne_iff_irreducible hF1 hF2]
  haveI : Nonempty (Fin t ↪ Fin f.natDegree) := ⟨Fin.castLEEmb ht⟩
  rw [irreducible_iff_transitive ℓ tupleAct (tupleExpr c) hm (tupleExpr_equivariant ℓ t c) hinj
    hRm hR]
  constructor
  · intro h
    refine ⟨fun x y => ?_⟩
    obtain ⟨π, hπ, hxy⟩ := h x y
    exact ⟨⟨π, hπ⟩, by rw [← hxy]; ext i; rfl⟩
  · intro h x y
    obtain ⟨g, hg⟩ := h.exists_smul_eq x y
    exact ⟨g, g.2, by rw [← hg]; ext i; rfl⟩

/-- **Correctness of the transitivity test.** -/
theorem transP_spec (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) {t : ℕ} (ht : t ≤ f.natDegree) :
    (transP f a t).run O = true ↔
      MulAction.IsMultiplyPretransitive (GalLab f ℓ) (Fin f.natDegree) t := by
  set cands := (candsP f a t).run O
  have hcands : cands = (List.range (t * Fintype.card (Fin t ↪ Fin f.natDegree) ^ 2 + 1)).map
      fun k => (k + 1, (injCheckP f a t (k + 1)).run O) := by
    simp only [cands, candsP, Prog.run_mapM, Prog.run_bind, Prog.run_pure', length_tupleList]
  obtain ⟨c₀, hc₀1, hc₀2, hc₀⟩ := exists_tuple_injective ℓ t
  have hsome : (cands.find? (fun p : ℕ × Bool => p.2)).isSome := by
    rw [List.find?_isSome]
    refine ⟨(c₀, true), ?_, rfl⟩
    rw [hcands, List.mem_map]
    exact ⟨c₀ - 1, List.mem_range.2 (by omega), by
      rw [Nat.sub_add_cancel hc₀1, (injCheck_spec hO hg t c₀ hc₀1).2 hc₀]⟩
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hsome
  have hp2 : p.2 = true := List.find?_some hp
  have hpmem : p ∈ cands := List.mem_of_find?_eq_some hp
  rw [hcands, List.mem_map] at hpmem
  obtain ⟨k, -, rfl⟩ := hpmem
  have hinj := (injCheck_spec hO hg t (k + 1) (by omega)).1 hp2
  have hrun : (transP f a t).run O = (resolventTestP f a t (k + 1)).run O := by
    simp only [transP, Prog.run_bind]
    change (match cands.find? (fun p : ℕ × Bool => p.2) with
      | none => pure false
      | some p => resolventTestP f a t p.1).run O = _
    rw [hp]
  rw [hrun]
  exact resolventTest_spec hO hg ht hinj

end

end GaloisGroups.E2E.Core
