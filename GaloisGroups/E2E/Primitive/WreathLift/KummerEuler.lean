import GaloisGroups.E2E.Galois.Labels
import GaloisGroups.E2E.Primitive.RelNF
import GaloisGroups.E2E.Primitive.SymPolyNF
import GaloisGroups.E2E.Primitive.WreathLift.Case2LiftBase

/-!
# Kummer duality: Euler numerator and the cleared `p`-th power test (`KummerEuler`)

Let `K` be a valid number field (`NFData.Valid`) with primitive element `θ = K.gen`, defining
polynomial `μ`, and derivative `μ'`. The module proves:

1. `euler_numerator_exists`: every `γ ∈ K` has a numerator `U ∈ ℚ[X]` with `deg U < deg μ` and
   `U(θ) = γ · μ'(θ)`, that is `γ = U(θ) / μ'(θ)`. The denominator `μ'(θ)` is nonzero because
   `μ` is separable (irreducible over `ℚ`, characteristic `0`).
2. `eulerClearList`: the coefficient list of `(μ')^(p-1) · U`, a computable list operation with
   value `γ̃ = (μ')^(p-1) U(θ) = γ · μ'(θ)^p` (`eltVal_eulerClearList`). Since `μ'(θ)^p` is a
   `p`-th power, `γ` is a `p`-th power in `K` iff `γ̃` is (`kummer_clear_iff`).
3. `kummer_euler_test`: for `1 ≤ p`, the existing test `nfPrimePowTestP` applied to the cleared
   list of a suitable numerator decides whether `γ` is a `p`-th power in `K`.

The cleared list is not reduced modulo `μ`; no size bound is proved in this module.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial IntermediateField
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. The Euler denominator `μ'(θ)` -/

section Denominator

/-- Coefficient list of the derivative `μ'` of `μ : ℤ[X]` over `ℚ`, constant term first. -/
def kummerDerivList (μ : ℤ[X]) : List ℚ := (derivCoeffs μ).map fun z : ℤ => (z : ℚ)

theorem listToPoly_kummerDerivList (μ : ℤ[X]) :
    listToPoly (kummerDerivList μ) = derivative (fQ μ) := by
  rw [kummerDerivList, listToPoly_intCast, intPoly_derivCoeffs, fQ, derivative_map]

theorem eltVal_kummerDerivList (K : NFData) :
    eltVal K (kummerDerivList K.μ) = aeval K.gen (derivative (fQ K.μ)) := by
  rw [eltVal, listToPoly_kummerDerivList]

theorem fQ_natDegree_of_valid {K : NFData} (hK : K.Valid) :
    (fQ K.μ).natDegree = K.μ.natDegree :=
  hK.1.natDegree_map (Int.castRingHom ℚ)

theorem aeval_fQ_gen {K : NFData} (hK : K.Valid) : aeval K.gen (fQ K.μ) = 0 :=
  (Polynomial.mem_rootSet_of_ne (hK.1.map (Int.castRingHom ℚ)).ne_zero).1 (K.gen_isRoot hK)

theorem irreducible_fQ_of_valid {K : NFData} (hK : K.Valid) : Irreducible (fQ K.μ) :=
  irreducible_map_rat hK.1.isPrimitive hK.2.1

/-- `μ'(θ) ≠ 0`: `μ` is separable, so its root `θ` is simple. -/
theorem aeval_derivative_fQ_ne_zero {K : NFData} (hK : K.Valid) :
    aeval K.gen (derivative (fQ K.μ)) ≠ 0 :=
  (irreducible_fQ_of_valid hK).separable.aeval_derivative_ne_zero (aeval_fQ_gen hK)

theorem aeval_derivative_fQ_mem (K : NFData) :
    aeval K.gen (derivative (fQ K.μ)) ∈ K.field := by
  rw [← eltVal_kummerDerivList]
  exact eltVal_mem K _

end Denominator

/-! ## 2. Euler numerator -/

section Numerator

/-- Every element of `K.field = ℚ(θ)` is a polynomial in `θ` with rational coefficients. -/
theorem exists_aeval_of_mem_field {K : NFData} (hK : K.Valid) {γ : ℂ} (hγ : γ ∈ K.field) :
    ∃ q : ℚ[X], aeval K.gen q = γ := by
  have halg : IsAlgebraic ℚ K.gen :=
    ⟨fQ K.μ, (hK.1.map (Int.castRingHom ℚ)).ne_zero, aeval_fQ_gen hK⟩
  have h : γ ∈ Algebra.adjoin ℚ {K.gen} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg]
    exact hγ
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at h
  exact h

/-- Euler numerator: for `γ ∈ K` there is `U ∈ ℚ[X]` with `deg U < deg μ` and
`U(θ) = γ · μ'(θ)`. The numerator is `q · μ'` reduced modulo `μ`, where `q(θ) = γ`. -/
theorem euler_numerator_exists {K : NFData} (hK : K.Valid) {γ : ℂ} (hγ : γ ∈ K.field) :
    ∃ U : ℚ[X], U.natDegree < K.μ.natDegree ∧
      aeval K.gen U = γ * aeval K.gen (derivative (fQ K.μ)) := by
  obtain ⟨q, hq⟩ := exists_aeval_of_mem_field hK hγ
  have hFm : (fQ K.μ).Monic := hK.1.map (Int.castRingHom ℚ)
  have hF0 : aeval K.gen (fQ K.μ) = 0 := aeval_fQ_gen hK
  have hF1 : fQ K.μ ≠ 1 := by
    intro h1
    have hpos := (irreducible_fQ_of_valid hK).natDegree_pos
    rw [h1, natDegree_one] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨(q * derivative (fQ K.μ)) %ₘ fQ K.μ, ?_, ?_⟩
  · rw [← fQ_natDegree_of_valid hK]
    exact natDegree_modByMonic_lt _ hFm hF1
  · have h := congrArg (aeval K.gen) (modByMonic_add_div (q * derivative (fQ K.μ)) (fQ K.μ))
    simp only [map_add, map_mul, hF0, zero_mul, add_zero, hq] at h
    exact h

end Numerator

/-! ## 3. Coefficient lists and the cleared numerator -/

section CoefficientLists

/-- Every polynomial over `ℚ` is `listToPoly` of some coefficient list. -/
theorem exists_listToPoly (q : ℚ[X]) : ∃ c : List ℚ, listToPoly c = q := by
  induction q using Polynomial.induction_on with
  | C a => exact ⟨[a], by simp [listToPoly]⟩
  | add p r hp hr =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hr
    exact ⟨qpolyAdd a b, by rw [listToPoly_qpolyAdd, ha, hb]⟩
  | monomial n a ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨0 :: c, ?_⟩
    rw [listToPoly, Polynomial.C_0, zero_add, hc]
    ring

/-- Coefficient list of `c ^ n` over `ℚ`, by repeated `qpolyMul`. -/
def qpolyPowList (c : List ℚ) : ℕ → List ℚ
  | 0 => [1]
  | n + 1 => qpolyMul c (qpolyPowList c n)

/-- Coefficient list of `(μ')^(p-1) · u`, where `dμ` is the coefficient list of `μ'`
(`kummerDerivList μ` in `kummer_euler_test`). The product is not reduced modulo `μ`. -/
def eulerClearList (dμ : List ℚ) (p : ℕ) (u : List ℚ) : List ℚ :=
  qpolyMul (qpolyPowList dμ (p - 1)) u

/-- info: GaloisGroups.E2E.Primitive.qpolyPowList is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.qpolyPowList

/-- info: GaloisGroups.E2E.Primitive.eulerClearList is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.eulerClearList

theorem eltVal_qpolyPowList (K : NFData) (c : List ℚ) (n : ℕ) :
    eltVal K (qpolyPowList c n) = eltVal K c ^ n := by
  induction n with
  | zero => simp [qpolyPowList, eltVal_single]
  | succ n ih =>
    rw [qpolyPowList, eltVal_qpolyMul, ih]
    ring

/-- The cleared numerator has value `(μ'(θ))^(p-1) · eltVal K u`. -/
theorem eltVal_eulerClearList (K : NFData) (dμ u : List ℚ) (p : ℕ) :
    eltVal K (eulerClearList dμ p u) = eltVal K dμ ^ (p - 1) * eltVal K u := by
  rw [eulerClearList, eltVal_qpolyMul, eltVal_qpolyPowList]

end CoefficientLists

/-! ## 4. Clearing the denominator in a field -/

section Clearing

/-- Over a field, with `c ≠ 0` and `u = x · c`, the element `x` is a `p`-th power iff
`c^(p-1) · u` is (`p ≥ 1`). The forward map is `w ↦ c w`, the backward map `w ↦ w / c`. -/
theorem kummer_clear_iff {F : Type*} [Field F] {p : ℕ} (hp : 1 ≤ p) {c x u : F}
    (hc : c ≠ 0) (hu : u = x * c) :
    (∃ w : F, w ^ p = x) ↔ ∃ w : F, w ^ p = c ^ (p - 1) * u := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have key : c ^ (m + 1 - 1) * u = c ^ (m + 1) * x := by
    rw [Nat.add_sub_cancel, hu]
    ring
  rw [key]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨c * w, by rw [mul_pow, hw]⟩
  · rintro ⟨w, hw⟩
    refine ⟨w / c, ?_⟩
    rw [div_pow, hw]
    field_simp

end Clearing

/-! ## 5. The cleared `p`-th power test -/

/-- For `1 ≤ p` and `γ ∈ K`, some numerator list `u` makes the existing test `nfPrimePowTestP`,
run on the cleared list `(μ')^(p-1) · u`, decide whether `γ` is a `p`-th power in `K`. -/
theorem kummer_euler_test {O : GOracle} (hO : Level0Spec O) {K : NFData} (hK : K.Valid)
    {p : ℕ} (hp : 1 ≤ p) {γ : ℂ} (hγ : γ ∈ K.field) :
    ∃ u : List ℚ,
      (((nfPrimePowTestP K p (eulerClearList (kummerDerivList K.μ) p u)).run O).isSome = true ↔
        ∃ y : K.field, y ^ p = ⟨γ, hγ⟩) := by
  obtain ⟨U, _, hU⟩ := euler_numerator_exists hK hγ
  obtain ⟨u, hu⟩ := exists_listToPoly U
  refine ⟨u, ?_⟩
  have hDmem := aeval_derivative_fQ_mem K
  have hDne := aeval_derivative_fQ_ne_zero hK
  have hev : eltVal K u = γ * aeval K.gen (derivative (fQ K.μ)) := by
    rw [eltVal, hu]
    exact hU
  have hc : (⟨aeval K.gen (derivative (fQ K.μ)), hDmem⟩ : K.field) ≠ 0 := by
    intro h
    apply hDne
    simpa using congrArg Subtype.val h
  have hu' : (⟨eltVal K u, eltVal_mem K u⟩ : K.field) =
      ⟨γ, hγ⟩ * ⟨aeval K.gen (derivative (fQ K.μ)), hDmem⟩ := by
    apply Subtype.ext
    exact hev
  have hcl : (⟨eltVal K (eulerClearList (kummerDerivList K.μ) p u),
      eltVal_mem K _⟩ : K.field) =
      ⟨aeval K.gen (derivative (fQ K.μ)), hDmem⟩ ^ (p - 1) * ⟨eltVal K u, eltVal_mem K u⟩ := by
    apply Subtype.ext
    show eltVal K (eulerClearList (kummerDerivList K.μ) p u) =
      aeval K.gen (derivative (fQ K.μ)) ^ (p - 1) * eltVal K u
    rw [eltVal_eulerClearList, eltVal_kummerDerivList]
  rw [(nfPrimePowTestP_spec hO hK hp (eulerClearList (kummerDerivList K.μ) p u)).1, hcl]
  exact (kummer_clear_iff hp hc hu').symm

end GaloisGroups.E2E.Primitive
