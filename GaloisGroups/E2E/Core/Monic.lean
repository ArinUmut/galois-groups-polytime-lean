import Mathlib
import GaloisGroups.E2E.Core.Basic
import GaloisGroups.E2E.Interface.Data

/-!
# Reduction to monic `f` (Section 2.1, inventory B.1)

For `f ∈ ℤ[X]` of degree `n ≥ 1` with leading coefficient `a`, the polynomial
`g = a^{n-1} f(x/a)` is Mathlib's `integralNormalization f` (`monicReduce f`). It is monic of
degree `n` (`monicReduce_monic`, `natDegree_monicReduce`), its roots are `a α` for the roots `α` of
`f` (`aeval_monicReduce`, `scaleRoot`), it has the same field of roots
(`rootField_monicReduce`), the same labelled Galois group (`galPermGroup_monicLabel`), it is
irreducible when `f` is (`irreducible_monicReduce`), and its bit size is at most
`(n + 2)² · size f` (`polySize_monicReduce_le`).
-/

namespace GaloisGroups.E2E.Core

open Polynomial GaloisGroups GaloisGroups.E2E IntermediateField

/-- The monic polynomial `a^{n-1} f(x/a)`, `a` the leading coefficient of `f`. -/
noncomputable def monicReduce (f : ℤ[X]) : ℤ[X] := f.integralNormalization

variable {f : ℤ[X]}

theorem monicReduce_monic (hf : f ≠ 0) : (monicReduce f).Monic :=
  monic_integralNormalization hf

theorem natDegree_monicReduce : (monicReduce f).natDegree = f.natDegree :=
  natDegree_integralNormalization

theorem leadingCoeff_fQ : (fQ f).leadingCoeff = (f.leadingCoeff : ℚ) := by
  rw [leadingCoeff_map_of_injective (RingHom.injective_int (Int.castRingHom ℚ))]
  rfl

theorem natDegree_fQ : (fQ f).natDegree = f.natDegree :=
  natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) f

theorem fQ_monicReduce (hf : f ≠ 0) : fQ (monicReduce f) = (fQ f).integralNormalization := by
  unfold monicReduce
  rw [integralNormalization_map]
  simpa using hf

theorem fQ_ne_zero (hf : f ≠ 0) : fQ f ≠ 0 :=
  (Polynomial.map_ne_zero_iff (RingHom.injective_int (Int.castRingHom ℚ))).2 hf

/-- `g(a x) = a^{n-1} f(x)`. -/
theorem aeval_monicReduce (hf : f ≠ 0) (h1 : 1 ≤ f.natDegree) (x : ℂ) :
    aeval ((f.leadingCoeff : ℂ) * x) (fQ (monicReduce f)) =
      (f.leadingCoeff : ℂ) ^ (f.natDegree - 1) * aeval x (fQ f) := by
  have h1' : 1 ≤ (fQ f).natDegree := by rwa [natDegree_fQ]
  have h := integralNormalization_aeval_smul (S := ℂ) h1' x
  rw [leadingCoeff_fQ, natDegree_fQ, Rat.smul_def, Rat.smul_def] at h
  rw [fQ_monicReduce hf]
  simpa using h

theorem lc_ne_zero (hf : f ≠ 0) : (f.leadingCoeff : ℂ) ≠ 0 :=
  Int.cast_ne_zero.2 (leadingCoeff_ne_zero.2 hf)

theorem monicReduce_ne_zero (hf : f ≠ 0) : fQ (monicReduce f) ≠ 0 :=
  fQ_ne_zero (monicReduce_monic hf).ne_zero

/-- `α` is a root of `f` iff `a α` is a root of `g`. -/
theorem mem_rootSet_monicReduce (hf : f ≠ 0) (h1 : 1 ≤ f.natDegree) (x : ℂ) :
    (f.leadingCoeff : ℂ) * x ∈ (fQ (monicReduce f)).rootSet ℂ ↔ x ∈ (fQ f).rootSet ℂ := by
  rw [mem_rootSet_of_ne (monicReduce_ne_zero hf), mem_rootSet_of_ne (fQ_ne_zero hf),
    aeval_monicReduce hf h1, mul_eq_zero, or_iff_right (pow_ne_zero _ (lc_ne_zero hf))]

/-- The bijection `α ↦ a α` from the roots of `f` to the roots of `g`. -/
noncomputable def scaleRoot (hf : f ≠ 0) (h1 : 1 ≤ f.natDegree) :
    (fQ f).rootSet ℂ ≃ (fQ (monicReduce f)).rootSet ℂ where
  toFun x := ⟨(f.leadingCoeff : ℂ) * x, (mem_rootSet_monicReduce hf h1 x).2 x.2⟩
  invFun y := ⟨(f.leadingCoeff : ℂ)⁻¹ * y, by
    rw [← mem_rootSet_monicReduce hf h1, ← mul_assoc, mul_inv_cancel₀ (lc_ne_zero hf), one_mul]
    exact y.2⟩
  left_inv x := by
    apply Subtype.ext
    simp only
    rw [← mul_assoc, inv_mul_cancel₀ (lc_ne_zero hf), one_mul]
  right_inv y := by
    apply Subtype.ext
    simp only
    rw [← mul_assoc, mul_inv_cancel₀ (lc_ne_zero hf), one_mul]

theorem coe_scaleRoot (hf : f ≠ 0) (h1 : 1 ≤ f.natDegree) (x : (fQ f).rootSet ℂ) :
    (scaleRoot hf h1 x : ℂ) = (f.leadingCoeff : ℂ) * x := rfl

/-- The labels of the roots of `f` transported to the roots of `g`: `a α_i`. -/
noncomputable def monicLabel (hf : f ≠ 0) (h1 : 1 ≤ f.natDegree) {ι : Type*}
    (ℓ : ι ≃ (fQ f).rootSet ℂ) : ι ≃ (fQ (monicReduce f)).rootSet ℂ :=
  ℓ.trans (scaleRoot hf h1)

/-- `g` and `f` have the same field of roots in `ℂ`. -/
theorem rootField_monicReduce (hf : f ≠ 0) (h1 : 1 ≤ f.natDegree) :
    rootField (fQ (monicReduce f)) ℂ = rootField (fQ f) ℂ := by
  have hc : ∀ L : IntermediateField ℚ ℂ, ((f.leadingCoeff : ℂ)) ∈ L := fun L => by
    have := L.algebraMap_mem (f.leadingCoeff : ℚ)
    simpa using this
  have hci : ∀ L : IntermediateField ℚ ℂ, ((f.leadingCoeff : ℂ))⁻¹ ∈ L :=
    fun L => inv_mem (hc L)
  apply le_antisymm
  · rw [adjoin_le_iff]
    intro y hy
    have hy' : (f.leadingCoeff : ℂ)⁻¹ * y ∈ (fQ f).rootSet ℂ := ((scaleRoot hf h1).symm ⟨y, hy⟩).2
    have : y = (f.leadingCoeff : ℂ) * ((f.leadingCoeff : ℂ)⁻¹ * y) := by
      rw [← mul_assoc, mul_inv_cancel₀ (lc_ne_zero hf), one_mul]
    rw [this]
    exact mul_mem (hc _) (mem_rootField _ _ hy')
  · rw [adjoin_le_iff]
    intro x hx
    have hx' := (scaleRoot hf h1 ⟨x, hx⟩).2
    have : x = (f.leadingCoeff : ℂ)⁻¹ * ((f.leadingCoeff : ℂ) * x) := by
      rw [← mul_assoc, inv_mul_cancel₀ (lc_ne_zero hf), one_mul]
    rw [this]
    exact mul_mem (hci _) (mem_rootField _ _ hx')

/-- **The labelled Galois group of `g` on the labels `a α_i` is that of `f` on `α_i`.** -/
theorem galPermGroup_monicLabel (hf : f ≠ 0) (h1 : 1 ≤ f.natDegree) {ι : Type*}
    (ℓ : ι ≃ (fQ f).rootSet ℂ) :
    galPermGroup (fQ (monicReduce f)) ℂ (monicLabel hf h1 ℓ) = galPermGroup (fQ f) ℂ ℓ :=
  galPermGroup_eq_of_smul (fQ f) ℂ (rootField_monicReduce hf h1) ℓ (monicLabel hf h1 ℓ)
    (f.leadingCoeff : ℚ) (by exact_mod_cast leadingCoeff_ne_zero.2 hf) fun i => by
      change (f.leadingCoeff : ℂ) * ℓ i = _
      simp
/-- `g` is irreducible when `f` is (`n ≥ 1`). -/
theorem irreducible_monicReduce (hf : Irreducible f) (h1 : 1 ≤ f.natDegree) :
    Irreducible (monicReduce f) := by
  have hf0 : f ≠ 0 := hf.ne_zero
  have hprim : f.IsPrimitive := hf.isPrimitive (by omega)
  have hQ : Irreducible (fQ f) := irreducible_map_rat hprim hf
  have hgm : (fQ (monicReduce f)).Monic := (monicReduce_monic hf0).map _
  rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (monicReduce_monic hf0).isPrimitive]
  obtain ⟨α, hα⟩ : ∃ α : ℂ, aeval α (fQ f) = 0 := by
    have : (fQ f).degree ≠ 0 := by
      rw [degree_eq_natDegree (fQ_ne_zero hf0), natDegree_fQ]; exact_mod_cast (by omega)
    exact IsAlgClosed.exists_aeval_eq_zero ℂ (fQ f) this
  set β : ℂ := (f.leadingCoeff : ℂ) * α with hβdef
  have hβ : aeval β (fQ (monicReduce f)) = 0 := by
    rw [hβdef, aeval_monicReduce hf0 h1, hα, mul_zero]
  have hαint : IsIntegral ℚ α := (IsAlgebraic.isIntegral ⟨fQ f, fQ_ne_zero hf0, hα⟩)
  have hβint : IsIntegral ℚ β := ⟨_, hgm, by rw [← aeval_def]; exact hβ⟩
  have hc := lc_ne_zero hf0
  have hcm : ∀ L : IntermediateField ℚ ℂ, (f.leadingCoeff : ℂ) ∈ L := fun L => by
    have := L.algebraMap_mem (f.leadingCoeff : ℚ)
    simpa using this
  have hadj : ℚ⟮β⟯ = ℚ⟮α⟯ := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]
      exact mul_mem (hcm _) (mem_adjoin_simple_self ℚ α)
    · rw [adjoin_simple_le_iff]
      have : α = (f.leadingCoeff : ℂ)⁻¹ * β := by
        rw [hβdef, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      rw [this]
      exact mul_mem (inv_mem (hcm _)) (mem_adjoin_simple_self ℚ β)
  have hdegα : (minpoly ℚ α).natDegree = f.natDegree := by
    rw [← minpoly.eq_of_irreducible hQ hα, natDegree_mul_C (inv_ne_zero
      (leadingCoeff_ne_zero.2 (fQ_ne_zero hf0))), natDegree_fQ]
  have hdegβ : (minpoly ℚ β).natDegree = f.natDegree := by
    rw [← adjoin.finrank hβint, hadj, adjoin.finrank hαint, hdegα]
  have heq : fQ (monicReduce f) = minpoly ℚ β :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hβint) hgm (minpoly.dvd ℚ β hβ)
      (by rw [hdegβ, natDegree_fQ, natDegree_monicReduce])
  change Irreducible (fQ (monicReduce f))
  rw [heq]
  exact minpoly.irreducible hβint

/-! ### Bit size -/

theorem nat_size_mul_le (m k : ℕ) : Nat.size (m * k) ≤ Nat.size m + Nat.size k := by
  rw [Nat.size_le, pow_add]
  exact mul_lt_mul'' (Nat.lt_size_self m) (Nat.lt_size_self k) (Nat.zero_le _) (Nat.zero_le _)

theorem bitLen_mul_le (x y : ℤ) : bitLen (x * y) ≤ bitLen x + bitLen y := by
  unfold bitLen
  rw [Int.natAbs_mul]
  have := nat_size_mul_le x.natAbs y.natAbs
  omega

theorem bitLen_one : bitLen 1 = 2 := by simp [bitLen]

theorem bitLen_pow_le (a : ℤ) (k : ℕ) : bitLen (a ^ k) ≤ 2 + k * bitLen a := by
  induction k with
  | zero => simp [bitLen_one]
  | succ k ih =>
    rw [pow_succ]
    have := bitLen_mul_le (a ^ k) a
    rw [Nat.succ_mul]
    omega

theorem one_le_bitLen (z : ℤ) : 1 ≤ bitLen z := by unfold bitLen; omega

/-- The bit size of `g` is at most `(n + 2)² · size f`. -/
theorem polySize_monicReduce_le (hf : f ≠ 0) :
    polySize (monicReduce f) ≤ (f.natDegree + 2) ^ 2 * polySize f := by
  unfold polySize
  rw [natDegree_monicReduce, Finset.sum_range_succ]
  have hlast : (monicReduce f).coeff f.natDegree = 1 := integralNormalization_coeff_natDegree hf
  have hcoef : ∀ i ∈ Finset.range f.natDegree, bitLen ((monicReduce f).coeff i) ≤
      bitLen (f.coeff i) + (2 + f.natDegree * bitLen f.leadingCoeff) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [monicReduce, integralNormalization_coeff_ne_natDegree (by omega)]
    have h2 := bitLen_mul_le (f.coeff i) (f.leadingCoeff ^ (f.natDegree - 1 - i))
    have h3 := bitLen_pow_le f.leadingCoeff (f.natDegree - 1 - i)
    have h4 : (f.natDegree - 1 - i) * bitLen f.leadingCoeff ≤
        f.natDegree * bitLen f.leadingCoeff := Nat.mul_le_mul_right _ (by omega)
    omega
  have hsum := Finset.sum_le_sum hcoef
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  have hbla : bitLen f.leadingCoeff ≤ ∑ i ∈ Finset.range (f.natDegree + 1), bitLen (f.coeff i) := by
    rw [Finset.sum_range_succ]
    have : f.coeff f.natDegree = f.leadingCoeff := rfl
    rw [this]; omega
  have hP1 : ∑ i ∈ Finset.range f.natDegree, bitLen (f.coeff i) ≤
      ∑ i ∈ Finset.range (f.natDegree + 1), bitLen (f.coeff i) := by
    rw [Finset.sum_range_succ]; omega
  generalize ∑ i ∈ Finset.range (f.natDegree + 1), bitLen (f.coeff i) = P at hbla hP1 ⊢
  generalize ∑ i ∈ Finset.range f.natDegree, bitLen (f.coeff i) = Q at hsum hP1
  generalize ∑ i ∈ Finset.range f.natDegree, bitLen ((monicReduce f).coeff i) = S at hsum ⊢
  have hP : 1 ≤ P := le_trans (one_le_bitLen f.leadingCoeff) hbla
  rw [hlast, bitLen_one]
  generalize bitLen f.leadingCoeff = b at hbla hsum
  generalize f.natDegree = n at hsum ⊢
  have h5 : n * (n * b) ≤ n * (n * P) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hbla)
  have h6 : n * 2 + 2 ≤ (4 * n + 3) * P := by nlinarith
  calc S + 2 ≤ P + n * (2 + n * b) + 2 := by omega
    _ ≤ (n + 2) ^ 2 * P := by nlinarith

end GaloisGroups.E2E.Core