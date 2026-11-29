import Mathlib
import GaloisGroups.MultiQuadratic

/-!
# Quadratic Kummer theory for a finite Galois extension

Let `L/F` be a finite Galois extension with `2 ≠ 0`. An element `a ∈ Fˣ` that is a square in `L`,
say `a = b ^ 2` with `b ∈ L`, gives the quadratic character `g ↦ g b / b` of `Gal(L/F)`, with values
`± 1`; it does not depend on the choice of `b`. This file proves

  `(Fˣ ∩ L^{×2}) / F^{×2} ≃* Hom(Gal(L/F), {±1})`  (`kummerEquiv`),

the identification used in the proofs of Corollary 6.1 (with `F = ℚ`) and of Theorem 6.2 (b) (with
`F = F_S`). The kernel is computed with `IsGalois.mem_range_algebraMap_iff_fixed`; surjectivity is
Noether's form of Hilbert's Theorem 90 in Mathlib
(`groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units`). Mathlib's
`FieldTheory.KummerExtension` treats the cyclic extensions `K(ⁿ√a)/K` in the presence of `n`-th
roots of unity; the identification above, for `n = 2` and an arbitrary finite Galois `L/F`, is
proved here.

* `sqrtChar`: the character of a square root `b ≠ 0` of an element of `F`; `sqrtChar_spec`:
  `g b = sqrtChar g • b`.
* `sqClasses F L`, `sqSub F`: the subgroups `Fˣ ∩ L^{×2}` and `F^{×2}` of `Fˣ`.
* `kummerHom`, `kummerHom_eq_one_iff`, `kummerHom_ker`, `kummerHom_surjective`, `kummerEquiv`,
  `card_sqClasses_quotient`.
* `exists_isSquare_mul_prod_of_card_le`: if `Gal(L/F)` has at most `2 ^ m` quadratic characters
  and `D 0, …, D (m - 1)` are squares in `L`, independent modulo `F^{×2}`, then every element of
  `Fˣ ∩ L^{×2}` lies in `F^{×2} ⟨D 0, …, D (m - 1)⟩`.
-/

namespace GaloisGroups

open IntermediateField

section SqrtChar

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- A Galois conjugate of a square root of an element of `F` is that square root or its
negative. -/
theorem algEquiv_apply_eq_or_eq_neg (g : L ≃ₐ[F] L) {b : L} {a : F}
    (hb : b ^ 2 = algebraMap F L a) : g b = b ∨ g b = -b := by
  have h : g b ^ 2 = b ^ 2 := by rw [← map_pow, hb, AlgEquiv.commutes]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h

theorem ne_neg_self_of_ne_zero (h2 : (2 : L) ≠ 0) {b : L} (hb0 : b ≠ 0) : b ≠ -b := by
  intro h
  apply hb0
  have : (2 : L) * b = 0 := by linear_combination h
  exact (mul_eq_zero.mp this).resolve_left h2

theorem int_units_ne_one_iff (u : ℤˣ) : u ≠ 1 ↔ u = -1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp only [ne_eq, iff_true]
    decide

open Classical in
/-- The quadratic character of a square root `b ≠ 0` of an element of `F`: `g ↦ 1` if `g b = b`,
and `g ↦ -1` if `g b = -b`. -/
noncomputable def sqrtChar (h2 : (2 : L) ≠ 0) {b : L} (hb0 : b ≠ 0) {a : F}
    (hb : b ^ 2 = algebraMap F L a) : (L ≃ₐ[F] L) →* ℤˣ where
  toFun g := if g b = b then 1 else -1
  map_one' := by simp
  map_mul' g h := by
    have hne := ne_neg_self_of_ne_zero h2 hb0
    have hne' : -b ≠ b := fun e => hne e.symm
    rcases algEquiv_apply_eq_or_eq_neg g hb with hg | hg <;>
      rcases algEquiv_apply_eq_or_eq_neg h hb with hh | hh <;>
      simp [AlgEquiv.mul_apply, hg, hh, hne', map_neg]

theorem sqrtChar_apply_eq_one_iff (h2 : (2 : L) ≠ 0) {b : L} (hb0 : b ≠ 0) {a : F}
    (hb : b ^ 2 = algebraMap F L a) (g : L ≃ₐ[F] L) :
    sqrtChar h2 hb0 hb g = 1 ↔ g b = b := by
  classical
  simp only [sqrtChar, MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs with h
  · simp [h]
  · simp only [h, iff_false]
    decide

/-- `g b = sqrtChar g • b`. -/
theorem sqrtChar_spec (h2 : (2 : L) ≠ 0) {b : L} (hb0 : b ≠ 0) {a : F}
    (hb : b ^ 2 = algebraMap F L a) (g : L ≃ₐ[F] L) :
    g b = ((sqrtChar h2 hb0 hb g : ℤ) : L) * b := by
  rcases Int.units_eq_one_or (sqrtChar h2 hb0 hb g) with h | h
  · rw [h, Units.val_one, Int.cast_one, one_mul]
    exact (sqrtChar_apply_eq_one_iff h2 hb0 hb g).mp h
  · rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
    have hne : sqrtChar h2 hb0 hb g ≠ 1 := (int_units_ne_one_iff _).mpr h
    rw [Ne, sqrtChar_apply_eq_one_iff] at hne
    exact (algEquiv_apply_eq_or_eq_neg g hb).resolve_left hne

/-- Two characters with values `± 1` are equal if they have the same kernel. -/
theorem int_units_hom_ext {G : Type*} [Group G] {χ χ' : G →* ℤˣ}
    (h : ∀ g, χ g = 1 ↔ χ' g = 1) : χ = χ' := by
  refine MonoidHom.ext fun g => ?_
  rcases Int.units_eq_one_or (χ g) with h1 | h1 <;>
    rcases Int.units_eq_one_or (χ' g) with h1' | h1'
  · rw [h1, h1']
  · exact absurd ((h g).mp h1) (by rw [h1']; decide)
  · exact absurd ((h g).mpr h1') (by rw [h1]; decide)
  · rw [h1, h1']

/-- The character does not change when `b` is replaced by `± b`. -/
theorem sqrtChar_congr (h2 : (2 : L) ≠ 0) {b b' : L} (hb0 : b ≠ 0) (hb0' : b' ≠ 0) {a a' : F}
    (hb : b ^ 2 = algebraMap F L a) (hb' : b' ^ 2 = algebraMap F L a') (hbb : b' = b ∨ b' = -b) :
    sqrtChar h2 hb0' hb' = sqrtChar h2 hb0 hb := by
  refine int_units_hom_ext fun g => ?_
  rw [sqrtChar_apply_eq_one_iff, sqrtChar_apply_eq_one_iff]
  rcases hbb with rfl | rfl
  · rfl
  · rw [map_neg, neg_inj]

/-- The character of a product of square roots is the product of the characters. -/
theorem sqrtChar_mul (h2 : (2 : L) ≠ 0) {b b' : L} (hb0 : b ≠ 0) (hb0' : b' ≠ 0) {a a' : F}
    (hb : b ^ 2 = algebraMap F L a) (hb' : b' ^ 2 = algebraMap F L a') :
    sqrtChar h2 (mul_ne_zero hb0 hb0') (show (b * b') ^ 2 = algebraMap F L (a * a') by
      rw [mul_pow, hb, hb', map_mul]) = sqrtChar h2 hb0 hb * sqrtChar h2 hb0' hb' := by
  refine MonoidHom.ext fun g => ?_
  have hbb := sqrtChar_spec h2 (mul_ne_zero hb0 hb0') (show (b * b') ^ 2 = algebraMap F L (a * a') by
      rw [mul_pow, hb, hb', map_mul]) g
  rw [map_mul, sqrtChar_spec h2 hb0 hb g, sqrtChar_spec h2 hb0' hb' g] at hbb
  have hprod : (((sqrtChar h2 hb0 hb g * sqrtChar h2 hb0' hb' g : ℤˣ) : ℤ) : L) * (b * b') =
      ((sqrtChar h2 (mul_ne_zero hb0 hb0') (show (b * b') ^ 2 = algebraMap F L (a * a') by
        rw [mul_pow, hb, hb', map_mul]) g : ℤ) : L) * (b * b') := by
    rw [Units.val_mul, Int.cast_mul, ← hbb]
    ring
  have hcast := mul_right_cancel₀ (mul_ne_zero hb0 hb0') hprod
  rw [MonoidHom.mul_apply]
  -- `± 1` are distinct in `L`
  have hinj : ∀ u v : ℤˣ, ((u : ℤ) : L) = ((v : ℤ) : L) → u = v := by
    intro u v huv
    have h11 : (1 : L) ≠ -1 := by
      intro h
      apply h2
      linear_combination h
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
    · rfl
    · exact absurd (by simpa using huv) h11
    · exact absurd (by simpa using huv.symm) h11
    · rfl
  exact (hinj _ _ hcast).symm

end SqrtChar

section Kummer

variable (F L : Type*) [Field F] [Field L] [Algebra F L]

/-- The subgroup `Fˣ ∩ L^{×2}` of `Fˣ`: the elements of `Fˣ` that are squares in `L`. -/
def sqClasses : Subgroup Fˣ where
  carrier := {a | IsSquare (algebraMap F L (a : F))}
  mul_mem' {a a'} ha ha' := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, map_mul] at *
    exact ha.mul ha'
  one_mem' := by simp
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, Units.val_inv_eq_inv_val, map_inv₀] at *
    exact ha.inv

/-- The subgroup `F^{×2}` of squares in `Fˣ`. -/
def sqSub : Subgroup Fˣ where
  carrier := {a | IsSquare (a : F)}
  mul_mem' {a a'} ha ha' := by
    simp only [Set.mem_ofPred_eq, Units.val_mul] at *
    exact ha.mul ha'
  one_mem' := by simp
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, Units.val_inv_eq_inv_val] at *
    exact ha.inv

variable {F L}

theorem mem_sqClasses (a : Fˣ) : a ∈ sqClasses F L ↔ IsSquare (algebraMap F L (a : F)) := Iff.rfl

theorem mem_sqSub (a : Fˣ) : a ∈ sqSub F ↔ IsSquare (a : F) := Iff.rfl

theorem sqSub_le_sqClasses : sqSub F ≤ sqClasses F L := fun _ ha => ha.map (algebraMap F L)

/-- A chosen square root in `L` of an element of `Fˣ ∩ L^{×2}`. -/
noncomputable def sqRoot (a : sqClasses F L) : L := Classical.choose a.2

theorem sqRoot_sq (a : sqClasses F L) : sqRoot a ^ 2 = algebraMap F L ((a : Fˣ) : F) := by
  rw [sq]
  exact (Classical.choose_spec a.2).symm

theorem sqRoot_ne_zero (a : sqClasses F L) : sqRoot a ≠ 0 := by
  intro h
  have h0 := sqRoot_sq a
  rw [h, zero_pow two_ne_zero] at h0
  exact Units.ne_zero (a : Fˣ) ((map_eq_zero_iff _ (algebraMap F L).injective).mp h0.symm)

/-- **The Kummer map** `Fˣ ∩ L^{×2} → Hom(Gal(L/F), {±1})`, `a ↦ (g ↦ g √a / √a)`. -/
noncomputable def kummerHom (h2 : (2 : L) ≠ 0) : sqClasses F L →* ((L ≃ₐ[F] L) →* ℤˣ) where
  toFun a := sqrtChar h2 (sqRoot_ne_zero a) (sqRoot_sq a)
  map_one' := by
    refine int_units_hom_ext fun g => ?_
    rw [sqrtChar_apply_eq_one_iff, MonoidHom.one_apply]
    refine iff_of_true ?_ rfl
    have h1 : sqRoot (1 : sqClasses F L) ^ 2 = 1 ^ 2 := by
      rw [sqRoot_sq, OneMemClass.coe_one, Units.val_one, map_one, one_pow]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h <;> rw [h] <;> simp
  map_mul' a a' := by
    have hsq : sqRoot (a * a') ^ 2 = (sqRoot a * sqRoot a') ^ 2 := by
      rw [sqRoot_sq, mul_pow, sqRoot_sq, sqRoot_sq, Subgroup.coe_mul, Units.val_mul, map_mul]
    rw [sqrtChar_congr h2 (mul_ne_zero (sqRoot_ne_zero a) (sqRoot_ne_zero a')) (sqRoot_ne_zero _)
      (show (sqRoot a * sqRoot a') ^ 2 = algebraMap F L (((a : Fˣ) : F) * ((a' : Fˣ) : F)) by
        rw [mul_pow, sqRoot_sq, sqRoot_sq, map_mul]) (sqRoot_sq _)
      (sq_eq_sq_iff_eq_or_eq_neg.mp hsq)]
    exact sqrtChar_mul h2 (sqRoot_ne_zero a) (sqRoot_ne_zero a') (sqRoot_sq a) (sqRoot_sq a')

theorem kummerHom_apply_eq_one_iff (h2 : (2 : L) ≠ 0) (a : sqClasses F L) (g : L ≃ₐ[F] L) :
    kummerHom h2 a g = 1 ↔ g (sqRoot a) = sqRoot a :=
  sqrtChar_apply_eq_one_iff h2 (sqRoot_ne_zero a) (sqRoot_sq a) g

/-- The Kummer map in terms of an arbitrary square root `b` of `a`: `g b = χ_a(g) • b`. -/
theorem kummerHom_spec (h2 : (2 : L) ≠ 0) (a : sqClasses F L) {b : L}
    (hb : b ^ 2 = algebraMap F L ((a : Fˣ) : F)) (g : L ≃ₐ[F] L) :
    g b = ((kummerHom h2 a g : ℤ) : L) * b := by
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hb
    exact Units.ne_zero (a : Fˣ) ((map_eq_zero_iff _ (algebraMap F L).injective).mp hb.symm)
  have hroot : b ^ 2 = sqRoot a ^ 2 := by rw [hb, sqRoot_sq]
  have hchar : kummerHom h2 a = sqrtChar h2 hb0 hb :=
    sqrtChar_congr h2 hb0 (sqRoot_ne_zero a) hb (sqRoot_sq a)
      (sq_eq_sq_iff_eq_or_eq_neg.mp hroot.symm)
  rw [hchar]
  exact sqrtChar_spec h2 hb0 hb g

variable [FiniteDimensional F L] [IsGalois F L]

/-- **Kernel of the Kummer map.** `χ_a` is trivial iff `a` is a square in `F`. -/
theorem kummerHom_eq_one_iff (h2 : (2 : L) ≠ 0) (a : sqClasses F L) :
    kummerHom h2 a = 1 ↔ IsSquare ((a : Fˣ) : F) := by
  constructor
  · intro h
    have hfix : ∀ g : L ≃ₐ[F] L, g (sqRoot a) = sqRoot a := fun g =>
      (kummerHom_apply_eq_one_iff h2 a g).mp (by rw [h, MonoidHom.one_apply])
    obtain ⟨c, hc⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (sqRoot a)).mpr hfix
    refine ⟨c, (algebraMap F L).injective ?_⟩
    rw [map_mul, hc, ← sq, sqRoot_sq]
  · rintro ⟨c, hc⟩
    refine int_units_hom_ext fun g => ?_
    rw [kummerHom_apply_eq_one_iff, MonoidHom.one_apply]
    refine iff_of_true ?_ rfl
    have h1 : sqRoot a ^ 2 = algebraMap F L c ^ 2 := by rw [sqRoot_sq, hc, map_mul, sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h <;> rw [h] <;> simp

theorem kummerHom_ker (h2 : (2 : L) ≠ 0) :
    (kummerHom h2).ker = (sqSub F).subgroupOf (sqClasses F L) := by
  ext a
  rw [MonoidHom.mem_ker, kummerHom_eq_one_iff, Subgroup.mem_subgroupOf, mem_sqSub]

/-- **Surjectivity of the Kummer map** (Hilbert's Theorem 90). Every quadratic character of
`Gal(L/F)` is `χ_a` for some `a ∈ Fˣ ∩ L^{×2}`. -/
theorem kummerHom_surjective (h2 : (2 : L) ≠ 0) :
    Function.Surjective (kummerHom (F := F) (L := L) h2) := by
  intro χ
  obtain ⟨f, hfval⟩ : ∃ f : (L ≃ₐ[F] L) → Lˣ, ∀ g, ((f g : Lˣ) : L) = ((χ g : ℤ) : L) :=
    ⟨fun g => Units.map (Int.castRingHom L).toMonoidHom (χ g), fun g => rfl⟩
  have hf : groupCohomology.IsMulCocycle₁ f := by
    intro g h
    apply Units.ext
    have e1 : ((f (g * h) : Lˣ) : L) = ((χ g : ℤ) : L) * ((χ h : ℤ) : L) := by
      rw [hfval, map_mul, Units.val_mul, Int.cast_mul]
    have e2 : ((g • f h : Lˣ) : L) = ((χ h : ℤ) : L) := by
      rw [AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_ofClass, hfval, map_intCast]
    rw [e1, Units.val_mul, e2, hfval, mul_comm]
  obtain ⟨β, hβ⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hf
  have hβg : ∀ g : L ≃ₐ[F] L, g (β : L) = ((χ g : ℤ) : L) * β := by
    intro g
    have h := congrArg Units.val (hβ g)
    rw [Units.val_div_eq_div_val, AlgEquiv.smul_units_def, Units.coe_map, hfval,
      div_eq_iff (Units.ne_zero β)] at h
    exact h
  have hfix : ∀ g : L ≃ₐ[F] L, g ((β : L) ^ 2) = (β : L) ^ 2 := by
    intro g
    rw [map_pow, hβg, mul_pow, ← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq,
      Units.val_one, Int.cast_one, one_mul]
  obtain ⟨c, hc⟩ := (IsGalois.mem_range_algebraMap_iff_fixed ((β : L) ^ 2)).mpr hfix
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact Units.ne_zero β (pow_eq_zero_iff two_ne_zero |>.mp hc.symm)
  have hmem : Units.mk0 c hc0 ∈ sqClasses F L := ⟨β, by rw [Units.val_mk0, hc, sq]⟩
  refine ⟨⟨Units.mk0 c hc0, hmem⟩, int_units_hom_ext fun g => ?_⟩
  have hspec := kummerHom_spec h2 ⟨Units.mk0 c hc0, hmem⟩ (b := (β : L))
    (by show (β : L) ^ 2 = algebraMap F L c; exact hc.symm) g
  rw [hβg] at hspec
  have hcast := mul_right_cancel₀ (Units.ne_zero β) hspec
  have h11 : (1 : L) ≠ -1 := by
    intro h
    apply h2
    linear_combination h
  constructor
  · intro h1
    rw [h1, Units.val_one, Int.cast_one] at hcast
    rcases Int.units_eq_one_or (χ g) with h | h
    · exact h
    · rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hcast
      exact absurd hcast.symm h11
  · intro h1
    rw [h1, Units.val_one, Int.cast_one] at hcast
    rcases Int.units_eq_one_or (kummerHom h2 ⟨Units.mk0 c hc0, hmem⟩ g) with h | h
    · exact h
    · rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hcast
      exact absurd hcast h11

/-- **Kummer theory for quadratic characters** (proof of Corollary 6.1 and of Theorem 6.2 (b)).
For a finite Galois extension `L/F` with `2 ≠ 0`,
`(Fˣ ∩ L^{×2}) / F^{×2} ≃* Hom(Gal(L/F), {±1})`. -/
noncomputable def kummerEquiv (h2 : (2 : L) ≠ 0) :
    sqClasses F L ⧸ (sqSub F).subgroupOf (sqClasses F L) ≃* ((L ≃ₐ[F] L) →* ℤˣ) :=
  (QuotientGroup.quotientMulEquivOfEq (kummerHom_ker h2).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (kummerHom_surjective h2))

/-- `|(Fˣ ∩ L^{×2}) / F^{×2}| = |Hom(Gal(L/F), {±1})|`. -/
theorem card_sqClasses_quotient (h2 : (2 : L) ≠ 0) :
    Nat.card (sqClasses F L ⧸ (sqSub F).subgroupOf (sqClasses F L)) =
      Nat.card ((L ≃ₐ[F] L) →* ℤˣ) :=
  Nat.card_congr (kummerEquiv h2).toEquiv

/-- An element of `Fˣ ∩ L^{×2}` from a nonzero `x ∈ F` that is a square in `L`. -/
def sqClassesMk {x : F} (hx0 : x ≠ 0) (hxL : IsSquare (algebraMap F L x)) : sqClasses F L :=
  ⟨Units.mk0 x hx0, hxL⟩

omit [FiniteDimensional F L] [IsGalois F L] in
theorem kummerHom_mk_mul (h2 : (2 : L) ≠ 0) {x y : F} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hxL : IsSquare (algebraMap F L x)) (hyL : IsSquare (algebraMap F L y)) :
    kummerHom h2 (sqClassesMk (mul_ne_zero hx0 hy0) (by rw [map_mul]; exact hxL.mul hyL)) =
      kummerHom h2 (sqClassesMk hx0 hxL) * kummerHom h2 (sqClassesMk hy0 hyL) := by
  rw [← (kummerHom h2).map_mul]
  congr 1
  apply Subtype.ext
  apply Units.ext
  rfl

theorem int_units_hom_mul_self {G : Type*} [Group G] (χ : G →* ℤˣ) : χ * χ = 1 :=
  MonoidHom.ext fun g => by rw [MonoidHom.mul_apply, Int.units_mul_self, MonoidHom.one_apply]

/-- **Kummer counting** (the counting step in the proof of Corollary 6.1). Suppose that
`Gal(L/F)` has at most `2 ^ m` quadratic characters, and let `D 0, …, D (m - 1) ∈ F` be nonzero
squares in `L` that are independent modulo `F^{×2}` (their relation module over `F` is `0`). Then
every nonzero `d ∈ F` that is a square in `L` lies in `F^{×2} ⟨D 0, …, D (m - 1)⟩`. -/
theorem exists_isSquare_mul_prod_of_card_le (h2 : (2 : L) ≠ 0) {m : ℕ}
    (hcard : Nat.card ((L ≃ₐ[F] L) →* ℤˣ) ≤ 2 ^ m)
    (D : Fin m → F) (hD0 : ∀ i, D i ≠ 0) (hDL : ∀ i, IsSquare (algebraMap F L (D i)))
    (hind : relationModule D hD0 = ⊥) {d : F} (hd0 : d ≠ 0) (hdL : IsSquare (algebraMap F L d)) :
    ∃ v : Fin m → ZMod 2, IsSquare (d * ∏ i, D i ^ (v i).val) := by
  have hP0 : ∀ v : Fin m → ZMod 2, ∏ i, D i ^ (v i).val ≠ 0 := fun v =>
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hD0 i)
  have hPL : ∀ v : Fin m → ZMod 2, IsSquare (algebraMap F L (∏ i, D i ^ (v i).val)) := by
    intro v
    rw [map_prod]
    exact Finset.prod_induction _ (fun x => IsSquare x) (fun _ _ hx hy => hx.mul hy)
      IsSquare.one fun i _ => by rw [map_pow]; exact (hDL i).pow _
  let Φ : (Fin m → ZMod 2) → ((L ≃ₐ[F] L) →* ℤˣ) := fun v =>
    kummerHom h2 (sqClassesMk (hP0 v) (hPL v))
  -- the product of two products of the `D i` is a product of the `D i` times a square
  have key : ∀ v w : Fin m → ZMod 2, (∏ i, D i ^ ((v + w) i).val) *
      (∏ i, D i ^ ((v i).val * (w i).val)) ^ 2 = (∏ i, D i ^ (v i).val) * ∏ i, D i ^ (w i).val := by
    intro v w
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => pow_val_add_mul (D i) (v i) (w i)
  have hΦinj : Function.Injective Φ := by
    intro v w hvw
    have h1 : kummerHom h2 (sqClassesMk (mul_ne_zero (hP0 v) (hP0 w))
        (by rw [map_mul]; exact (hPL v).mul (hPL w))) = 1 := by
      rw [kummerHom_mk_mul]
      change Φ v * Φ w = 1
      rw [hvw, int_units_hom_mul_self]
    rw [kummerHom_eq_one_iff] at h1
    have h1' : IsSquare ((∏ i, D i ^ (v i).val) * ∏ i, D i ^ (w i).val) := h1
    rw [← key] at h1'
    have hsq := isSquare_of_mul_sq (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hD0 i)) h1'
    have hmem : v + w ∈ relationModule D hD0 := (mem_relationModule D hD0 _).mpr hsq
    rw [hind, Submodule.mem_bot] at hmem
    have : v = -w := eq_neg_of_add_eq_zero_left hmem
    rw [this]
    funext i
    simp only [Pi.neg_apply]
    exact ZModModule.neg_eq_self (w i)
  have hcardle : Nat.card ((L ≃ₐ[F] L) →* ℤˣ) ≤ Nat.card (Fin m → ZMod 2) := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin]
    exact hcard
  obtain ⟨v, hv⟩ := (hΦinj.bijective_of_nat_card_le hcardle).2
    (kummerHom h2 (sqClassesMk hd0 hdL))
  refine ⟨v, ?_⟩
  have h1 : kummerHom h2 (sqClassesMk (mul_ne_zero hd0 (hP0 v))
      (by rw [map_mul]; exact hdL.mul (hPL v))) = 1 := by
    rw [kummerHom_mk_mul]
    change kummerHom h2 (sqClassesMk hd0 hdL) * Φ v = 1
    rw [hv, int_units_hom_mul_self]
  rw [kummerHom_eq_one_iff] at h1
  exact h1

/-- **Kummer duality for quadratic extensions** (plan item G.7): for a finite Galois extension `L/F`
with `2 ≠ 0`, `(Fˣ ∩ L^{×2}) / F^{×2} ≃* Hom(Gal(L/F), {±1})`. -/
theorem kummer_quadratic_duality (h2 : (2 : L) ≠ 0) :
    Nonempty (sqClasses F L ⧸ (sqSub F).subgroupOf (sqClasses F L) ≃* ((L ≃ₐ[F] L) →* ℤˣ)) :=
  ⟨kummerEquiv h2⟩

end Kummer

end GaloisGroups
