import Mathlib.FieldTheory.KummerExtension
import Mathlib.Algebra.Group.Equiv.Basic

/-!
# Kummer duality: fixed roots of unity and the Kummer character

Let `L/K` be a field extension and `p` a positive integer such that `K` contains a primitive
`p`-th root of unity `ζ`. This module collects the elementary algebra used by `KummerDuality`.

1. `algEquiv_apply_eq_of_pow_eq_one`: every `p`-th root of unity in `L` is fixed by every
   `K`-algebra automorphism of `L`. The roots of `X^p - 1` in `L` are exactly the powers of the
   image of `ζ`, so a `K`-algebra automorphism fixes all of them.
2. `kummerChar`: for `β ∈ L^×` with `σ β ^ p = β ^ p` for all `σ`, the map
   `σ ↦ σ β / β` is a monoid homomorphism `Gal(L/K) →* rootsOfUnity p L`. Its value is a
   `p`-th root of unity because it is the quotient of two elements with the same `p`-th power.
3. `kummerChar_eq_one_iff`: the character is trivial at `σ` exactly when `σ` fixes `β`.
4. Compatibility lemmas: multiplicativity in `β`, triviality on elements of `K`, and the
   statement that the character only depends on `β` up to a scalar in `K^×`.

No Galois or finiteness hypothesis is needed in this file; those enter in `KummerDuality`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial IntermediateField

section RootsFixed

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **A `p`-th root of unity in `L` is fixed by `Gal(L/K)`.** If `ζ ∈ K` is a primitive
`p`-th root of unity, then every `η ∈ L` with `η ^ p = 1` is a power of the image of `ζ`, hence
is fixed by every `K`-algebra automorphism of `L`. -/
theorem algEquiv_apply_eq_of_pow_eq_one {p : ℕ} [NeZero p] {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) (g : L ≃ₐ[K] L) {η : L} (hη : η ^ p = 1) :
    g η = η := by
  have hζL : IsPrimitiveRoot (algebraMap K L ζ) p :=
    hζ.map_of_injective (algebraMap K L).injective
  obtain ⟨i, -, rfl⟩ := hζL.eq_pow_of_pow_eq_one hη
  rw [map_pow, AlgEquiv.commutes]

end RootsFixed

section KummerChar

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **The Kummer character of `β`.** For `β ∈ L^×` whose `p`-th power is fixed by every
`K`-algebra automorphism of `L`, the quotient `σ β / β` is a `p`-th root of unity. The assignment
`σ ↦ σ β / β` is a monoid homomorphism `Gal(L/K) →* rootsOfUnity p L`: multiplicativity uses that
`p`-th roots of unity in `L` are fixed by `Gal(L/K)`. -/
noncomputable def kummerChar {p : ℕ} [NeZero p] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (β : L) (hβ0 : β ≠ 0)
    (hβp : ∀ g : L ≃ₐ[K] L, g β ^ p = β ^ p) :
    (L ≃ₐ[K] L) →* rootsOfUnity p L where
  toFun g := rootsOfUnity.mkOfPowEq (g β / β) (by
    rw [div_pow, hβp g, div_self (pow_ne_zero p hβ0)])
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    change β / β = 1
    exact div_self hβ0
  map_mul' g h := by
    apply Subtype.ext
    apply Units.ext
    simp only [rootsOfUnity.coe_mkOfPowEq, Subgroup.coe_mul, Units.val_mul]
    have hroot : (h β / β) ^ p = 1 := by
      rw [div_pow, hβp h, div_self (pow_ne_zero p hβ0)]
    have hfix : g (h β / β) = h β / β := algEquiv_apply_eq_of_pow_eq_one hζ g hroot
    have hgβ0 : g β ≠ 0 := by simpa using hβ0
    rw [AlgEquiv.mul_apply]
    calc g (h β) / β = (g (h β) / g β) * (g β / β) := by
          field_simp
      _ = g (h β / β) * (g β / β) := by rw [map_div₀]
      _ = (h β / β) * (g β / β) := by rw [hfix]
      _ = (g β / β) * (h β / β) := mul_comm _ _

/-- Evaluation of the Kummer character on the level of `L`. -/
@[simp]
theorem kummerChar_coe_apply {p : ℕ} [NeZero p] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (β : L) (hβ0 : β ≠ 0) (hβp : ∀ g : L ≃ₐ[K] L, g β ^ p = β ^ p)
    (g : L ≃ₐ[K] L) :
    (((kummerChar hζ β hβ0 hβp g : rootsOfUnity p L) : Lˣ) : L) = g β / β :=
  rfl

/-- The Kummer character is trivial at `σ` exactly when `σ` fixes `β`. -/
theorem kummerChar_eq_one_iff {p : ℕ} [NeZero p] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (β : L) (hβ0 : β ≠ 0) (hβp : ∀ g : L ≃ₐ[K] L, g β ^ p = β ^ p)
    (g : L ≃ₐ[K] L) :
    kummerChar hζ β hβ0 hβp g = 1 ↔ g β = β := by
  constructor
  · intro h
    have hcoe : g β / β = 1 := by
      have hval := congrArg (fun x : rootsOfUnity p L => ((x : Lˣ) : L)) h
      rw [kummerChar_coe_apply] at hval
      simpa using hval
    exact (div_eq_one_iff_eq hβ0).mp hcoe
  · intro h
    apply Subtype.ext
    apply Units.ext
    rw [kummerChar_coe_apply]
    rw [h, div_self hβ0]
    simp

/-- Contributing to the Kummer pairing: a `p`-th root `β` of an element of `K` gives a character
of `Gal(L/K)`. This is the form used by the duality statement. -/
theorem kummerChar_of_pow_mem_range {p : ℕ} [NeZero p] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    {β : L} (hβ0 : β ≠ 0) {a : K} (hβ : β ^ p = algebraMap K L a) :
    ∃ H : (L ≃ₐ[K] L) →* rootsOfUnity p L,
      ∀ g : L ≃ₐ[K] L, (((H g : rootsOfUnity p L) : Lˣ) : L) = g β / β := by
  have hβp : ∀ g : L ≃ₐ[K] L, g β ^ p = β ^ p := by
    intro g
    rw [← map_pow, hβ, AlgEquiv.commutes, ← hβ]
  refine ⟨kummerChar hζ β hβ0 hβp, fun g => kummerChar_coe_apply hζ β hβ0 hβp g⟩

/-- **Multiplicativity in `β`.** The character of a product is the product of the characters. -/
theorem kummerChar_mul {p : ℕ} [NeZero p] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    {β₁ β₂ : L} (h₁0 : β₁ ≠ 0) (h₂0 : β₂ ≠ 0)
    (h₁p : ∀ g : L ≃ₐ[K] L, g β₁ ^ p = β₁ ^ p)
    (h₂p : ∀ g : L ≃ₐ[K] L, g β₂ ^ p = β₂ ^ p) :
    kummerChar hζ (β₁ * β₂) (mul_ne_zero h₁0 h₂0)
        (fun g => by rw [map_mul, mul_pow, h₁p g, h₂p g, mul_pow]) =
      kummerChar hζ β₁ h₁0 h₁p * kummerChar hζ β₂ h₂0 h₂p := by
  refine MonoidHom.ext fun g => ?_
  refine Subtype.ext ?_
  refine Units.ext ?_
  rw [kummerChar_coe_apply, MonoidHom.mul_apply]
  simp only [Subgroup.coe_mul, Units.val_mul, kummerChar_coe_apply]
  simp only [map_mul]
  field_simp

/-- **The character depends only on the `p`-th power.** If `β` and `β'` have the same `p`-th
power, their Kummer characters agree: `β' / β` is a `p`-th root of unity and is fixed by every
`K`-algebra automorphism. -/
theorem kummerChar_congr_of_pow_eq {p : ℕ} [NeZero p] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    {β β' : L} (hβ0 : β ≠ 0) (hβ'0 : β' ≠ 0)
    (hβp : ∀ g : L ≃ₐ[K] L, g β ^ p = β ^ p)
    (hβ'p : ∀ g : L ≃ₐ[K] L, g β' ^ p = β' ^ p)
    (hpow : β' ^ p = β ^ p) :
    kummerChar hζ β' hβ'0 hβ'p = kummerChar hζ β hβ0 hβp := by
  refine MonoidHom.ext fun g => ?_
  refine rootsOfUnity.coe_injective (n := p) ?_
  change g β' / β' = g β / β
  have hroot : (β' / β) ^ p = 1 := by
    rw [div_pow, hpow, div_self (pow_ne_zero p hβ0)]
  have hfix : g (β' / β) = β' / β := algEquiv_apply_eq_of_pow_eq_one hζ g hroot
  rw [div_eq_div_iff (by simpa using g.injective.ne hβ'0)
    (by simpa using g.injective.ne hβ0)]
  have hrel : g β' / g β = β' / β := by
    rw [← map_div₀, hfix]
  rw [div_eq_div_iff (by simpa using g.injective.ne hβ0) hβ0] at hrel
  rw [mul_comm (g β) β']
  exact hrel

/-- **Triviality on `K`.** An element of the base field has trivial Kummer character. -/
theorem kummerChar_eq_one_of_mem_range {p : ℕ} [NeZero p] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    {β : L} (hβ0 : β ≠ 0) (hβp : ∀ g : L ≃ₐ[K] L, g β ^ p = β ^ p)
    (hβ : ∃ b : K, algebraMap K L b = β) :
    kummerChar hζ β hβ0 hβp = 1 := by
  obtain ⟨b, rfl⟩ := hβ
  refine MonoidHom.ext fun g => ?_
  exact (kummerChar_eq_one_iff hζ (algebraMap K L b) hβ0 hβp g).mpr (g.commutes b)

/-- **Invariance under a scalar in `K^×`.** Replacing `β` by `c β` with `c ∈ K^×` does not change
the Kummer character. -/
theorem kummerChar_mul_algebraMap {p : ℕ} [NeZero p] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    {β : L} (hβ0 : β ≠ 0)
    (hβp : ∀ g : L ≃ₐ[K] L, g β ^ p = β ^ p) {c : K} (hc0 : c ≠ 0) :
    kummerChar hζ (algebraMap K L c * β)
        (mul_ne_zero (by simpa using (algebraMap K L).injective.ne hc0) hβ0)
        (fun g => by
          rw [map_mul, mul_pow, AlgEquiv.commutes, hβp g, mul_pow]) =
      kummerChar hζ β hβ0 hβp := by
  refine MonoidHom.ext fun g => ?_
  refine Subtype.ext ?_
  refine Units.ext ?_
  rw [kummerChar_coe_apply, kummerChar_coe_apply, map_mul, AlgEquiv.commutes]
  have hc : algebraMap K L c ≠ 0 := by
    simpa using (algebraMap K L).injective.ne hc0
  field_simp

end KummerChar

end GaloisGroups.E2E.Primitive
