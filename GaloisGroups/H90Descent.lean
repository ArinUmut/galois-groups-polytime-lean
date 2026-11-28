import Mathlib

/-!
# The Hilbert-90 descent identity (Lemma H90)

Let `F'/F` be quadratic with conjugation `x ↦ x̄`, and `η ∈ F'` with `N(η) = η η̄ = c²`, `c ∈ F`.
Put `θ = c + η`, so `N(θ) = (c + η)(c + η̄) ∈ F`.  Then `η · N(θ) = c · θ²`, hence
`η ≡ c · N(θ)  (mod F'^{×2})` whenever `N(θ) ≠ 0`: the Kummer class of `η` descends to `F`.
Only the ring identity is formalised here (the conjugation enters only through `η * ηb = c^2`).
-/

namespace GaloisGroups

theorem h90_identity {R : Type*} [CommRing R] (c η ηb : R) (h : η * ηb = c ^ 2) :
    η * ((c + η) * (c + ηb)) = c * (c + η) ^ 2 := by
  have e : η * ((c + η) * (c + ηb)) = c * (c + η) ^ 2 + (η * ηb - c ^ 2) * (c + η) := by ring
  rw [e, h]
  ring

/-- Square-class form: `η = (c · N(θ)) · (θ / N(θ))²`. -/
theorem h90_square_class {K : Type*} [Field K] (c η ηb : K) (h : η * ηb = c ^ 2)
    (hN : (c + η) * (c + ηb) ≠ 0) :
    η = (c * ((c + η) * (c + ηb))) * ((c + η) / ((c + η) * (c + ηb))) ^ 2 := by
  have key := h90_identity c η ηb h
  have hN' : ((c + η) * (c + ηb)) ^ 2 ≠ 0 := pow_ne_zero 2 hN
  rw [div_pow, mul_div_assoc', eq_div_iff hN']
  linear_combination ((c + η) * (c + ηb)) * key


end GaloisGroups
