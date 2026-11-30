import Mathlib

/-!
# Degree-one primes and roots modulo `p` (Kummer–Dedekind)

Paper reference: Proposition 1.2, "Primes" (E.3): "each having a prime `𝔭_j` of `F` of degree `1`
above it, by testing whether `h mod ℓ` has a root"; Theorem C2 (3) (G.31): counting degree-one
primes.

`card_degOne_primesOver`: for `θ ∈ 𝓞 K` and a prime `p ∤ exponent θ` (Mathlib's condition
`ℤ[θ]` is `p`-maximal), the primes of `𝓞 K` above `p` with residue degree `1` are as many as the
distinct roots of `minpoly θ` modulo `p`. It is derived from Mathlib's
`NumberField.Ideal.primesOverSpanEquivMonicFactorsMod`.
-/

open Polynomial NumberField NumberField.RingOfIntegers UniqueFactorizationMonoid

namespace GaloisGroups.E2E.NumberTheory

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {p : ℕ} [hp : Fact p.Prime]

/-- Degree-one monic irreducible factors of `ḡ` are the `X - a` for the roots `a` of `ḡ`. -/
theorem card_degOne_monicFactorsMod :
    ((monicFactorsMod θ p).filter fun Q => Q.natDegree = 1).card =
      ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))).roots.toFinset.card := by
  classical
  set g := (minpoly ℤ θ).map (Int.castRingHom (ZMod p))
  have hg0 : g ≠ 0 := (minpoly.monic θ.isIntegral).map _ |>.ne_zero
  apply Finset.card_nbij' (fun Q => -Q.coeff 0) (fun a => X - C a)
  · intro Q hQ
    obtain ⟨hQm, hQ1⟩ := Finset.mem_filter.1 hQ
    obtain ⟨-, hmon, hdvd⟩ := mem_monicFactorsMod_iff.1 hQm
    have hQeq : Q = X - C (-Q.coeff 0) := by
      rw [map_neg, sub_neg_eq_add]; exact hmon.eq_X_add_C hQ1
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hg0, ← dvd_iff_isRoot, ← hQeq]
    exact hdvd
  · intro a ha
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hg0] at ha
    rw [Finset.mem_coe, Finset.mem_filter, mem_monicFactorsMod_iff]
    exact ⟨⟨irreducible_X_sub_C a, monic_X_sub_C a, dvd_iff_isRoot.2 ha⟩, natDegree_X_sub_C a⟩
  · intro Q hQ
    obtain ⟨hQm, hQ1⟩ := Finset.mem_filter.1 hQ
    obtain ⟨-, hmon, -⟩ := mem_monicFactorsMod_iff.1 hQm
    simp only
    rw [map_neg, sub_neg_eq_add]; exact (hmon.eq_X_add_C hQ1).symm
  · intro a _
    simp

/-- **Degree-one primes ↔ roots modulo `p`.** If `p ∤ exponent θ`, the number of primes of `𝓞 K`
above `p` with residue degree `1` is the number of distinct roots of `minpoly θ` in `𝔽_p`. -/
theorem card_degOne_primesOver (hpe : ¬ p ∣ exponent θ) :
    Nat.card {P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) // (P : Ideal (𝓞 K)).inertiaDeg ℤ = 1} =
      ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))).roots.toFinset.card := by
  classical
  set e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hpe
  have h1 : Nat.card {P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) //
      (P : Ideal (𝓞 K)).inertiaDeg ℤ = 1} =
      Nat.card {Q : monicFactorsMod θ p // (Q : (ZMod p)[X]).natDegree = 1} :=
    Nat.card_congr (e.subtypeEquiv fun P => by
      rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_apply hpe])
  rw [h1, ← card_degOne_monicFactorsMod, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
  congr 1
  ext Q
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨Q', hQ'⟩, h, rfl⟩; exact ⟨hQ', h⟩
  · rintro ⟨hQ, h⟩; exact ⟨⟨Q, hQ⟩, h, rfl⟩

end GaloisGroups.E2E.NumberTheory
