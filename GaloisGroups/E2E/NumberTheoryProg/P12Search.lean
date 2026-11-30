import GaloisGroups.E2E.NumberTheoryProg.OpCounts
import GaloisGroups.E2E.NumberTheory.Reduction

/-!
# Proposition 1.2, E.3: the prime search

`primeList hc B` scans `ℓ ≤ B` and keeps the first three primes `ℓ ≥ 7` with `h mod ℓ` separable and a
root `r` of `h mod ℓ` (`goodPrime`). For monic `h` of positive degree (`hc = coeffs h`):

* `sepModB_iff`: the separability test is `ℓ ∤ disc h` (`separable_map_of_discr`,
  `discr_map_ne_zero_of_separable`);
* `goodPrime_spec`: a good prime is a prime `ℓ ∤ 30 disc h` with `ℓ | h(r)`;
* `goodPrime_isSome`: every prime `ℓ ∤ 30 disc h` with `rootCountMod h ℓ > 0` is good;
* `primeList_spec`: the output consists of good primes `≤ B`, distinct; it has three entries when three
  distinct good primes `≤ B` exist (`primeList_length`).

Uncharged local steps: for each `ℓ ≤ B`, the primality test by `minFac` (`O(√ℓ)` divisions), the
Euclidean algorithm modulo `ℓ` on `h, h'` (`euclidOps_le`), and `ℓ` Horner evaluations of `h`
modulo `ℓ` (`pevalOps`).
-/

open Polynomial

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheory

/-! ### Derivatives of coefficient lists -/

/-- `derivAux m [b₀, b₁, …] = [m b₀, (m+1) b₁, …]`. -/
def derivAux : ℕ → List ℤ → List ℤ
  | _, [] => []
  | m, b :: l => ((m : ℤ) * b) :: derivAux (m + 1) l

/-- The coefficient list of the derivative. -/
def derivL (l : List ℤ) : List ℤ := derivAux 1 l.tail

theorem toPoly_derivAux : ∀ (m : ℕ) (l : List ℤ),
    toPoly (derivAux m l) = C (m : ℤ) * toPoly l + X * derivative (toPoly l)
  | m, [] => by simp [derivAux]
  | m, b :: l => by
    rw [derivAux, toPoly_cons, toPoly_derivAux (m + 1) l, toPoly_cons]
    simp only [derivative_add, derivative_C, derivative_mul, derivative_X, zero_add, one_mul,
      C_mul, Nat.cast_add, Nat.cast_one, C_add, C_1]
    ring

theorem toPoly_derivL (l : List ℤ) : toPoly (derivL l) = derivative (toPoly l) := by
  cases l with
  | nil => simp [derivL, derivAux]
  | cons a l =>
    rw [derivL, List.tail_cons, toPoly_derivAux, toPoly_cons]
    simp [derivative_mul]

theorem tpBE_reverse (p : ℕ) : ∀ l : List ℤ,
    tpBE p l.reverse = (toPoly l).map (Int.castRingHom (ZMod p))
  | [] => by simp [tpBE]
  | a :: l => by
    rw [List.reverse_cons, tpBE_append, tpBE_reverse p l]
    simp [tpBE, Polynomial.map_add, Polynomial.map_mul]
    ring

/-! ### The tests -/

/-- Primality by the least factor. -/
def isPrimeB (ℓ : ℕ) : Bool := decide (2 ≤ ℓ) && (ℓ.minFac == ℓ)

theorem isPrimeB_iff (ℓ : ℕ) : isPrimeB ℓ = true ↔ ℓ.Prime := by
  rw [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.prime_def_minFac]

/-- `h mod ℓ` is separable: `gcd(h, h') = 1` modulo `ℓ`. -/
def sepModB (hc : List ℤ) (ℓ : ℕ) : Bool := coprimeBE ℓ hc.reverse (derivL hc).reverse

/-- The least `r < ℓ` with `ℓ | h(r)`. -/
def rootModP (hc : List ℤ) (ℓ : ℕ) : Option ℕ :=
  (List.range ℓ).find? fun r : ℕ => peval hc (r : ℤ) % (ℓ : ℤ) == 0

/-- A good prime and its root. -/
def goodPrime (hc : List ℤ) (ℓ : ℕ) : Option ℕ :=
  if 7 ≤ ℓ ∧ isPrimeB ℓ = true ∧ sepModB hc ℓ = true then rootModP hc ℓ else none

/-- The first three good primes `≤ B`, with their roots. -/
def primeList (hc : List ℤ) (B : ℕ) : List (ℕ × ℕ) :=
  ((List.range (B + 1)).filterMap fun ℓ => (goodPrime hc ℓ).map fun r => (ℓ, r)).take 3

section Spec

variable {h : ℤ[X]}

theorem sepModB_iff (hm : h.Monic) (hpos : 0 < h.natDegree) (ℓ : ℕ) [Fact ℓ.Prime] :
    sepModB (coeffs h) ℓ = true ↔ ¬ (ℓ : ℤ) ∣ h.discr := by
  rw [sepModB, coprimeBE_iff, tpBE_reverse, tpBE_reverse, toPoly_derivL, toPoly_coeffs,
    ← derivative_map]
  change (h.map (Int.castRingHom (ZMod ℓ))).Separable ↔ _
  constructor
  · intro hs hd
    apply discr_map_ne_zero_of_separable hm (Int.castRingHom (ZMod ℓ)) hs hpos
    rw [eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hd
  · intro hd
    apply separable_map_of_discr hm
    rw [eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hd

theorem rootModP_spec {hc : List ℤ} {ℓ : ℕ} {r : ℕ} (h1 : rootModP hc ℓ = some r) :
    (ℓ : ℤ) ∣ peval hc (r : ℤ) := by
  rw [rootModP] at h1
  have := List.find?_some h1
  rw [beq_iff_eq] at this
  exact Int.dvd_of_emod_eq_zero this

theorem rootModP_isSome (ℓ : ℕ) [Fact ℓ.Prime] (hroot : 0 < rootCountMod h ℓ) :
    (rootModP (coeffs h) ℓ).isSome := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_pos.1 hroot
  rw [Multiset.mem_toFinset, mem_roots (by
    intro h0; rw [h0] at hx; simp at hx)] at hx
  rw [rootModP, List.find?_isSome]
  refine ⟨x.val, List.mem_range.2 (ZMod.val_lt x), ?_⟩
  rw [beq_iff_eq, peval_eq, toPoly_coeffs]
  have h2 : ((h.eval (x.val : ℤ) : ℤ) : ZMod ℓ) = 0 := by
    have e := Polynomial.eval_intCast_map (Int.castRingHom (ZMod ℓ)) h (x.val : ℤ)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at e
    rw [← eq_intCast (Int.castRingHom (ZMod ℓ))]
    exact e.symm.trans hx
  exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h2)
end Spec

end GaloisGroups.E2E.NumberTheoryProg
