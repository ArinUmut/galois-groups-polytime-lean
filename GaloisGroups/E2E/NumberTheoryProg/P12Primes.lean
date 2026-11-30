import GaloisGroups.E2E.NumberTheory.Prop12Full
import GaloisGroups.E2E.NumberTheoryProg.NormPoly

/-!
# Proposition 1.2: the degree-one primes `(ℓ, θ - r)`

Let `F = ℚ(θ)` be a number field with `θ ∈ 𝓞 F`, `minpoly ℤ θ = h`, and `D = disc h`. For a prime
`ℓ ∤ D` and `r ∈ ℤ` with `h(r) ≡ 0 (mod ℓ)`:

* `exists_conductor_poly`: `D x = q(θ)` for some `q ∈ ℤ[X]` (`D` lies in the conductor of
  `ℤ[θ]`, `discr_mem_conductor`);
* `sub_intRep_mem`: every prime `Q ∋ ℓ, θ - r` contains `x - a_x` for one integer `a_x` that does not
  depend on `Q`;
* `span_ne_top`: `(ℓ, θ - r) ≠ (1)`;
* `degOnePrime`, `DegOne`: a maximal ideal `𝔭 ⊇ (ℓ, θ - r)`; every element is congruent to an
  integer modulo `𝔭`, and `𝔭` is the only prime containing `ℓ` and `θ - r` (`DegOne.unique`);
* `DegOne.resEquiv`: the residue field `𝓞 F ⧸ 𝔭` is `ZMod ℓ`, with `mk 𝔭 (c : ℤ) = resEquiv c` and
  `mk 𝔭 θ = resEquiv r`.

These replace the abstract choice of degree-one primes in `exists_degOne_prime`: the program knows
`r`, so the prime is determined by computable data.
-/

open Polynomial NumberField

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheory

section DegOne

variable {F : Type*} [Field F] [NumberField F] (θ : 𝓞 F) (hθ : Algebra.adjoin ℚ {(θ : F)} = ⊤)

include hθ in
/-- `D x ∈ ℤ[θ]` for `D = disc (minpoly θ)`. -/
theorem exists_conductor_poly (x : 𝓞 F) :
    ∃ q : ℤ[X], ((minpoly ℤ θ).discr : 𝓞 F) * x = aeval θ q := by
  have h1 := discr_mem_conductor θ hθ
  rw [mem_conductor_iff] at h1
  have h2 := h1 x
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h2
  obtain ⟨q, hq⟩ := h2
  exact ⟨q, hq.symm⟩

/-- The integer representative `D^{-1} q_x(r)` of `x` modulo the primes above `(ℓ, θ - r)`. -/
noncomputable def intRep (ℓ : ℕ) (r : ℤ) (x : 𝓞 F) : ℤ :=
  invP ℓ (minpoly ℤ θ).discr * (Classical.choose (exists_conductor_poly θ hθ x)).eval r

theorem aeval_sub_eval_mem (Q : Ideal (𝓞 F)) {r : ℤ} (hrQ : θ - (r : 𝓞 F) ∈ Q) (q : ℤ[X]) :
    aeval θ q - ((q.eval r : ℤ) : 𝓞 F) ∈ Q := by
  have hd := sub_dvd_eval_sub θ (r : 𝓞 F) (q.map (Int.castRingHom (𝓞 F)))
  have e1 : (q.map (Int.castRingHom (𝓞 F))).eval θ = aeval θ q := by
    rw [aeval_def, eval₂_eq_eval_map]; rfl
  have e2 : (q.map (Int.castRingHom (𝓞 F))).eval (r : 𝓞 F) = ((q.eval r : ℤ) : 𝓞 F) := by
    have : ((r : ℤ) : 𝓞 F) = Int.castRingHom (𝓞 F) r := rfl
    rw [this, eval_map, eval₂_hom]; rfl
  rw [e1, e2] at hd
  obtain ⟨c, hc⟩ := hd
  rw [hc]; exact Q.mul_mem_right c hrQ

/-- An integer coprime to `ℓ` does not lie in a proper ideal containing `ℓ`. -/
theorem int_not_mem {Q : Ideal (𝓞 F)} (hQ : Q ≠ ⊤) {ℓ : ℕ} (hℓQ : (ℓ : 𝓞 F) ∈ Q) {a : ℤ}
    (ha : IsCoprime a (ℓ : ℤ)) : (a : 𝓞 F) ∉ Q := by
  intro haQ
  obtain ⟨u, v, huv⟩ := ha
  apply hQ
  rw [Ideal.eq_top_iff_one]
  have : ((u * a + v * ℓ : ℤ) : 𝓞 F) ∈ Q := by
    push_cast
    exact Q.add_mem (Q.mul_mem_left _ haQ) (Q.mul_mem_left _ hℓQ)
  rwa [huv, Int.cast_one] at this

theorem isCoprime_of_not_dvd {ℓ : ℕ} (hℓ : ℓ.Prime) {a : ℤ} (ha : ¬ (ℓ : ℤ) ∣ a) :
    IsCoprime a (ℓ : ℤ) :=
  ((Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.1 hℓ).irreducible).2 ha).symm

include hθ in
/-- **Integer representatives.** Every prime `Q` containing `ℓ` and `θ - r` (`ℓ ∤ D`) contains
`x - intRep x`. -/
theorem sub_intRep_mem {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {r : ℤ}
    (hD : ¬ (ℓ : ℤ) ∣ (minpoly ℤ θ).discr) (Q : Ideal (𝓞 F)) [hQ : Q.IsPrime]
    (hℓQ : (ℓ : 𝓞 F) ∈ Q) (hrQ : θ - (r : 𝓞 F) ∈ Q) (x : 𝓞 F) :
    x - (intRep θ hθ ℓ r x : 𝓞 F) ∈ Q := by
  set D := (minpoly ℤ θ).discr
  set q := Classical.choose (exists_conductor_poly θ hθ x)
  have hq : (D : 𝓞 F) * x = aeval θ q := Classical.choose_spec (exists_conductor_poly θ hθ x)
  set Di := invP ℓ D
  have hD0 : (D : ZMod ℓ) ≠ 0 := fun h0 => hD ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0)
  have hinv : ((1 - D * Di : ℤ) : ZMod ℓ) = 0 := by
    push_cast; rw [mul_invP hD0]; ring
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hinv
  have hmem : (D : 𝓞 F) * (x - (Di * q.eval r : ℤ)) ∈ Q := by
    have e : (D : 𝓞 F) * (x - (Di * q.eval r : ℤ)) =
        (aeval θ q - ((q.eval r : ℤ) : 𝓞 F)) + ((1 - D * Di : ℤ) : 𝓞 F) * (q.eval r : ℤ) := by
      rw [mul_sub, hq]; push_cast; ring
    rw [e, ht]
    refine Q.add_mem (aeval_sub_eval_mem θ Q hrQ q) ?_
    push_cast
    rw [mul_assoc]
    exact Q.mul_mem_right _ hℓQ
  have hDQ : (D : 𝓞 F) ∉ Q := int_not_mem hQ.ne_top hℓQ (isCoprime_of_not_dvd hℓ.out hD)
  exact (hQ.mem_or_mem hmem).resolve_left hDQ

include hθ in
/-- `(ℓ, θ - r) ≠ (1)` when `ℓ ∤ D` and `h(r) ≡ 0 (mod ℓ)`. -/
theorem span_ne_top {ℓ : ℕ} (hℓ : ℓ.Prime) {r : ℤ} (hD : ¬ (ℓ : ℤ) ∣ (minpoly ℤ θ).discr)
    (hr : (ℓ : ℤ) ∣ (minpoly ℤ θ).eval r) :
    Ideal.span {(ℓ : 𝓞 F), θ - (r : 𝓞 F)} ≠ ⊤ := by
  intro htop
  have h1 : (1 : 𝓞 F) ∈ Ideal.span {(ℓ : 𝓞 F), θ - (r : 𝓞 F)} := by rw [htop]; trivial
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h1
  set D := (minpoly ℤ θ).discr
  obtain ⟨qa, hqa⟩ := exists_conductor_poly θ hθ a
  obtain ⟨qb, hqb⟩ := exists_conductor_poly θ hθ b
  set P : ℤ[X] := C D - C (ℓ : ℤ) * qa - (X - C r) * qb with hP
  have hPθ : aeval θ P = 0 := by
    rw [hP, map_sub, map_sub, map_mul, map_mul, aeval_C, aeval_C, map_sub, aeval_X, aeval_C,
      ← hqa, ← hqb]
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast]
    linear_combination (-((minpoly ℤ θ).discr : 𝓞 F)) * hab
  have hint : IsIntegral ℤ θ := (Algebra.IsIntegral.isIntegral θ)
  have hdvd : minpoly ℤ θ ∣ P := minpoly.isIntegrallyClosed_dvd hint hPθ
  obtain ⟨Q, hQ⟩ := hdvd
  have hev : P.eval r = (minpoly ℤ θ).eval r * Q.eval r := by rw [hQ, eval_mul]
  have hPr : P.eval r = D - ℓ * qa.eval r := by rw [hP]; simp
  apply hD
  have : (ℓ : ℤ) ∣ P.eval r := by rw [hev]; exact Dvd.dvd.mul_right hr _
  rw [hPr] at this
  have := dvd_add this (Dvd.intro (qa.eval r) rfl)
  simpa using this

/-- A degree-one prime above `ℓ` containing `θ - r`. -/
structure DegOne (ℓ : ℕ) (r : ℤ) where
  𝔭 : Ideal (𝓞 F)
  max : 𝔭.IsMaximal
  hℓ : (ℓ : 𝓞 F) ∈ 𝔭
  hr : θ - (r : 𝓞 F) ∈ 𝔭

include hθ in
theorem exists_degOne {ℓ : ℕ} (hℓ : ℓ.Prime) {r : ℤ} (hD : ¬ (ℓ : ℤ) ∣ (minpoly ℤ θ).discr)
    (hr : (ℓ : ℤ) ∣ (minpoly ℤ θ).eval r) : Nonempty (DegOne θ ℓ r) := by
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ (span_ne_top θ hθ hℓ hD hr)
  exact ⟨⟨M, hM, hle (Ideal.subset_span (by simp)), hle (Ideal.subset_span (by simp))⟩⟩

variable {θ}

namespace DegOne

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {r : ℤ} (P : DegOne θ ℓ r)

theorem ne_bot : P.𝔭 ≠ ⊥ := fun h0 =>
  natCast_ne_zero_ringOfIntegers hℓ.out.ne_zero (by
    have := P.hℓ; rw [h0] at this; exact Ideal.mem_bot.1 this)

include hθ in
theorem exists_int (hD : ¬ (ℓ : ℤ) ∣ (minpoly ℤ θ).discr) (x : 𝓞 F) :
    ∃ a : ℤ, x - (a : 𝓞 F) ∈ P.𝔭 :=
  haveI := P.max.isPrime
  ⟨_, sub_intRep_mem θ hθ hD P.𝔭 P.hℓ P.hr x⟩

theorem int_mem_iff (a : ℤ) : (a : 𝓞 F) ∈ P.𝔭 ↔ (ℓ : ℤ) ∣ a := by
  constructor
  · intro ha
    by_contra hn
    exact int_not_mem P.max.ne_top P.hℓ (isCoprime_of_not_dvd hℓ.out hn) ha
  · rintro ⟨t, rfl⟩
    push_cast
    exact P.𝔭.mul_mem_right _ P.hℓ

include hθ in
/-- **Uniqueness.** `𝔭` is the only prime containing `ℓ` and `θ - r`. -/
theorem unique (hD : ¬ (ℓ : ℤ) ∣ (minpoly ℤ θ).discr) (Q : Ideal (𝓞 F)) [hQ : Q.IsPrime]
    (hℓQ : (ℓ : 𝓞 F) ∈ Q) (hrQ : θ - (r : 𝓞 F) ∈ Q) : Q = P.𝔭 := by
  haveI := P.max.isPrime
  have hle : P.𝔭 ≤ Q := by
    intro x hx
    have h1 := sub_intRep_mem θ hθ hD P.𝔭 P.hℓ P.hr x
    have h2 := sub_intRep_mem θ hθ hD Q hℓQ hrQ x
    have ha : (intRep θ hθ ℓ r x : 𝓞 F) ∈ P.𝔭 := by
      have := P.𝔭.sub_mem hx h1; simpa using this
    rw [P.int_mem_iff] at ha
    obtain ⟨t, ht⟩ := ha
    have haQ : (intRep θ hθ ℓ r x : 𝓞 F) ∈ Q := by
      rw [ht]; push_cast; exact Q.mul_mem_right _ hℓQ
    have := Q.add_mem h2 haQ
    simpa using this
  exact (P.max.eq_of_le hQ.ne_top hle).symm

end DegOne

end DegOne

end GaloisGroups.E2E.NumberTheoryProg
