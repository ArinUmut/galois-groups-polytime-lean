import Mathlib

/-!
# Analytic inputs: QRH, Chebotarev under a zero-free region, Serre's bound (plan §2.5)

Mathlib's `NumberField.dedekindZeta L` is the Dirichlet series `∑ #{I : N I = n} n^{-s}`; outside its
half-plane of convergence `Re s > 1` it takes the junk value `0`. A zero-free region to the left of
`Re s = 1` is therefore stated for the analytic continuation: `ZetaZeroFree L δ` asks for a function
holomorphic on `ℂ ∖ {1}` that agrees with the series on `Re s > 1` and has no zeros in
`Re s > 1 - δ`, `s ≠ 1`. By the identity theorem such a continuation is unique, so this is the
statement "ζ_L has no zeros in `Re s > 1 - δ`" of the paper. (The sketch in plan §2.5, which applies
`dedekindZeta L s ≠ 0` directly, would be false at every `s` with `Re s ≤ 1`.)

* `ZetaZeroFree`, `QRH δ`, `CureThornerQRH` (`QRH (1/32)`, [CT26]).
* `Li x = ∫_2^x dt / log t`.
* `frobClass K L 𝔭`: the Frobenius elements `σ ∈ Gal(L/K)` at primes `𝔓 ∣ 𝔭` (the condition
  of Mathlib's `IsArithFrobAt`); `IsUnramifiedIn K L 𝔭`; `chebPrimes K L C a x`: the nonzero primes `𝔭` of `𝓞 K`,
  unramified in `L`, with `a < N𝔭 ≤ x` and Frobenius class `C`.
* `FSWChebotarev δ` [FSW26, Theorem 1.1, Corollary 1.2], `FSWHypothesis` (all `δ ∈ (0, 1/2]`).
* `SerreDiscBound` [Ser81, Proposition 6].
* `AnalyticLiterature`: the conjunction of `FSWHypothesis` and `SerreDiscBound`.
-/

namespace GaloisGroups.E2E

open NumberField

noncomputable section

/-- `ζ_L` has no zeros in `Re s > 1 - δ`: some function holomorphic on `ℂ ∖ {1}` agrees with the
Dirichlet series `dedekindZeta L` on `Re s > 1` and does not vanish on `{s ≠ 1, Re s > 1 - δ}`. -/
def ZetaZeroFree (L : Type) [Field L] [NumberField L] (δ : ℝ) : Prop :=
  ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {1}ᶜ ∧ (∀ s : ℂ, 1 < s.re → F s = dedekindZeta L s) ∧
    ∀ s : ℂ, s ≠ 1 → 1 - δ < s.re → F s ≠ 0

/-- **QRH** with constant `δ`: for every number field `L`, `ζ_L(s) ≠ 0` for `Re s > 1 - δ`. -/
def QRH (δ : ℝ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], ZetaZeroFree L δ

/-- **Cureton–Thorner** [CT26, version 2]: QRH holds with `δ = 1/32`. Optional; it makes the results
conditional on QRH unconditional by instantiation. -/
def CureThornerQRH : Prop := QRH (1 / 32)

/-- The logarithmic integral `Li x = ∫_2^x dt / log t`. -/
def Li (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t

section Primes

variable (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

/-- The Frobenius elements of `Gal(L/K)` at the primes of `𝓞 L` above `𝔭`: `σ` with
`σ x ≡ x ^ N𝔭 (mod 𝔓)` for all `x ∈ 𝓞 L`, for a prime `𝔓` over `𝔭`. This is the definition of
Mathlib's `IsArithFrobAt (𝓞 K) σ 𝔓` (since `𝔓.under (𝓞 K) = 𝔭`), written out because the instance
`SMulCommClass Gal(L/K) (𝓞 K) (𝓞 L)` that `IsArithFrobAt` requires is not found by Mathlib's
instance search. -/
def frobClass (𝔭 : Ideal (𝓞 K)) : Set (L ≃ₐ[K] L) :=
  {σ | ∃ 𝔓 : Ideal (𝓞 L), 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧
    ∀ x : 𝓞 L, σ • x - x ^ Nat.card (𝓞 K ⧸ 𝔭) ∈ 𝔓}

/-- `𝔭` is unramified in `L`: every prime of `𝓞 L` above `𝔭` is unramified over `𝓞 K`. -/
def IsUnramifiedIn (𝔭 : Ideal (𝓞 K)) : Prop :=
  ∀ (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime], 𝔓.LiesOver 𝔭 → Algebra.IsUnramifiedAt (𝓞 K) 𝔓

/-- The primes counted by the Chebotarev density theorem: nonzero primes `𝔭` of `𝓞 K`, unramified in
`L`, with `a < N𝔭 ≤ x` and a Frobenius element in the class `C`. For unramified `𝔭` the Frobenius
elements above `𝔭` form one conjugacy class, so this is "Frobenius class `C`". -/
def chebPrimes (C : ConjClasses (L ≃ₐ[K] L)) (a x : ℝ) : Set (Ideal (𝓞 K)) :=
  {𝔭 | 𝔭.IsMaximal ∧ 𝔭 ≠ ⊥ ∧ IsUnramifiedIn K L 𝔭 ∧ a < (Ideal.absNorm 𝔭 : ℝ) ∧
    (Ideal.absNorm 𝔭 : ℝ) ≤ x ∧ ∃ σ ∈ C.carrier, σ ∈ frobClass K L 𝔭}

/-- The density `|C| / |Gal(L/K)|`. -/
def classDensity (C : ConjClasses (L ≃ₐ[K] L)) : ℝ :=
  (C.carrier.ncard : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ)

end Primes

/-- `Δ_L = |disc L|`, the absolute value of the absolute discriminant. -/
def absDisc (L : Type) [Field L] [NumberField L] : ℝ := |((NumberField.discr L : ℤ) : ℝ)|

/-- **Effective Chebotarev under a zero-free region** [FSW26, Theorem 1.1 and Corollary 1.2], as
stated in Theorem 2.10 of the paper. Let `L/K` be Galois with group `𝒢` such that `ζ_L` has no zeros
in `Re s > 1 - δ`, and `C` a conjugacy class.

* (a) For `x > 2`, `|π_C(x) - |C|/|𝒢| Li(x)| ≤ c₁ |C|/|𝒢| x^{1-δ} log(Δ_L^{1/δ} x^{n_L})`.
* (b) If `x ≥ c(δ) (log Δ_L)^{1/δ} (log log Δ_L)^{2/δ}`, at least `(1/4) |C|/|𝒢| x / log x` of these
  primes satisfy `x/2 < N𝔭 ≤ x`.

In (a) the constant `c₁` is absolute in [FSW26]; here it may depend on `δ`, which is weaker. In (b)
the hypothesis `Δ_L ≥ 3` (that is, `L ≠ ℚ`) excludes the value `log log 1 = 0` of Lean's logarithm,
for which the threshold would be `0`. (check: the exponents `1/δ`, `2/δ` and the form of (a).) -/
structure FSWChebotarev (δ : ℝ) : Prop where
  part_a : ∃ c₁ : ℝ, ∀ (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L], ZetaZeroFree L δ → ∀ (C : ConjClasses (L ≃ₐ[K] L)) (x : ℝ),
      2 < x →
      |((chebPrimes K L C 0 x).ncard : ℝ) - classDensity K L C * Li x| ≤
        c₁ * classDensity K L C * x ^ (1 - δ) *
          Real.log (absDisc L ^ (1 / δ) * x ^ (Module.finrank ℚ L))
  part_b : ∃ c : ℝ, ∀ (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L], ZetaZeroFree L δ → 3 ≤ absDisc L →
      ∀ (C : ConjClasses (L ≃ₐ[K] L)) (x : ℝ),
        c * Real.log (absDisc L) ^ (1 / δ) * Real.log (Real.log (absDisc L)) ^ (2 / δ) ≤ x →
          (1 / 4) * classDensity K L C * (x / Real.log x) ≤ ((chebPrimes K L C (x / 2) x).ncard : ℝ)

/-- [FSW26] for every `δ ∈ (0, 1/2]`. -/
def FSWHypothesis : Prop := ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → FSWChebotarev δ

/-- **Serre's discriminant bound** [Ser81, Proposition 6], for `M/ℚ` Galois:
`log Δ_M ≤ (n_M - 1) Σ_{p ∈ P(M)} log p + n_M log n_M · |P(M)|`, where `P(M)` is the set of primes
ramified in `M`, i.e. the prime divisors of `disc M`. (check: the form of Proposition 6.) -/
def SerreDiscBound : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] [IsGalois ℚ M],
    Real.log (absDisc M) ≤
      ((Module.finrank ℚ M : ℝ) - 1) *
          ∑ p ∈ (NumberField.discr M).natAbs.primeFactors, Real.log p +
        (Module.finrank ℚ M : ℝ) * Real.log (Module.finrank ℚ M) *
          ((NumberField.discr M).natAbs.primeFactors.card : ℝ)

/-- The analytic literature used by the paper. -/
structure AnalyticLiterature : Prop where
  fsw : FSWHypothesis
  serre : SerreDiscBound

end

end GaloisGroups.E2E
