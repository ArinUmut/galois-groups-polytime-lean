import GaloisGroups.E2E.NumberTheory.ChebConseq
import GaloisGroups.E2E.NumberTheory.DiscBound

/-!
# Scanning rational primes

WP-0's `chebPrimes ℚ M C a x` consists of prime ideals of `𝓞 ℚ`. A nonzero prime `𝔭` of `𝓞 ℚ` has
prime absolute norm `p` and lies over `(p)` (`absNorm_prime_ratInt`, `under_eq_span_absNorm`), and
distinct such primes have distinct norms. Together with Theorem 2.10 (b), this gives primes
`p ∤ disc f` in `(x/2, x]` with prescribed Frobenius class, once `x / log x` exceeds
`4 n_M ω(disc f)` (`exists_rational_frob_prime`).

Paper reference: B.32, used in Proposition 4.9 (D.24) and Theorem 6.2 (c) (G.12).
-/

open Polynomial NumberField

namespace GaloisGroups.E2E.NumberTheory

open GaloisGroups.E2E

section RatPrimes

/-- `ℤ → 𝓞 ℚ` is the inverse of `Rat.ringOfIntegersEquiv`. -/
theorem algebraMap_int_ratInt :
    algebraMap ℤ (𝓞 ℚ) = (Rat.ringOfIntegersEquiv.symm : ℤ →+* 𝓞 ℚ) :=
  RingHom.ext_int _ _

/-- A nonzero prime of `𝓞 ℚ` lies over `(p)` with `p = N𝔭` prime. -/
theorem under_eq_span_absNorm (𝔭 : Ideal (𝓞 ℚ)) [h𝔭 : 𝔭.IsMaximal] (hne : 𝔭 ≠ ⊥) :
    (Ideal.absNorm 𝔭).Prime ∧ 𝔭.under ℤ = Ideal.span {((Ideal.absNorm 𝔭 : ℕ) : ℤ)} := by
  set e := Rat.ringOfIntegersEquiv
  set I : Ideal ℤ := 𝔭.under ℤ with hI
  have hIe : I = 𝔭.comap e.symm := by
    rw [hI, Ideal.under, algebraMap_int_ratInt]; rfl
  have hIe' : I = 𝔭.map e := hIe.trans (Ideal.comap_symm e)
  have hImax : I.IsMaximal := by
    rw [hIe]; exact Ideal.comap_isMaximal_of_surjective _ e.symm.surjective
  have hIne : I ≠ ⊥ := by
    intro h0
    apply hne
    rw [hIe', Ideal.map_eq_bot_iff_of_injective e.injective] at h0
    exact h0
  obtain ⟨q, hq⟩ := (IsPrincipalIdealRing.principal I).principal
  have hq' : I = Ideal.span {(q.natAbs : ℤ)} := by
    rw [hq, Ideal.submodule_span_eq, Ideal.span_singleton_eq_span_singleton.2
      (Int.associated_natAbs q)]
  have hqprime : q.natAbs.Prime := by
    have hp : (Ideal.span {(q.natAbs : ℤ)}).IsPrime := hq' ▸ hImax.isPrime
    have hq0 : (q.natAbs : ℤ) ≠ 0 := by
      intro h0; apply hIne; rw [hq', h0, Ideal.span_singleton_eq_bot.2 rfl]
    exact Nat.prime_iff_prime_int.2 ((Ideal.span_singleton_prime hq0).1 hp)
  have hcard : Ideal.absNorm 𝔭 = q.natAbs := by
    have h1 : Nat.card (𝓞 ℚ ⧸ 𝔭) = Nat.card (ℤ ⧸ I) := by
      exact Nat.card_congr (Ideal.quotientEquiv 𝔭 I e hIe').toEquiv
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, h1, hq']
    haveI : NeZero q.natAbs := ⟨hqprime.ne_zero⟩
    rw [Nat.card_congr (Int.quotientSpanNatEquivZMod q.natAbs).toEquiv, Nat.card_zmod]
  rw [hcard]
  exact ⟨hqprime, hq'⟩

/-- A nonzero prime of `𝓞 ℚ` is determined by its norm. -/
theorem eq_of_absNorm_eq {𝔭 𝔮 : Ideal (𝓞 ℚ)} [𝔭.IsMaximal] [𝔮.IsMaximal] (h𝔭 : 𝔭 ≠ ⊥)
    (h𝔮 : 𝔮 ≠ ⊥) (h : Ideal.absNorm 𝔭 = Ideal.absNorm 𝔮) : 𝔭 = 𝔮 := by
  set e := Rat.ringOfIntegersEquiv
  have hu : 𝔭.under ℤ = 𝔮.under ℤ := by
    rw [(under_eq_span_absNorm 𝔭 h𝔭).2, (under_eq_span_absNorm 𝔮 h𝔮).2, h]
  have key : ∀ 𝔯 : Ideal (𝓞 ℚ), 𝔯 = (𝔯.under ℤ).map e.symm := fun 𝔯 => by
    rw [Ideal.under, algebraMap_int_ratInt]
    exact (Ideal.map_comap_of_surjective _ e.symm.surjective 𝔯).symm
  rw [key 𝔭, key 𝔮, hu]

end RatPrimes

section Scan

/-- **Frobenius primes not dividing `disc f` (B.32 with rational primes).** Under [FSW26] (WP-0
`FSWChebotarev δ`, part (b)) there is `c` such that for every Galois `M/ℚ` with `Δ_M ≥ 3`, every
conjugacy class `C` of `Gal(M/ℚ)` and every `f` with `disc f ≠ 0`: if `x > 1` is above the
threshold of Theorem 2.10 (b) and `ω(disc f) < (1/4) |C|/|G| · x / log x`, there is a prime
`p ∤ disc f` with `x/2 < p ≤ x` and a Frobenius element in `C` at a prime `𝔓 ∋ p` of `𝓞 M`. -/
theorem exists_rational_frob_prime {δ : ℝ} (hFSW : FSWChebotarev δ) :
    ∃ c : ℝ, ∀ (f : ℤ[X]), f.discr ≠ 0 → ∀ (M : Type) [Field M] [NumberField M] [IsGalois ℚ M],
      ZetaZeroFree M δ → 3 ≤ absDisc M →
      ∀ (C : ConjClasses (M ≃ₐ[ℚ] M)) (x : ℝ), 1 < x →
        c * Real.log (absDisc M) ^ (1 / δ) * Real.log (Real.log (absDisc M)) ^ (2 / δ) ≤ x →
        (f.discr.natAbs.primeFactors.card : ℝ) < (1 / 4) * classDensity ℚ M C * (x / Real.log x) →
        ∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ f.discr ∧ x / 2 < p ∧ (p : ℝ) ≤ x ∧
          ∃ σ ∈ C.carrier, ∃ 𝔓 : Ideal (𝓞 M), 𝔓.IsPrime ∧ (p : 𝓞 M) ∈ 𝔓 ∧
            ∀ y : 𝓞 M, σ • y - y ^ p ∈ 𝔓 := by
  obtain ⟨c, hc⟩ := hFSW.part_b
  refine ⟨c, fun f hd M _ _ _ hz hΔ C x hx hthr hcount => ?_⟩
  have hb := hc ℚ M hz hΔ C x hthr
  set S := chebPrimes ℚ M C (x / 2) x
  have hex : ∃ 𝔭 ∈ S, ¬ ((Ideal.absNorm 𝔭 : ℕ) : ℤ) ∣ f.discr := by
    by_contra hall
    push Not at hall
    have hle : S.ncard ≤ (f.discr.natAbs.primeFactors : Set ℕ).ncard := by
      apply Set.ncard_le_ncard_of_injOn (fun 𝔭 => Ideal.absNorm 𝔭) _ _ (Finset.finite_toSet _)
      · intro 𝔭 h𝔭
        have hdv := hall 𝔭 h𝔭
        obtain ⟨hmax, hne, -⟩ := h𝔭
        haveI := hmax
        rw [Finset.mem_coe, Nat.mem_primeFactors]
        exact ⟨(under_eq_span_absNorm 𝔭 hne).1, Int.ofNat_dvd_left.1 hdv,
          Int.natAbs_ne_zero.2 hd⟩
      · intro 𝔭 h𝔭 𝔮 h𝔮 h
        haveI := h𝔭.1
        haveI := h𝔮.1
        exact eq_of_absNorm_eq h𝔭.2.1 h𝔮.2.1 h
    rw [Set.ncard_coe_finset] at hle
    have : ((S.ncard : ℕ) : ℝ) ≤ (f.discr.natAbs.primeFactors.card : ℝ) := by exact_mod_cast hle
    linarith
  obtain ⟨𝔭, ⟨hmax, hne, -, hlow, hhigh, σ, hσC, 𝔓, h𝔓, hlies, hfrob⟩, hndvd⟩ := hex
  haveI := hmax
  obtain ⟨hpr, hunder⟩ := under_eq_span_absNorm 𝔭 hne
  have hcard : Nat.card (𝓞 ℚ ⧸ 𝔭) = Ideal.absNorm 𝔭 := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  refine ⟨Ideal.absNorm 𝔭, hpr, hndvd, hlow, hhigh, σ, hσC, 𝔓, h𝔓, ?_, ?_⟩
  · have h1 : ((Ideal.absNorm 𝔭 : ℕ) : ℤ) ∈ 𝔭.under ℤ := by
      rw [hunder]; exact Ideal.mem_span_singleton_self _
    have h2 : ((Ideal.absNorm 𝔭 : ℕ) : 𝓞 ℚ) ∈ 𝔭 := by
      have := Ideal.mem_comap.1 h1
      rwa [map_natCast] at this
    have h3 : ((Ideal.absNorm 𝔭 : ℕ) : 𝓞 ℚ) ∈ 𝔓.under (𝓞 ℚ) := by
      rw [← hlies.over]; exact h2
    have := Ideal.mem_comap.1 h3
    rwa [map_natCast] at this
  · intro y
    have := hfrob y
    rwa [hcard] at this

end Scan

end GaloisGroups.E2E.NumberTheory