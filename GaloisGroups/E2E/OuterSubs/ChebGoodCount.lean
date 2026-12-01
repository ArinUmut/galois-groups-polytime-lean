import GaloisGroups.E2E.NumberTheoryProg.P49Cheb

/-!
# Scanning primes that avoid a prescribed integer

`chebScanQuot` counts the primes dividing `disc f` as the bad primes of the scan. For the coord
clause of `ModelOK` the scan must also avoid the primes dividing a second integer (the resolvent
discriminants). The counting argument only uses that the set of bad primes is finite; this file
replaces `disc f` by an arbitrary nonzero `D` with `disc f ∣ D`.

* `exists_rational_frob_prime_avoid`: `exists_rational_frob_prime` with `D` in place of `disc f`
  (`D ≠ 0`, `disc f ∣ D`).
* `exists_frob_mod_normal_avoid`, `exists_frobLab_mod_normal_avoid`: the same for
  `ScanQuot.exists_frob_mod_normal` and `exists_frobLab_mod_normal`.
-/

open Polynomial NumberField IntermediateField

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheory

set_option linter.style.haveILetI false

/-- **Frobenius primes avoiding a prescribed nonzero integer.** Under [FSW26] (WP-0
`FSWChebotarev δ`) there is `c` such that for every Galois `M/ℚ` with `Δ_M ≥ 3`, every conjugacy
class `C` of `Gal(M/ℚ)` and every `D ≠ 0`: if `x > 1` is above the threshold of Theorem 2.10 (b)
and `ω(D) < (1/4) |C|/|G| · x / log x`, there is a prime `p ∤ D` with `x/2 < p ≤ x` and a Frobenius
element in `C` at a prime `𝔓 ∋ p` of `𝓞 M`. -/
theorem exists_rational_frob_prime_avoid {δ : ℝ} (hFSW : FSWChebotarev δ) :
    ∃ c : ℝ, ∀ (D : ℕ), D ≠ 0 → ∀ (M : Type) [Field M] [NumberField M] [IsGalois ℚ M],
      ZetaZeroFree M δ → 3 ≤ absDisc M →
      ∀ (C : ConjClasses (M ≃ₐ[ℚ] M)) (x : ℝ), 1 < x →
        c * Real.log (absDisc M) ^ (1 / δ) * Real.log (Real.log (absDisc M)) ^ (2 / δ) ≤ x →
        (D.primeFactors.card : ℝ) < (1 / 4) * classDensity ℚ M C * (x / Real.log x) →
        ∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ (D : ℤ) ∧ x / 2 < p ∧ (p : ℝ) ≤ x ∧
          ∃ σ ∈ C.carrier, ∃ 𝔓 : Ideal (𝓞 M), 𝔓.IsPrime ∧ (p : 𝓞 M) ∈ 𝔓 ∧
            ∀ y : 𝓞 M, σ • y - y ^ p ∈ 𝔓 := by
  obtain ⟨c, hc⟩ := hFSW.part_b
  refine ⟨c, fun D hD M _ _ _ hz hΔ C x hx hthr hcount => ?_⟩
  have hb := hc ℚ M hz hΔ C x hthr
  set S := chebPrimes ℚ M C (x / 2) x
  have hex : ∃ 𝔭 ∈ S, ¬ ((Ideal.absNorm 𝔭 : ℕ) : ℤ) ∣ (D : ℤ) := by
    by_contra hall
    push Not at hall
    have hle : S.ncard ≤ (D.primeFactors : Set ℕ).ncard := by
      apply Set.ncard_le_ncard_of_injOn (fun 𝔭 => Ideal.absNorm 𝔭) _ _ (Finset.finite_toSet _)
      · intro 𝔭 h𝔭
        have hdv := hall 𝔭 h𝔭
        obtain ⟨hmax, hne, -⟩ := h𝔭
        haveI := hmax
        rw [Finset.mem_coe, Nat.mem_primeFactors]
        exact ⟨(under_eq_span_absNorm 𝔭 hne).1, Int.ofNat_dvd_left.1 hdv, hD⟩
      · intro 𝔭 h𝔭 𝔮 h𝔮 h
        haveI := h𝔭.1
        haveI := h𝔮.1
        exact eq_of_absNorm_eq h𝔭.2.1 h𝔮.2.1 h
    rw [Set.ncard_coe_finset] at hle
    have : ((S.ncard : ℕ) : ℝ) ≤ (D.primeFactors.card : ℝ) := by exact_mod_cast hle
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

/-- **The scan modulo a normal subgroup, avoiding a prescribed integer.** The setting of
`ScanQuot.exists_frob_mod_normal` with `disc f` replaced by a nonzero `D` divisible by `disc f`:
the prime `p` found satisfies `p ∤ D`. -/
theorem exists_frob_mod_normal_avoid {δ : ℝ} (hFSW : FSWChebotarev δ) :
    ∃ c : ℝ, ∀ (f : ℤ[X]), f.Monic → f.discr ≠ 0 →
      ∀ (N : Subgroup ((fQ f).SplittingField ≃ₐ[ℚ] (fQ f).SplittingField)) [N.Normal],
      ZetaZeroFree (fixedField N) δ → 3 ≤ absDisc (fixedField N) →
      ∀ (D : ℕ), D ≠ 0 → f.discr.natAbs ∣ D →
      ∀ (g : (fQ f).SplittingField ≃ₐ[ℚ] (fQ f).SplittingField) (x : ℝ), 1 < x →
        c * Real.log (absDisc (fixedField N)) ^ (1 / δ) *
            Real.log (Real.log (absDisc (fixedField N))) ^ (2 / δ) ≤ x →
        4 * (D.primeFactors.card : ℝ) *
            Nat.card (fixedField N ≃ₐ[ℚ] fixedField N) < x / Real.log x →
        ∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ (D : ℤ) ∧ x / 2 < p ∧ (p : ℝ) ≤ x ∧
          ∃ h σ : (fQ f).SplittingField ≃ₐ[ℚ] (fQ f).SplittingField,
            σ * (h * g * h⁻¹)⁻¹ ∈ N ∧
            ∃ 𝔓 : Ideal (𝓞 (fQ f).SplittingField), 𝔓.IsPrime ∧
              (p : 𝓞 (fQ f).SplittingField) ∈ 𝔓 ∧
              ∀ y : 𝓞 (fQ f).SplittingField, σ • y - y ^ p ∈ 𝔓 := by
  obtain ⟨c, hc⟩ := exists_rational_frob_prime_avoid hFSW
  refine ⟨c, fun f hf hd N _ hz hΔ D hD hdvd g x hx hthr hcount => ?_⟩
  set L := (fQ f).SplittingField
  have hsep : (fQ f).Separable :=
    separable_map_of_discr hf _ (by rw [eq_intCast, Int.cast_ne_zero]; exact hd)
  haveI : IsGalois ℚ L := IsGalois.of_separable_splitting_field hsep
  set M := fixedField N
  set C : ConjClasses (M ≃ₐ[ℚ] M) := ConjClasses.mk (AlgEquiv.restrictNormalHom M g)
  have hdens := classDensity_ge_inv ℚ M C
  have hGpos : (0 : ℝ) < Nat.card (M ≃ₐ[ℚ] M) := by exact_mod_cast Nat.card_pos
  have hlx : 0 < x / Real.log x := div_pos (by linarith) (Real.log_pos hx)
  have hcount' : (D.primeFactors.card : ℝ) < (1 / 4) * classDensity ℚ M C *
      (x / Real.log x) := by
    have h1 : (1 / 4) * (1 / (Nat.card (M ≃ₐ[ℚ] M) : ℝ)) * (x / Real.log x) ≤
        (1 / 4) * classDensity ℚ M C * (x / Real.log x) := by gcongr
    have h2 : (D.primeFactors.card : ℝ) <
        (1 / 4) * (1 / (Nat.card (M ≃ₐ[ℚ] M) : ℝ)) * (x / Real.log x) := by
      rw [show (1 / 4) * (1 / (Nat.card (M ≃ₐ[ℚ] M) : ℝ)) * (x / Real.log x) =
        (x / Real.log x) / (4 * Nat.card (M ≃ₐ[ℚ] M)) by field_simp]
      rw [lt_div_iff₀ (by positivity)]
      linarith
    linarith
  obtain ⟨p, hp, hpdD, hlow, hhigh, σM, hσM, 𝔓M, h𝔓M, hp𝔓M, hfrobM⟩ :=
    hc D hD M hz hΔ C x hx hthr hcount'
  have hpd : ¬ (p : ℤ) ∣ f.discr := by
    intro h
    exact hpdD (Int.natCast_dvd_natCast.2 (Nat.dvd_trans (Int.ofNat_dvd_left.1 h) hdvd))
  haveI : Fact p.Prime := ⟨hp⟩
  -- a prime of `𝓞 L` above `𝔓M` and a Frobenius element there
  obtain ⟨Q, hQ, hQu⟩ := exists_prime_over_rel (F := M) (M := L) 𝔓M
  haveI := hQ
  haveI := h𝔓M
  have hpQ : (p : 𝓞 L) ∈ Q := by
    have h1 : (p : 𝓞 M) ∈ Q.under (𝓞 M) := by rw [hQu]; exact hp𝔓M
    have := Ideal.mem_comap.1 h1
    rwa [map_natCast] at this
  have hQu' : Q.under ℤ = Ideal.span {(p : ℤ)} := under_eq_span_of_mem Q hp hpQ
  haveI : Finite (𝓞 L ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q (ne_bot_of_under_eq_span hQu')
  haveI := IsGaloisGroup.of_isFractionRing (L ≃ₐ[ℚ] L) ℤ (𝓞 L) ℚ L
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (L ≃ₐ[ℚ] L) Q
  have hqcard : Nat.card (ℤ ⧸ Q.under ℤ) = p := natCard_residue_int Q p hQu'
  have hσp : ∀ y : 𝓞 L, σ • y - y ^ p ∈ Q := fun y => by
    have := hσ y; rwa [hqcard] at this
  -- the restriction of `σ` is the Frobenius `σM`
  have hres := restrict_frob M σ Q hσp
  rw [show Q.comap (algebraMap (𝓞 M) (𝓞 L)) = 𝔓M from hQu] at hres
  have hunr : Algebra.IsUnramifiedAt ℤ 𝔓M := by
    have hndM := not_dvd_discr_of_not_dvd_discr_poly (L := L) M hf (splittingField_aroots_card hf)
      (splittingField_aroots_nodup hsep) (splittingField_faithful (f := f)) hp hpd
    exact (NumberField.not_dvd_discr_iff_forall_mem M (𝓞 M) (Nat.prime_iff_prime_int.1 hp)).1
      hndM 𝔓M h𝔓M (by exact_mod_cast hp𝔓M)
  have heq := frob_unique_of_unramified 𝔓M hp hp𝔓M hunr hres hfrobM
  -- conjugacy in `Gal(M/ℚ)` lifts to `Gal(L/ℚ)` modulo `N`
  have hconj : IsConj (AlgEquiv.restrictNormalHom M g) σM := by
    rw [← ConjClasses.mk_eq_mk_iff_isConj, ConjClasses.mem_carrier_iff_mk_eq.1 hσM]
  obtain ⟨k, hk⟩ := isConj_iff.1 hconj
  obtain ⟨h, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := M) L k
  refine ⟨p, hp, hpdD, hlow, hhigh, h, σ, ?_, Q, hQ, hpQ, hσp⟩
  have hker : (AlgEquiv.restrictNormalHom M).ker = N := by
    rw [IntermediateField.restrictNormalHom_ker, IntermediateField.fixingSubgroup_fixedField]
  rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, map_inv, heq, ← hk]
  group

/-- **The scan modulo a normal subgroup, avoiding a prescribed integer, on labels.** -/
theorem exists_frobLab_mod_normal_avoid {δ : ℝ} (hFSW : FSWChebotarev δ) :
    ∃ c : ℝ, ∀ (f : ℤ[X]), f.Monic → f.discr ≠ 0 → ∀ (ℓ : Labelling f),
      ∀ (N : Subgroup ((fQ f).SplittingField ≃ₐ[ℚ] (fQ f).SplittingField)) [N.Normal],
      ZetaZeroFree (fixedField N) δ → 3 ≤ absDisc (fixedField N) →
      ∀ (D : ℕ), D ≠ 0 → f.discr.natAbs ∣ D →
      ∀ (g : (fQ f).SplittingField ≃ₐ[ℚ] (fQ f).SplittingField) (x : ℝ), 1 < x →
        c * Real.log (absDisc (fixedField N)) ^ (1 / δ) *
            Real.log (Real.log (absDisc (fixedField N))) ^ (2 / δ) ≤ x →
        4 * (D.primeFactors.card : ℝ) *
            Nat.card (fixedField N ≃ₐ[ℚ] fixedField N) < x / Real.log x →
        ∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ (D : ℤ) ∧ x / 2 < p ∧ (p : ℝ) ≤ x ∧
          ∃ h σ : (fQ f).SplittingField ≃ₐ[ℚ] (fQ f).SplittingField,
            σ * (h * g * h⁻¹)⁻¹ ∈ N ∧
            IsFrobLab ℓ p (galLabEquiv ℓ (σ : (fQ f).Gal) : Equiv.Perm (Fin f.natDegree)) := by
  obtain ⟨c, hc⟩ := exists_frob_mod_normal_avoid hFSW
  refine ⟨c, fun f hf hd ℓ N _ hz hΔ D hD hdvd g x hx hthr hcount => ?_⟩
  obtain ⟨p, hp, hpd, hlow, hhigh, h, σ, hN, 𝔓, h𝔓, hp𝔓, hσ⟩ :=
    hc f hf hd N hz hΔ D hD hdvd g x hx hthr hcount
  exact ⟨p, hp, hpd, hlow, hhigh, h, σ, hN, isFrobLab_of_frob hf ℓ σ 𝔓 hp𝔓 hσ⟩

end GaloisGroups.E2E.OuterSubs
