import GaloisGroups.E2E.NumberTheory.ScanPrimes
import GaloisGroups.E2E.NumberTheory.FrobLab
import GaloisGroups.E2E.NumberTheory.RelRoots

/-!
# The Chebotarev scan modulo a normal subgroup

Paper reference: Proposition 4.9, "Search" (D.24): `M = L^S` is Galois over `ℚ` with group
`Ḡ = G/S` of order at most `n`, and every element of `Ḡ` is the Frobenius class of a prime
`p ≤ x`. This file lifts the field-level statement `exists_rational_frob_prime` (for `M`) to
Frobenius elements of `G = Gal(L/ℚ)`:

* `restrict_frob`: the restriction of a Frobenius element at `𝔓 ⊆ 𝓞 L` to a normal subfield `M` is
  a Frobenius element at `𝔓 ∩ 𝓞 M`;
* `frob_unique_of_unramified`: at an unramified prime of `𝓞 M`, two Frobenius elements coincide.
-/

open Polynomial NumberField IntermediateField

namespace GaloisGroups.E2E.NumberTheory

open GaloisGroups.E2E

section Restrict

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]

/-- The restriction of a Frobenius element to a normal subfield is a Frobenius element at the prime
below. -/
theorem restrict_frob (M : IntermediateField ℚ L) [Normal ℚ M] (σ : L ≃ₐ[ℚ] L)
    (𝔓 : Ideal (𝓞 L)) {p : ℕ} (hσ : ∀ y : 𝓞 L, σ • y - y ^ p ∈ 𝔓) (z : 𝓞 M) :
    AlgEquiv.restrictNormalHom M σ • z - z ^ p ∈ 𝔓.comap (algebraMap (𝓞 M) (𝓞 L)) := by
  rw [Ideal.mem_comap, map_sub, map_pow]
  have h : algebraMap (𝓞 M) (𝓞 L) (AlgEquiv.restrictNormalHom M σ • z) =
      σ • algebraMap (𝓞 M) (𝓞 L) z := by
    apply IsFractionRing.injective (𝓞 L) L
    change (((AlgEquiv.restrictNormalHom M σ ((z : M)) : M) : L)) = σ ((z : M) : L)
    exact AlgEquiv.restrictNormalHom_apply M σ (z : M)
  rw [h]
  exact hσ _

end Restrict

section Unique

variable {M : Type*} [Field M] [NumberField M] [IsGalois ℚ M]

/-- **Uniqueness of Frobenius at unramified primes.** Two elements of `Gal(M/ℚ)` that are both
Frobenius at a prime `𝔓 ∋ p` of `𝓞 M` unramified over `ℤ` are equal. -/
theorem frob_unique_of_unramified (𝔓 : Ideal (𝓞 M)) [𝔓.IsPrime] {p : ℕ} (hp : p.Prime)
    (hp𝔓 : (p : 𝓞 M) ∈ 𝔓) (hunr : Algebra.IsUnramifiedAt ℤ 𝔓) {τ τ' : M ≃ₐ[ℚ] M}
    (hτ : ∀ z : 𝓞 M, τ • z - z ^ p ∈ 𝔓) (hτ' : ∀ z : 𝓞 M, τ' • z - z ^ p ∈ 𝔓) : τ = τ' := by
  haveI := IsGaloisGroup.of_isFractionRing (M ≃ₐ[ℚ] M) ℤ (𝓞 M) ℚ M
  have hu : 𝔓.under ℤ = Ideal.span {(p : ℤ)} := under_eq_span_of_mem 𝔓 hp hp𝔓
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hq : Nat.card (ℤ ⧸ 𝔓.under ℤ) = p := natCard_residue_int 𝔓 p hu
  have H : IsArithFrobAt ℤ τ 𝔓 := fun z => by rw [hq]; exact hτ z
  have H' : IsArithFrobAt ℤ τ' 𝔓 := fun z => by rw [hq]; exact hτ' z
  have hle : 𝔓.primeCompl ≤ nonZeroDivisors (𝓞 M) := fun x hx =>
    mem_nonZeroDivisors_of_ne_zero (fun h0 => hx (h0 ▸ 𝔓.zero_mem))
  have heq := AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt H H' hle
  have hfaith : FaithfulSMul (M ≃ₐ[ℚ] M) (𝓞 M) := IsGaloisGroup.faithful ℤ
  apply hfaith.eq_of_smul_eq_smul
  intro z
  exact congrArg (fun φ : 𝓞 M →ₐ[ℤ] 𝓞 M => φ z) heq

end Unique

section Scan

theorem classDensity_ge_inv (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (C : ConjClasses (L ≃ₐ[K] L)) :
    1 / (Nat.card (L ≃ₐ[K] L) : ℝ) ≤ classDensity K L C := by
  unfold classDensity
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective C
  have h1 : 1 ≤ (ConjClasses.mk g).carrier.ncard :=
    (Set.ncard_pos (Set.toFinite _)).2 ⟨g, ConjClasses.mem_carrier_mk⟩
  have h3 : (0 : ℝ) < Nat.card (L ≃ₐ[K] L) := by exact_mod_cast Nat.card_pos
  apply div_le_div_of_nonneg_right _ h3.le
  exact_mod_cast h1

/-- **The scan modulo a normal subgroup (D.24).** Let `L` be the splitting field of the monic
`f ∈ ℤ[X]` with `disc f ≠ 0`, `N ⊴ Gal(L/ℚ)` and `M = L^N` with `ζ_M` zero-free in
`Re s > 1 - δ` and `Δ_M ≥ 3`. Under [FSW26] there is `c` such that for every `g ∈ Gal(L/ℚ)` and
every `x > 1` above `c (log Δ_M)^{1/δ} (log log Δ_M)^{2/δ}` with `4 ω(disc f) |Gal(M/ℚ)| <
x / log x`, there are a prime `p ∤ disc f` in `(x/2, x]`, an element `h`, and a Frobenius element
`σ` at a prime `𝔓 ∋ p` of `𝓞 L` with `σ ≡ h g h⁻¹ (mod N)`. -/
theorem exists_frob_mod_normal {δ : ℝ} (hFSW : FSWChebotarev δ) :
    ∃ c : ℝ, ∀ (f : ℤ[X]), f.Monic → f.discr ≠ 0 →
      ∀ (N : Subgroup ((fQ f).SplittingField ≃ₐ[ℚ] (fQ f).SplittingField)) [N.Normal],
      ZetaZeroFree (fixedField N) δ → 3 ≤ absDisc (fixedField N) →
      ∀ (g : (fQ f).SplittingField ≃ₐ[ℚ] (fQ f).SplittingField) (x : ℝ), 1 < x →
        c * Real.log (absDisc (fixedField N)) ^ (1 / δ) *
            Real.log (Real.log (absDisc (fixedField N))) ^ (2 / δ) ≤ x →
        4 * (f.discr.natAbs.primeFactors.card : ℝ) *
            Nat.card (fixedField N ≃ₐ[ℚ] fixedField N) < x / Real.log x →
        ∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ f.discr ∧ x / 2 < p ∧ (p : ℝ) ≤ x ∧
          ∃ h σ : (fQ f).SplittingField ≃ₐ[ℚ] (fQ f).SplittingField,
            σ * (h * g * h⁻¹)⁻¹ ∈ N ∧
            ∃ 𝔓 : Ideal (𝓞 (fQ f).SplittingField), 𝔓.IsPrime ∧
              (p : 𝓞 (fQ f).SplittingField) ∈ 𝔓 ∧
              ∀ y : 𝓞 (fQ f).SplittingField, σ • y - y ^ p ∈ 𝔓 := by
  obtain ⟨c, hc⟩ := exists_rational_frob_prime hFSW
  refine ⟨c, fun f hf hd N _ hz hΔ g x hx hthr hcount => ?_⟩
  set L := (fQ f).SplittingField
  have hsep : (fQ f).Separable :=
    separable_map_of_discr hf _ (by rw [eq_intCast, Int.cast_ne_zero]; exact hd)
  haveI : IsGalois ℚ L := IsGalois.of_separable_splitting_field hsep
  set M := fixedField N
  set C : ConjClasses (M ≃ₐ[ℚ] M) := ConjClasses.mk (AlgEquiv.restrictNormalHom M g)
  have hdens := classDensity_ge_inv ℚ M C
  have hGpos : (0 : ℝ) < Nat.card (M ≃ₐ[ℚ] M) := by exact_mod_cast Nat.card_pos
  have hlx : 0 < x / Real.log x := div_pos (by linarith) (Real.log_pos hx)
  have hcount' : (f.discr.natAbs.primeFactors.card : ℝ) < (1 / 4) * classDensity ℚ M C *
      (x / Real.log x) := by
    have h1 : (1 / 4) * (1 / (Nat.card (M ≃ₐ[ℚ] M) : ℝ)) * (x / Real.log x) ≤
        (1 / 4) * classDensity ℚ M C * (x / Real.log x) := by gcongr
    have h2 : (f.discr.natAbs.primeFactors.card : ℝ) <
        (1 / 4) * (1 / (Nat.card (M ≃ₐ[ℚ] M) : ℝ)) * (x / Real.log x) := by
      rw [show (1 / 4) * (1 / (Nat.card (M ≃ₐ[ℚ] M) : ℝ)) * (x / Real.log x) =
        (x / Real.log x) / (4 * Nat.card (M ≃ₐ[ℚ] M)) by field_simp]
      rw [lt_div_iff₀ (by positivity)]
      linarith
    linarith
  obtain ⟨p, hp, hpd, hlow, hhigh, σM, hσM, 𝔓M, h𝔓M, hp𝔓M, hfrobM⟩ :=
    hc f hd M hz hΔ C x hx hthr hcount'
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
  refine ⟨p, hp, hpd, hlow, hhigh, h, σ, ?_, Q, hQ, hpQ, hσp⟩
  have hker : (AlgEquiv.restrictNormalHom M).ker = N := by
    rw [IntermediateField.restrictNormalHom_ker, IntermediateField.fixingSubgroup_fixedField]
  rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, map_inv, heq, ← hk]
  group

/-- **The scan modulo a normal subgroup, on labels (D.24).** In the setting of
`exists_frob_mod_normal`, the Frobenius element is read on the labels: `IsFrobLab ℓ p (lab σ)` with
`σ ≡ h g h⁻¹ (mod N)`. -/
theorem exists_frobLab_mod_normal {δ : ℝ} (hFSW : FSWChebotarev δ) :
    ∃ c : ℝ, ∀ (f : ℤ[X]), f.Monic → f.discr ≠ 0 → ∀ (ℓ : Labelling f),
      ∀ (N : Subgroup ((fQ f).SplittingField ≃ₐ[ℚ] (fQ f).SplittingField)) [N.Normal],
      ZetaZeroFree (fixedField N) δ → 3 ≤ absDisc (fixedField N) →
      ∀ (g : (fQ f).SplittingField ≃ₐ[ℚ] (fQ f).SplittingField) (x : ℝ), 1 < x →
        c * Real.log (absDisc (fixedField N)) ^ (1 / δ) *
            Real.log (Real.log (absDisc (fixedField N))) ^ (2 / δ) ≤ x →
        4 * (f.discr.natAbs.primeFactors.card : ℝ) *
            Nat.card (fixedField N ≃ₐ[ℚ] fixedField N) < x / Real.log x →
        ∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ f.discr ∧ x / 2 < p ∧ (p : ℝ) ≤ x ∧
          ∃ h σ : (fQ f).SplittingField ≃ₐ[ℚ] (fQ f).SplittingField,
            σ * (h * g * h⁻¹)⁻¹ ∈ N ∧
            IsFrobLab ℓ p (galLabEquiv ℓ (σ : (fQ f).Gal) : Equiv.Perm (Fin f.natDegree)) := by
  obtain ⟨c, hc⟩ := exists_frob_mod_normal hFSW
  refine ⟨c, fun f hf hd ℓ N _ hz hΔ g x hx hthr hcount => ?_⟩
  obtain ⟨p, hp, hpd, hlow, hhigh, h, σ, hN, 𝔓, h𝔓, hp𝔓, hσ⟩ :=
    hc f hf hd N hz hΔ g x hx hthr hcount
  exact ⟨p, hp, hpd, hlow, hhigh, h, σ, hN, isFrobLab_of_frob hf ℓ σ 𝔓 hp𝔓 hσ⟩

end Scan

end GaloisGroups.E2E.NumberTheory