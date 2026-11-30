import GaloisGroups.E2E.NumberTheory.FixedCosets
import GaloisGroups.E2E.NumberTheory.ChebConseq

/-!
# The prime count of a fixed field against Frobenius-fixed cosets

Paper reference: Theorem C2 (3) (G.31), the algebraic input `KPointCount.sum_approx`. For a Galois
number field `L` with group `G`, `H ≤ G` and `M = L^H` of degree `n = [G : H]`:

* `primesAbove`: the primes of `M` above `q` are the images `(τ⁻¹𝔓) ∩ 𝓞 M`, `τH ∈ G/H`, of one
  prime `𝔓 ∋ q` of `L`; there are at most `n` of them.
-/

open Polynomial NumberField IntermediateField

open scoped Pointwise

namespace GaloisGroups.E2E.NumberTheory

section Count

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]

/-- `[L^H : ℚ] = [G : H]`. -/
theorem finrank_fixedField_eq_index (H : Subgroup (L ≃ₐ[ℚ] L)) :
    Module.finrank ℚ (fixedField H) = H.index := by
  have h1 := Module.finrank_mul_finrank ℚ (fixedField H) L
  rw [IntermediateField.finrank_fixedField_eq_card, ← IsGalois.card_aut_eq_finrank ℚ L,
    ← H.index_mul_card] at h1
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h1

/-- Every prime of `M = L^H` above `q` is `(ρ𝔓) ∩ 𝓞 M`. -/
theorem exists_smul_under_eq (H : Subgroup (L ≃ₐ[ℚ] L)) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    {q : ℕ} (hq : q.Prime) (hq𝔓 : (q : 𝓞 L) ∈ 𝔓) (𝔭 : Ideal (𝓞 (fixedField H))) [𝔭.IsPrime]
    (hq𝔭 : (q : 𝓞 (fixedField H)) ∈ 𝔭) :
    ∃ ρ : L ≃ₐ[ℚ] L, (ρ • 𝔓).under (𝓞 (fixedField H)) = 𝔭 := by
  haveI := IsGaloisGroup.of_isFractionRing (L ≃ₐ[ℚ] L) ℤ (𝓞 L) ℚ L
  obtain ⟨P, -, hP, hPu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 L) 𝔭 ⊥
    (by
      show Ideal.comap (algebraMap (𝓞 (fixedField H)) (𝓞 L)) ⊥ ≤ 𝔭
      rw [Ideal.comap_bot_of_injective _
        (FaithfulSMul.algebraMap_injective (𝓞 (fixedField H)) (𝓞 L))]
      exact bot_le)
  haveI := hP
  have hqP : (q : 𝓞 L) ∈ P := by
    have h1 : (q : 𝓞 (fixedField H)) ∈ P.under (𝓞 (fixedField H)) := by rw [hPu]; exact hq𝔭
    have := Ideal.mem_comap.1 h1
    rwa [map_natCast] at this
  have hund : 𝔓.under ℤ = P.under ℤ := by
    rw [under_eq_span_of_mem 𝔓 hq hq𝔓, under_eq_span_of_mem P hq hqP]
  obtain ⟨ρ, hρ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq ℤ (𝓞 L) (L ≃ₐ[ℚ] L) 𝔓 P hund
  exact ⟨ρ, by rw [← hρ, hPu]⟩

open scoped Classical in
/-- The primes of `M = L^H` below the conjugates of `𝔓`. -/
noncomputable def primesAbove (H : Subgroup (L ≃ₐ[ℚ] L)) (𝔓 : Ideal (𝓞 L)) :
    Finset (Ideal (𝓞 (fixedField H))) :=
  (Finset.univ : Finset ((L ≃ₐ[ℚ] L) ⧸ H)).image fun c => ((c.out)⁻¹ • 𝔓).under _

theorem card_primesAbove_le (H : Subgroup (L ≃ₐ[ℚ] L)) (𝔓 : Ideal (𝓞 L)) :
    (primesAbove H 𝔓).card ≤ Module.finrank ℚ (fixedField H) := by
  classical
  rw [finrank_fixedField_eq_index, Subgroup.index, Nat.card_eq_fintype_card]
  exact Finset.card_image_le.trans (by rw [Finset.card_univ])

theorem mem_primesAbove (H : Subgroup (L ≃ₐ[ℚ] L)) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    {q : ℕ} (hq : q.Prime) (hq𝔓 : (q : 𝓞 L) ∈ 𝔓) (𝔭 : Ideal (𝓞 (fixedField H))) :
    𝔭 ∈ primesAbove H 𝔓 ↔ 𝔭.IsPrime ∧ (q : 𝓞 (fixedField H)) ∈ 𝔭 := by
  classical
  have hprime : ∀ τ : L ≃ₐ[ℚ] L, (τ • 𝔓).IsPrime := fun τ => by
    rw [Ideal.pointwise_smul_eq_comap]
    exact Ideal.comap_isPrime _ _
  have hqsmul : ∀ τ : L ≃ₐ[ℚ] L, (q : 𝓞 L) ∈ τ • 𝔓 := fun τ => by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem,
      show τ⁻¹ • (q : 𝓞 L) = q from map_natCast (MulSemiringAction.toRingHom _ _ τ⁻¹) q]
    exact hq𝔓
  constructor
  · intro h
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 h
    haveI := hprime (c.out)⁻¹
    refine ⟨Ideal.IsPrime.under _ _, ?_⟩
    rw [Ideal.under, Ideal.mem_comap, map_natCast]; exact hqsmul _
  · rintro ⟨hp, hq𝔭⟩
    haveI := hp
    obtain ⟨ρ, hρ⟩ := exists_smul_under_eq H 𝔓 hq hq𝔓 𝔭 hq𝔭
    set c : (L ≃ₐ[ℚ] L) ⧸ H := QuotientGroup.mk ρ⁻¹
    have hmemH : ρ * c.out ∈ H := by
      have := QuotientGroup.eq.1 (QuotientGroup.out_eq' c).symm
      simpa using this
    refine Finset.mem_image.2 ⟨c, Finset.mem_univ _, ?_⟩
    have hτc : (c.out)⁻¹ • 𝔓 = (ρ * c.out)⁻¹ • (ρ • 𝔓) := by
      rw [← mul_smul]; congr 1; group
    rw [hτc, under_smul_of_mem H (H.inv_mem hmemH), hρ]

end Count

section Norm

variable {K : Type*} [Field K] [NumberField K]

theorem under_eq_span_of_mem' (P : Ideal (𝓞 K)) [P.IsPrime] {q : ℕ} (hq : q.Prime)
    (hmem : (q : 𝓞 K) ∈ P) : P.under ℤ = Ideal.span {(q : ℤ)} := by
  have hp : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 hq
  have := (Ideal.liesOver_span_iff Ideal.IsPrime.ne_top' hp).mpr (by exact_mod_cast hmem)
  exact this.over.symm

/-- `N𝔭 = q^{f(𝔭|q)}`. -/
theorem absNorm_eq_pow_of_mem (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] {q : ℕ} (hq : q.Prime)
    (hq𝔭 : (q : 𝓞 K) ∈ 𝔭) : Ideal.absNorm 𝔭 = q ^ 𝔭.inertiaDeg ℤ := by
  haveI : 𝔭.LiesOver (Ideal.span {(q : ℤ)}) := ⟨(under_eq_span_of_mem' 𝔭 hq hq𝔭).symm⟩
  rw [← Ideal.natAbs_pow_inertiaDeg (q : ℤ) 𝔭, Int.natAbs_natCast]

/-- A prime of `𝓞 K` contains at most one rational prime. -/
theorem eq_of_mem_of_mem (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hq𝔭 : (q : 𝓞 K) ∈ 𝔭) (hr𝔭 : (r : 𝓞 K) ∈ 𝔭) : q = r := by
  have h1 := under_eq_span_of_mem' 𝔭 hq hq𝔭
  have h2 : (r : ℤ) ∈ 𝔭.under ℤ := by
    rw [Ideal.under, Ideal.mem_comap]; exact_mod_cast hr𝔭
  rw [h1, Ideal.mem_span_singleton] at h2
  exact (Nat.prime_dvd_prime_iff_eq hq hr).1 (by exact_mod_cast h2)

theorem natCast_ne_zero_ringOfIntegers {q : ℕ} (hq : q ≠ 0) : (q : 𝓞 K) ≠ 0 := by
  intro h
  have := congrArg (algebraMap (𝓞 K) K) h
  rw [map_natCast, map_zero] at this
  exact hq (by exact_mod_cast this)

/-- Every nonzero prime of `𝓞 K` contains a rational prime `q ≤ N𝔭`. -/
theorem exists_prime_mem (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (hne : 𝔭 ≠ ⊥) :
    ∃ q : ℕ, q.Prime ∧ (q : 𝓞 K) ∈ 𝔭 ∧ q ≤ Ideal.absNorm 𝔭 := by
  haveI : NeZero 𝔭 := ⟨hne⟩
  have hq := Nat.absNorm_under_prime 𝔭
  have hmem := Int.absNorm_under_mem 𝔭
  refine ⟨_, hq, hmem, ?_⟩
  rw [absNorm_eq_pow_of_mem 𝔭 hq hmem]
  exact Nat.le_self_pow (Ideal.inertiaDeg_pos 𝔭 ℤ).ne' _

theorem card_filter_prime_range_le (m : ℕ) :
    ((Finset.range (m + 1)).filter Nat.Prime).card ≤ m := by
  calc _ ≤ ((Finset.range (m + 1)).erase 0).card := by
        apply Finset.card_le_card
        intro q hq
        rw [Finset.mem_filter] at hq
        exact Finset.mem_erase.2 ⟨hq.2.ne_zero, hq.1⟩
    _ = m := by rw [Finset.card_erase_of_mem (by simp), Finset.card_range]; rfl

end Norm

section Main

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]

/-- **The prime count of `M = L^H` against Frobenius-fixed cosets.** Let `D ≠ 0` be such that
every prime `q ∤ D` is unramified in `L`, with a Frobenius element `σ q` at a prime `𝔓 q ∋ q`.
Then `∑_{q ≤ x, q ∤ D} #{τH : σ_q τH = τH}` differs from `π_M(x)` by at most
`[M : ℚ] (√x + 2 log D)`: the difference counts the primes of `M` of norm `≤ x` that have
residue degree `≥ 2` (at most `[M:ℚ]` above each `q ≤ √x`) or lie above a divisor of `D`. -/
theorem abs_sum_fixed_sub_primeCount_le (H : Subgroup (L ≃ₐ[ℚ] L)) {D : ℕ} (hD : D ≠ 0)
    (𝔓 : ℕ → Ideal (𝓞 L)) (σ : ℕ → (L ≃ₐ[ℚ] L))
    (h𝔓 : ∀ q, q.Prime → (𝔓 q).IsMaximal ∧ 𝔓 q ≠ ⊥ ∧ (q : 𝓞 L) ∈ 𝔓 q)
    (hσ : ∀ q, q.Prime → ¬ q ∣ D → ∀ y : 𝓞 L, σ q • y - y ^ q ∈ 𝔓 q)
    (hunr : ∀ q, q.Prime → ¬ q ∣ D → ∀ P : Ideal (𝓞 L), P.IsPrime → (q : 𝓞 L) ∈ P →
      P.ramificationIdx ℤ = 1)
    {x : ℝ} (hx : 0 ≤ x) :
    |∑ q ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun q => q.Prime ∧ ¬ q ∣ D),
        (Nat.card {c : (L ≃ₐ[ℚ] L) ⧸ H // σ q • c = c} : ℝ) -
      ({𝔭 : Ideal (𝓞 (fixedField H)) |
        𝔭.IsMaximal ∧ 𝔭 ≠ ⊥ ∧ (Ideal.absNorm 𝔭 : ℝ) ≤ x}.ncard : ℝ)| ≤
      (Module.finrank ℚ (fixedField H) : ℝ) * (√x + 2 * Real.log D) := by
  classical
  set n := Module.finrank ℚ (fixedField H)
  set A : ℕ → Finset (Ideal (𝓞 (fixedField H))) := fun q => primesAbove H (𝔓 q) with hAdef
  have hA : ∀ q, q.Prime → ∀ 𝔭, 𝔭 ∈ A q ↔ 𝔭.IsPrime ∧ (q : 𝓞 (fixedField H)) ∈ 𝔭 :=
    fun q hq 𝔭 => by
      haveI := (h𝔓 q hq).1
      exact mem_primesAbove H (𝔓 q) hq (h𝔓 q hq).2.2 𝔭
  have hAcard : ∀ q, (A q).card ≤ n := fun q => card_primesAbove_le H (𝔓 q)
  set Qx := (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime with hQx
  set Qs := (Finset.range (⌊√x⌋₊ + 1)).filter Nat.Prime with hQs
  set Q1 := (Finset.range (⌊x⌋₊ + 1)).filter (fun q => q.Prime ∧ ¬ q ∣ D) with hQ1
  set S := (Qx.biUnion A).filter (fun 𝔭 => (Ideal.absNorm 𝔭 : ℝ) ≤ x) with hSdef
  set S1 := Q1.biUnion (fun q => (A q).filter (fun 𝔭 => 𝔭.inertiaDeg ℤ = 1)) with hS1def
  have hSset : {𝔭 : Ideal (𝓞 (fixedField H)) |
      𝔭.IsMaximal ∧ 𝔭 ≠ ⊥ ∧ (Ideal.absNorm 𝔭 : ℝ) ≤ x} = ↑S := by
    ext 𝔭
    rw [Set.mem_setOf_eq, Finset.mem_coe, hSdef, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hmax, hne, hle⟩
      obtain ⟨q, hq, hq𝔭, hqle⟩ := exists_prime_mem 𝔭 hne
      refine ⟨⟨q, ?_, (hA q hq 𝔭).2 ⟨hmax.isPrime, hq𝔭⟩⟩, hle⟩
      rw [hQx, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.lt_succ_of_le (Nat.le_floor ?_), hq⟩
      exact le_trans (by exact_mod_cast hqle) hle
    · rintro ⟨⟨q, hqQ, h𝔭⟩, hle⟩
      have hq := (Finset.mem_filter.1 hqQ).2
      obtain ⟨hp, hq𝔭⟩ := (hA q hq 𝔭).1 h𝔭
      have hne : 𝔭 ≠ ⊥ := fun h0 =>
        natCast_ne_zero_ringOfIntegers hq.ne_zero (Ideal.mem_bot.1 (by rw [← h0]; exact hq𝔭))
      exact ⟨hp.isMaximal hne, hne, hle⟩
  have hS1sub : S1 ⊆ S := by
    intro 𝔭 h
    rw [hS1def, Finset.mem_biUnion] at h
    obtain ⟨q, hqQ, h'⟩ := h
    rw [hQ1, Finset.mem_filter] at hqQ
    obtain ⟨hqr, hq, -⟩ := hqQ
    obtain ⟨h𝔭, hdeg⟩ := Finset.mem_filter.1 h'
    obtain ⟨hp, hq𝔭⟩ := (hA q hq 𝔭).1 h𝔭
    haveI := hp
    rw [hSdef, Finset.mem_filter, Finset.mem_biUnion]
    refine ⟨⟨q, by rw [hQx, Finset.mem_filter]; exact ⟨hqr, hq⟩, h𝔭⟩, ?_⟩
    rw [absNorm_eq_pow_of_mem 𝔭 hq hq𝔭, hdeg, pow_one]
    have := Finset.mem_range.1 hqr
    calc (q : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.lt_succ_iff.1 this
      _ ≤ x := Nat.floor_le hx
  have hS1card : (S1.card : ℝ) =
      ∑ q ∈ Q1, (Nat.card {c : (L ≃ₐ[ℚ] L) ⧸ H // σ q • c = c} : ℝ) := by
    rw [hS1def, Finset.card_biUnion]
    · push_cast
      apply Finset.sum_congr rfl
      intro q hqQ
      rw [hQ1, Finset.mem_filter] at hqQ
      obtain ⟨-, hq, hqD⟩ := hqQ
      obtain ⟨hmax, hne, hq𝔓⟩ := h𝔓 q hq
      haveI := hmax
      rw [← card_degOne_eq_card_fixed H (𝔓 q) hne hq hq𝔓 (hunr q hq hqD) (hσ q hq hqD)]
      norm_cast
      symm
      rw [← Nat.card_eq_finsetCard]
      apply Nat.card_congr
      refine Equiv.subtypeEquivRight fun 𝔭 => ?_
      rw [Finset.mem_filter, hA q hq 𝔭, and_assoc]
    · intro q₁ hq₁ q₂ hq₂ hne
      refine Finset.disjoint_left.2 ?_
      intro 𝔭 h₁ h₂
      have hq₁' : q₁.Prime := ((Finset.mem_filter.1 (Finset.mem_coe.1 hq₁)).2).1
      have hq₂' : q₂.Prime := ((Finset.mem_filter.1 (Finset.mem_coe.1 hq₂)).2).1
      obtain ⟨hp, hm₁⟩ := (hA q₁ hq₁' 𝔭).1 (Finset.mem_filter.1 h₁).1
      obtain ⟨-, hm₂⟩ := (hA q₂ hq₂' 𝔭).1 (Finset.mem_filter.1 h₂).1
      haveI := hp
      exact hne (eq_of_mem_of_mem 𝔭 hq₁' hq₂' hm₁ hm₂)
  have hdiff : S \ S1 ⊆ Qs.biUnion A ∪ D.primeFactors.biUnion A := by
    intro 𝔭 h
    rw [Finset.mem_sdiff] at h
    obtain ⟨hS, hnS1⟩ := h
    rw [hSdef, Finset.mem_filter, Finset.mem_biUnion] at hS
    obtain ⟨⟨q, hqQ, h𝔭⟩, hle⟩ := hS
    rw [hQx, Finset.mem_filter] at hqQ
    obtain ⟨hqr, hq⟩ := hqQ
    obtain ⟨hp, hq𝔭⟩ := (hA q hq 𝔭).1 h𝔭
    haveI := hp
    rw [Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion]
    by_cases hqD : q ∣ D
    · exact Or.inr ⟨q, Nat.mem_primeFactors.2 ⟨hq, hqD, hD⟩, h𝔭⟩
    · left
      have hdeg : 𝔭.inertiaDeg ℤ ≠ 1 := by
        intro h1; apply hnS1
        rw [hS1def, Finset.mem_biUnion]
        exact ⟨q, by rw [hQ1, Finset.mem_filter]; exact ⟨hqr, hq, hqD⟩,
          Finset.mem_filter.2 ⟨h𝔭, h1⟩⟩
      have h2 : 2 ≤ 𝔭.inertiaDeg ℤ := by
        have := Ideal.inertiaDeg_pos 𝔭 ℤ; omega
      refine ⟨q, ?_, h𝔭⟩
      rw [hQs, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.lt_succ_of_le (Nat.le_floor ?_), hq⟩
      have hq2 : (q : ℝ) ^ 2 ≤ x :=
        calc (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 𝔭.inertiaDeg ℤ :=
              pow_le_pow_right₀ (by exact_mod_cast hq.one_lt.le) h2
          _ = (Ideal.absNorm 𝔭 : ℝ) := by rw [absNorm_eq_pow_of_mem 𝔭 hq hq𝔭]; push_cast; ring
          _ ≤ x := hle
      calc (q : ℝ) = √((q : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
        _ ≤ √x := Real.sqrt_le_sqrt hq2
  have hcardS : (S.card : ℝ) = S1.card + (S \ S1).card := by
    rw [← Finset.card_sdiff_add_card_eq_card hS1sub]; push_cast; ring
  have hbU : ∀ s : Finset ℕ, (s.biUnion A).card ≤ s.card * n := fun s =>
    calc _ ≤ ∑ q ∈ s, (A q).card := Finset.card_biUnion_le
      _ ≤ ∑ q ∈ s, n := Finset.sum_le_sum fun q _ => hAcard q
      _ = s.card * n := by rw [Finset.sum_const, smul_eq_mul]
  have hdiffcard : ((S \ S1).card : ℝ) ≤ n * (√x + 2 * Real.log D) := by
    have h1 := Finset.card_le_card hdiff
    have h2 := Finset.card_union_le (Qs.biUnion A) (D.primeFactors.biUnion A)
    have h5 : (Qs.card : ℝ) ≤ √x :=
      le_trans (by exact_mod_cast card_filter_prime_range_le _) (Nat.floor_le (Real.sqrt_nonneg x))
    have h6 : (D.primeFactors.card : ℝ) ≤ 2 * Real.log D := by
      have := card_primeFactors_mul_log_two_le hD
      have hl2 := Real.log_two_gt_d9
      have hc : (0 : ℝ) ≤ D.primeFactors.card := Nat.cast_nonneg _
      nlinarith
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    calc ((S \ S1).card : ℝ) ≤ (Qs.card * n + D.primeFactors.card * n : ℕ) := by
          exact_mod_cast h1.trans (h2.trans (add_le_add (hbU Qs) (hbU _)))
      _ = Qs.card * n + D.primeFactors.card * n := by push_cast; ring
      _ ≤ √x * n + 2 * Real.log D * n := by gcongr
      _ = _ := by ring
  rw [hSset, Set.ncard_coe_finset, hcardS, ← hS1card,
    show (S1.card : ℝ) - (S1.card + (S \ S1).card) = -((S \ S1).card : ℝ) by ring, abs_neg,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact hdiffcard

end Main

section Orbits

open MulAction

variable {Γ X : Type*} [Group Γ] [MulAction Γ X]

theorem smul_mk_eq_iff' (H : Subgroup Γ) (σ g : Γ) :
    σ • (QuotientGroup.mk g : Γ ⧸ H) = QuotientGroup.mk g ↔ g⁻¹ * σ * g ∈ H := by
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq, ← H.inv_mem_iff,
    show ((σ * g)⁻¹ * g)⁻¹ = g⁻¹ * σ * g by group]

theorem smul_fixed_iff_mem_stabilizer (t₀ : X) (σ g : Γ) :
    σ • (g • t₀) = g • t₀ ↔ g⁻¹ * σ * g ∈ stabilizer Γ t₀ := by
  rw [mem_stabilizer_iff, mul_smul, mul_smul]
  constructor
  · intro h; rw [h, inv_smul_smul]
  · intro h
    have := congrArg (g • ·) h
    simpa only [smul_inv_smul] using this

/-- The fixed points of `σ` in the orbit of `t₀` are the cosets of `Stab(t₀)` fixed by `σ`. -/
theorem natCard_fixed_orbit_eq (t₀ : X) (σ : Γ) :
    Nat.card {t : X // t ∈ orbit Γ t₀ ∧ σ • t = t} =
      Nat.card {c : Γ ⧸ stabilizer Γ t₀ // σ • c = c} := by
  have hfix : ∀ c : Γ ⧸ stabilizer Γ t₀, σ • c = c ↔ σ • (c.out • t₀) = c.out • t₀ := fun c => by
    rw [smul_fixed_iff_mem_stabilizer, ← smul_mk_eq_iff', QuotientGroup.out_eq']
  symm
  apply Nat.card_eq_of_bijective (fun c => ⟨c.1.out • t₀, ⟨c.1.out, rfl⟩, (hfix c.1).1 c.2⟩)
  constructor
  · rintro ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ h
    have h' : c₁.out • t₀ = c₂.out • t₀ := congrArg Subtype.val h
    apply Subtype.ext
    change c₁ = c₂
    rw [← QuotientGroup.out_eq' c₁, ← QuotientGroup.out_eq' c₂, QuotientGroup.eq,
      mem_stabilizer_iff, mul_smul, ← h', inv_smul_smul]
  · rintro ⟨t, ⟨g, rfl⟩, ht⟩
    set c : Γ ⧸ stabilizer Γ t₀ := QuotientGroup.mk g
    have hc : c.out • t₀ = g • t₀ := by
      have := QuotientGroup.eq.1 (QuotientGroup.out_eq' c)
      rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at this
      exact this.symm
    refine ⟨⟨c, ?_⟩, Subtype.ext hc⟩
    rw [hfix, hc]; exact ht

/-- **Fixed points by orbits.** -/
theorem natCard_fixed_eq_sum_orbits [Finite X] [Fintype (Quotient (orbitRel Γ X))] (σ : Γ) :
    Nat.card {t : X // σ • t = t} =
      ∑ j : Quotient (orbitRel Γ X), Nat.card {c : Γ ⧸ stabilizer Γ j.out // σ • c = c} := by
  have hmem : ∀ (j : Quotient (orbitRel Γ X)) (t : X),
      (Quotient.mk (orbitRel Γ X) t = j ↔ t ∈ orbit Γ j.out) := fun j t => by
    constructor
    · intro h
      have : Quotient.mk (orbitRel Γ X) t = Quotient.mk (orbitRel Γ X) j.out :=
        h.trans (Quotient.out_eq j).symm
      exact orbitRel_apply.1 (Quotient.exact this)
    · intro h
      exact (Quotient.sound (orbitRel_apply.2 h)).trans (Quotient.out_eq j)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv
    (fun s : {t : X // σ • t = t} => Quotient.mk (orbitRel Γ X) s.1)), Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro j _
  rw [← natCard_fixed_orbit_eq]
  exact Nat.card_congr
    { toFun := fun s => ⟨s.1.1, (hmem j s.1.1).1 s.2, s.1.2⟩
      invFun := fun t => ⟨⟨t.1, t.2.2⟩, (hmem j t.1).2 t.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end Orbits

end GaloisGroups.E2E.NumberTheory