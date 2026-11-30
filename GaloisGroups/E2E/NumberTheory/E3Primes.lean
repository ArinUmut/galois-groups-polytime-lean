import GaloisGroups.E2E.NumberTheory.C2Final
import GaloisGroups.E2E.NumberTheory.ConductorDisc
import GaloisGroups.E2E.NumberTheory.ScanBound
import GaloisGroups.E2E.NumberTheory.KummerRoots

/-!
# Proposition 1.2, step E.3: three primes with a degree-one prime above them

Paper reference: proof of Proposition 1.2, "Primes" (E.3). For monic irreducible `h ∈ ℤ[X]` of
degree `k ≥ 2`, [FSW26] (b) with `L = K = F = ℚ(γ)` gives at least `x / (4 log x)` primes of `F`
of norm in `(x/2, x]`; at most `k √x` have degree `≥ 2`, and few lie above divisors of `30 disc h`.
So there are three primes `ℓ_j ∤ 30 disc h` below `x = poly(k, s_h)` at which `h` has a root.

* `exists_frobData`: a prime `𝔓_q ∋ q` of `L` with a Frobenius element `τ_q`, for every prime `q`.
* `primeSet_finite`, `chebPrimes_self_subset`.
-/

open Polynomial NumberField IntermediateField

open scoped Pointwise

namespace GaloisGroups.E2E.NumberTheory

section Generic

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]

/-- A prime `𝔓_q ∋ q` of `L` and a Frobenius element at it, for every prime `q`. -/
theorem exists_frobData :
    ∃ (P : ℕ → Ideal (𝓞 L)) (τ : ℕ → (L ≃ₐ[ℚ] L)), ∀ q, q.Prime →
      (P q).IsMaximal ∧ P q ≠ ⊥ ∧ (q : 𝓞 L) ∈ P q ∧ (P q).under ℤ = Ideal.span {(q : ℤ)} ∧
        ∀ y : 𝓞 L, τ q • y - y ^ q ∈ P q := by
  have hex : ∀ q : ℕ, ∃ (P : Ideal (𝓞 L)) (τ : L ≃ₐ[ℚ] L), q.Prime →
      P.IsMaximal ∧ P ≠ ⊥ ∧ (q : 𝓞 L) ∈ P ∧ P.under ℤ = Ideal.span {(q : ℤ)} ∧
        ∀ y : 𝓞 L, τ • y - y ^ q ∈ P := by
    intro q
    by_cases hq : q.Prime
    · haveI : Fact q.Prime := ⟨hq⟩
      haveI : NeZero q := ⟨hq.ne_zero⟩
      obtain ⟨Q, hQ, hQu⟩ := exists_prime_over_int L q
      haveI := hQ
      have hne := ne_bot_of_under_eq_span hQu
      haveI : Finite (𝓞 L ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q hne
      haveI := IsGaloisGroup.of_isFractionRing (L ≃ₐ[ℚ] L) ℤ (𝓞 L) ℚ L
      obtain ⟨τ, hτ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (L ≃ₐ[ℚ] L) Q
      have hcard : Nat.card (ℤ ⧸ Q.under ℤ) = q := natCard_residue_int Q q hQu
      refine ⟨Q, τ, fun _ => ⟨hQ.isMaximal hne, hne, ?_, hQu, fun y => ?_⟩⟩
      · have : (q : ℤ) ∈ Q.under ℤ := by rw [hQu]; exact Ideal.subset_span rfl
        rw [Ideal.under, Ideal.mem_comap, map_natCast] at this
        exact this
      · have := hτ y
        rwa [hcard] at this
    · exact ⟨⊥, 1, fun h => absurd h hq⟩
  choose P τ hPτ using hex
  exact ⟨P, τ, hPτ⟩

/-- Finitely many primes of `L^H` have norm `≤ x`. -/
theorem primeSet_finite (H : Subgroup (L ≃ₐ[ℚ] L)) (x : ℝ) :
    {𝔭 : Ideal (𝓞 (fixedField H)) |
      𝔭.IsMaximal ∧ 𝔭 ≠ ⊥ ∧ (Ideal.absNorm 𝔭 : ℝ) ≤ x}.Finite := by
  classical
  obtain ⟨P, τ, hP⟩ := exists_frobData (L := L)
  apply Set.Finite.subset
    (((Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime).biUnion fun q => primesAbove H (P q)).finite_toSet
  rintro 𝔭 ⟨hmax, hne, hle⟩
  obtain ⟨q, hq, hq𝔭, hqle⟩ := exists_prime_mem 𝔭 hne
  obtain ⟨hPm, -, hqP, -⟩ := hP q hq
  haveI := hPm
  rw [Finset.coe_biUnion]
  refine Set.mem_iUnion₂.2 ⟨q, ?_, ?_⟩
  · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.lt_succ_of_le (Nat.le_floor ?_), hq⟩
    exact le_trans (by exact_mod_cast hqle) hle
  · rw [Finset.mem_coe, mem_primesAbove H (P q) hq hqP]
    exact ⟨hmax.isPrime, hq𝔭⟩

end Generic

section Self

variable (M : Type) [Field M] [NumberField M]

theorem chebPrimes_self_subset (a x : ℝ) :
    chebPrimes M M (ConjClasses.mk 1) a x ⊆
      {𝔭 : Ideal (𝓞 M) | 𝔭.IsMaximal ∧ 𝔭 ≠ ⊥ ∧ a < (Ideal.absNorm 𝔭 : ℝ) ∧
        (Ideal.absNorm 𝔭 : ℝ) ≤ x} := by
  rintro 𝔭 ⟨hm, hne, -, ha, hx, -⟩
  exact ⟨hm, hne, ha, hx⟩

end Self

section Dyadic

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]

/-- `#{𝔭 : x/2 < N𝔭 ≤ x} = π(x) - π(x/2)`. -/
theorem ncard_dyadic (H : Subgroup (L ≃ₐ[ℚ] L)) {x : ℝ} (hx : 0 ≤ x) :
    ({𝔭 : Ideal (𝓞 (fixedField H)) | 𝔭.IsMaximal ∧ 𝔭 ≠ ⊥ ∧ x / 2 < (Ideal.absNorm 𝔭 : ℝ) ∧
        (Ideal.absNorm 𝔭 : ℝ) ≤ x}.ncard : ℝ) =
      ({𝔭 : Ideal (𝓞 (fixedField H)) |
        𝔭.IsMaximal ∧ 𝔭 ≠ ⊥ ∧ (Ideal.absNorm 𝔭 : ℝ) ≤ x}.ncard : ℝ) -
      ({𝔭 : Ideal (𝓞 (fixedField H)) |
        𝔭.IsMaximal ∧ 𝔭 ≠ ⊥ ∧ (Ideal.absNorm 𝔭 : ℝ) ≤ x / 2}.ncard : ℝ) := by
  set A := {𝔭 : Ideal (𝓞 (fixedField H)) | 𝔭.IsMaximal ∧ 𝔭 ≠ ⊥ ∧ (Ideal.absNorm 𝔭 : ℝ) ≤ x}
  set B := {𝔭 : Ideal (𝓞 (fixedField H)) | 𝔭.IsMaximal ∧ 𝔭 ≠ ⊥ ∧ (Ideal.absNorm 𝔭 : ℝ) ≤ x / 2}
  set C := {𝔭 : Ideal (𝓞 (fixedField H)) | 𝔭.IsMaximal ∧ 𝔭 ≠ ⊥ ∧ x / 2 < (Ideal.absNorm 𝔭 : ℝ) ∧
    (Ideal.absNorm 𝔭 : ℝ) ≤ x}
  have hAB : A = B ∪ C := by
    ext 𝔭
    simp only [A, B, C, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases h : (Ideal.absNorm 𝔭 : ℝ) ≤ x / 2
      · exact Or.inl ⟨h1, h2, h⟩
      · exact Or.inr ⟨h1, h2, lt_of_not_ge h, h3⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, -, h3⟩)
      · exact ⟨h1, h2, by linarith⟩
      · exact ⟨h1, h2, h3⟩
  have hdisj : Disjoint B C := by
    rw [Set.disjoint_left]
    rintro 𝔭 ⟨-, -, h1⟩ ⟨-, -, h2, -⟩
    linarith
  have hBf : B.Finite := primeSet_finite H (x / 2)
  have hCf : C.Finite := (primeSet_finite H x).subset fun 𝔭 h => ⟨h.1, h.2.1, h.2.2.2⟩
  rw [hAB, Set.ncard_union_eq hdisj hBf hCf]
  push_cast
  ring

end Dyadic

section Analytic

/-- The choice of `x` in E.3: above the [FSW26] (b) threshold for `log Δ ≤ 6 T²`, with
`T³ √x ≤ x / (4 log x)`, `1000 T⁶ ≤ √x` and `x ≤ K T^{K/δ}`. -/
theorem choose_x_e3 {δ : ℝ} (c : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∃ K : ℕ, ∀ T : ℝ, 1 ≤ T →
      ∃ x : ℝ, 1 < x ∧ max c 0 * (6 * T ^ 2) ^ (1 / δ) * Real.log (6 * T ^ 2) ^ (2 / δ) ≤ x ∧
        T ^ 3 * √x ≤ x / (4 * Real.log x) ∧ 1000 * T ^ 6 ≤ √x ∧ x ≤ K * T ^ ((K : ℝ) / δ) := by
  set A := max c 0 * (6 : ℝ) ^ (3 / δ) + 10 ^ 6 with hA
  refine ⟨⌈A⌉₊ + 24, fun T hT => ?_⟩
  have hc0 : 0 ≤ max c 0 := le_max_right c 0
  have hT0 : 0 < T := by linarith
  have hd1 : 0 < 1 / δ := by positivity
  set x := max (max c 0 * (6 * T ^ 2) ^ (3 / δ)) (10 ^ 6 * T ^ 12) with hxdef
  have hx12 : 10 ^ 6 * T ^ 12 ≤ x := le_max_right _ _
  have hT12 : 1 ≤ T ^ 12 := one_le_pow₀ hT
  have hx1 : 1 < x := by nlinarith
  have hsq : 1000 * T ^ 6 ≤ √x := by
    rw [show 1000 * T ^ 6 = √((1000 * T ^ 6) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    nlinarith
  refine ⟨x, hx1, ?_, ?_, hsq, ?_⟩
  · -- threshold
    have hB1 : (1 : ℝ) ≤ 6 * T ^ 2 := by nlinarith
    have hlogB0 : 0 ≤ Real.log (6 * T ^ 2) := Real.log_nonneg hB1
    have hlogB : Real.log (6 * T ^ 2) ≤ 6 * T ^ 2 :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    calc max c 0 * (6 * T ^ 2) ^ (1 / δ) * Real.log (6 * T ^ 2) ^ (2 / δ)
        ≤ max c 0 * (6 * T ^ 2) ^ (1 / δ) * (6 * T ^ 2) ^ (2 / δ) := by
          have h2 : Real.log (6 * T ^ 2) ^ (2 / δ) ≤ (6 * T ^ 2) ^ (2 / δ) :=
            Real.rpow_le_rpow hlogB0 hlogB (by positivity)
          have h4 : 0 ≤ max c 0 * (6 * T ^ 2) ^ (1 / δ) := by positivity
          exact mul_le_mul_of_nonneg_left h2 h4
      _ = max c 0 * (6 * T ^ 2) ^ (3 / δ) := by
          rw [mul_assoc, ← Real.rpow_add (by positivity)]
          congr 2; ring
      _ ≤ x := le_max_left _ _
  · -- `T³ √x ≤ x / (4 log x)`
    set y := √x with hy
    have hy1 : 1 < y := by
      rw [hy, show (1 : ℝ) = √1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) hx1
    have hyy : y * y = x := Real.mul_self_sqrt (by linarith)
    have hlogx : Real.log x = 2 * Real.log y := by
      rw [← hyy, Real.log_mul (by linarith) (by linarith)]; ring
    have hlogy : 0 < Real.log y := Real.log_pos hy1
    have hk := sqrt_div_two_lt_div_log hy1
    have hsy : 31 * T ^ 3 ≤ √y := by
      rw [show 31 * T ^ 3 = √((31 * T ^ 3) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      apply Real.sqrt_le_sqrt
      nlinarith
    rw [hlogx, le_div_iff₀ (by positivity)]
    -- `T³ y · 8 log y ≤ y²`, from `√y / 2 < y / log y` and `31 T³ ≤ √y`
    have h1 : √y * Real.log y < 2 * y := by
      have := (lt_div_iff₀ hlogy).1 hk
      linarith
    have hT3 : 0 ≤ T ^ 3 := by positivity
    have h2 : 31 * T ^ 3 * Real.log y ≤ √y * Real.log y :=
      mul_le_mul_of_nonneg_right hsy hlogy.le
    rw [← hyy]
    nlinarith
  · -- the bound `x ≤ K T^{K/δ}`
    have hK : A ≤ ((⌈A⌉₊ + 24 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.le_ceil A]
    have hexp : (24 : ℝ) / δ ≤ ((⌈A⌉₊ + 24 : ℕ) : ℝ) / δ := by
      apply div_le_div_of_nonneg_right _ hδ.le
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈A⌉₊]
    have hT24 : T ^ ((24 : ℝ) / δ) ≤ T ^ (((⌈A⌉₊ + 24 : ℕ) : ℝ) / δ) :=
      Real.rpow_le_rpow_of_exponent_le hT hexp
    have h12 : T ^ 12 ≤ T ^ ((24 : ℝ) / δ) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hT
      rw [le_div_iff₀ hδ]; push_cast; linarith
    have h6 : T ^ ((6 : ℝ) / δ) ≤ T ^ ((24 : ℝ) / δ) := by
      apply Real.rpow_le_rpow_of_exponent_le hT
      exact div_le_div_of_nonneg_right (by norm_num) hδ.le
    have h6T : (6 * T ^ 2) ^ (3 / δ) = (6 : ℝ) ^ (3 / δ) * T ^ ((6 : ℝ) / δ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast T 2,
        ← Real.rpow_mul hT0.le]
      congr 2; push_cast; ring
    have hTpos : 0 ≤ T ^ ((24 : ℝ) / δ) := by positivity
    have hpow6 : 0 ≤ (6 : ℝ) ^ (3 / δ) := by positivity
    have hxle : x ≤ A * T ^ ((24 : ℝ) / δ) := by
      apply max_le
      · rw [h6T, hA]
        nlinarith [mul_le_mul_of_nonneg_left h6 (mul_nonneg hc0 hpow6)]
      · rw [hA]; nlinarith [mul_nonneg (mul_nonneg hc0 hpow6) hTpos]
    calc x ≤ A * T ^ ((24 : ℝ) / δ) := hxle
      _ ≤ ((⌈A⌉₊ + 24 : ℕ) : ℝ) * T ^ (((⌈A⌉₊ + 24 : ℕ) : ℝ) / δ) :=
          mul_le_mul hK hT24 hTpos (by positivity)

end Analytic

section Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- **The field `F = ℚ(β) = L^{Fix(β)}`.** For a root `β` of a monic irreducible `h ∈ ℤ[X]`:
`Δ_F ∣ disc h` (so `log Δ_F ≤ log |disc h|`), and `Δ_F ≥ 3` when `deg h ≥ 2`. -/
theorem absDisc_fixedField_adjoin {h : ℤ[X]} (hh : h.Monic) (hirr : Irreducible (fQ h))
    (hd : h.discr ≠ 0) {β : L} (hβ : aeval β h = 0) :
    Real.log (absDisc (fixedField (ℚ⟮β⟯.fixingSubgroup))) ≤ Real.log h.discr.natAbs ∧
      (2 ≤ h.natDegree → 3 ≤ absDisc (fixedField (ℚ⟮β⟯.fixingSubgroup))) := by
  have hFeq : fixedField (ℚ⟮β⟯.fixingSubgroup) = ℚ⟮β⟯ := IsGalois.fixedField_fixingSubgroup _
  have hdeq : NumberField.discr (fixedField (ℚ⟮β⟯.fixingSubgroup)) = NumberField.discr ℚ⟮β⟯ :=
    NumberField.discr_eq_discr_of_algEquiv _ (IntermediateField.equivOfEq hFeq)
  have hβQ : aeval β (fQ h) = 0 := by rw [fQ, ← algebraMap_int_eq, aeval_map_algebraMap]; exact hβ
  have hβZ : IsIntegral ℤ β := ⟨h, hh, by rw [← aeval_def]; exact hβ⟩
  have hβint : IsIntegral ℚ β := hβZ.tower_top
  have hmin : minpoly ℚ β = fQ h :=
    (minpoly.eq_of_irreducible_of_monic hirr hβQ (hh.map _)).symm
  set pb := IntermediateField.adjoin.powerBasis hβint
  have hgen : pb.gen = AdjoinSimple.gen ℚ β := IntermediateField.adjoin.powerBasis_gen hβint
  have hminpb : minpoly ℚ pb.gen = h.map (Int.castRingHom ℚ) := by
    rw [hgen, IntermediateField.minpoly_gen, hmin]
  have hintpb : IsIntegral ℤ pb.gen := by
    rw [hgen]
    exact (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ⟮β⟯) (B := L)).1
      (by rw [AdjoinSimple.algebraMap_gen]; exact hβZ)
  have hdvd := discr_dvd_of_powerBasis pb hh hminpb hintpb
  have hle : (NumberField.discr ℚ⟮β⟯).natAbs ≤ h.discr.natAbs :=
    Int.natAbs_le_of_dvd_ne_zero hdvd hd
  have habs : absDisc (fixedField (ℚ⟮β⟯.fixingSubgroup)) =
      ((NumberField.discr ℚ⟮β⟯).natAbs : ℝ) := by
    rw [absDisc, hdeq, Nat.cast_natAbs, Int.cast_abs]
  have hpos : (0 : ℝ) < ((NumberField.discr ℚ⟮β⟯).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.2 (NumberField.discr_ne_zero _)
  refine ⟨?_, fun hk => ?_⟩
  · rw [habs]
    exact Real.log_le_log hpos (by exact_mod_cast hle)
  · have hfin : 1 < Module.finrank ℚ ℚ⟮β⟯ := by
      rw [IntermediateField.adjoin.finrank hβint, hmin, hh.natDegree_map]; omega
    have h2 := NumberField.abs_discr_gt_two hfin
    rw [habs]
    have : 3 ≤ (NumberField.discr ℚ⟮β⟯).natAbs := by
      rw [← Int.natCast_natAbs] at h2; omega
    exact_mod_cast this

end Field

section Count

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]

/-- The primes of `L^H` with norm in `(x/2, x]`. -/
def dyadicSet (H : Subgroup (L ≃ₐ[ℚ] L)) (x : ℝ) : Set (Ideal (𝓞 (fixedField H))) :=
  {𝔭 | 𝔭.IsMaximal ∧ 𝔭 ≠ ⊥ ∧ x / 2 < (Ideal.absNorm 𝔭 : ℝ) ∧ (Ideal.absNorm 𝔭 : ℝ) ≤ x}

/-- Those of degree `1` whose norm does not divide `D`. -/
def goodSet (H : Subgroup (L ≃ₐ[ℚ] L)) (x : ℝ) (D : ℕ) : Set (Ideal (𝓞 (fixedField H))) :=
  {𝔭 | 𝔭 ∈ dyadicSet H x ∧ 𝔭.inertiaDeg ℤ = 1 ∧ ¬ Ideal.absNorm 𝔭 ∣ D}

theorem dyadicSet_finite (H : Subgroup (L ≃ₐ[ℚ] L)) (x : ℝ) : (dyadicSet H x).Finite :=
  (primeSet_finite H x).subset fun 𝔭 h => ⟨h.1, h.2.1, h.2.2.2⟩

/-- **Primes of higher degree and above divisors of `D`.** At most `n (√x + ω(D))` primes of
`L^H` with norm in `(x/2, x]` are not in `goodSet`. -/
theorem ncard_dyadic_sdiff_good_le (H : Subgroup (L ≃ₐ[ℚ] L)) {D : ℕ} (hD : D ≠ 0) {x : ℝ}
    (hx : 0 ≤ x) :
    (dyadicSet H x \ goodSet H x D).ncard ≤
      Module.finrank ℚ (fixedField H) * (⌊√x⌋₊ + D.primeFactors.card) := by
  classical
  obtain ⟨P, τ, hP⟩ := exists_frobData (L := L)
  set n := Module.finrank ℚ (fixedField H)
  set Q := (Finset.range (⌊√x⌋₊ + 1)).filter Nat.Prime with hQ
  have hsub : dyadicSet H x \ goodSet H x D ⊆
      ↑(Q.biUnion (fun q => primesAbove H (P q)) ∪
        D.primeFactors.biUnion (fun q => primesAbove H (P q))) := by
    rintro 𝔭 ⟨h𝔭, hng⟩
    obtain ⟨hmax, hne, hlo, hle⟩ := h𝔭
    obtain ⟨q, hq, hq𝔭, -⟩ := exists_prime_mem 𝔭 hne
    obtain ⟨hPm, -, hqP, -⟩ := hP q hq
    haveI := hPm
    haveI := hmax
    have hmem : 𝔭 ∈ primesAbove H (P q) :=
      (mem_primesAbove H (P q) hq hqP 𝔭).2 ⟨hmax.isPrime, hq𝔭⟩
    have hN := absNorm_eq_pow_of_mem 𝔭 hq hq𝔭
    rw [Finset.coe_union, Finset.coe_biUnion, Finset.coe_biUnion]
    by_cases hf : 𝔭.inertiaDeg ℤ = 1
    · right
      refine Set.mem_iUnion₂.2 ⟨q, ?_, hmem⟩
      rw [Finset.mem_coe, Nat.mem_primeFactors]
      refine ⟨hq, ?_, hD⟩
      by_contra hqD
      exact hng ⟨⟨hmax, hne, hlo, hle⟩, hf, by rw [hN, hf, pow_one]; exact hqD⟩
    · left
      refine Set.mem_iUnion₂.2 ⟨q, ?_, hmem⟩
      have h2 : 2 ≤ 𝔭.inertiaDeg ℤ := by
        have := Ideal.inertiaDeg_pos 𝔭 ℤ; omega
      have hq2 : (q : ℝ) ^ 2 ≤ x :=
        calc (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 𝔭.inertiaDeg ℤ :=
              pow_le_pow_right₀ (by exact_mod_cast hq.one_lt.le) h2
          _ = (Ideal.absNorm 𝔭 : ℝ) := by rw [hN]; push_cast; ring
          _ ≤ x := hle
      rw [Finset.mem_coe, hQ, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.lt_succ_of_le (Nat.le_floor ?_), hq⟩
      calc (q : ℝ) = √((q : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
        _ ≤ √x := Real.sqrt_le_sqrt hq2
  have hbU : ∀ s : Finset ℕ, (s.biUnion fun q => primesAbove H (P q)).card ≤ s.card * n :=
    fun s => Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum fun q _ => card_primesAbove_le H (P q)).trans (by
        rw [Finset.sum_const, smul_eq_mul]))
  calc (dyadicSet H x \ goodSet H x D).ncard
      ≤ (Q.biUnion (fun q => primesAbove H (P q)) ∪
          D.primeFactors.biUnion (fun q => primesAbove H (P q))).card := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ ≤ Q.card * n + D.primeFactors.card * n :=
        Finset.card_union_le _ _ |>.trans (add_le_add (hbU Q) (hbU _))
    _ ≤ ⌊√x⌋₊ * n + D.primeFactors.card * n := by
        gcongr; exact card_filter_prime_range_le _
    _ = n * (⌊√x⌋₊ + D.primeFactors.card) := by ring



/-- The norm of a good prime is a rational prime not dividing `D`, and `≤ x`. -/
theorem goodSet_norm (H : Subgroup (L ≃ₐ[ℚ] L)) {x : ℝ} {D : ℕ} {𝔭 : Ideal (𝓞 (fixedField H))}
    (h : 𝔭 ∈ goodSet H x D) :
    (Ideal.absNorm 𝔭).Prime ∧ ¬ Ideal.absNorm 𝔭 ∣ D ∧ (Ideal.absNorm 𝔭 : ℝ) ≤ x ∧
      ((Ideal.absNorm 𝔭 : ℕ) : 𝓞 (fixedField H)) ∈ 𝔭 := by
  obtain ⟨⟨hmax, hne, -, hle⟩, hf, hD⟩ := h
  haveI := hmax
  obtain ⟨q, hq, hq𝔭, -⟩ := exists_prime_mem 𝔭 hne
  have hN := absNorm_eq_pow_of_mem 𝔭 hq hq𝔭
  rw [hf, pow_one] at hN
  rw [hN] at hD hle ⊢
  exact ⟨hq, hD, hle, hq𝔭⟩

/-- **Three distinct rational primes.** If more than `2n` primes of `L^H` are good, then three
distinct primes `ℓ_1, ℓ_2, ℓ_3 ≤ x`, none dividing `D`, each the norm of a degree-one prime
of `L^H`. -/
theorem exists_three_primes (H : Subgroup (L ≃ₐ[ℚ] L)) {x : ℝ} {D : ℕ}
    (hG : 2 * Module.finrank ℚ (fixedField H) < (goodSet H x D).ncard) :
    ∃ l₁ l₂ l₃ : ℕ, l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ ∧
      ∀ l ∈ ({l₁, l₂, l₃} : Set ℕ), l.Prime ∧ ¬ l ∣ D ∧ (l : ℝ) ≤ x ∧
        ∃ 𝔭 ∈ goodSet H x D, Ideal.absNorm 𝔭 = l := by
  classical
  obtain ⟨P, τ, hP⟩ := exists_frobData (L := L)
  set n := Module.finrank ℚ (fixedField H)
  have hfin : (goodSet H x D).Finite := (dyadicSet_finite H x).subset fun 𝔭 h => h.1
  set S := hfin.toFinset with hS
  have hSc : S.card = (goodSet H x D).ncard := (Set.ncard_eq_toFinset_card _ hfin).symm
  have hfib : ∀ a ∈ S.image (fun 𝔭 => Ideal.absNorm 𝔭),
      (S.filter fun 𝔭 => Ideal.absNorm 𝔭 = a).card ≤ n := by
    intro a ha
    obtain ⟨𝔮, h𝔮, rfl⟩ := Finset.mem_image.1 ha
    have h𝔮' := goodSet_norm H ((Set.Finite.mem_toFinset hfin).1 h𝔮)
    obtain ⟨hPm, -, hqP, -⟩ := hP _ h𝔮'.1
    haveI := hPm
    calc (S.filter fun 𝔭 => Ideal.absNorm 𝔭 = Ideal.absNorm 𝔮).card
        ≤ (primesAbove H (P (Ideal.absNorm 𝔮))).card := by
          apply Finset.card_le_card
          intro 𝔭 h𝔭
          rw [Finset.mem_filter, hS, Set.Finite.mem_toFinset] at h𝔭
          obtain ⟨hg, hEq⟩ := h𝔭
          have h𝔭' := goodSet_norm H hg
          rw [hEq] at h𝔭'
          rw [mem_primesAbove H _ h𝔮'.1 hqP]
          exact ⟨hg.1.1.isPrime, h𝔭'.2.2.2⟩
      _ ≤ n := card_primesAbove_le H _
  have hmul := Finset.card_le_mul_card_image S n hfib
  have h3 : 2 < (S.image fun 𝔭 => Ideal.absNorm 𝔭).card := by
    by_contra hle
    push_neg at hle
    have : n * (S.image fun 𝔭 => Ideal.absNorm 𝔭).card ≤ n * 2 := Nat.mul_le_mul_left _ hle
    omega
  obtain ⟨l₁, l₂, l₃, h1, h2, h3', h12, h13, h23⟩ := Finset.two_lt_card_iff.1 h3
  refine ⟨l₁, l₂, l₃, h12, h13, h23, ?_⟩
  intro l hl
  have hl' : l ∈ S.image fun 𝔭 => Ideal.absNorm 𝔭 := by
    rcases hl with rfl | rfl | rfl <;> assumption
  obtain ⟨𝔭, h𝔭, rfl⟩ := Finset.mem_image.1 hl'
  have h𝔭' := (Set.Finite.mem_toFinset hfin).1 h𝔭
  obtain ⟨a, b, c, d⟩ := goodSet_norm H h𝔭'
  exact ⟨a, b, c, 𝔭, h𝔭', rfl⟩



end Count

section Root

variable {F : Type*} [Field F] [NumberField F]

/-- **A degree-one prime above `ℓ ∤ disc h` gives a root of `h mod ℓ`** (Kummer–Dedekind). -/
theorem exists_root_mod_of_degOne (θ : 𝓞 F) (hgen : Algebra.adjoin ℚ {(θ : F)} = ⊤) (l : ℕ)
    [Fact l.Prime] (hl : ¬ (l : ℤ) ∣ (minpoly ℤ θ).discr) (𝔭 : Ideal (𝓞 F)) [h𝔭 : 𝔭.IsPrime]
    (hl𝔭 : (l : 𝓞 F) ∈ 𝔭) (hdeg : 𝔭.inertiaDeg ℤ = 1) :
    0 < ((minpoly ℤ θ).map (Int.castRingHom (ZMod l))).roots.toFinset.card := by
  have hpe := not_dvd_exponent_of_not_dvd_discr θ hgen hl
  rw [← card_degOne_primesOver hpe]
  haveI : Finite ((Ideal.span {(l : ℤ)}).primesOver (𝓞 F)) :=
    (IsDedekindDomain.primesOver_finite _ _).to_subtype
  have hu := under_eq_span_of_mem' 𝔭 (Fact.out : l.Prime) hl𝔭
  exact Nat.card_pos_iff.2 ⟨⟨⟨⟨𝔭, h𝔭, ⟨hu.symm⟩⟩, hdeg⟩⟩, inferInstance⟩



end Root

section Gen

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- **A generator of `F = L^{Fix β}` with minimal polynomial `h`.** -/
theorem exists_gen_fixedField {h : ℤ[X]} (hh : h.Monic) (hirr : Irreducible (fQ h)) {β : L}
    (hβ : aeval β h = 0) :
    ∃ θ : 𝓞 (fixedField (ℚ⟮β⟯.fixingSubgroup)),
      Algebra.adjoin ℚ {(θ : fixedField (ℚ⟮β⟯.fixingSubgroup))} = ⊤ ∧ minpoly ℤ θ = h := by
  have hFeq : fixedField (ℚ⟮β⟯.fixingSubgroup) = ℚ⟮β⟯ := IsGalois.fixedField_fixingSubgroup _
  have hβZ : IsIntegral ℤ β := ⟨h, hh, by rw [← aeval_def]; exact hβ⟩
  have hβQ : IsIntegral ℚ β := hβZ.tower_top
  set β' : fixedField (ℚ⟮β⟯.fixingSubgroup) :=
    ⟨β, by rw [hFeq]; exact IntermediateField.mem_adjoin_simple_self ℚ β⟩ with hβ'
  have hcoe : algebraMap (fixedField (ℚ⟮β⟯.fixingSubgroup)) L β' = β := rfl
  have hint : IsIntegral ℤ β' :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := fixedField (ℚ⟮β⟯.fixingSubgroup)) (B := L)).1
      (by rw [hcoe]; exact hβZ)
  have hmz : minpoly ℤ β = h := by
    have hβQ' : aeval β (fQ h) = 0 := by
      rw [fQ, ← algebraMap_int_eq, aeval_map_algebraMap]; exact hβ
    have hmQ : minpoly ℚ β = fQ h :=
      (minpoly.eq_of_irreducible_of_monic hirr hβQ' (hh.map _)).symm
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβZ] at hmQ
    exact Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _) hmQ
  have hintM : β' ∈ integralClosure ℤ (fixedField (ℚ⟮β⟯.fixingSubgroup)) :=
    (mem_integralClosure_iff ℤ _).2 hint
  refine ⟨⟨β', hintM⟩, ?_, ?_⟩
  · rw [eq_top_iff]
    intro y _
    have hy : (y : L) ∈ ℚ⟮β⟯ := (SetLike.ext_iff.1 hFeq (y : L)).1 y.2
    have hy' : (y : L) ∈ Algebra.adjoin ℚ {β} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hβQ.isAlgebraic]; exact hy
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy'
    obtain ⟨q, hq⟩ := hy'
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    refine ⟨q, ?_⟩
    apply Subtype.ext
    show (aeval β' q : fixedField (ℚ⟮β⟯.fixingSubgroup)).1 = y.1
    have := aeval_algebraMap_apply L β' q
    rw [hcoe] at this
    rw [← hq]
    exact this.symm
  · refine (NumberField.RingOfIntegers.minpoly_coe (⟨β', hintM⟩ : 𝓞 (fixedField (ℚ⟮β⟯.fixingSubgroup)))).symm.trans ?_
    show minpoly ℤ β' = h
    rw [← minpoly.algebraMap_eq (A := ℤ) (algebraMap (fixedField (ℚ⟮β⟯.fixingSubgroup)) L).injective β', hcoe]
    exact hmz



end Gen

section Final

theorem e3_arith {T u g bad dy : ℝ} (hT : 4 ≤ T) (hu : 1000 * T ^ 6 ≤ u) (hdy : T ^ 3 * u ≤ dy)
    (hbad : bad ≤ T * (u + 20 * T ^ 2)) (hsum : dy ≤ bad + g) : 2 * T < g := by
  have hT0 : 0 < T := by linarith
  have hu0 : 0 ≤ u := by nlinarith [pow_pos hT0 6]
  have h1 : 15 * (T * u) ≤ T ^ 3 * u - T * u := by
    nlinarith [mul_nonneg (mul_nonneg hT0.le hu0) (by nlinarith : 0 ≤ T ^ 2 - 16)]
  have h3 : 1000 * T ^ 7 ≤ T * u := by
    have := mul_le_mul_of_nonneg_left hu hT0.le
    calc 1000 * T ^ 7 = T * (1000 * T ^ 6) := by ring
      _ ≤ T * u := this
  have h4 : T ^ 3 ≤ T ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : T ^ 1 ≤ T ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  rw [pow_one] at h5
  nlinarith

open scoped Pointwise in
set_option maxHeartbeats 800000 in
/-- **Proposition 1.2, E.3.** Under `QRH δ` and `AnalyticLiterature`, there is `K` such that for
every monic irreducible `h ∈ ℤ[X]` of degree `k ≥ 2` and size `s`, there are three distinct primes
`ℓ_j ≤ K (k + s + 2)^{K/δ}`, none dividing `30 disc h`, such that `h mod ℓ_j` has a root. -/
theorem e3_primes {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hQRH : QRH δ)
    (hlit : AnalyticLiterature) :
    ∃ K : ℕ, ∀ h : ℤ[X], h.Monic → Irreducible h → 2 ≤ h.natDegree →
      ∃ l₁ l₂ l₃ : ℕ, l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ ∧
        ∀ l ∈ ({l₁, l₂, l₃} : Set ℕ), l.Prime ∧ ¬ l ∣ 30 * h.discr.natAbs ∧
          (l : ℝ) ≤ K * (((h.natDegree + polySize h + 2 : ℕ)) : ℝ) ^ ((K : ℝ) / δ) ∧
          ∃ _ : Fact l.Prime, 0 < rootCountMod h l := by
  classical
  obtain ⟨c, hc⟩ := (hlit.fsw δ hδ0 hδ).part_b
  obtain ⟨K, hK⟩ := choose_x_e3 c hδ0 hδ
  refine ⟨K, fun h hh hirr hk => ?_⟩
  set k := h.natDegree with hkdef
  set T : ℝ := ((k + polySize h + 2 : ℕ) : ℝ) with hTdef
  have hT4 : 4 ≤ T := by
    rw [hTdef]; exact_mod_cast (by omega : 4 ≤ k + polySize h + 2)
  obtain ⟨x, hx1, hthr, hcount, hsq, hxK⟩ := hK T (by linarith)
  have hirrQ : Irreducible (fQ h) := by
    have := (hh.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 hirr
    rwa [algebraMap_int_eq] at this
  have hsep : (fQ h).Separable := hirrQ.separable
  have hd : h.discr ≠ 0 := by
    have := discr_map_ne_zero_of_separable hh (Int.castRingHom ℚ) hsep (by omega)
    intro h0; apply this; rw [h0, map_zero]
  set L := (fQ h).SplittingField
  haveI : NumberField L := ⟨⟩
  haveI : IsGalois ℚ L := IsGalois.of_separable_splitting_field hsep
  -- a root
  have hdegQ : (fQ h).natDegree = k := hh.natDegree_map _
  obtain ⟨β, hβQ⟩ : ∃ β : L, aeval β (fQ h) = 0 := by
    haveI hfact : Fact (((fQ h).map (algebraMap ℚ L)).Splits) := ⟨SplittingField.splits _⟩
    have hcard : 0 < Multiset.card ((fQ h).aroots L) := by
      rw [Polynomial.aroots_def, splits_iff_card_roots.1 hfact.out, natDegree_map, hdegQ]
      omega
    obtain ⟨β, hβ⟩ := Multiset.card_pos_iff_exists_mem.1 hcard
    exact ⟨β, (mem_aroots.1 hβ).2⟩
  have hβ : aeval β h = 0 := by
    have : aeval β (h.map (algebraMap ℤ ℚ)) = 0 := by rw [algebraMap_int_eq]; exact hβQ
    rw [aeval_map_algebraMap] at this
    exact this
  set H : Subgroup (L ≃ₐ[ℚ] L) := ℚ⟮β⟯.fixingSubgroup with hHdef
  have hFeq : fixedField H = ℚ⟮β⟯ := IsGalois.fixedField_fixingSubgroup _
  obtain ⟨hlogΔ, hΔ3⟩ := absDisc_fixedField_adjoin hh hirrQ hd hβ
  have hΔ3' := hΔ3 hk
  have hn : Module.finrank ℚ (fixedField H) = k := by
    have : Module.finrank ℚ (fixedField H) = Module.finrank ℚ ℚ⟮β⟯ := by rw [hFeq]
    have hmin : minpoly ℚ β = fQ h :=
      (minpoly.eq_of_irreducible_of_monic hirrQ hβQ (hh.map _)).symm
    rw [this, IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral β), hmin, hdegQ]
  have hx0 : 0 ≤ x := by linarith
  have hB : Real.log (absDisc (fixedField H)) ≤ 6 * T ^ 2 := by
    refine hlogΔ.trans (log_discr_le_six_sq hh ?_)
    rw [hTdef]; push_cast; exact le_rfl
  have hthr' := (threshold_le_of_log_le hδ0 hΔ3' hB).trans hthr
  have hcheb := hc (fixedField H) (fixedField H) (hQRH _) hΔ3' (ConjClasses.mk 1) x hthr'
  rw [classDensity_self] at hcheb
  have hdy : T ^ 3 * √x ≤ ((dyadicSet H x).ncard : ℝ) := by
    have h1 : ((chebPrimes (fixedField H) (fixedField H) (ConjClasses.mk 1) (x / 2) x).ncard : ℝ) ≤
        ((dyadicSet H x).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard (fun 𝔭 h => chebPrimes_self_subset (fixedField H) (x / 2) x h)
        (dyadicSet_finite H x)
    have h2 : x / (4 * Real.log x) = 1 / 4 * 1 * (x / Real.log x) := by ring
    linarith
  set D := 30 * h.discr.natAbs with hDdef
  have hnat0 : h.discr.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hd
  have hD : D ≠ 0 := by rw [hDdef]; omega
  have hω : (D.primeFactors.card : ℝ) ≤ 20 * T ^ 2 := by
    have h1 := card_primeFactors_mul_log_two_le hD
    have hl30 : Real.log 30 < 4 := by
      have h32 : Real.log 30 < Real.log 32 := Real.log_lt_log (by norm_num) (by norm_num)
      rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow] at h32
      have h2 := Real.log_two_lt_d9
      push_cast at h32
      linarith
    have hlogD : Real.log (D : ℝ) ≤ 4 + 6 * T ^ 2 := by
      rw [hDdef, Nat.cast_mul, Real.log_mul (by norm_num) (by exact_mod_cast hnat0)]
      have := log_discr_le_six_sq hh (T := T) (by rw [hTdef]; push_cast; exact le_rfl)
      push_cast at this ⊢
      linarith
    have hl2 := Real.log_two_gt_d9
    have hc0 : (0 : ℝ) ≤ D.primeFactors.card := Nat.cast_nonneg _
    nlinarith [mul_nonneg hc0 (by linarith : (0 : ℝ) ≤ Real.log 2 - 1 / 2)]
  have hbad : ((dyadicSet H x \ goodSet H x D).ncard : ℝ) ≤ T * (√x + 20 * T ^ 2) := by
    have h1 := ncard_dyadic_sdiff_good_le H hD hx0
    rw [hn] at h1
    have h2 : (((dyadicSet H x \ goodSet H x D).ncard : ℕ) : ℝ) ≤
        (k : ℝ) * ((⌊√x⌋₊ : ℝ) + D.primeFactors.card) := by exact_mod_cast h1
    have hk' : (k : ℝ) ≤ T := by rw [hTdef]; exact_mod_cast (by omega : k ≤ k + polySize h + 2)
    have hfl : (⌊√x⌋₊ : ℝ) ≤ √x := Nat.floor_le (Real.sqrt_nonneg x)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    calc _ ≤ (k : ℝ) * ((⌊√x⌋₊ : ℝ) + D.primeFactors.card) := h2
      _ ≤ T * (√x + 20 * T ^ 2) := by
          apply mul_le_mul hk' (by linarith) (by positivity) (by linarith)
  have hgoodfin : (goodSet H x D).Finite := (dyadicSet_finite H x).subset fun 𝔭 h => h.1
  have hsum : ((dyadicSet H x).ncard : ℝ) ≤
      ((dyadicSet H x \ goodSet H x D).ncard : ℝ) + ((goodSet H x D).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard_sdiff_add_ncard (dyadicSet H x) (goodSet H x D) hgoodfin
  have hgood := e3_arith hT4 hsq hdy hbad hsum
  have hk' : (k : ℝ) ≤ T := by rw [hTdef]; exact_mod_cast (by omega : k ≤ k + polySize h + 2)
  have hG : 2 * Module.finrank ℚ (fixedField H) < (goodSet H x D).ncard := by
    rw [hn]
    have : (2 * (k : ℝ)) < ((goodSet H x D).ncard : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨l₁, l₂, l₃, h12, h13, h23, hl⟩ := exists_three_primes H hG
  refine ⟨l₁, l₂, l₃, h12, h13, h23, fun l hl' => ?_⟩
  obtain ⟨hlp, hlD, hlx, 𝔭, h𝔭, hN⟩ := hl l hl'
  refine ⟨hlp, hlD, hlx.trans hxK, ?_⟩
  haveI : Fact l.Prime := ⟨hlp⟩
  refine ⟨inferInstance, ?_⟩
  obtain ⟨θ, hgen, hmin⟩ := exists_gen_fixedField hh hirrQ hβ
  have hnorm := goodSet_norm H h𝔭
  have hl𝔭 : (l : 𝓞 (fixedField H)) ∈ 𝔭 := by
    have := hnorm.2.2.2
    rw [hN] at this
    exact this
  haveI : 𝔭.IsPrime := h𝔭.1.1.isPrime
  have hlθ : ¬ (l : ℤ) ∣ (minpoly ℤ θ).discr := by
    rw [hmin]
    intro hdv
    exact hlD (dvd_mul_of_dvd_right (Int.natCast_dvd.1 hdv) 30)
  have := exists_root_mod_of_degOne θ hgen l hlθ 𝔭 hl𝔭 h𝔭.2.1
  rw [hmin] at this
  exact this

end Final

end GaloisGroups.E2E.NumberTheory