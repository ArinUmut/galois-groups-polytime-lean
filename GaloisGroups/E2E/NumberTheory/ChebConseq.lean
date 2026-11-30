import GaloisGroups.E2E.NumberTheory.Unramified
import GaloisGroups.E2E.Interface.Cheb

/-!
# Lemma 2.11 and the consequences of Chebotarev used in the paper

Paper references: Lemma 2.11 (B.31) and the paragraph after it (B.32).

* `splittingField_aroots_card`, `splittingField_aroots_nodup`, `splittingField_faithful`: the
  splitting field `L` of `f` satisfies the hypotheses of `Unramified.lean`.
* `primeFactors_discr_subset`: for every number field `M` with `M → L`, the primes dividing
  `disc M` divide `disc f` (Lemma 2.11, first claim).
* `serre_bound_poly`: with Serre's bound (`SerreDiscBound`, [Ser81, Prop. 6], from WP-0),
  `log Δ_M ≤ (n_M - 1) Σ_{p ∣ disc f} log p + n_M log n_M · ω(disc f)` (Lemma 2.11 as stated).
-/

open Polynomial NumberField

namespace GaloisGroups.E2E.NumberTheory

section SplittingField

variable {f : ℤ[X]}

/-- All `deg f` roots of a monic `f ∈ ℤ[X]` lie in its splitting field over `ℚ`. -/
theorem splittingField_aroots_card (hf : f.Monic) :
    Multiset.card (f.aroots (f.map (Int.castRingHom ℚ)).SplittingField) = f.natDegree := by
  have h1 : Multiset.card ((f.map (Int.castRingHom ℚ)).aroots
      (f.map (Int.castRingHom ℚ)).SplittingField) = f.natDegree := by
    rw [splits_iff_card_roots.1 (SplittingField.splits _), natDegree_map, hf.natDegree_map]
  exact aroots_map_int f (f.map (Int.castRingHom ℚ)).SplittingField ▸ h1

theorem splittingField_aroots_nodup (hsep : (f.map (Int.castRingHom ℚ)).Separable) :
    (f.aroots (f.map (Int.castRingHom ℚ)).SplittingField).Nodup := by
  exact aroots_map_int f (f.map (Int.castRingHom ℚ)).SplittingField ▸ nodup_roots hsep.map

/-- `Gal(L/ℚ)` acts faithfully on the roots of `f` in its splitting field `L`. -/
theorem splittingField_faithful (σ : (f.map (Int.castRingHom ℚ)).SplittingField ≃ₐ[ℚ]
      (f.map (Int.castRingHom ℚ)).SplittingField)
    (h : ∀ x ∈ f.rootSet (f.map (Int.castRingHom ℚ)).SplittingField, σ x = x) : σ = 1 :=
  Polynomial.Gal.ext (p := f.map (Int.castRingHom ℚ)) (σ := σ) (τ := 1) fun x hx =>
    h x (by rw [rootSet_map_int] at hx; exact hx)

end SplittingField

/-- **Lemma 2.11, first claim.** Let `f ∈ ℤ[X]` be monic with `disc f ≠ 0`, and let `M` be a
number field with a map to the splitting field of `f`. Every prime dividing `disc M` divides
`disc f`. -/
theorem primeFactors_discr_subset {f : ℤ[X]} (hf : f.Monic) (hd : f.discr ≠ 0)
    (M : Type*) [Field M] [NumberField M] [Algebra M (f.map (Int.castRingHom ℚ)).SplittingField] :
    (NumberField.discr M).natAbs.primeFactors ⊆ f.discr.natAbs.primeFactors := by
  set L := (f.map (Int.castRingHom ℚ)).SplittingField
  haveI : NumberField L := ⟨⟩
  have hsep : (f.map (Int.castRingHom ℚ)).Separable :=
    separable_map_of_discr hf _ (by rw [eq_intCast, Int.cast_ne_zero]; exact hd)
  haveI : IsGalois ℚ L := IsGalois.of_separable_splitting_field hsep
  intro q hq
  rw [Nat.mem_primeFactors] at hq ⊢
  refine ⟨hq.1, ?_, Int.natAbs_ne_zero.2 hd⟩
  by_contra hndvd
  have hndvd' : ¬ (q : ℤ) ∣ f.discr := by rwa [Int.ofNat_dvd_left]
  apply not_dvd_discr_of_not_dvd_discr_poly (L := L) M hf (splittingField_aroots_card hf)
    (splittingField_aroots_nodup hsep) (splittingField_faithful (f := f)) hq.1 hndvd'
  rw [Int.ofNat_dvd_left]
  exact hq.2.1

/-- **Lemma 2.11.** Let `f ∈ ℤ[X]` be monic with `disc f ≠ 0` and `M/ℚ` Galois inside the
splitting field of `f`. With Serre's bound [Ser81, Proposition 6] (`SerreDiscBound`),
`log Δ_M ≤ (n_M - 1) Σ_{p ∣ disc f} log p + n_M log n_M · ω(disc f)`. -/
theorem serre_bound_poly (hSerre : SerreDiscBound) {f : ℤ[X]} (hf : f.Monic) (hd : f.discr ≠ 0)
    (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    [Algebra M (f.map (Int.castRingHom ℚ)).SplittingField] :
    Real.log (absDisc M) ≤
      ((Module.finrank ℚ M : ℝ) - 1) * ∑ p ∈ f.discr.natAbs.primeFactors, Real.log p +
        (Module.finrank ℚ M : ℝ) * Real.log (Module.finrank ℚ M) *
          (f.discr.natAbs.primeFactors.card : ℝ) := by
  have hsub := primeFactors_discr_subset hf hd M
  have hS := hSerre M
  have hn1 : (1 : ℝ) ≤ Module.finrank ℚ M := by exact_mod_cast Module.finrank_pos
  refine hS.trans (add_le_add ?_ ?_)
  · apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p hp _
    exact Real.log_natCast_nonneg p
  · apply mul_le_mul_of_nonneg_left _
      (mul_nonneg (by linarith) (Real.log_nonneg hn1))
    exact_mod_cast Finset.card_le_card hsub

/-- `Σ_{p ∣ n} log p ≤ log n`. -/
theorem sum_log_primeFactors_le {n : ℕ} (hn : n ≠ 0) :
    ∑ p ∈ n.primeFactors, Real.log p ≤ Real.log n := by
  rw [← Real.log_prod (fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  apply Real.log_le_log
  · exact Finset.prod_pos fun p hp => by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  · rw [← Nat.cast_prod]
    exact Nat.cast_le.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n))

/-- `ω(n) log 2 ≤ log n`. -/
theorem card_primeFactors_mul_log_two_le {n : ℕ} (hn : n ≠ 0) :
    (n.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log n := by
  have h2 : 2 ^ n.primeFactors.card ≤ n := by
    calc 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p :=
          Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)
  rw [← Real.log_pow]
  apply Real.log_le_log (by positivity)
  exact_mod_cast h2

/-- **Lemma 2.11, polynomial form.** `log Δ_M ≤ ((n_M - 1) + n_M log n_M / log 2) · log |disc f|`;
with `log |disc f| = poly(n, s)` this is `poly(n_M, n, s)`. -/
theorem serre_bound_log_discr (hSerre : SerreDiscBound) {f : ℤ[X]} (hf : f.Monic)
    (hd : f.discr ≠ 0) (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    [Algebra M (f.map (Int.castRingHom ℚ)).SplittingField] :
    Real.log (absDisc M) ≤
      (((Module.finrank ℚ M : ℝ) - 1) +
        (Module.finrank ℚ M : ℝ) * Real.log (Module.finrank ℚ M) / Real.log 2) *
          Real.log (f.discr.natAbs) := by
  have hnz : f.discr.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hd
  have hn1 : (1 : ℝ) ≤ Module.finrank ℚ M := by exact_mod_cast Module.finrank_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA := sum_log_primeFactors_le hnz
  have hB := card_primeFactors_mul_log_two_le hnz
  have hB' : (f.discr.natAbs.primeFactors.card : ℝ) ≤ Real.log f.discr.natAbs / Real.log 2 := by
    rw [le_div_iff₀ hl2]; exact hB
  have hc : 0 ≤ (Module.finrank ℚ M : ℝ) * Real.log (Module.finrank ℚ M) :=
    mul_nonneg (by linarith) (Real.log_nonneg hn1)
  calc Real.log (absDisc M) ≤ _ := serre_bound_poly hSerre hf hd M
    _ ≤ ((Module.finrank ℚ M : ℝ) - 1) * Real.log f.discr.natAbs +
        (Module.finrank ℚ M : ℝ) * Real.log (Module.finrank ℚ M) *
          (Real.log f.discr.natAbs / Real.log 2) := by
      gcongr
    _ = _ := by ring

section Chebotarev

theorem classDensity_pos (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (C : ConjClasses (L ≃ₐ[K] L)) :
    0 < classDensity K L C := by
  unfold classDensity
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective C
  have h1 : (ConjClasses.mk g).carrier.Nonempty := ⟨g, ConjClasses.mem_carrier_mk⟩
  have h2 : 0 < (ConjClasses.mk g).carrier.ncard := (Set.ncard_pos (Set.toFinite _)).2 h1
  have h3 : 0 < Nat.card (L ≃ₐ[K] L) := Nat.card_pos
  positivity

/-- **Theorem 2.10 (b), existence form.** Under [FSW26] (WP-0 `FSWChebotarev δ`), above the
threshold `c (log Δ_L)^{1/δ} (log log Δ_L)^{2/δ}` every conjugacy class `C` of `Gal(L/K)` is the
Frobenius class of a prime `𝔭` of `K`, unramified in `L`, with `x/2 < N𝔭 ≤ x`. -/
theorem exists_chebPrime {δ : ℝ} (hFSW : FSWChebotarev δ) :
    ∃ c : ℝ, ∀ (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
      [IsGalois K L], ZetaZeroFree L δ → 3 ≤ absDisc L →
      ∀ (C : ConjClasses (L ≃ₐ[K] L)) (x : ℝ), 1 < x →
        c * Real.log (absDisc L) ^ (1 / δ) * Real.log (Real.log (absDisc L)) ^ (2 / δ) ≤ x →
          (chebPrimes K L C (x / 2) x).Nonempty := by
  obtain ⟨c, hc⟩ := hFSW.part_b
  refine ⟨c, fun K L _ _ _ _ _ _ hz hΔ C x hx hthr => ?_⟩
  have hb := hc K L hz hΔ C x hthr
  have hpos : 0 < (1 / 4) * classDensity K L C * (x / Real.log x) := by
    have := classDensity_pos K L C
    have hl : 0 < Real.log x := Real.log_pos hx
    positivity
  have hne : (chebPrimes K L C (x / 2) x).ncard ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero] at hb
    linarith
  exact Set.nonempty_of_ncard_ne_zero hne

/-- The threshold of Theorem 2.10 (b) is monotone: any `B ≥ log Δ_L` gives a valid threshold
`max c 0 · B^{1/δ} (log B)^{2/δ}`. -/
theorem threshold_le_of_log_le {δ c B Δ : ℝ} (hδ : 0 < δ) (hΔ : 3 ≤ Δ) (hB : Real.log Δ ≤ B) :
    c * Real.log Δ ^ (1 / δ) * Real.log (Real.log Δ) ^ (2 / δ) ≤
      max c 0 * B ^ (1 / δ) * Real.log B ^ (2 / δ) := by
  have hl3 : 1 ≤ Real.log Δ := by
    have : Real.exp 1 ≤ Δ := le_trans (Real.exp_one_lt_d9.le.trans (by norm_num)) hΔ
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
  have hll : 0 ≤ Real.log (Real.log Δ) := Real.log_nonneg hl3
  have hA : Real.log Δ ^ (1 / δ) ≤ B ^ (1 / δ) :=
    Real.rpow_le_rpow (by linarith) hB (by positivity)
  have hBpos : 0 < Real.log Δ := by linarith
  have hLL : Real.log (Real.log Δ) ≤ Real.log B := Real.log_le_log hBpos hB
  have hC : Real.log (Real.log Δ) ^ (2 / δ) ≤ Real.log B ^ (2 / δ) :=
    Real.rpow_le_rpow hll hLL (by positivity)
  have h0 : 0 ≤ Real.log Δ ^ (1 / δ) * Real.log (Real.log Δ) ^ (2 / δ) := by positivity
  calc c * Real.log Δ ^ (1 / δ) * Real.log (Real.log Δ) ^ (2 / δ)
      ≤ max c 0 * Real.log Δ ^ (1 / δ) * Real.log (Real.log Δ) ^ (2 / δ) := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left c 0) h0
    _ ≤ max c 0 * B ^ (1 / δ) * Real.log B ^ (2 / δ) := by
        rw [mul_assoc, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (le_max_right c 0)
        exact mul_le_mul hA hC (Real.rpow_nonneg hll _) (Real.rpow_nonneg (by linarith) _)

/-- **Consequence of Theorem 2.10 and Lemma 2.11 (B.32).** Assume QRH with constant `δ`, [FSW26]
and Serre's bound. There is a constant `c` such that, for every monic `f ∈ ℤ[X]` with
`disc f ≠ 0` and every Galois `M/ℚ` inside the splitting field of `f` with `Δ_M ≥ 3`, every
conjugacy class of `Gal(M/ℚ)` is the Frobenius class of a prime `𝔭` with `x/2 < N𝔭 ≤ x`,
unramified in `M`, as soon as `x > 1` and `x ≥ max c 0 · B^{1/δ} (log B)^{2/δ}`, where
`B = ((n_M - 1) + n_M log n_M / log 2) log |disc f|`. -/
theorem frobenius_exists_below {δ : ℝ} (hδ : 0 < δ) (hQRH : QRH δ) (hFSW : FSWChebotarev δ)
    (hSerre : SerreDiscBound) :
    ∃ c : ℝ, ∀ (f : ℤ[X]), f.Monic → f.discr ≠ 0 →
      ∀ (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
        [Algebra M (f.map (Int.castRingHom ℚ)).SplittingField], 3 ≤ absDisc M →
        ∀ (C : ConjClasses (M ≃ₐ[ℚ] M)) (x : ℝ), 1 < x →
          max c 0 *
              ((((Module.finrank ℚ M : ℝ) - 1) +
                (Module.finrank ℚ M : ℝ) * Real.log (Module.finrank ℚ M) / Real.log 2) *
                  Real.log (f.discr.natAbs)) ^ (1 / δ) *
            Real.log ((((Module.finrank ℚ M : ℝ) - 1) +
                (Module.finrank ℚ M : ℝ) * Real.log (Module.finrank ℚ M) / Real.log 2) *
                  Real.log (f.discr.natAbs)) ^ (2 / δ) ≤ x →
          (chebPrimes ℚ M C (x / 2) x).Nonempty := by
  obtain ⟨c, hc⟩ := exists_chebPrime hFSW
  refine ⟨c, fun f hf hd M _ _ _ _ hΔ C x hx hthr => ?_⟩
  refine hc ℚ M (hQRH M) hΔ C x hx (le_trans ?_ hthr)
  exact threshold_le_of_log_le hδ hΔ (serre_bound_log_discr hSerre hf hd M)

end Chebotarev

end GaloisGroups.E2E.NumberTheory