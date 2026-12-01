import GaloisGroups.E2E.OuterSubs.ChebGoodBad

/-!
# A small prime avoiding a prescribed integer

`E3Primes.e3_primes` produces three primes with a degree-one prime above them in `ℚ(β)`, none
dividing `30 disc h`. The counting part (`dyadicSet`, `goodSet`, `ncard_dyadic_sdiff_good_le`,
`e3_arith`) already allows an arbitrary nonzero integer `D` in place of `30 disc h`. This file
runs the same argument with `D` prescribed: for monic irreducible `f` of degree `≥ 2` there is a
prime `p ∤ D` with `p ≤ K T^{K/δ}` for `T ≥ deg f + polySize f + 2` and `log D ≤ T²`.

This is the input of the trivial case `S = ι₀ Gal(f) ι₀⁻¹` of the Chebotarev scan, where no
conjugacy condition modulo a normal subgroup is needed.
-/

open Polynomial NumberField IntermediateField

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheory

set_option linter.style.haveILetI false in
set_option maxHeartbeats 800000 in
/-- **A prime avoiding a prescribed integer.** Under `QRH δ` and `AnalyticLiterature`, there is `K`
such that for every monic irreducible `f ∈ ℤ[X]` of degree `≥ 2`, every `D ≠ 0` divisible by
`disc f`, and every `T ≥ deg f + polySize f + 2` with `log D ≤ T²`, there is a prime `p ∤ D` with
`p ≤ K T^{K/δ}`. -/
theorem exists_prime_avoid {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hQRH : QRH δ)
    (hlit : AnalyticLiterature) :
    ∃ K : ℕ, ∀ (f : ℤ[X]), f.Monic → Irreducible f → 2 ≤ f.natDegree →
      ∀ (D T : ℕ), D ≠ 0 → f.discr.natAbs ∣ D →
        f.natDegree + polySize f + 2 ≤ T → Real.log (D : ℝ) ≤ (T : ℝ) ^ 2 →
        ∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ (D : ℤ) ∧ (p : ℝ) ≤ K * (T : ℝ) ^ ((K : ℝ) / δ) := by
  classical
  obtain ⟨c, hc⟩ := (hlit.fsw δ hδ0 hδ).part_b
  obtain ⟨K, hK⟩ := choose_x_e3 c hδ0 hδ
  refine ⟨K, fun f hf hirr hk D T hD hdvd hT hlogD => ?_⟩
  set k := f.natDegree with hkdef
  have hT4 : 4 ≤ (T : ℝ) := by
    have : 4 ≤ T := by omega
    exact_mod_cast this
  obtain ⟨x, hx1, hthr, hcount, hsq, hxK⟩ := hK (T : ℝ) (by linarith)
  have hirrQ : Irreducible (fQ f) := by
    have := (hf.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 hirr
    rwa [algebraMap_int_eq] at this
  have hsep : (fQ f).Separable := hirrQ.separable
  have hd : f.discr ≠ 0 := by
    have := discr_map_ne_zero_of_separable hf (Int.castRingHom ℚ) hsep (by omega)
    intro h0; apply this; rw [h0, map_zero]
  set L := (fQ f).SplittingField
  haveI : NumberField L := ⟨⟩
  haveI : IsGalois ℚ L := IsGalois.of_separable_splitting_field hsep
  -- a root
  have hdegQ : (fQ f).natDegree = k := hf.natDegree_map _
  obtain ⟨β, hβQ⟩ : ∃ β : L, aeval β (fQ f) = 0 := by
    haveI hfact : Fact (((fQ f).map (algebraMap ℚ L)).Splits) := ⟨SplittingField.splits _⟩
    have hcard : 0 < Multiset.card ((fQ f).aroots L) := by
      rw [Polynomial.aroots_def, splits_iff_card_roots.1 hfact.out, natDegree_map, hdegQ]
      omega
    obtain ⟨β, hβ⟩ := Multiset.card_pos_iff_exists_mem.1 hcard
    exact ⟨β, (mem_aroots.1 hβ).2⟩
  have hβ : aeval β f = 0 := by
    have : aeval β (f.map (algebraMap ℤ ℚ)) = 0 := by rw [algebraMap_int_eq]; exact hβQ
    rw [aeval_map_algebraMap] at this
    exact this
  set H : Subgroup (L ≃ₐ[ℚ] L) := ℚ⟮β⟯.fixingSubgroup with hHdef
  have hFeq : fixedField H = ℚ⟮β⟯ := IsGalois.fixedField_fixingSubgroup _
  obtain ⟨hlogΔ, hΔ3⟩ := absDisc_fixedField_adjoin hf hirrQ hd hβ
  have hΔ3' := hΔ3 hk
  have hn : Module.finrank ℚ (fixedField H) = k := by
    have h1 : Module.finrank ℚ (fixedField H) = Module.finrank ℚ ℚ⟮β⟯ := by rw [hFeq]
    have hmin : minpoly ℚ β = fQ f :=
      (minpoly.eq_of_irreducible_of_monic hirrQ hβQ (hf.map _)).symm
    rw [h1, IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral β), hmin, hdegQ]
  have hx0 : 0 ≤ x := by linarith
  have hB : Real.log (absDisc (fixedField H)) ≤ 6 * (T : ℝ) ^ 2 := by
    refine hlogΔ.trans ?_
    exact log_discr_le_six_sq hf (T := (T : ℝ)) (by exact_mod_cast hT)
  have hthr' := (threshold_le_of_log_le hδ0 hΔ3' hB).trans hthr
  have hcheb := hc (fixedField H) (fixedField H) (hQRH _) hΔ3' (ConjClasses.mk 1) x hthr'
  rw [classDensity_self] at hcheb
  have hdy : (T : ℝ) ^ 3 * √x ≤ ((dyadicSet H x).ncard : ℝ) := by
    have h1 : ((chebPrimes (fixedField H) (fixedField H) (ConjClasses.mk 1) (x / 2) x).ncard : ℝ) ≤
        ((dyadicSet H x).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard (fun 𝔭 h => chebPrimes_self_subset (fixedField H) (x / 2) x h)
        (dyadicSet_finite H x)
    have h2 : x / (4 * Real.log x) = 1 / 4 * 1 * (x / Real.log x) := by ring
    linarith
  -- the count of primes dividing `D`
  have hω : (D.primeFactors.card : ℝ) ≤ 20 * (T : ℝ) ^ 2 := by
    have h1 := card_primeFactors_mul_log_two_le hD
    have hl2 := Real.log_two_gt_d9
    have hc0 : (0 : ℝ) ≤ D.primeFactors.card := Nat.cast_nonneg _
    have h2 : (D.primeFactors.card : ℝ) * (1 / 2) ≤ (T : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hbad : ((dyadicSet H x \ goodSet H x D).ncard : ℝ) ≤
      (T : ℝ) * (√x + 20 * (T : ℝ) ^ 2) := by
    have h1 := ncard_dyadic_sdiff_good_le H hD hx0
    rw [hn] at h1
    have h2 : (((dyadicSet H x \ goodSet H x D).ncard : ℕ) : ℝ) ≤
        (k : ℝ) * ((⌊√x⌋₊ : ℝ) + D.primeFactors.card) := by exact_mod_cast h1
    have hk' : (k : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : k ≤ T)
    have hfl : (⌊√x⌋₊ : ℝ) ≤ √x := Nat.floor_le (Real.sqrt_nonneg x)
    calc _ ≤ (k : ℝ) * ((⌊√x⌋₊ : ℝ) + D.primeFactors.card) := h2
      _ ≤ (T : ℝ) * (√x + 20 * (T : ℝ) ^ 2) := by
          apply mul_le_mul hk' (by linarith) (by positivity) (by linarith)
  have hgoodfin : (goodSet H x D).Finite := (dyadicSet_finite H x).subset fun 𝔭 h => h.1
  have hsum : ((dyadicSet H x).ncard : ℝ) ≤
      ((dyadicSet H x \ goodSet H x D).ncard : ℝ) + ((goodSet H x D).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard_sdiff_add_ncard (dyadicSet H x) (goodSet H x D) hgoodfin
  have hgood := e3_arith hT4 hsq hdy hbad hsum
  have hposR : (0 : ℝ) < ((goodSet H x D).ncard : ℝ) := by
    have hT0 : (0 : ℝ) ≤ 2 * (T : ℝ) := by positivity
    linarith
  have hpos : (goodSet H x D).ncard ≠ 0 := by
    intro h0
    rw [h0] at hposR
    norm_num at hposR
  obtain ⟨𝔭, h𝔭⟩ := Set.nonempty_of_ncard_ne_zero hpos
  obtain ⟨hp, hpD, hpx, -⟩ := goodSet_norm H h𝔭
  refine ⟨Ideal.absNorm 𝔭, hp, ?_, hpx.trans hxK⟩
  intro h
  exact hpD (Int.natCast_dvd_natCast.1 h)

end GaloisGroups.E2E.OuterSubs
