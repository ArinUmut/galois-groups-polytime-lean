import GaloisGroups.E2E.OuterSubs.ChebGoodCase1

/-!
# The Chebotarev scan avoiding a prescribed finite set of primes

`P49Cheb.cheb49` (Proposition 4.9, D.24) produces, for group data `S0 ≤ ι₀ Gal(f) ι₀⁻¹ ≤ A` and
`x ∈ Gal(f)`, a prime `p ∤ disc f` and a Frobenius label at `p` congruent to a conjugate of `x`
modulo `S0` in the coordinates `ι₀`. The coord clause of `ModelOK` needs this at primes that also
avoid the finitely many primes dividing the resolvent discriminants.

`Cheb49Good K S` is the variant: the prime satisfies `p ∉ S` and
`p ≤ K (2 deg f + polySize f + ∑_{s ∈ S} log₂(s+1) + 2)^K`.

The bad integer `D = badInt f S` is divisible by `disc f` and by every `s ∈ S` with `s ≥ 2`, so
`p ∤ D` implies `p ∉ S` and `p ∤ disc f`. `chebScanQuotAvoid` gives the prime for the nontrivial
case `S0 ≠ ι₀ Gal(f) ι₀⁻¹`, `exists_prime_avoid` for the trivial case, where no conjugacy condition
modulo a normal subgroup is needed.
-/

open Polynomial NumberField IntermediateField Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheory GaloisGroups.E2E.NumberTheoryProg

/-- **The Chebotarev scan on labels avoiding a finite set of primes.** For every prime `p ∉ S` the
scan gives a Frobenius label `π` at `p` such that `x` is congruent modulo `S0` (in the coordinates
`ι₀`) to a `Gal(f)`-conjugate of `π`, with `p` bounded polynomially in the input and the bit sizes
of the elements of `S`. -/
def Cheb49Good (K : ℕ) (S : Finset ℕ) : Prop :=
  ∀ (f : ℤ[X]) (ℓ : Labelling f), f.Monic → Irreducible f → (fQ f).Separable → 2 ≤ f.natDegree →
    ∀ (S0 A : Subgroup (Perm (Fin f.natDegree))) (ι₀ : Perm (Fin f.natDegree)),
      S0 ≤ conjSub ι₀ (GalLab f ℓ) → conjSub ι₀ (GalLab f ℓ) ≤ A →
      (∀ g ∈ A, ∀ s ∈ S0, g * s * g⁻¹ ∈ S0) → S0.relIndex A ≤ f.natDegree →
      ∀ x ∈ GalLab f ℓ, ∃ p : ℕ, p.Prime ∧ p ∉ S ∧ ¬ (p : ℤ) ∣ f.discr ∧
        p ≤ K * (chebSize f S) ^ K ∧
        ∃ π ∈ GalLab f ℓ, IsFrobLab ℓ p π ∧
          ∃ h ∈ GalLab f ℓ, ι₀ * (x * (h * π * h⁻¹)⁻¹) * ι₀⁻¹ ∈ S0

/-- A scan bound at the parameter `T²` is a bound at `T` with twice the constant. -/
theorem nat_bound_of_scan {δ : ℝ} {K₁ K T p : ℕ} (hδ : 0 < δ) (hT : 1 ≤ T) (hK : 2 * K₁ ≤ K)
    (h : (p : ℝ) ≤ K₁ * ((T ^ 2 : ℕ) : ℝ) ^ ((K₁ : ℝ) / δ)) :
    (p : ℝ) ≤ K * (T : ℝ) ^ ((K : ℝ) / δ) := by
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hT0 : (0 : ℝ) ≤ (T : ℝ) := by positivity
  have hKcast : (K₁ : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (by omega : K₁ ≤ K)
  have hpow : ((T ^ 2 : ℕ) : ℝ) ^ ((K₁ : ℝ) / δ) = (T : ℝ) ^ (((2 * K₁ : ℕ) : ℝ) / δ) := by
    have hT2 : ((T ^ 2 : ℕ) : ℝ) = (T : ℝ) ^ (2 : ℕ) := by push_cast; ring
    rw [hT2, ← Real.rpow_natCast (T : ℝ) 2, ← Real.rpow_mul hT0]
    congr 1
    push_cast
    ring
  have hexp : (((2 * K₁ : ℕ) : ℝ) / δ) ≤ ((K : ℝ) / δ) := by
    apply div_le_div_of_nonneg_right _ hδ.le
    have h2 : 2 * K₁ ≤ K := hK
    exact_mod_cast h2
  calc (p : ℝ) ≤ K₁ * ((T ^ 2 : ℕ) : ℝ) ^ ((K₁ : ℝ) / δ) := h
    _ = (K₁ : ℝ) * (T : ℝ) ^ (((2 * K₁ : ℕ) : ℝ) / δ) := by rw [hpow]
    _ ≤ (K : ℝ) * (T : ℝ) ^ ((K : ℝ) / δ) := by
        exact mul_le_mul hKcast (Real.rpow_le_rpow_of_exponent_le hT1 hexp)
          (Real.rpow_nonneg hT0 _) (by positivity)

set_option linter.style.haveILetI false in
set_option maxHeartbeats 1600000 in
/-- **Proposition 4.9 with a prescribed finite set of primes to avoid.** Under `QRH δ` and the
analytic literature there is `K` such that for every finite `S ⊆ ℕ` the variant `Cheb49Good K S`
holds. -/
theorem cheb49Good_exists {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hQRH : QRH δ)
    (hlit : AnalyticLiterature) : ∃ K : ℕ, ∀ S : Finset ℕ, Cheb49Good K S := by
  classical
  obtain ⟨K1, hK1⟩ := chebScanQuotAvoid hδ hδ2 hQRH hlit
  obtain ⟨K2, hK2⟩ := exists_prime_avoid hδ hδ2 hQRH hlit
  set K₀ : ℕ := 2 * (K1 + K2) with hK₀def
  set K : ℕ := K₀ + ⌈((K₀ : ℝ) / δ)⌉₊ with hKdef
  refine ⟨K, fun S => ?_⟩
  intro f ℓ hf hirr hsep hk S0 A ι₀ hSG hGA hnorm hidx x hx
  have hd : f.discr ≠ 0 := by
    have := discr_map_ne_zero_of_separable hf (Int.castRingHom ℚ) hsep (by omega)
    intro h0; apply this; rw [h0, map_zero]
  set D := badInt f S with hDdef
  set T := chebSize f S with hTdef
  have hDne : D ≠ 0 := badInt_ne_zero hd S
  have hdvd : f.discr.natAbs ∣ D := discr_natAbs_dvd_badInt f S
  have hT1 : 1 ≤ T := by
    have := chebSize_pos f S
    omega
  have hT1' : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
  have hnsp : f.natDegree + polySize f + 2 ≤ T ^ 2 := by
    have h1 : f.natDegree + polySize f + 2 ≤ T := by rw [hTdef, chebSize]; omega
    nlinarith
  have hlogTs : Real.log (D : ℝ) ≤ ((T ^ 2 : ℕ) : ℝ) ^ 2 := by
    have h1 : Real.log (D : ℝ) ≤ 7 * (T : ℝ) ^ 2 := by
      rw [hDdef, hTdef]
      exact log_badInt_le hf S
    have hT2eq : ((T ^ 2 : ℕ) : ℝ) = (T : ℝ) ^ 2 := by push_cast; ring
    have hTge : (3 : ℝ) ≤ (T : ℝ) := by
      have h3 : 3 ≤ T := by rw [hTdef, chebSize]; omega
      exact_mod_cast h3
    have h7 : (7 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
    have h4 : (7 : ℝ) * (T : ℝ) ^ 2 ≤ ((T : ℝ) ^ 2) ^ 2 := by nlinarith
    rw [hT2eq]
    linarith
  have hbound : ∀ {p Kᵢ : ℕ}, Kᵢ ≤ K1 + K2 →
      (p : ℝ) ≤ Kᵢ * ((T ^ 2 : ℕ) : ℝ) ^ ((Kᵢ : ℝ) / δ) → p ≤ K * T ^ K := by
    intro p Kᵢ hKᵢ hp
    have hp' : (p : ℝ) ≤ (K₀ : ℝ) * (T : ℝ) ^ ((K₀ : ℝ) / δ) := by
      have hle : 2 * Kᵢ ≤ K₀ := by omega
      exact nat_bound_of_scan hδ hT1 hle hp
    refine nat_bound_of_real hT1 hp' (by omega) ?_
    have hc1 : (K₀ : ℝ) / δ ≤ (⌈((K₀ : ℝ) / δ)⌉₊ : ℝ) := Nat.le_ceil _
    have hc2 : (⌈((K₀ : ℝ) / δ)⌉₊ : ℝ) ≤ (K : ℕ) := by
      rw [hKdef]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) K₀]
    linarith
  by_cases hSG' : conjSub ι₀ (GalLab f ℓ) ≤ S0
  · -- trivial case: `S0 = ι₀ Gal(f) ι₀⁻¹`, no conjugacy condition modulo `S0`
    obtain ⟨p, hp, hpD, hpx⟩ := hK2 f hf hirr hk D (T ^ 2) hDne hdvd hnsp hlogTs
    have hpd : ¬ (p : ℤ) ∣ f.discr := fun h =>
      hpD (Int.natCast_dvd_natCast.2 (Nat.dvd_trans (Int.ofNat_dvd_left.1 h) hdvd))
    have hpS : p ∉ S := not_mem_of_not_dvd_badInt hp hpD
    haveI : Fact p.Prime := ⟨hp⟩
    obtain ⟨π, hπ, hfrob⟩ := exists_frobLab hf ℓ hpd
    refine ⟨p, hp, hpS, hpd, ?_, π, hπ, hfrob, 1, (GalLab f ℓ).one_mem, ?_⟩
    · exact hbound (by omega) hpx
    · have hmem : x * π⁻¹ ∈ GalLab f ℓ :=
        (GalLab f ℓ).mul_mem hx ((GalLab f ℓ).inv_mem hπ)
      have e : ι₀ * (x * (1 * π * 1⁻¹)⁻¹) * ι₀⁻¹ = ι₀ * (x * π⁻¹) * ι₀⁻¹ := by group
      rw [e]
      apply hSG'
      rw [mem_conjSub]
      have e2 : ι₀⁻¹ * (ι₀ * (x * π⁻¹) * ι₀⁻¹) * ι₀ = x * π⁻¹ := by group
      rw [e2]
      exact hmem
  · -- the normal subgroup `N = χ⁻¹(S0)` of `Gal(f)`
    set L := (fQ f).SplittingField
    haveI : NumberField L := ⟨⟩
    haveI : IsGalois ℚ L := IsGalois.of_separable_splitting_field hsep
    obtain ⟨χ, hχ, hrange⟩ : ∃ χ : (L ≃ₐ[ℚ] L) →* Perm (Fin f.natDegree),
        (∀ σ, χ σ = ι₀ * (galLabEquiv ℓ σ : Perm (Fin f.natDegree)) * ι₀⁻¹) ∧
        χ.range = conjSub ι₀ (GalLab f ℓ) := ⟨chiHom ℓ ι₀, chiHom_apply ℓ ι₀, range_chiHom ℓ ι₀⟩
    have hχA : ∀ σ, χ σ ∈ A := fun σ => hGA (by rw [← hrange]; exact ⟨σ, rfl⟩)
    set N : Subgroup (L ≃ₐ[ℚ] L) := S0.comap χ with hNdef
    haveI hNn : N.Normal := ⟨fun s hs g => by
      show χ (g * s * g⁻¹) ∈ S0
      rw [map_mul, map_mul, map_inv]
      exact hnorm _ (hχA g) _ hs⟩
    have hNtop : N ≠ ⊤ := by
      intro h
      apply hSG'
      rw [← hrange]
      rintro _ ⟨σ, rfl⟩
      have : σ ∈ N := h ▸ Subgroup.mem_top σ
      exact this
    have hidxN : N.index ≤ f.natDegree := by
      rw [hNdef, Subgroup.index_comap, hrange]
      refine (Subgroup.relIndex_le_of_le_right hGA ?_).trans hidx
      exact Subgroup.index_ne_zero_of_finite
    have hidx1 : 1 < N.index := by
      have h0 : N.index ≠ 0 := Subgroup.index_ne_zero_of_finite
      have h1 : N.index ≠ 1 := fun h => hNtop (Subgroup.index_eq_one.1 h)
      omega
    have hfin : Module.finrank ℚ (fixedField N) = N.index := by
      have e1 := IsGalois.card_aut_eq_finrank ℚ L
      have e2 := IntermediateField.finrank_fixedField_eq_card N
      have e3 := Module.finrank_mul_finrank ℚ (fixedField N) L
      have e4 := N.card_mul_index
      have hpos : 0 < Nat.card N := Nat.card_pos
      rw [e2, ← e1, ← e4] at e3
      exact Nat.eq_of_mul_eq_mul_left hpos
        (show Nat.card N * Module.finrank ℚ (fixedField N) = Nat.card N * N.index by
          rw [mul_comm]; exact e3)
    have hcard : Nat.card (fixedField N ≃ₐ[ℚ] fixedField N) ≤ f.natDegree := by
      rw [IsGalois.card_aut_eq_finrank, hfin]; exact hidxN
    have hΔ : 3 ≤ absDisc (fixedField N) := by
      have h2 := NumberField.abs_discr_gt_two (K := fixedField N) (by rw [hfin]; exact hidx1)
      have : 3 ≤ (NumberField.discr (fixedField N)).natAbs := by
        rw [← Int.natCast_natAbs] at h2; omega
      rw [absDisc, ← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast this
    have hmT : Nat.card (fixedField N ≃ₐ[ℚ] fixedField N) + f.natDegree + polySize f + 2 ≤ T ^ 2 := by
      have h1 : f.natDegree + polySize f + 2 ≤ T := by rw [hTdef, chebSize]; omega
      have := hcard
      nlinarith
    obtain ⟨g, hg⟩ := (galLabEquiv ℓ).surjective ⟨x, hx⟩
    have hxg : (galLabEquiv ℓ g : Perm (Fin f.natDegree)) = x := by rw [hg]
    obtain ⟨p, hp, hpD, hpx, h, σ, hN, hfrob⟩ :=
      hK1 f hf hd ℓ N hΔ D (T ^ 2) hDne hdvd hmT hlogTs g
    have hpd : ¬ (p : ℤ) ∣ f.discr := fun h' =>
      hpD (Int.natCast_dvd_natCast.2 (Nat.dvd_trans (Int.ofNat_dvd_left.1 h') hdvd))
    have hpS : p ∉ S := not_mem_of_not_dvd_badInt hp hpD
    refine ⟨p, hp, hpS, hpd, ?_, _, (galLabEquiv ℓ σ).2, hfrob,
      (galLabEquiv ℓ h : Perm (Fin f.natDegree))⁻¹, (GalLab f ℓ).inv_mem (galLabEquiv ℓ h).2, ?_⟩
    · exact hbound (by omega) hpx
    · obtain ⟨h', rfl⟩ : ∃ h' : L ≃ₐ[ℚ] L, h' = h := ⟨h, rfl⟩
      obtain ⟨g', rfl⟩ : ∃ g' : L ≃ₐ[ℚ] L, g' = g := ⟨g, rfl⟩
      have hu : χ (σ * (h' * g' * h'⁻¹)⁻¹) ∈ S0 := hN
      rw [map_mul, map_inv, map_mul, map_mul, map_inv, hχ, hχ, hχ, hxg] at hu
      have hc : ι₀ * (galLabEquiv ℓ h' : Perm (Fin f.natDegree))⁻¹ * ι₀⁻¹ ∈ A := by
        have := hχA h'⁻¹
        have e : galLabEquiv ℓ (h'⁻¹ : L ≃ₐ[ℚ] L) = (galLabEquiv ℓ h')⁻¹ :=
          map_inv (galLabEquiv ℓ) h'
        rw [hχ, e] at this
        simpa using this
      have := S0.inv_mem (hnorm _ hc _ hu)
      convert this using 1
      group

end GaloisGroups.E2E.OuterSubs
