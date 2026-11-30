import GaloisGroups.E2E.NumberTheoryProg.P49Spec
import GaloisGroups.E2E.NumberTheory.ScanBound
import GaloisGroups.E2E.NumberTheory.E3Primes

/-!
# Proposition 4.9: the Chebotarev scan on labels (D.24)

**`cheb49`**: under `QRH δ` and `AnalyticLiterature` there is `K` such that for every monic
irreducible separable `f` of degree `≥ 2`, every labelling `ℓ`, every coordinatization `ι₀` and
every `S ⊴ A` with `S ≤ ι₀ G ι₀⁻¹ ≤ A` and `|A : S| ≤ n`: every `x ∈ G` is congruent modulo `S` (in
coordinates) to a `G`-conjugate of a Frobenius permutation `π` at a prime `p ∤ disc f`,
`p ≤ K (2n + s + 2)^K`.

For `S ≠ ι₀ G ι₀⁻¹` this is `chebScanQuot` for the normal subgroup `N = χ⁻¹(S)` of `Gal(f)`, whose
fixed field has degree `|G : N| ≤ n` and discriminant `≥ 3`; for `S = ι₀ G ι₀⁻¹` one prime from
`e3_primes` suffices.
-/

open Polynomial Equiv IntermediateField

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheory

/-- From the real bound `p ≤ K₀ T^{K₀/δ}` to `p ≤ K T^K`. -/
theorem nat_bound_of_real {K₀ K T p : ℕ} {δ : ℝ} (hT : 1 ≤ T)
    (hp : (p : ℝ) ≤ K₀ * (T : ℝ) ^ ((K₀ : ℝ) / δ)) (hK₀ : K₀ ≤ K) (hKδ : (K₀ : ℝ) / δ ≤ K) :
    p ≤ K * T ^ K := by
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h1 : (T : ℝ) ^ ((K₀ : ℝ) / δ) ≤ (T : ℝ) ^ (K : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hT1 hKδ
  rw [Real.rpow_natCast] at h1
  have h2 : (p : ℝ) ≤ K * (T : ℝ) ^ K :=
    hp.trans (mul_le_mul (by exact_mod_cast hK₀) h1 (Real.rpow_nonneg (by linarith) _)
      (Nat.cast_nonneg _))
  exact_mod_cast h2

/-- The labelled Galois group in coordinates, as a homomorphism from `Gal(f)`. -/
noncomputable def chiHom {f : ℤ[X]} (ℓ : Labelling f) (ι₀ : Perm (Fin f.natDegree)) :
    (fQ f).Gal →* Perm (Fin f.natDegree) :=
  (MulAut.conj ι₀).toMonoidHom.comp ((GalLab f ℓ).subtype.comp (galLabEquiv ℓ).toMonoidHom)

theorem chiHom_apply {f : ℤ[X]} (ℓ : Labelling f) (ι₀ : Perm (Fin f.natDegree)) (σ : (fQ f).Gal) :
    chiHom ℓ ι₀ σ = ι₀ * (galLabEquiv ℓ σ : Perm (Fin f.natDegree)) * ι₀⁻¹ := rfl

theorem range_chiHom {f : ℤ[X]} (ℓ : Labelling f) (ι₀ : Perm (Fin f.natDegree)) :
    (chiHom ℓ ι₀).range = conjSub ι₀ (GalLab f ℓ) := by
  ext y
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨galLabEquiv ℓ σ, (galLabEquiv ℓ σ).2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨σ, hσ⟩ := (galLabEquiv ℓ).surjective ⟨x, hx⟩
    exact ⟨σ, by rw [chiHom_apply, hσ]; rfl⟩

/-- **The Chebotarev scan on labels (D.24).** -/
theorem cheb49 {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hQRH : QRH δ) (hlit : AnalyticLiterature) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (ℓ : Labelling f), f.Monic → Irreducible f → (fQ f).Separable →
      2 ≤ f.natDegree →
      ∀ (S A : Subgroup (Perm (Fin f.natDegree))) (ι₀ : Perm (Fin f.natDegree)),
        S ≤ conjSub ι₀ (GalLab f ℓ) → conjSub ι₀ (GalLab f ℓ) ≤ A →
        (∀ g ∈ A, ∀ s ∈ S, g * s * g⁻¹ ∈ S) → S.relIndex A ≤ f.natDegree →
        ∀ x ∈ GalLab f ℓ, ∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ f.discr ∧
          p ≤ K * (2 * f.natDegree + polySize f + 2) ^ K ∧
          ∃ π ∈ GalLab f ℓ, IsFrobLab ℓ p π ∧
            ∃ h ∈ GalLab f ℓ, ι₀ * (x * (h * π * h⁻¹)⁻¹) * ι₀⁻¹ ∈ S := by
  classical
  obtain ⟨K1, hK1⟩ := chebScanQuot hδ hδ2 hQRH hlit
  obtain ⟨K2, hK2⟩ := e3_primes hδ hδ2 hQRH hlit
  set K := K1 + K2 + ⌈((K1 + K2 : ℕ) : ℝ) / δ⌉₊ with hKdef
  have hKδ : ∀ K₀ : ℕ, K₀ ≤ K1 + K2 → (K₀ : ℝ) / δ ≤ K := by
    intro K₀ hK₀
    have h1 : (K₀ : ℝ) / δ ≤ ((K1 + K2 : ℕ) : ℝ) / δ :=
      div_le_div_of_nonneg_right (by exact_mod_cast hK₀) hδ.le
    have h2 := Nat.le_ceil (((K1 + K2 : ℕ) : ℝ) / δ)
    have h3 : (⌈((K1 + K2 : ℕ) : ℝ) / δ⌉₊ : ℝ) ≤ K := by rw [hKdef]; push_cast; linarith
    linarith
  refine ⟨K, fun f ℓ hf hirr hsep hk S A ι₀ hSG hGA hnorm hidx x hx => ?_⟩
  have hd : f.discr ≠ 0 := by
    have := discr_map_ne_zero_of_separable hf (Int.castRingHom ℚ) hsep (by omega)
    intro h0; apply this; rw [h0, map_zero]
  set T := 2 * f.natDegree + polySize f + 2 with hTdef
  have hT1 : 1 ≤ T := by omega
  by_cases hSG' : conjSub ι₀ (GalLab f ℓ) ≤ S
  · -- `S = ι₀ G ι₀⁻¹`: one good prime
    obtain ⟨l₁, l₂, l₃, -, -, -, hl⟩ := hK2 f hf hirr hk
    obtain ⟨hp, hn, hle, -⟩ := hl l₁ (by simp)
    haveI : Fact l₁.Prime := ⟨hp⟩
    have hpd : ¬ (l₁ : ℤ) ∣ f.discr := by
      intro h; exact hn (Dvd.dvd.mul_left (Int.natCast_dvd.1 h) 30)
    obtain ⟨π, hπ, hfrob⟩ := exists_frobLab hf ℓ hpd
    refine ⟨l₁, hp, hpd, ?_, π, hπ, hfrob, 1, (GalLab f ℓ).one_mem, ?_⟩
    · have hle' : (l₁ : ℝ) ≤ K2 * ((T : ℕ) : ℝ) ^ ((K2 : ℝ) / δ) := by
        refine hle.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
          (by exact_mod_cast (show f.natDegree + polySize f + 2 ≤ T by omega))
          (by positivity)) (Nat.cast_nonneg _))
      exact nat_bound_of_real hT1 hle' (by omega) (hKδ K2 (by omega))
    · apply hSG'
      rw [mem_conjSub]
      have : ι₀⁻¹ * (ι₀ * (x * (1 * π * 1⁻¹)⁻¹) * ι₀⁻¹) * ι₀ = x * π⁻¹ := by group
      rw [this]
      exact (GalLab f ℓ).mul_mem hx ((GalLab f ℓ).inv_mem hπ)
  · -- the normal subgroup `N = χ⁻¹(S)` of `Gal(f)`
    set L := (fQ f).SplittingField
    haveI : NumberField L := ⟨⟩
    haveI : IsGalois ℚ L := IsGalois.of_separable_splitting_field hsep
    obtain ⟨χ, hχ, hrange⟩ : ∃ χ : (L ≃ₐ[ℚ] L) →* Perm (Fin f.natDegree),
        (∀ σ, χ σ = ι₀ * (galLabEquiv ℓ σ : Perm (Fin f.natDegree)) * ι₀⁻¹) ∧
        χ.range = conjSub ι₀ (GalLab f ℓ) := ⟨chiHom ℓ ι₀, chiHom_apply ℓ ι₀, range_chiHom ℓ ι₀⟩
    have hχA : ∀ σ, χ σ ∈ A := fun σ => hGA (by rw [← hrange]; exact ⟨σ, rfl⟩)
    set N : Subgroup (L ≃ₐ[ℚ] L) := S.comap χ with hNdef
    haveI hNn : N.Normal := ⟨fun s hs g => by
      show χ (g * s * g⁻¹) ∈ S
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
    obtain ⟨g, hg⟩ := (galLabEquiv ℓ).surjective ⟨x, hx⟩
    obtain ⟨p, hp, hpd, hbound, h, σ, hN, hfrob⟩ := hK1 f hf hd ℓ N hΔ g
    have hxg : (galLabEquiv ℓ g : Perm (Fin f.natDegree)) = x := by rw [hg]
    refine ⟨p, hp, hpd, ?_, _, (galLabEquiv ℓ σ).2, hfrob, (galLabEquiv ℓ h : Perm (Fin f.natDegree))⁻¹,
      (GalLab f ℓ).inv_mem (galLabEquiv ℓ h).2, ?_⟩
    · have hle' : (p : ℝ) ≤ K1 * ((T : ℕ) : ℝ) ^ ((K1 : ℝ) / δ) := by
        refine hbound.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
          (by exact_mod_cast (show Nat.card (fixedField N ≃ₐ[ℚ] fixedField N) + f.natDegree +
            polySize f + 2 ≤ T by omega)) (by positivity)) (Nat.cast_nonneg _))
      exact nat_bound_of_real hT1 hle' (by omega) (hKδ K1 (by omega))
    · obtain ⟨h', rfl⟩ : ∃ h' : L ≃ₐ[ℚ] L, h' = h := ⟨h, rfl⟩
      obtain ⟨g', rfl⟩ : ∃ g' : L ≃ₐ[ℚ] L, g' = g := ⟨g, rfl⟩
      have hu : χ (σ * (h' * g' * h'⁻¹)⁻¹) ∈ S := hN
      rw [map_mul, map_inv, map_mul, map_mul, map_inv, hχ, hχ, hχ, hxg] at hu
      have hc : ι₀ * (galLabEquiv ℓ h' : Perm (Fin f.natDegree))⁻¹ * ι₀⁻¹ ∈ A := by
        have := hχA h'⁻¹
        have e : galLabEquiv ℓ (h'⁻¹ : L ≃ₐ[ℚ] L) = (galLabEquiv ℓ h')⁻¹ :=
          map_inv (galLabEquiv ℓ) h'
        rw [hχ, e] at this
        simpa using this
      have := S.inv_mem (hnorm _ hc _ hu)
      convert this using 1
      group

end GaloisGroups.E2E.NumberTheoryProg
