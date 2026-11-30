import GaloisGroups.E2E.NumberTheory.Dedekind
import GaloisGroups.E2E.NumberTheory.Reduction
import GaloisGroups.E2E.Interface.Contracts
import GaloisGroups.E2E.NumberTheory.PrimeDegreeCert

/-!
# Frobenius labels: the partition half of `FrobCycleType`

Paper reference: E.5, G.29 (Dedekind's theorem for `p ∤ disc f`); WP-0 contract `FrobCycleType`.

For a permutation `π` of the labels with `IsFrobLab ℓ p π` (a prime `𝔓` of
`rootRing f = ℤ[α_1, …, α_n] ⊆ ℂ` containing `p` with `α_{π i} ≡ α_i^p (mod 𝔓)`) and `p ∤ disc f`,
the cycle type of `π` is the multiset of degrees of the irreducible factors of `f mod p`
(`frobLab_partition`).
-/

open Polynomial UniqueFactorizationMonoid NumberField

namespace GaloisGroups.E2E.NumberTheory

open GaloisGroups.E2E

section RootRing

variable {f : ℤ[X]}

theorem rootElt_injective : Function.Injective (rootElt (f := f)) := fun a b h =>
  Subtype.ext (congrArg (fun x : rootRing f => (x : ℂ)) h)

/-- Every root of `f` in `rootRing f` is one of the labelled roots. -/
theorem exists_label_of_mem_aroots (hf : f.Monic) (ℓ : Labelling f) {a : rootRing f}
    (ha : a ∈ f.aroots (rootRing f)) :
    ∃ i, rootElt (ℓ i) = a := by
  have h0 := (mem_aroots'.1 ha).2
  have hC : aeval (a : ℂ) (fQ f) = 0 := by
    rw [fQ, show Int.castRingHom ℚ = algebraMap ℤ ℚ from RingHom.ext_int _ _, aeval_map_algebraMap]
    have := congrArg Subtype.val h0
    rwa [aeval_subalgebra_coe] at this
  have hmem : (a : ℂ) ∈ (fQ f).rootSet ℂ := by
    rw [mem_rootSet']
    exact ⟨((hf.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)).ne_zero, hC⟩
  refine ⟨ℓ.symm ⟨a, hmem⟩, ?_⟩
  apply Subtype.ext
  simp [rootElt]

/-- All `n` roots of `f` lie in `rootRing f`. -/
theorem card_aroots_rootRing (hf : f.Monic) (ℓ : Labelling f) :
    Multiset.card (f.aroots (rootRing f)) = f.natDegree := by
  classical
  apply le_antisymm
  · exact (card_roots' _).trans natDegree_map_le
  · have hsub : (Finset.univ.image fun i => rootElt (ℓ i)) ⊆ (f.aroots (rootRing f)).toFinset := by
      intro a ha
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      exact Multiset.mem_toFinset.2 (mem_aroots'.2 ⟨(hf.map _).ne_zero, aeval_rootElt _⟩)
    calc f.natDegree = (Finset.univ.image fun i => rootElt (ℓ i)).card := by
          rw [Finset.card_image_of_injective _ (f := fun i => rootElt (ℓ i))
              (rootElt_injective.comp ℓ.injective),
            Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Multiset.toFinset_card_le _

theorem rootElt_mem_aroots (hf : f.Monic) (α : (fQ f).rootSet ℂ) :
    rootElt α ∈ f.aroots (rootRing f) :=
  mem_aroots'.2 ⟨(hf.map _).ne_zero, aeval_rootElt α⟩

/-- `p ∤ disc f` keeps `disc f` outside every prime of `rootRing f` containing `p`. -/
theorem discr_not_mem_under {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ f.discr)
    (𝔓 : Ideal (rootRing f)) [𝔓.IsPrime] (hp𝔓 : (p : rootRing f) ∈ 𝔓) :
    f.discr ∉ 𝔓.under ℤ := by
  intro hmem
  obtain ⟨a, b, hab⟩ :=
    ((Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd).2 hd
  apply Ideal.IsPrime.ne_top' (I := 𝔓)
  rw [Ideal.eq_top_iff_one]
  have h1 : algebraMap ℤ (rootRing f) (a * p + b * f.discr) ∈ 𝔓 := by
    rw [map_add, map_mul, map_mul]
    refine 𝔓.add_mem (𝔓.mul_mem_left _ ?_) (𝔓.mul_mem_left _ hmem)
    simpa using hp𝔓
  rwa [hab, map_one] at h1

end RootRing

section FrobLab

/-- **`FrobCycleType`, partition part (Dedekind; E.5, G.29).** If `p ∤ disc f` and `π` is a
Frobenius permutation of the labels at `p` (`IsFrobLab ℓ p π`), the cycle type of `π` (fixed points
counted as `1`-cycles) is the multiset of degrees of the irreducible factors of `f mod p`. -/
theorem frobLab_partition {f : ℤ[X]} (hf : f.Monic) (ℓ : Labelling f) {p : ℕ} [hp : Fact p.Prime]
    (hd : ¬ (p : ℤ) ∣ f.discr) {π : Equiv.Perm (Fin f.natDegree)} (hπ : IsFrobLab ℓ p π) :
    π.partition.parts =
      (normalizedFactors (f.map (Int.castRingHom (ZMod p)))).map natDegree := by
  obtain ⟨𝔓, h𝔓, hp𝔓, hcong⟩ := hπ
  haveI := h𝔓
  haveI : CharP (rootRing f ⧸ 𝔓) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    rw [← map_natCast (Ideal.Quotient.mk 𝔓), Ideal.Quotient.eq_zero_iff_mem]; exact hp𝔓)
  letI : Algebra (ZMod p) (rootRing f ⧸ 𝔓) := (ZMod.castHom (dvd_refl p) _).toAlgebra
  have hsplitS := card_aroots_rootRing hf ℓ
  have hnodup := nodup_map_mk_of_discr 𝔓 hf hsplitS (discr_not_mem_under hp.out hd 𝔓 hp𝔓)
  have hgm : (f.map (Int.castRingHom (ZMod p))).Monic := hf.map _
  have hsep : (f.map (Int.castRingHom (ZMod p))).Separable := separable_map_of_discr hf _ (by
    rwa [eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd])
  have hroots : (f.map (Int.castRingHom (ZMod p))).aroots (rootRing f ⧸ 𝔓) =
      (f.aroots (rootRing f)).map (Ideal.Quotient.mk 𝔓) := by
    rw [aroots, Polynomial.map_map, show (algebraMap (ZMod p) (rootRing f ⧸ 𝔓)).comp
        (Int.castRingHom (ZMod p)) = (Ideal.Quotient.mk 𝔓).comp (algebraMap ℤ (rootRing f)) from
      RingHom.ext_int _ _]
    exact roots_map_comp_eq hf hsplitS _
  apply partition_eq_normalizedFactors π hgm hsep
    (ρ := fun i => Ideal.Quotient.mk 𝔓 (rootElt (ℓ i)))
  · rw [hroots, Multiset.card_map, hsplitS, hf.natDegree_map]
  · rw [hroots]; exact hnodup
  · intro i j hij
    exact ℓ.injective (rootElt_injective (Multiset.inj_on_of_nodup_map hnodup _
      (rootElt_mem_aroots hf _) _ (rootElt_mem_aroots hf _) hij))
  · intro i
    rw [hroots]
    exact Multiset.mem_map_of_mem _ (rootElt_mem_aroots hf _)
  · intro β hβ
    rw [hroots] at hβ
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hβ
    obtain ⟨i, rfl⟩ := exists_label_of_mem_aroots hf ℓ ha
    exact ⟨i, rfl⟩
  · intro i
    rw [Nat.card_zmod, ← map_pow]
    exact Ideal.Quotient.eq.2 (hcong i)

end FrobLab

section Embedding

variable (f : ℤ[X])

/-- The embedding of the splitting field of `f` into `ℂ` that Mathlib's `galAction` uses. -/
noncomputable abbrev embC : (fQ f).SplittingField →ₐ[ℚ] ℂ :=
  IsScalarTower.toAlgHom ℚ (fQ f).SplittingField ℂ

/-- The action of `Gal(f)` on the complex roots is the action on the roots in the splitting field,
transported along `embC f`. -/
theorem galAction_embC (σ : (fQ f).Gal) (y : (fQ f).rootSet (fQ f).SplittingField) :
    ((σ • Polynomial.Gal.rootsEquivRootsAux (fQ f) ℂ y : (fQ f).rootSet ℂ) : ℂ) =
      embC f (σ (y : (fQ f).SplittingField)) := by
  rw [Polynomial.Gal.smul_def, Equiv.symm_apply_apply]
  rfl

/-- Every complex root of `f` is the image of a root in the splitting field. -/
theorem exists_rootsEquivRootsAux (z : (fQ f).rootSet ℂ) :
    ∃ y : (fQ f).rootSet (fQ f).SplittingField, Polynomial.Gal.rootsEquivRootsAux (fQ f) ℂ y = z :=
  (Polynomial.Gal.rootsEquivRootsAux (fQ f) ℂ).surjective z

theorem rootsEquivRootsAux_coe (y : (fQ f).rootSet (fQ f).SplittingField) :
    ((Polynomial.Gal.rootsEquivRootsAux (fQ f) ℂ y : (fQ f).rootSet ℂ) : ℂ) =
      embC f (y : (fQ f).SplittingField) := rfl

instance numberField_splittingField : NumberField (fQ f).SplittingField := ⟨⟩

/-- `𝓞 L → ℂ` for the splitting field `L`, as a `ℤ`-algebra map. -/
noncomputable def embO : 𝓞 (fQ f).SplittingField →ₐ[ℤ] ℂ :=
  ((embC f).toRingHom.comp (algebraMap (𝓞 (fQ f).SplittingField) (fQ f).SplittingField)).toIntAlgHom

theorem embO_apply (w : 𝓞 (fQ f).SplittingField) :
    embO f w = embC f (w : (fQ f).SplittingField) := rfl

theorem embO_injective : Function.Injective (embO f) :=
  (embC f).toRingHom.injective.comp (IsFractionRing.injective _ _)

theorem rootRing_le_range_embO (hf : f.Monic) : rootRing f ≤ (embO f).range := by
  rw [Algebra.adjoin_le_iff]
  intro z hz
  obtain ⟨y, hyz⟩ := exists_rootsEquivRootsAux f ⟨z, hz⟩
  have hz' : z = embC f (y : (fQ f).SplittingField) := by
    rw [← rootsEquivRootsAux_coe, hyz]
  have hy : aeval (y : (fQ f).SplittingField) f = 0 := by
    have := (mem_rootSet'.1 y.2).2
    change aeval _ (f.map (Int.castRingHom ℚ)) = 0 at this
    rwa [show Int.castRingHom ℚ = algebraMap ℤ ℚ from RingHom.ext_int _ _,
      aeval_map_algebraMap] at this
  exact ⟨⟨y, isIntegral_of_aeval_eq_zero hf hy⟩, by rw [hz']; rfl⟩

/-- The inverse of the embedding on `rootRing f = ℤ[α_1, …, α_n]`, as a map to `𝓞 L`. -/
noncomputable def rootRingToO (hf : f.Monic) : rootRing f →ₐ[ℤ] 𝓞 (fQ f).SplittingField :=
  (AlgEquiv.ofInjective (embO f) (embO_injective f)).symm.toAlgHom.comp
    (Subalgebra.inclusion (rootRing_le_range_embO f hf))

theorem embO_rootRingToO (hf : f.Monic) (x : rootRing f) :
    embO f (rootRingToO f hf x) = (x : ℂ) := by
  have h := congrArg Subtype.val
    ((AlgEquiv.ofInjective (embO f) (embO_injective f)).apply_symm_apply
      (Subalgebra.inclusion (rootRing_le_range_embO f hf) x))
  rw [AlgEquiv.ofInjective_apply] at h
  exact h

/-- `rootRingToO` commutes with the Galois action on the roots. -/
theorem rootRingToO_smul (hf : f.Monic) (σ : (fQ f).Gal) (z : (fQ f).rootSet ℂ) :
    rootRingToO f hf (rootElt (σ • z)) = σ • rootRingToO f hf (rootElt z) := by
  apply embO_injective f
  obtain ⟨y, rfl⟩ := exists_rootsEquivRootsAux f z
  have hy : ((rootRingToO f hf (rootElt (Polynomial.Gal.rootsEquivRootsAux (fQ f) ℂ y)) :
      𝓞 (fQ f).SplittingField) : (fQ f).SplittingField) = y := by
    apply (embC f).toRingHom.injective
    have := embO_rootRingToO f hf (rootElt (Polynomial.Gal.rootsEquivRootsAux (fQ f) ℂ y))
    rw [embO_apply] at this
    exact this.trans (rootsEquivRootsAux_coe f y)
  rw [embO_rootRingToO, embO_apply]
  change ((σ • Polynomial.Gal.rootsEquivRootsAux (fQ f) ℂ y : (fQ f).rootSet ℂ) : ℂ) =
    embC f (σ ((rootRingToO f hf (rootElt (Polynomial.Gal.rootsEquivRootsAux (fQ f) ℂ y)) :
      𝓞 (fQ f).SplittingField) : (fQ f).SplittingField))
  rw [hy, galAction_embC]

end Embedding

section Contract

/-- A Frobenius element `σ ∈ Gal(f)` at a prime `𝔓 ∋ p` of `𝓞 L` (`L` the splitting field, with the
congruence `σ y ≡ y^p`) gives a Frobenius permutation of the labels: `IsFrobLab ℓ p (lab σ)`. -/
theorem isFrobLab_of_frob {f : ℤ[X]} (hf : f.Monic) (ℓ : Labelling f) {p : ℕ}
    (σ : (fQ f).Gal) (𝔓 : Ideal (𝓞 (fQ f).SplittingField)) [𝔓.IsPrime]
    (hp : (p : 𝓞 (fQ f).SplittingField) ∈ 𝔓)
    (hσ : ∀ y : 𝓞 (fQ f).SplittingField, σ • y - y ^ p ∈ 𝔓) :
    IsFrobLab ℓ p (galLabEquiv ℓ σ : Equiv.Perm (Fin f.natDegree)) := by
  refine ⟨𝔓.comap (rootRingToO f hf), inferInstance, ?_, ?_⟩
  · rw [Ideal.mem_comap, map_natCast]; exact hp
  · intro i
    rw [Ideal.mem_comap, map_sub, map_pow, galLabEquiv_apply, rootRingToO_smul]
    exact hσ _

/-- **`FrobCycleType`, existence part.** For `p ∤ disc f`, some element of the labelled Galois
group is a Frobenius permutation at `p`: take a Frobenius element at a prime of `𝓞 L` above `p`
(`L` the splitting field) and pull the prime back to `rootRing f` along `rootRingToO`. -/
theorem exists_frobLab {f : ℤ[X]} (hf : f.Monic) (ℓ : Labelling f) {p : ℕ} [hp : Fact p.Prime]
    (hd : ¬ (p : ℤ) ∣ f.discr) : ∃ π ∈ GalLab f ℓ, IsFrobLab ℓ p π := by
  set L := (fQ f).SplittingField
  have hsep : (fQ f).Separable := separable_of_not_dvd_discr hf hd
  haveI : IsGalois ℚ L := IsGalois.of_separable_splitting_field hsep
  obtain ⟨Q, hQ, hQu⟩ := exists_prime_over_int L p
  haveI := hQ
  haveI : Finite (𝓞 L ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q (ne_bot_of_under_eq_span hQu)
  haveI := IsGaloisGroup.of_isFractionRing (L ≃ₐ[ℚ] L) ℤ (𝓞 L) ℚ L
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (L ≃ₐ[ℚ] L) Q
  have hq : Nat.card (ℤ ⧸ Q.under ℤ) = p := natCard_residue_int Q p hQu
  let σ' : (fQ f).Gal := σ
  refine ⟨(galLabEquiv ℓ σ' : Equiv.Perm (Fin f.natDegree)), (galLabEquiv ℓ σ').2,
    Q.comap (rootRingToO f hf), inferInstance, ?_, ?_⟩
  · rw [Ideal.mem_comap, map_natCast]
    have h1 : (p : ℤ) ∈ Q.under ℤ := by rw [hQu]; exact Ideal.mem_span_singleton_self _
    have h2 := Ideal.mem_comap.1 h1
    rwa [map_natCast] at h2
  · intro i
    rw [Ideal.mem_comap, map_sub, map_pow, galLabEquiv_apply, rootRingToO_smul]
    have := hσ (rootRingToO f hf (rootElt (ℓ i)))
    rw [hq] at this
    exact this

/-- **WP-0 contract `FrobCycleType`** (Dedekind; E.5, G.29). -/
theorem frobCycleType : FrobCycleType := by
  intro f ℓ p _ hf _ hd
  exact ⟨exists_frobLab hf ℓ hd, fun π _ hπ => frobLab_partition hf ℓ hd hπ⟩

end Contract

end GaloisGroups.E2E.NumberTheory