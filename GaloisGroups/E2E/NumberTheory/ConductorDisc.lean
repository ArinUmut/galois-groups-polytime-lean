import Mathlib

/-!
# The discriminant of `minpoly γ` lies in the conductor of `ℤ[γ]`

Paper reference: Proposition 1.2, proof, "The quintic" (E.3, E.4): "Because `ℓ_j ∤ disc h`, the
ring `ℤ[γ]` is `ℓ_j`-maximal". Mathlib's Kummer–Dedekind theorem
(`NumberField.Ideal.primesOverSpanEquivMonicFactorsMod`) is stated under `¬ ℓ ∣ exponent γ`; this
file proves `exponent γ ∣ disc h`, so `ℓ ∤ disc h` suffices.

* `resultant_derivative_eq_prod`: over an algebraically closed field of characteristic `0`,
  `Res(f, f') = ∏_{f(r) = 0} f'(r)` for monic `f` (with the degrees `n`, `n - 1`).
-/

open Polynomial

namespace GaloisGroups.E2E.NumberTheory

section Resultant

variable {E : Type*} [Field E] [IsAlgClosed E] [CharZero E]

theorem multiset_prod_product_map {α β M : Type*} [CommMonoid M] (s : Multiset α)
    (t : Multiset β) (F : α × β → M) :
    ((s ×ˢ t).map F).prod = (s.map fun a => (t.map fun b => F (a, b)).prod).prod := by
  rw [show s ×ˢ t = s.bind fun a => t.map (Prod.mk a) from rfl, Multiset.map_bind,
    Multiset.prod_bind]
  congr 1
  apply Multiset.map_congr rfl
  intro a _
  rw [Multiset.map_map]
  rfl

/-- `Res(f, f') = ∏_{f(r)=0} f'(r)` for monic `f` over an algebraically closed field of
characteristic `0`. -/
theorem resultant_derivative_eq_prod {f : E[X]} (hf : f.Monic) (hn : 0 < f.natDegree) :
    resultant f (derivative f) f.natDegree (f.natDegree - 1) =
      (f.roots.map fun r => (derivative f).eval r).prod := by
  set n := f.natDegree with hndef
  have hn0 : (n : E) ≠ 0 := by exact_mod_cast hn.ne'
  have hdeg' : (derivative f).natDegree = n - 1 := natDegree_derivative f
  have hlc' : (derivative f).leadingCoeff = n := by
    rw [leadingCoeff, hdeg', coeff_derivative, Nat.sub_add_cancel hn, hf.coeff_natDegree, one_mul,
      Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
  set g := C ((n : E)⁻¹) * derivative f with hg
  have hfg : derivative f = C (n : E) * g := by
    rw [hg, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hn0, C_1, one_mul]
  have hgm : g.Monic := by
    rw [Monic, hg, leadingCoeff_mul, leadingCoeff_C, hlc', inv_mul_cancel₀ hn0]
  have hgdeg : g.natDegree = n - 1 := by
    rw [hg, natDegree_C_mul (inv_ne_zero hn0), hdeg']
  have hcard : Multiset.card f.roots = n := (IsAlgClosed.splits f).natDegree_eq_card_roots.symm
  rw [hfg, resultant_C_mul_right, ← hgdeg]
  rw [show resultant f g n g.natDegree = resultant f g from rfl,
    resultant_eq_prod_roots_sub f g hf hgm (IsAlgClosed.splits f) (IsAlgClosed.splits g),
    multiset_prod_product_map]
  have hev : ∀ r, (g.roots.map fun b => r - b).prod = g.eval r := fun r =>
    ((IsAlgClosed.splits g).eval_eq_prod_roots_of_monic hgm r).symm
  simp only [hev]
  rw [show (f.roots.map fun r => (C (n : E) * g).eval r) = f.roots.map fun r => (n : E) * g.eval r
    from Multiset.map_congr rfl fun r _ => by simp, Multiset.prod_map_mul, Multiset.map_const',
    Multiset.prod_replicate, hcard]

end Resultant

section Norm

variable {K F E : Type*} [Field K] [CharZero K] [Field F] [Algebra K F] [FiniteDimensional K F]
  [Field E] [Algebra K E] [IsAlgClosed E]

/-- The norm of `p(γ)` is the product of `p` over the conjugates of the generator `γ`. -/
theorem algebraMap_norm_aeval_gen (pb : PowerBasis K F) (q : K[X]) :
    algebraMap K E (Algebra.norm K (aeval pb.gen q)) =
      (((minpoly K pb.gen).map (algebraMap K E)).roots.map fun r => (q.map (algebraMap K E)).eval r).prod := by
  classical
  rw [Algebra.norm_eq_prod_embeddings K E]
  have hσ : ∀ σ : F →ₐ[K] E, σ (aeval pb.gen q) = (q.map (algebraMap K E)).eval (σ pb.gen) := by
    intro σ; rw [← aeval_algHom_apply, aeval_def, eval₂_eq_eval_map]
  simp only [hσ]
  set s := ((minpoly K pb.gen).map (algebraMap K E)).roots
  have hnd : s.Nodup := nodup_roots (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable K pb.gen))
  rw [Fintype.prod_equiv pb.liftEquiv' (fun σ : F →ₐ[K] E => (q.map (algebraMap K E)).eval (σ pb.gen))
    (fun y : { y : E // y ∈ (minpoly K pb.gen).aroots E } => (q.map (algebraMap K E)).eval y.1)
    (fun σ => rfl)]
  rw [← Finset.prod_subtype s.toFinset (fun x => Multiset.mem_toFinset)
    (fun y => (q.map (algebraMap K E)).eval y), Finset.prod_eq_multiset_prod,
    Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]

end Norm

section Discr

variable {F : Type*} [Field F] [NumberField F]

/-- **The discriminant of a power basis is the discriminant of the minimal polynomial.** If
`minpoly ℚ γ = h` for a monic `h ∈ ℤ[X]` (`γ = pb.gen`), then `disc_ℚ(1, γ, …, γ^{n-1}) = disc h`. -/
theorem discr_powerBasis_eq_discr (pb : PowerBasis ℚ F) {h : ℤ[X]} (hh : h.Monic)
    (hmin : minpoly ℚ pb.gen = h.map (Int.castRingHom ℚ)) :
    Algebra.discr ℚ pb.basis = (h.discr : ℚ) := by
  set E := AlgebraicClosure ℚ
  apply (algebraMap ℚ E).injective
  set n := Module.finrank ℚ F
  have hnF : n = h.natDegree := by
    rw [show n = pb.dim from pb.finrank, ← pb.natDegree_minpoly, hmin, hh.natDegree_map]
  have hpos : 0 < h.natDegree := by rw [← hnF]; exact Module.finrank_pos
  set hE := h.map (Int.castRingHom E) with hhE
  have hfE : (minpoly ℚ pb.gen).map (algebraMap ℚ E) = hE := by
    rw [hmin, Polynomial.map_map]; congr 1
  have hEm : hE.Monic := hh.map _
  have hEdeg : hE.natDegree = h.natDegree := hh.natDegree_map _
  rw [Algebra.discr_powerBasis_eq_norm, map_mul, map_pow, map_neg, map_one,
    algebraMap_norm_aeval_gen, hfE, ← derivative_map, hfE]
  have hres := resultant_derivative_eq_prod hEm (by rw [hEdeg]; exact hpos)
  rw [← hres, hEdeg, hhE, derivative_map, resultant_map_map, resultant_deriv
    (natDegree_pos_iff_degree_pos.1 hpos), hh.leadingCoeff, mul_one, map_mul, map_pow, map_neg,
    map_one, ← mul_assoc, show Module.finrank ℚ F = h.natDegree from hnF, ← mul_pow]
  rw [show ((-1 : E) * -1) = 1 by ring, one_pow, one_mul, eq_intCast]
  simp

open NumberField in
/-- **`disc h` lies in the conductor of `ℤ[θ]`.** For `θ ∈ 𝓞 K` generating `K` over `ℚ` and
`h = minpoly ℤ θ`, `disc h · 𝓞 K ⊆ ℤ[θ]`. -/
theorem discr_mem_conductor (θ : 𝓞 F) (hgen : Algebra.adjoin ℚ {(θ : F)} = ⊤) :
    ((minpoly ℤ θ).discr : 𝓞 F) ∈ conductor ℤ θ := by
  have hint : IsIntegral ℤ (θ : F) := θ.isIntegral_coe
  set pb := PowerBasis.ofAdjoinEqTop (hint.tower_top (A := ℚ)) hgen
  have hgen' : pb.gen = (θ : F) := PowerBasis.ofAdjoinEqTop_gen _ _
  have hminZ : minpoly ℤ (θ : F) = minpoly ℤ θ := NumberField.RingOfIntegers.minpoly_coe θ
  have hmin : minpoly ℚ pb.gen = (minpoly ℤ θ).map (Int.castRingHom ℚ) := by
    rw [hgen', minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, hminZ]
    congr 1
  have hdisc := discr_powerBasis_eq_discr pb (minpoly.monic θ.isIntegral) hmin
  rw [mem_conductor_iff]
  intro b
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin (R := ℤ) (K := ℚ) (B := pb)
    (by rw [hgen']; exact hint) (z := (b : F)) b.isIntegral_coe
  rw [hdisc, hgen'] at hmem
  -- pull the membership back to `𝓞 F`
  have himg : Algebra.adjoin ℤ {(θ : F)} =
      (Algebra.adjoin ℤ {θ}).map (IsScalarTower.toAlgHom ℤ (𝓞 F) F) := by
    rw [AlgHom.map_adjoin, Set.image_singleton]; rfl
  rw [himg] at hmem
  obtain ⟨y, hy, hyb⟩ := Subalgebra.mem_map.1 hmem
  have : y = ((minpoly ℤ θ).discr : 𝓞 F) * b := by
    apply IsFractionRing.injective (𝓞 F) F
    rw [show algebraMap (𝓞 F) F y = IsScalarTower.toAlgHom ℤ (𝓞 F) F y from rfl, hyb]
    simp [Algebra.smul_def]
  rwa [this] at hy

open NumberField in
/-- **`ℓ ∤ disc h ⇒ ℓ ∤ exponent θ`** (`ℤ[θ]` is `ℓ`-maximal). -/
theorem exponent_dvd_discr (θ : 𝓞 F) (hgen : Algebra.adjoin ℚ {(θ : F)} = ⊤) :
    (RingOfIntegers.exponent θ : ℤ) ∣ (minpoly ℤ θ).discr :=
  (Int.cast_mem_ideal_iff (I := conductor ℤ θ)).1 (discr_mem_conductor θ hgen)

open NumberField in
theorem not_dvd_exponent_of_not_dvd_discr (θ : 𝓞 F) (hgen : Algebra.adjoin ℚ {(θ : F)} = ⊤)
    {ℓ : ℕ} (hℓ : ¬ (ℓ : ℤ) ∣ (minpoly ℤ θ).discr) : ¬ ℓ ∣ RingOfIntegers.exponent θ := fun h =>
  hℓ ((Int.natCast_dvd_natCast.2 h).trans (exponent_dvd_discr θ hgen))

open NumberField in
/-- **`Δ_F ∣ disc h`** for a power basis `1, γ, …, γ^{n-1}` of `F` with `γ` integral and
`minpoly_ℚ γ = h`: `disc h = det(P)² Δ_F` with `P` the integer matrix of the power basis in an
integral basis. -/
theorem discr_dvd_of_powerBasis (pb : PowerBasis ℚ F) {h : ℤ[X]} (hh : h.Monic)
    (hmin : minpoly ℚ pb.gen = h.map (Int.castRingHom ℚ)) (hint : IsIntegral ℤ pb.gen) :
    NumberField.discr F ∣ h.discr := by
  classical
  have hdisc := discr_powerBasis_eq_discr pb hh hmin
  set b := integralBasis F
  set e := b.indexEquiv pb.basis
  set P := (b.reindex e).toMatrix pb.basis
  have hP : ∀ i j, IsIntegral ℤ (P i j) := by
    intro i j
    show IsIntegral ℤ ((b.reindex e).toMatrix pb.basis i j)
    rw [Module.Basis.toMatrix_apply, Module.Basis.repr_reindex_apply, PowerBasis.coe_basis]
    beta_reduce
    have hy : pb.gen ^ (j : ℕ) ∈ integralClosure ℤ F := hint.pow _
    have hrep := integralBasis_repr_apply F ⟨_, hy⟩ (e.symm i)
    rw [show pb.gen ^ (j : ℕ) = algebraMap (𝓞 F) F ⟨_, hy⟩ from rfl]
    simp only [b]
    rw [hrep]
    exact isIntegral_algebraMap
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.det fun i j => hP i j)
  have hvec := (b.reindex e).toMatrix_map_vecMul pb.basis
  have h1 := Algebra.discr_of_matrix_vecMul (A := ℚ) (b.reindex e) P
  rw [hvec, Module.Basis.coe_reindex, Algebra.discr_reindex, ← coe_discr, hdisc, ← hr] at h1
  refine ⟨r ^ 2, ?_⟩
  have : (h.discr : ℚ) = ((NumberField.discr F * r ^ 2 : ℤ) : ℚ) := by
    rw [h1, eq_intCast]; push_cast; ring
  exact_mod_cast this

open NumberField in
/-- **`Δ_F ∣ disc h`.** For `θ ∈ 𝓞 F` generating `F` and `h = minpoly ℤ θ`. -/
theorem discr_dvd_discr_minpoly (θ : 𝓞 F) (hgen : Algebra.adjoin ℚ {(θ : F)} = ⊤) :
    NumberField.discr F ∣ (minpoly ℤ θ).discr := by
  have hint : IsIntegral ℤ (θ : F) := θ.isIntegral_coe
  set pb := PowerBasis.ofAdjoinEqTop (hint.tower_top (A := ℚ)) hgen
  have hgen' : pb.gen = (θ : F) := PowerBasis.ofAdjoinEqTop_gen _ _
  have hminZ : minpoly ℤ (θ : F) = minpoly ℤ θ := NumberField.RingOfIntegers.minpoly_coe θ
  have hmin : minpoly ℚ pb.gen = (minpoly ℤ θ).map (Int.castRingHom ℚ) := by
    rw [hgen', minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, hminZ]
    congr 1
  exact discr_dvd_of_powerBasis pb (minpoly.monic θ.isIntegral) hmin (hgen' ▸ hint)
open NumberField in
theorem natAbs_discr_le_natAbs_discr_minpoly (θ : 𝓞 F) (hgen : Algebra.adjoin ℚ {(θ : F)} = ⊤)
    (hd : (minpoly ℤ θ).discr ≠ 0) :
    (NumberField.discr F).natAbs ≤ (minpoly ℤ θ).discr.natAbs :=
  Int.natAbs_le_of_dvd_ne_zero (discr_dvd_discr_minpoly θ hgen) hd

end Discr

end GaloisGroups.E2E.NumberTheory