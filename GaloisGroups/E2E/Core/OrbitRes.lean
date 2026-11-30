import Mathlib
import GaloisGroups.E2E.Core.StableSep
import GaloisGroups.E2E.Core.Monic

/-!
# Orbits and factors for families of root expressions (Lemma 2.5, B.15, B.17)

Let `G = GalLab f ℓ` act on a finite set `Ω` through `act`, and let `φ : Ω → ℤ[X_1, …, X_n]` be
equivariant (`φ(π x)(α) = (φ x)(α ∘ π)`) with injective values `v x = (φ x)(α)`.

* `minpoly_eq_iff_orbit`: `minpoly_ℚ (v x) = minpoly_ℚ (v y)` iff `y ∈ G x`.
* `irreducible_iff_transitive`: for monic `R ∈ ℤ[X]` with `R = ∏_x (X - v x)`, `R` is irreducible
  iff `G` is transitive on `Ω`.
* `orbit_of_factor`, `factor_of_orbit`: a monic irreducible `h ∈ ℤ[X]` vanishing at `v x`
  vanishes at `v y` iff `y ∈ G x`.
-/

namespace GaloisGroups.E2E.Core

open Polynomial IntermediateField GaloisGroups GaloisGroups.E2E

noncomputable section

variable {f : ℤ[X]} (ℓ : Labelling f) {Ω : Type*} (act : Equiv.Perm (Fin f.natDegree) → Ω → Ω)
  (φ : Ω → MvPolynomial (Fin f.natDegree) ℤ)

/-- Equivariance of the expressions. -/
def Equivariant : Prop :=
  ∀ π ∈ GalLab f ℓ, ∀ x, exprVal ℓ (MvPolynomial.rename π (φ x)) = exprVal ℓ (φ (act π x))

theorem aeval_fQ (z : ℂ) (h : ℤ[X]) : aeval z (fQ h) = aeval z h := by
  rw [fQ, ← algebraMap_int_eq, aeval_map_algebraMap]

theorem minpoly_coe_eq (w : rootField (fQ f) ℂ) :
    minpoly ℚ (w : ℂ) = minpoly ℚ w :=
  minpoly.algHom_eq (rootField (fQ f) ℂ).val (rootField (fQ f) ℂ).val.injective w

/-- **Same minimal polynomial iff same orbit.** -/
theorem minpoly_eq_iff_orbit (heq : Equivariant ℓ act φ)
    (hinj : Function.Injective fun x => exprVal ℓ (φ x)) (x y : Ω) :
    minpoly ℚ (exprVal ℓ (φ x)) = minpoly ℚ (exprVal ℓ (φ y)) ↔
      ∃ π ∈ GalLab f ℓ, act π x = y := by
  rw [← coe_aeval_labL, ← coe_aeval_labL, minpoly_coe_eq, minpoly_coe_eq]
  constructor
  · intro h
    have h' := (Normal.minpoly_eq_iff_mem_orbit (E := rootField (fQ f) ℂ)).1 h.symm
    obtain ⟨σ, hσ⟩ := MulAction.mem_orbit_iff.1 h'
    set π := permOfAut (fQ f) ℂ ℓ σ
    refine ⟨π, permOfAut_mem (fQ f) ℂ ℓ σ, hinj ?_⟩
    simp only
    rw [← heq π (permOfAut_mem (fQ f) ℂ ℓ σ) x, ← coe_aeval_labL, ← algEquiv_aeval_labL,
      ← coe_aeval_labL]
    exact congrArg Subtype.val hσ
  · rintro ⟨π, hπ, rfl⟩
    obtain ⟨σ, hσ⟩ := (mem_galPermGroup_iff_adjoin (fQ f) ℂ ℓ π).1 hπ
    have hσπ : permOfAut (fQ f) ℂ ℓ σ = π := by
      ext i
      apply congrArg Fin.val
      apply ℓ.injective
      apply Subtype.ext
      rw [coe_permOfAut, hσ i]
    have h1 : (σ (MvPolynomial.aeval (labL ℓ) (φ x)) : ℂ) = exprVal ℓ (φ (act π x)) := by
      rw [algEquiv_aeval_labL, coe_aeval_labL, hσπ, heq π hπ x]
    have h2 : MvPolynomial.aeval (labL ℓ) (φ (act π x)) = σ (MvPolynomial.aeval (labL ℓ) (φ x)) := by
      apply Subtype.ext; rw [coe_aeval_labL, h1]
    rw [h2, minpoly.algEquiv_eq]

theorem isIntegral_val (hm : f.Monic) (x : Ω) : IsIntegral ℚ (exprVal ℓ (φ x)) :=
  (isIntegral_exprVal hm ℓ (φ x)).tower_top

/-- **Irreducible resolvent iff transitive action.** -/
theorem irreducible_iff_transitive (hm : f.Monic) [Fintype Ω] [Nonempty Ω]
    (heq : Equivariant ℓ act φ) (hinj : Function.Injective fun x => exprVal ℓ (φ x))
    {R : ℤ[X]} (hRm : R.Monic)
    (hR : R.map (Int.castRingHom ℂ) = ∏ x, (X - C (exprVal ℓ (φ x)))) :
    Irreducible R ↔ ∀ x y, ∃ π ∈ GalLab f ℓ, act π x = y := by
  have hRQ : ∀ x, aeval (exprVal ℓ (φ x)) (fQ R) = 0 := by
    intro x
    rw [aeval_fQ, aeval_def, eval₂_eq_eval_map,
      show (algebraMap ℤ ℂ) = Int.castRingHom ℂ from RingHom.ext_int _ _, hR, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp)
  have hdeg : (fQ R).natDegree = Fintype.card Ω := by
    rw [natDegree_fQ, ← natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int, hR,
      natDegree_prod_of_monic _ _ (fun x _ => monic_X_sub_C _)]
    simp
  rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hRm.isPrimitive]
  change Irreducible (fQ R) ↔ _
  constructor
  · intro hirr x y
    rw [← minpoly_eq_iff_orbit ℓ act φ heq hinj]
    have hmon : (fQ R).Monic := hRm.map _
    rw [← minpoly.eq_of_irreducible_of_monic hirr (hRQ x) hmon,
      ← minpoly.eq_of_irreducible_of_monic hirr (hRQ y) hmon]
  · intro htr
    obtain ⟨x₀⟩ := ‹Nonempty Ω›
    set m := minpoly ℚ (exprVal ℓ (φ x₀))
    have hint := isIntegral_val ℓ φ hm x₀
    have hroots : ∀ y, aeval (exprVal ℓ (φ y)) m = 0 := by
      intro y
      obtain ⟨π, hπ, hy⟩ := htr x₀ y
      have := (minpoly_eq_iff_orbit ℓ act φ heq hinj x₀ y).2 ⟨π, hπ, hy⟩
      change aeval (exprVal ℓ (φ y)) (minpoly ℚ (exprVal ℓ (φ x₀))) = 0
      rw [this]
      exact minpoly.aeval ℚ _
    have hmdvd : m ∣ fQ R := minpoly.dvd ℚ _ (hRQ x₀)
    have hcard : Fintype.card Ω ≤ m.natDegree := by
      classical
      have hm0 : m ≠ 0 := minpoly.ne_zero hint
      have hsub : (Finset.univ.image fun y => exprVal ℓ (φ y)) ⊆ (m.aroots ℂ).toFinset := by
        intro z hz
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hz
        rw [Multiset.mem_toFinset, mem_aroots]
        exact ⟨hm0, hroots y⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ] at h1
      exact h1.trans ((Multiset.toFinset_card_le _).trans (card_roots' _ |>.trans
        natDegree_map_le))
    have heqm : fQ R = m :=
      eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (hRm.map _) hmdvd
        (by rw [hdeg]; exact hcard)
    rw [heqm]
    exact minpoly.irreducible hint

/-- A monic irreducible integer factor vanishing at two values: the arguments are in one orbit. -/
theorem orbit_of_factor (heq : Equivariant ℓ act φ)
    (hinj : Function.Injective fun x => exprVal ℓ (φ x)) {h : ℤ[X]} (hh : h.Monic)
    (hirr : Irreducible h) {x y : Ω} (hx : aeval (exprVal ℓ (φ x)) h = 0)
    (hy : aeval (exprVal ℓ (φ y)) h = 0) : ∃ π ∈ GalLab f ℓ, act π x = y := by
  have hQ : Irreducible (fQ h) := irreducible_map_rat hh.isPrimitive hirr
  have hx' : aeval (exprVal ℓ (φ x)) (fQ h) = 0 := by rwa [aeval_fQ]
  have hy' : aeval (exprVal ℓ (φ y)) (fQ h) = 0 := by rwa [aeval_fQ]
  rw [← minpoly_eq_iff_orbit ℓ act φ heq hinj,
    ← minpoly.eq_of_irreducible_of_monic hQ hx' (hh.map _),
    ← minpoly.eq_of_irreducible_of_monic hQ hy' (hh.map _)]

/-- An integer polynomial vanishing at `v x` vanishes on the orbit of `x`. -/
theorem factor_of_orbit (heq : Equivariant ℓ act φ)
    (hinj : Function.Injective fun x => exprVal ℓ (φ x)) {h : ℤ[X]} {x y : Ω}
    (hxy : ∃ π ∈ GalLab f ℓ, act π x = y) (hx : aeval (exprVal ℓ (φ x)) h = 0) :
    aeval (exprVal ℓ (φ y)) h = 0 := by
  rw [← aeval_fQ] at hx ⊢
  obtain ⟨q, hq⟩ := minpoly.dvd ℚ _ hx
  rw [hq, aeval_mul, (minpoly_eq_iff_orbit ℓ act φ heq hinj x y).2 hxy, minpoly.aeval, zero_mul]
end

end GaloisGroups.E2E.Core
