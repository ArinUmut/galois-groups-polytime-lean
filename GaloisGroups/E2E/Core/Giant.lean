import Mathlib
import GaloisGroups.E2E.Core.Basic
import GaloisGroups.E2E.Galois.Labels
import GaloisGroups.E2E.Interface.Contracts

/-!
# The giant test (Theorem 2.4, inventory B.16)

Group theory, for `G ≤ Sym(Ω)`:

* `isMultiplyPretransitive_mono`: a group containing a `k`-transitive group is `k`-transitive.
* `alternatingGroup_sixTransitive`: `A_n` is `6`-transitive for `n ≥ 8` (from Mathlib's
  `(n - 2)`-transitivity of `A_n`).
* `isGiant_iff_sixTransitive`: for `n ≥ 8`, under `SixTransitiveGiant` [Cam81], `G ⊇ A_n` iff `G`
  is `6`-transitive.
* `eq_top_iff_isGiant_not_le`: `G = S_n` iff `G ⊇ A_n` and `G ⊄ A_n` (`n ≥ 2`).

Galois theory, for separable `f ∈ F[X]`, `char F ≠ 2`, with the roots labelled in `E`:

* `vdm` (`δ = ∏_{i<j} (α_j - α_i)`), `galAut_vdm`: `σ δ = sgn(σ) δ`.
* `galPermGroup_le_alternating_iff`: `G ≤ A_n` iff `δ ∈ F`; `..._iff_sq`: iff `δ² ∈ F` is a square
  in `F`. The same over every base field `F`, which is the relative version of Theorem 2.4.
-/

namespace GaloisGroups.E2E.Core

open Polynomial IntermediateField GaloisGroups GaloisGroups.E2E Equiv Equiv.Perm

/-! ### Group theory -/

section Groups

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

omit [Fintype Ω] [DecidableEq Ω] in
theorem isMultiplyPretransitive_mono {H G : Subgroup (Perm Ω)} (hle : H ≤ G) {k : ℕ}
    (hH : MulAction.IsMultiplyPretransitive H Ω k) : MulAction.IsMultiplyPretransitive G Ω k := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨h, hh⟩ := hH.exists_smul_eq x y
  exact ⟨⟨h, hle h.2⟩, hh⟩

theorem alternatingGroup_sixTransitive (hn : 8 ≤ Fintype.card Ω) :
    MulAction.IsMultiplyPretransitive (alternatingGroup Ω) Ω 6 := by
  have h := alternatingGroup.isMultiplyPretransitive Ω
  rw [Nat.card_eq_fintype_card] at h
  have := h
  exact MulAction.isMultiplyPretransitive_of_le (m := 6) (n := Fintype.card Ω - 2) (by omega)
    (by rw [Nat.card_eq_fintype_card]; omega)

/-- **Theorem 2.4, first claim.** For `n ≥ 8`, `G ⊇ A_n` iff `G` is `6`-transitive; the direction
`⇐` is the cited theorem `SixTransitiveGiant` [Cam81]. -/
theorem isGiant_iff_sixTransitive (hlit : SixTransitiveGiant) {Ω : Type} [Fintype Ω]
    [DecidableEq Ω] (G : Subgroup (Perm Ω)) (hn : 8 ≤ Fintype.card Ω) :
    IsGiant G ↔ MulAction.IsMultiplyPretransitive G Ω 6 :=
  ⟨fun h => isMultiplyPretransitive_mono h (alternatingGroup_sixTransitive hn),
    fun h => hlit Ω G hn h⟩

/-- **Theorem 2.4, second claim (group part).** `G = S_n` iff `G ⊇ A_n` and `G ⊄ A_n`. -/
theorem eq_top_iff_isGiant_not_le (hn : 2 ≤ Fintype.card Ω) (G : Subgroup (Perm Ω)) :
    G = ⊤ ↔ IsGiant G ∧ ¬ G ≤ alternatingGroup Ω := by
  constructor
  · rintro rfl
    refine ⟨le_top, fun h => ?_⟩
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (α := Ω) (by omega)
    have := h (Subgroup.mem_top (swap a b))
    rw [mem_alternatingGroup, sign_swap hab] at this
    exact absurd this (by decide)
  · rintro ⟨hA, hnot⟩
    obtain ⟨g, hg, hgA⟩ := Set.not_subset.1 hnot
    rw [SetLike.mem_coe, mem_alternatingGroup] at hgA
    have hsg : sign g = -1 := (Int.units_eq_one_or (sign g)).resolve_left hgA
    refine eq_top_iff.2 fun h _ => ?_
    rcases Int.units_eq_one_or (sign h) with hh | hh
    · exact hA (mem_alternatingGroup.2 hh)
    · have : h * g⁻¹ ∈ G := hA (by rw [mem_alternatingGroup, map_mul, map_inv, hh, hsg]; decide)
      simpa using G.mul_mem this hg

end Groups

/-! ### The discriminant square root -/

section Disc

variable {F : Type*} [Field F] (f : F[X]) (E : Type*) [Field E] [Algebra F E]
  [Fact ((f.map (algebraMap F E)).Splits)] {n : ℕ}

/-- `δ = ∏_{i<j} (α_j - α_i)` for labels `α_i`, the Vandermonde determinant. -/
def vdm {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) : R := (Matrix.vandermonde v).det

theorem vdm_eq_prod {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    vdm v = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i) := Matrix.det_vandermonde v

theorem vdm_comp_perm {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) (π : Perm (Fin n)) :
    vdm (v ∘ π) = (sign π : ℤ) * vdm v := by
  unfold vdm
  have : Matrix.vandermonde (v ∘ π) = (Matrix.vandermonde v).submatrix π id := by
    ext i j; simp [Matrix.vandermonde_apply]
  rw [this, Matrix.det_permute]

theorem map_vdm {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ} (v : Fin n → R) :
    φ (vdm v) = vdm (φ ∘ v) := by
  unfold vdm
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.vandermonde_apply]

theorem vdm_ne_zero {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} {v : Fin n → R}
    (hv : Function.Injective v) : vdm v ≠ 0 :=
  Matrix.det_vandermonde_ne_zero_iff.2 hv

/-- The labels in the splitting field. -/
noncomputable abbrev sfLab (e : Fin n ≃ f.rootSet E) (i : Fin n) : f.SplittingField :=
  (splittingFieldLabel f E e i : f.SplittingField)

theorem sfLab_injective (e : Fin n ≃ f.rootSet E) : Function.Injective (sfLab f E e) :=
  Subtype.val_injective.comp (splittingFieldLabel f E e).injective

/-- `σ δ = sgn(σ) δ`. -/
theorem galAut_vdm (e : Fin n ≃ f.rootSet E) (σ : f.Gal) :
    σ (vdm (sfLab f E e)) = (sign (galPerm f E e σ) : ℤ) * vdm (sfLab f E e) := by
  have h1 : σ (vdm (sfLab f E e)) = vdm ((σ : f.SplittingField →+* f.SplittingField) ∘ sfLab f E e) :=
    map_vdm (σ : f.SplittingField →+* f.SplittingField) _
  have h2 : ((σ : f.SplittingField →+* f.SplittingField) ∘ sfLab f E e) =
      sfLab f E e ∘ galPerm f E e σ := by
    funext i
    exact (splittingFieldLabel_galPerm f E e σ i).symm
  rw [h1, h2, vdm_comp_perm]

/-- **Theorem 2.4 (parity).** `G ≤ A_n` iff `δ ∈ F` (`char F ≠ 2`, `f` separable). -/
theorem galPermGroup_le_alternating_iff (hsep : f.Separable) (h2 : (2 : F) ≠ 0)
    (e : Fin n ≃ f.rootSet E) :
    galPermGroup f E e ≤ alternatingGroup (Fin n) ↔
      vdm (sfLab f E e) ∈ (⊥ : IntermediateField F f.SplittingField) := by
  have := IsGalois.of_separable_splitting_field (E := f.SplittingField) hsep
  have hδ := vdm_ne_zero (sfLab_injective f E e)
  have h2' : (2 : f.SplittingField) ≠ 0 := by
    have := (map_ne_zero_iff _ (algebraMap F f.SplittingField).injective).2 h2
    rwa [map_ofNat] at this
  rw [IsGalois.mem_bot_iff_fixed]
  constructor
  · intro hle σ
    have : galPerm f E e σ ∈ alternatingGroup (Fin n) := hle ⟨σ, rfl⟩
    rw [mem_alternatingGroup] at this
    have hσ : σ (vdm (sfLab f E e)) = (sign (galPerm f E e σ) : ℤ) * vdm (sfLab f E e) :=
      galAut_vdm f E e σ
    rw [hσ, this]
    simp
  · rintro hfix _ ⟨σ, rfl⟩
    rw [mem_alternatingGroup]
    rcases Int.units_eq_one_or (sign (galPerm f E e σ)) with h | h
    · exact h
    · exfalso
      have := hfix σ
      have hσ : σ (vdm (sfLab f E e)) = (sign (galPerm f E e σ) : ℤ) * vdm (sfLab f E e) :=
        galAut_vdm f E e σ
      change σ (vdm (sfLab f E e)) = _ at this
      rw [hσ, h] at this
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at this
      have : (2 : f.SplittingField) * vdm (sfLab f E e) = 0 := by
        rw [two_mul]; nth_rewrite 1 [← this]; ring
      exact (mul_ne_zero h2' hδ) this

/-- `δ²` lies in `F`. -/
theorem vdm_sq_mem_bot (hsep : f.Separable) (e : Fin n ≃ f.rootSet E) :
    vdm (sfLab f E e) ^ 2 ∈ (⊥ : IntermediateField F f.SplittingField) := by
  have := IsGalois.of_separable_splitting_field (E := f.SplittingField) hsep
  rw [IsGalois.mem_bot_iff_fixed]
  intro σ
  have hσ : σ (vdm (sfLab f E e)) = (sign (galPerm f E e σ) : ℤ) * vdm (sfLab f E e) :=
    galAut_vdm f E e σ
  change σ (vdm (sfLab f E e) ^ 2) = _
  rw [map_pow, hσ, mul_pow, ← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq]
  simp

/-- **Theorem 2.4 (parity), square form.** With `δ² = D ∈ F`: `G ≤ A_n` iff `D` is a square in
`F`. -/
theorem galPermGroup_le_alternating_iff_sq (hsep : f.Separable) (h2 : (2 : F) ≠ 0)
    (e : Fin n ≃ f.rootSet E) (D : F) (hD : algebraMap F f.SplittingField D = vdm (sfLab f E e) ^ 2) :
    galPermGroup f E e ≤ alternatingGroup (Fin n) ↔ ∃ c : F, c ^ 2 = D := by
  rw [galPermGroup_le_alternating_iff f E hsep h2, IntermediateField.mem_bot]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, (algebraMap F f.SplittingField).injective ?_⟩
    rw [map_pow, hc, hD]
  · rintro ⟨c, rfl⟩
    rw [map_pow, sq_eq_sq_iff_eq_or_eq_neg] at hD
    rcases hD with h | h
    · exact ⟨c, h⟩
    · exact ⟨-c, by rw [map_neg, h, neg_neg]⟩

end Disc

end GaloisGroups.E2E.Core
