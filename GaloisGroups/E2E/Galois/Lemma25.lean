import GaloisGroups.E2E.Galois.Labels
import GaloisGroups.E2E.Galois.Resolvent
import GaloisGroups.E2E.Galois.Separation

/-!
# Lemma 2.5 on labelled roots

Let `f` be a separable polynomial over a field `K` of characteristic zero, with roots in `E`
labelled by `e : ι ≃ f.rootSet E`, and let `G = galPermGroup f E e ≤ Sym(ι)` be its Galois group on
the labels. `Ω_t` is the set of `t`-sets of labels (`TSet ι t`), and for an integer `c`,
`φ_c(S) = ∑_{i ∈ S} ∑_{j=1}^{2t} c^j α_i^j`, computed in the splitting field `L` (`labelPhi`) or in
`E` (`labelPhiIn`).

* `exists_labelPhi_injective`: some `1 ≤ c ≤ 2t·C(|Ω_t|, 2) + 1` makes `φ_c` injective on `Ω_t`.
* `labelPhi_smul`: `φ_c` is `G`-equivariant.
* `lemma_2_5`: for such `c`, the resolvent `R = ∏_{S ∈ Ω_t} (X - φ_c(S))` has coefficients in `K`,
  and its monic irreducible factors over `K` correspond bijectively to the `G`-orbits on `Ω_t`; the
  factor that vanishes at `φ_c(S)` is that of the orbit of `S`.
* `map_resolvent_in`: the same resolvent computed from the labelled roots in `E`
  (for the paper, `E = ℂ`).
-/

namespace GaloisGroups

open Polynomial

open scoped Pointwise

section TSets

variable {G α : Type*} [Group G] [MulAction G α] [DecidableEq α]

/-- The `t`-subsets of `α`. -/
abbrev TSet (α : Type*) (t : ℕ) := {S : Finset α // S.card = t}

/-- A group acting on `α` acts on its `t`-subsets. -/
instance tSetMulAction (t : ℕ) : MulAction G (TSet α t) where
  smul g S := ⟨g • S.1, by rw [Finset.card_smul_finset]; exact S.2⟩
  one_smul S := Subtype.ext (one_smul G S.1)
  mul_smul g h S := Subtype.ext (mul_smul g h S.1)

@[simp]
theorem coe_tSet_smul {t : ℕ} (g : G) (S : TSet α t) : ((g • S : TSet α t) : Finset α) = g • S.1 :=
  rfl

end TSets

section Labelled

variable {K : Type*} [Field K] (f : K[X]) (E : Type*) [Field E] [Algebra K E]
  [Fact ((f.map (algebraMap K E)).Splits)] {ι : Type*} (e : ι ≃ f.rootSet E)


/-- The labelled roots in the splitting field. -/
noncomputable def labelRoot (i : ι) : f.SplittingField := splittingFieldLabel f E e i

theorem labelRoot_injective : Function.Injective (labelRoot f E e) :=
  fun _ _ h => (splittingFieldLabel f E e).injective (Subtype.ext h)

/-- The labelled Galois group maps onto `Gal(L/K)`: the inverse of `galPermGroupEquiv`. -/
noncomputable def labelRho : galPermGroup f E e →* Gal(f.SplittingField/K) :=
  (galPermGroupEquiv f E e).symm.toMonoidHom

theorem labelRho_surjective : Function.Surjective (labelRho f E e) :=
  (galPermGroupEquiv f E e).symm.surjective

theorem labelRoot_smul (π : galPermGroup f E e) (i : ι) :
    labelRoot f E e (π • i) = labelRho f E e π (labelRoot f E e i) := by
  set σ := (galPermGroupEquiv f E e).symm π with hσ
  have hπ : ((π : Equiv.Perm ι)) = galPerm f E e σ := by
    rw [hσ]
    exact (congrArg Subtype.val ((galPermGroupEquiv f E e).apply_symm_apply π)).symm
  have h1 : π • i = galPerm f E e σ i := by
    rw [Subgroup.smul_def, Equiv.Perm.smul_def, hπ]
  rw [h1, labelRoot, splittingFieldLabel_galPerm]
  rfl

variable [Fintype ι] [DecidableEq ι]

open scoped Classical

omit [Fintype ι] in
theorem image_labelRoot_smul (π : galPermGroup f E e) (S : Finset ι) :
    (π • S).image (labelRoot f E e) = (S.image (labelRoot f E e)).image (labelRho f E e π) := by
  rw [Finset.smul_finset_def, Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun i _ => labelRoot_smul f E e π i

/-- `φ_c(S) = ∑_{i ∈ S} ∑_{j=1}^{2t} c^j α_i^j`, in the splitting field. -/
noncomputable def labelPhi (t c : ℕ) (S : TSet ι t) : f.SplittingField :=
  phi (2 * t) (c : f.SplittingField) (S.1.image (labelRoot f E e))

/-- The same number computed from the labelled roots in `E`. -/
noncomputable def labelPhiIn [DecidableEq E] (t c : ℕ) (S : TSet ι t) : E :=
  phi (2 * t) (c : E) (S.1.image fun i => (e i : E))

omit [Fintype ι] in
/-- **Equivariance of `φ_c`.** -/
theorem labelPhi_smul (t c : ℕ) (π : galPermGroup f E e) (S : TSet ι t) :
    labelPhi f E e t c (π • S) = labelRho f E e π (labelPhi f E e t c S) := by
  rw [labelPhi, labelPhi, coe_tSet_smul, image_labelRoot_smul]
  have h := map_phi ((labelRho f E e π : Gal(f.SplittingField/K)) :
    f.SplittingField →+* f.SplittingField) (2 * t) c (S.1.image (labelRoot f E e))
  rw [RingHom.coe_coe] at h
  rw [h]

omit [Fintype ι] [DecidableEq ι] in
/-- The embedding `L → E` maps `φ_c(S)` to the value computed from the roots in `E`. -/
theorem algebraMap_labelPhi [DecidableEq E] (t c : ℕ) (S : TSet ι t) :
    algebraMap f.SplittingField E (labelPhi f E e t c S) = labelPhiIn f E e t c S := by
  rw [labelPhi, map_phi, labelPhiIn, Finset.image_image]
  congr 2
  funext i
  exact algebraMap_splittingFieldLabel f E e i

variable [CharZero K]

omit [DecidableEq ι] in
/-- **The separating integer of Lemma 2.5**: some `1 ≤ c ≤ 2t·C(|Ω_t|, 2) + 1` makes `φ_c`
injective on the `t`-sets of labels. -/
theorem exists_labelPhi_injective (t : ℕ) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ 2 * t * (Fintype.card (TSet ι t)).choose 2 + 1 ∧
      Function.Injective (labelPhi f E e t c) := by
  have hinj : Function.Injective fun S : TSet ι t => S.1.image (labelRoot f E e) :=
    fun S S' h => Subtype.ext (Finset.image_injective (labelRoot_injective f E e) h)
  have hcard : ∀ S : TSet ι t, (S.1.image (labelRoot f E e)).card = t := fun S => by
    rw [Finset.card_image_of_injective _ (labelRoot_injective f E e), S.2]
  obtain ⟨c, h1, h2, h3⟩ := exists_separating_nat (L := f.SplittingField)
    (fun S : TSet ι t => S.1.image (labelRoot f E e)) hinj hcard le_rfl
  refine ⟨c, h1, h2, fun S S' h => h3 ?_⟩
  exact h

omit [CharZero K] in
/-- **Lemma 2.5.** Let `f` be separable over `K` (characteristic zero), with labelled roots, and let
`c` make `φ_c` injective on the `t`-sets of labels (`exists_labelPhi_injective`). Then the resolvent
`R = ∏_{S ∈ Ω_t} (X - φ_c(S))` has coefficients in `K`; its monic irreducible factors over `K`
correspond bijectively to the orbits of the labelled Galois group on `Ω_t`, the orbit of `S`
corresponding to `minpoly K (φ_c S)`; and `φ_c(S)` is a root of the factor of the orbit of `S'`
exactly when `S` lies in that orbit. -/
theorem lemma_2_5 (hf : f.Separable) (t c : ℕ) (hc : Function.Injective (labelPhi f E e t c)) :
    ∃ R : K[X], R.map (algebraMap K f.SplittingField) = ∏ S, (X - C (labelPhi f E e t c S)) ∧
      Nonempty (MulAction.orbitRel.Quotient (galPermGroup f E e) (TSet ι t) ≃
        {p : K[X] // p.Monic ∧ Irreducible p ∧ p ∣ R}) ∧
      (∀ S S' : TSet ι t, aeval (labelPhi f E e t c S) (minpoly K (labelPhi f E e t c S')) = 0 ↔
        S ∈ MulAction.orbit (galPermGroup f E e) S') := by
  have : IsGalois K f.SplittingField := IsGalois.of_separable_splitting_field hf
  obtain ⟨R, hR⟩ := exists_resolvent (labelRho f E e) (labelPhi f E e t c)
    (labelRho_surjective f E e) (labelPhi_smul f E e t c)
  exact ⟨R, hR, ⟨orbitFactorEquiv (labelRho f E e) (labelPhi f E e t c) hR
    (labelRho_surjective f E e) hc (labelPhi_smul f E e t c)⟩,
    aeval_minpoly_eq_zero_iff (labelRho f E e) (labelPhi f E e t c)
      (labelRho_surjective f E e) hc (labelPhi_smul f E e t c)⟩

omit [CharZero K] [DecidableEq ι] in
/-- The resolvent computed from the labelled roots in `E` (for the paper, `E = ℂ`) is the image of
the resolvent over `K`. -/
theorem map_resolvent_in [DecidableEq E] (t c : ℕ) {R : K[X]}
    (hR : R.map (algebraMap K f.SplittingField) = ∏ S, (X - C (labelPhi f E e t c S))) :
    R.map (algebraMap K E) = ∏ S, (X - C (labelPhiIn f E e t c S)) := by
  rw [IsScalarTower.algebraMap_eq K f.SplittingField E, ← map_map, hR, Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, algebraMap_labelPhi]

end Labelled

end GaloisGroups
