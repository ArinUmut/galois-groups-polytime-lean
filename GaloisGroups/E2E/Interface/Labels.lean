import Mathlib
import GaloisGroups.E2E.Galois.Labels

/-!
# Labelled Galois groups of integer polynomials (plan §2.3, inventory B.3)

The input of the algorithms is `f ∈ ℤ[X]`; its Galois group is taken over `ℚ`, on the complex roots.
The action of `Gal(f)` on labels `e : ι ≃ rootSet` is the galois package's `galPerm`/`galPermGroup`
(`GaloisE2E.Labels`); this file specializes it to the interface used by all packages.

* `fQ f = f.map (Int.castRingHom ℚ)`; `Labelling f = Fin (natDegree f) ≃ (fQ f).rootSet ℂ`.
* `GalLab f ℓ : Subgroup (Perm (Fin n))`, the Galois group on the labels `ℓ`; `galLab_eq_map`
  identifies it with the image of `galActionHom` transported along `ℓ` (the definition of plan §2.3);
  `galLabEquiv : Gal(f) ≃* GalLab f ℓ`.
* `galLab_relabel`: changing the labelling conjugates `GalLab` by the induced permutation.
* `IsPrimitiveGal f`, `IsKTransitiveGal f k`: primitivity and `k`-transitivity of `Gal(f)` on the
  complex roots, without labels; `isPrimitiveGal_iff`, `isKTransitiveGal_iff` read them on any
  labelling.
* Residue labels (plan §2.3, restatement R-4): `rootRing f = ℤ[α_1, …, α_n] ⊆ ℂ`; for a ring
  homomorphism `φ : rootRing f →+* k` to a field (in the paper `k = 𝔽_{p^κ}`), the residue labels
  `ℓp : Fin n → k` are compatible with `ℓ` when `ℓp i = φ(α_i)` (`ResidueCompatible`); the residue
  labels are roots of `f mod p` (`residue_isRoot`).
-/

namespace GaloisGroups.E2E

open Polynomial GaloisGroups

/-- The polynomial `f ∈ ℤ[X]` viewed over `ℚ`. -/
noncomputable abbrev fQ (f : ℤ[X]) : ℚ[X] := f.map (Int.castRingHom ℚ)

/-- A labelling of the complex roots of `f ∈ ℤ[X]` by `1, …, n` (here `Fin n`, `n = natDegree f`). -/
abbrev Labelling (f : ℤ[X]) : Type := Fin f.natDegree ≃ (fQ f).rootSet ℂ

/-- The Galois group of `f` over `ℚ` as a permutation group on the labels `ℓ`. -/
noncomputable def GalLab (f : ℤ[X]) (ℓ : Labelling f) : Subgroup (Equiv.Perm (Fin f.natDegree)) :=
  galPermGroup (fQ f) ℂ ℓ

variable {f : ℤ[X]}

/-- `GalLab f ℓ` is the image of `galActionHom` transported along `ℓ` (plan §2.3). -/
theorem galLab_eq_map (ℓ : Labelling f) :
    GalLab f ℓ = (Gal.galActionHom (fQ f) ℂ).range.map (Equiv.permCongrHom ℓ.symm).toMonoidHom := by
  unfold GalLab galPermGroup galPerm
  exact MonoidHom.range_comp _ _

/-- A permutation of the labels lies in `GalLab f ℓ` iff it is induced by an element of `Gal(f)`. -/
theorem mem_galLab_iff (ℓ : Labelling f) (π : Equiv.Perm (Fin f.natDegree)) :
    π ∈ GalLab f ℓ ↔ ∃ σ : (fQ f).Gal, ∀ i, σ • ℓ i = ℓ (π i) :=
  mem_galPermGroup_iff _ ℂ ℓ π

/-- `Gal(f) ≃* GalLab f ℓ`. -/
noncomputable def galLabEquiv (ℓ : Labelling f) : (fQ f).Gal ≃* GalLab f ℓ :=
  galPermGroupEquiv _ ℂ ℓ

theorem galLabEquiv_apply (ℓ : Labelling f) (σ : (fQ f).Gal) (i : Fin f.natDegree) :
    ℓ ((galLabEquiv ℓ σ : Equiv.Perm (Fin f.natDegree)) i) = σ • ℓ i :=
  galPerm_apply _ ℂ ℓ σ i

theorem card_galLab (ℓ : Labelling f) : Nat.card (GalLab f ℓ) = Nat.card (fQ f).Gal :=
  (Nat.card_congr (galLabEquiv ℓ).toEquiv).symm

/-- Changing the labelling from `ℓ` to `ℓ'` conjugates the labelled group by the permutation
`ℓ'⁻¹ ∘ ℓ` of the labels. -/
theorem galLab_relabel (ℓ ℓ' : Labelling f) :
    GalLab f ℓ' = (GalLab f ℓ).map (Equiv.permCongrHom (ℓ.trans ℓ'.symm)).toMonoidHom := by
  have h : galPerm (fQ f) ℂ ℓ' =
      (Equiv.permCongrHom (ℓ.trans ℓ'.symm)).toMonoidHom.comp (galPerm (fQ f) ℂ ℓ) := by
    refine MonoidHom.ext fun σ => Equiv.ext fun i => ?_
    apply ℓ'.injective
    rw [galPerm_apply]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe,
      Equiv.permCongr_apply, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm,
      Equiv.apply_symm_apply]
    rw [galPerm_apply, Equiv.apply_symm_apply]
  unfold GalLab galPermGroup
  rw [h]
  exact MonoidHom.range_comp _ _

/-! ### Primitivity and multiple transitivity -/

/-- `Gal(f)` acts primitively on the complex roots of `f`. -/
def IsPrimitiveGal (f : ℤ[X]) : Prop :=
  MulAction.IsPreprimitive (fQ f).Gal ((fQ f).rootSet ℂ)

/-- `Gal(f)` acts `k`-transitively on the complex roots of `f`. -/
def IsKTransitiveGal (f : ℤ[X]) (k : ℕ) : Prop :=
  MulAction.IsMultiplyPretransitive (fQ f).Gal ((fQ f).rootSet ℂ) k

/-- The labelling as an equivariant map from the labels (acted on by `GalLab`) to the roots (acted on
by `Gal(f)`, through `galLabEquiv⁻¹`). -/
noncomputable def labelMap (ℓ : Labelling f) :
    Fin f.natDegree →ₑ[(galLabEquiv ℓ).symm] (fQ f).rootSet ℂ where
  toFun := ℓ
  map_smul' π i := by
    obtain ⟨σ, rfl⟩ := (galLabEquiv ℓ).surjective π
    simp only [MulEquiv.symm_apply_apply]
    exact galLabEquiv_apply ℓ σ i

theorem labelMap_bijective (ℓ : Labelling f) : Function.Bijective (labelMap ℓ) :=
  ℓ.bijective

theorem isPrimitiveGal_iff (ℓ : Labelling f) :
    IsPrimitiveGal f ↔ MulAction.IsPreprimitive (GalLab f ℓ) (Fin f.natDegree) :=
  (MulAction.isPreprimitive_congr (galLabEquiv ℓ).symm.surjective (labelMap_bijective ℓ)).symm

theorem isKTransitiveGal_iff (ℓ : Labelling f) (k : ℕ) :
    IsKTransitiveGal f k ↔ MulAction.IsMultiplyPretransitive (GalLab f ℓ) (Fin f.natDegree) k :=
  (MulAction.IsPretransitive.of_embedding_congr (galLabEquiv ℓ).symm.surjective
    (labelMap_bijective ℓ)).symm

/-! ### Input polynomials -/

/-- For monic irreducible `f ∈ ℤ[X]`, the complex roots can be labelled by `Fin (natDegree f)`. -/
theorem exists_labelling (hm : f.Monic) (hf : Irreducible f) : Nonempty (Labelling f) :=
  exists_labelling_int hm.isPrimitive hf

/-- For monic irreducible `f`, the labelled Galois group is transitive. -/
theorem galLab_isPretransitive (hm : f.Monic) (hf : Irreducible f) (ℓ : Labelling f) :
    MulAction.IsPretransitive (GalLab f ℓ) (Fin f.natDegree) :=
  galPermGroup_isPretransitive_int hm.isPrimitive hf ℓ

/-! ### Residue labels -/

/-- The ring `ℤ[α_1, …, α_n] ⊆ ℂ` generated by the complex roots of `f`. -/
noncomputable abbrev rootRing (f : ℤ[X]) : Subalgebra ℤ ℂ :=
  Algebra.adjoin ℤ ((fQ f).rootSet ℂ)

/-- The root `α` as an element of `rootRing f`. -/
def rootElt (α : (fQ f).rootSet ℂ) : rootRing f :=
  ⟨α, Algebra.subset_adjoin α.2⟩

/-- Residue labels `ℓp : Fin n → k` are compatible with the complex labels `ℓ` along the reduction
`φ : ℤ[α_1, …, α_n] →+* k` when `ℓp i = φ(α_i)`. With `k = 𝔽_{p^κ}` and `φ` the reduction modulo a
prime above `p`, these are the `p_0`-adic labels of the paper at precision 1 (plan §2.3, R-4). -/
def ResidueCompatible (ℓ : Labelling f) {k : Type*} [CommRing k] (φ : rootRing f →+* k)
    (ℓp : Fin f.natDegree → k) : Prop :=
  ∀ i, φ (rootElt (ℓ i)) = ℓp i

theorem aeval_rootElt (α : (fQ f).rootSet ℂ) : aeval (rootElt α) f = 0 := by
  apply Subtype.val_injective
  have h : aeval (α : ℂ) (f.map (algebraMap ℤ ℚ)) = 0 := (mem_rootSet.1 α.2).2
  rw [aeval_map_algebraMap] at h
  change (aeval (rootElt α) f : ℂ) = 0
  rw [aeval_subalgebra_coe]
  exact h

/-- The reduction of a root is a root of `f mod p`. -/
theorem residue_isRoot {k : Type*} [CommRing k] (φ : rootRing f →+* k) (α : (fQ f).rootSet ℂ) :
    (f.map (Int.castRingHom k)).eval (φ (rootElt α)) = 0 := by
  rw [eval_map, ← algebraMap_int_eq, ← aeval_def]
  have := Polynomial.aeval_algHom_apply φ.toIntAlgHom (rootElt α) f
  rw [aeval_rootElt, map_zero] at this
  exact this

end GaloisGroups.E2E
