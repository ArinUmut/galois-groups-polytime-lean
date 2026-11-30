import Mathlib
import GaloisGroups.E2E.Core.Giant
import GaloisGroups.E2E.Core.Stabilizer
import GaloisGroups.E2E.Core.Basic
import GaloisGroups.E2E.Galois.Resolvent

/-!
# The relative giant test: the field side

For a monic separable `f` over a subfield `F ⊆ ℂ`, `L = F(roots of f) ⊆ ℂ`:

* `isMultiplyPretransitive_iff_of_rel`: transport of `k`-transitivity along a labelling;
* `isGiant_iff_gal`: for `m ≥ 8`, under `SixTransitiveGiant`, `G ⊇ A_m` for the labelled Galois group
  `G` iff `Gal(L/F)` is `6`-transitive on the roots of `f` in `L`;
* `irreducible_iff_restProd`: for a chain `β` of distinct roots, a polynomial `q` over
  `A = F(β) ⊆ ℂ` with `q ∏ (X - β_i) = f` is irreducible iff the cofactor of `f` over `F(β)` in
  `L[X]` is (the form of `Core.transitivity_test`).
-/

namespace GaloisGroups.E2E

open Polynomial IntermediateField GaloisGroups GaloisGroups.E2E.Core

/-! ### Transport of multiple transitivity -/

theorem isMultiplyPretransitive_iff_of_rel {ι X G : Type*} [Group G] [MulAction G X]
    (H : Subgroup (Equiv.Perm ι)) (e : ι ≃ X)
    (hH : ∀ π : Equiv.Perm ι, π ∈ H ↔ ∃ φ : G, ∀ i, φ • e i = e (π i)) (k : ℕ) :
    MulAction.IsMultiplyPretransitive H ι k ↔ MulAction.IsMultiplyPretransitive G X k := by
  rw [MulAction.isMultiplyPretransitive_iff, MulAction.isMultiplyPretransitive_iff]
  constructor
  · intro h x y
    obtain ⟨⟨π, hπ⟩, hxy⟩ := h (x.trans e.symm.toEmbedding) (y.trans e.symm.toEmbedding)
    obtain ⟨φ, hφ⟩ := (hH π).1 hπ
    refine ⟨φ, ?_⟩
    ext i
    have h1 := congrArg (fun z : Fin k ↪ ι => z i) hxy
    simp only [Function.Embedding.smul_apply, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Subgroup.smul_def, Equiv.Perm.smul_def] at h1
    rw [Function.Embedding.smul_apply]
    have h2 := hφ (e.symm (x i))
    rw [Equiv.apply_symm_apply, h1, Equiv.apply_symm_apply] at h2
    exact h2
  · intro h x y
    obtain ⟨φ, hφ⟩ := h (x.trans e.toEmbedding) (y.trans e.toEmbedding)
    set π : Equiv.Perm ι := Equiv.permCongr e.symm (MulAction.toPerm φ) with hπ
    have hπe : ∀ i, φ • e i = e (π i) := fun i => by
      simp [hπ, Equiv.permCongr_apply]
    refine ⟨⟨π, (hH π).2 ⟨φ, hπe⟩⟩, ?_⟩
    ext i
    have h1 := congrArg (fun z : Fin k ↪ X => z i) hφ
    simp only [Function.Embedding.smul_apply, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding] at h1
    rw [Function.Embedding.smul_apply, Subgroup.smul_def, Equiv.Perm.smul_def]
    apply e.injective
    rw [← hπe, h1]

/-! ### Roots in `L` and in `ℂ` -/

section Roots

variable {F : IntermediateField ℚ ℂ} (f : F[X])

theorem mem_rootSet_rootField {x : rootField f ℂ} :
    x ∈ f.rootSet (rootField f ℂ) ↔ (x : ℂ) ∈ f.rootSet ℂ := by
  set_option synthInstance.maxHeartbeats 400000 in
  rw [mem_rootSet, mem_rootSet]
  refine and_congr Iff.rfl ?_
  have h := Polynomial.aeval_algHom_apply (rootField f ℂ).val x f
  constructor
  · intro h0
    rw [h0, map_zero] at h
    exact h
  · intro h0
    have h1 : (rootField f ℂ).val (aeval x f) = 0 := by rw [← h]; exact h0
    exact (map_eq_zero_iff _ (rootField f ℂ).val.injective).1 h1

/-- The roots of `f` in `ℂ` and in `L = F(roots of f)`. -/
noncomputable def rootSetEquiv : f.rootSet ℂ ≃ f.rootSet (rootField f ℂ) where
  toFun x := ⟨⟨x.1, mem_rootField f ℂ x.2⟩, (mem_rootSet_rootField f).2 x.2⟩
  invFun y := ⟨(y.1 : ℂ), (mem_rootSet_rootField f).1 y.2⟩
  left_inv x := rfl
  right_inv y := rfl

end Roots

/-! ### `G ⊇ A_m` iff `Gal(L/F)` is `6`-transitive -/

theorem isGiant_iff_gal (hlit : SixTransitiveGiant) {F : IntermediateField ℚ ℂ} (f : F[X])
    {m : ℕ} (e : Fin m ≃ f.rootSet ℂ) (hm : 8 ≤ m) :
    IsGiant (galPermGroup f ℂ e) ↔
      MulAction.IsMultiplyPretransitive (rootField f ℂ ≃ₐ[F] rootField f ℂ)
        (f.rootSet (rootField f ℂ)) 6 := by
  rw [isGiant_iff_sixTransitive hlit _ (by rw [Fintype.card_fin]; exact hm)]
  refine isMultiplyPretransitive_iff_of_rel _ (e.trans (rootSetEquiv f)) (fun π => ?_) 6
  rw [mem_galPermGroup_iff_adjoin f ℂ e π]
  refine exists_congr fun φ => forall_congr' fun i => ?_
  constructor
  · intro h
    apply Subtype.ext
    apply Subtype.ext
    simpa [rootSetEquiv] using h
  · intro h
    have h' := congrArg (fun z : f.rootSet (rootField f ℂ) => ((z : rootField f ℂ) : ℂ)) h
    simpa [rootSetEquiv] using h'

/-! ### The cofactor of a chain of roots -/

section Cofactor

variable {F : IntermediateField ℚ ℂ} (f : F[X])

theorem splits_rootField (hmon : f.Monic) :
    (f.map (algebraMap F (rootField f ℂ))).Splits := by
  have : IsSplittingField F (rootField f ℂ) f := adjoin_rootSet_isSplittingField Fact.out
  exact IsSplittingField.splits _ f

theorem filter_not_restRoots {s : ℕ} (β : Fin s → rootField f ℂ)
    (hroot : ∀ i, (β i : rootField f ℂ) ∈ f.rootSet (rootField f ℂ)) :
    (Finset.univ.filter fun x : f.rootSet (rootField f ℂ) => ¬ ∀ i, (x : rootField f ℂ) ≠ β i) =
      Finset.univ.image (fun i => (⟨β i, hroot i⟩ : f.rootSet (rootField f ℂ))) := by
  classical
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not, Finset.mem_image]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, Subtype.ext hi.symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, rfl⟩

theorem prod_restRoots_mul (hmon : f.Monic) (hsep : f.Separable) {s : ℕ}
    (β : Fin s → rootField f ℂ) (hβ : ∀ i, ((β i : rootField f ℂ) : ℂ) ∈ f.rootSet ℂ)
    (hinj : Function.Injective β) :
    (∏ x ∈ restRoots F f β, (X - C (x : rootField f ℂ))) * ∏ i, (X - C (β i)) =
      f.map (algebraMap F (rootField f ℂ)) := by
  classical
  have hroot : ∀ i, (β i : rootField f ℂ) ∈ f.rootSet (rootField f ℂ) := fun i =>
    (mem_rootSet_rootField f).2 (hβ i)
  have hinj' : ∀ i ∈ (Finset.univ : Finset (Fin s)), ∀ j ∈ (Finset.univ : Finset (Fin s)),
      (⟨β i, hroot i⟩ : f.rootSet (rootField f ℂ)) = ⟨β j, hroot j⟩ → i = j :=
    fun i _ j _ h => hinj (Subtype.mk.inj h)
  have hf := map_eq_prod_rootSet hmon hsep (splits_rootField f hmon)
  have h1 : (∏ x ∈ restRoots F f β, (X - C (x : rootField f ℂ))) *
      ∏ x ∈ Finset.univ.filter (fun x : f.rootSet (rootField f ℂ) => ¬ ∀ i, (x : rootField f ℂ) ≠ β i),
        (X - C (x : rootField f ℂ)) = ∏ x : f.rootSet (rootField f ℂ), (X - C (x : rootField f ℂ)) :=
    by
      convert Finset.prod_filter_mul_prod_filter_not
        (Finset.univ : Finset (f.rootSet (rootField f ℂ)))
        (fun x => ∀ i, (x : rootField f ℂ) ≠ β i) (fun x => X - C (x : rootField f ℂ))
      ext x
      simp [restRoots]
  have h2 := filter_not_restRoots f β hroot
  have h3 := Finset.prod_image (f := fun x : f.rootSet (rootField f ℂ) => X - C (x : rootField f ℂ))
    hinj'
  rw [h2, h3] at h1
  rw [hf, ← h1]

/-- The field `F(β) ⊆ ℂ` as an abstract field. -/
theorem exists_ringEquiv {s : ℕ} (β : Fin s → rootField f ℂ) (A : IntermediateField ℚ ℂ)
    (hA : A = (adjoin F (Set.range fun i => ((β i : rootField f ℂ) : ℂ))).restrictScalars ℚ) :
    ∃ ψ : adjoinFamily F β ≃+* A, ∀ x, ((ψ x : A) : ℂ) = (((x : rootField f ℂ)) : ℂ) := by
  classical
  have hmap : (adjoinFamily F β).map (rootField f ℂ).val =
      adjoin F (Set.range fun i => ((β i : (rootField f ℂ)) : ℂ)) := by
    rw [adjoinFamily, IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have hmem : ∀ x : adjoinFamily F β, ((x : (rootField f ℂ)) : ℂ) ∈ A := fun x => by
    rw [hA, mem_restrictScalars, ← hmap]
    exact ⟨(x : (rootField f ℂ)), x.2, rfl⟩
  let φ : adjoinFamily F β →+* A :=
    RingHom.codRestrict ((((rootField f ℂ).val.comp (adjoinFamily F β).val : adjoinFamily F β →ₐ[F] ℂ)).toRingHom)
      A hmem
  have hinj : Function.Injective φ := fun x y h => by
    apply Subtype.ext; apply Subtype.ext
    have h' : ((φ x : _) : ℂ) = ((φ y : _) : ℂ) := congrArg Subtype.val h
    exact h'
  have hsurj : Function.Surjective φ := fun z => by
    have hz : (z : ℂ) ∈ adjoin F (Set.range fun i => ((β i : (rootField f ℂ)) : ℂ)) := by
      have hz0 : (z : ℂ) ∈ (adjoin F (Set.range fun i => ((β i : (rootField f ℂ)) : ℂ))).restrictScalars ℚ := by
        rw [← hA]; exact z.2
      exact hz0
    rw [← hmap] at hz
    obtain ⟨y, hy, hyz⟩ := hz
    exact ⟨⟨y, hy⟩, Subtype.ext hyz⟩
  exact ⟨RingEquiv.ofBijective φ ⟨hinj, hsurj⟩, fun x => rfl⟩

/-- **The cofactor over `F(β)`.** -/
theorem irreducible_iff_restProd (hmon : f.Monic) (hsep : f.Separable) {s : ℕ}
    (β : Fin s → rootField f ℂ) (hβ : ∀ i, ((β i : rootField f ℂ) : ℂ) ∈ f.rootSet ℂ)
    (hinj : Function.Injective β) (A : IntermediateField ℚ ℂ)
    (hA : A = (adjoin F (Set.range fun i => ((β i : rootField f ℂ) : ℂ))).restrictScalars ℚ)
    (q : A[X]) (hq : q.map (algebraMap A ℂ) * ∏ i, (X - C ((β i : rootField f ℂ) : ℂ)) =
      f.map (algebraMap F ℂ)) :
    Irreducible q ↔ ∃ p : (adjoinFamily F β)[X], Irreducible p ∧
      p.map (algebraMap (adjoinFamily F β) (rootField f ℂ)) =
        ∏ x ∈ restRoots F f β, (X - C (x : rootField f ℂ)) := by
  classical
  obtain ⟨ψ, hψ⟩ := exists_ringEquiv f β A hA
  have hcomp : ∀ p : (adjoinFamily F β)[X],
      (p.map (algebraMap (adjoinFamily F β) (rootField f ℂ))).map (algebraMap (rootField f ℂ) ℂ) =
        (p.map (ψ : adjoinFamily F β →+* A)).map (algebraMap A ℂ) := fun p => by
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    ext x
    exact (hψ x).symm
  -- the cofactor in `ℂ`
  have hrest : (∏ x ∈ restRoots F f β, (X - C (x : (rootField f ℂ)))).map (algebraMap (rootField f ℂ) ℂ) = q.map (algebraMap A ℂ) := by
    have h1 := congrArg (Polynomial.map (algebraMap (rootField f ℂ) ℂ)) (prod_restRoots_mul f hmon hsep β hβ hinj)
    rw [Polynomial.map_mul, Polynomial.map_map, ← IsScalarTower.algebraMap_eq, ← hq] at h1
    have hne : (∏ i : Fin s, (X - C ((β i : rootField f ℂ) : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => X_sub_C_ne_zero _
    have h2 : (∏ i : Fin s, (X - C (β i))).map (algebraMap (rootField f ℂ) ℂ) =
        ∏ i : Fin s, (X - C ((β i : rootField f ℂ) : ℂ)) := by
      simp [Polynomial.map_prod]
    rw [h2] at h1
    exact mul_right_cancel₀ hne h1
  have hiff : ∀ p : (adjoinFamily F β)[X],
      p.map (algebraMap (adjoinFamily F β) (rootField f ℂ)) = ∏ x ∈ restRoots F f β, (X - C (x : (rootField f ℂ))) ↔
        p.map (ψ : adjoinFamily F β →+* A) = q := fun p => by
    rw [← Polynomial.map_injective (algebraMap (rootField f ℂ) ℂ) (algebraMap (rootField f ℂ) ℂ).injective |>.eq_iff,
      hcomp, hrest]
    exact (Polynomial.map_injective (algebraMap A ℂ) (algebraMap A ℂ).injective).eq_iff
  constructor
  · intro hirr
    refine ⟨(Polynomial.mapEquiv ψ).symm q, ?_, ?_⟩
    · exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv ψ).symm.toMulEquiv).2 hirr
    · rw [hiff]
      exact (Polynomial.mapEquiv ψ).apply_symm_apply q
  · rintro ⟨p, hp, hpq⟩
    rw [hiff] at hpq
    rw [← hpq]
    exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv ψ).toMulEquiv).2 hp

end Cofactor

end GaloisGroups.E2E
