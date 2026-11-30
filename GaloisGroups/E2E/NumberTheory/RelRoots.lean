import GaloisGroups.E2E.NumberTheory.FrobCycle

/-!
# Roots over a number field base

For number fields `F ⊆ M` and a monic `g ∈ 𝓞 F[X]`, the roots of `g` in `M` are algebraic
integers, so they lie in `𝓞 M`; the action of `Gal(M/F)` on them and the existence of Frobenius
elements at primes of `𝓞 M` are available as in the case `F = ℚ` (`NFRoots`, `PrimeDegreeCert`).

Paper reference: Proposition 1.2 (§5), where the base field is `F = ℚ(γ)`.
-/

open Polynomial NumberField

namespace GaloisGroups.E2E.NumberTheory

section RelRoots

variable {F M : Type*} [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M]

theorem isIntegral_int_of_aeval_eq_zero {g : (𝓞 F)[X]} (hg : g.Monic) {x : M}
    (hx : aeval x g = 0) : IsIntegral ℤ x :=
  isIntegral_trans (R := ℤ) (A := 𝓞 F) x ⟨g, hg, by rwa [← aeval_def]⟩

theorem aeval_coe_relRingOfIntegers (g : (𝓞 F)[X]) (a : 𝓞 M) :
    aeval (a : M) g = ((aeval a g : 𝓞 M) : M) :=
  Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom (𝓞 F) (𝓞 M) M) a g

theorem mem_rootSet_relRingOfIntegers_iff {g : (𝓞 F)[X]} (hg : g.Monic) {a : 𝓞 M} :
    a ∈ g.rootSet (𝓞 M) ↔ (a : M) ∈ g.rootSet M := by
  rw [mem_rootSet', mem_rootSet', aeval_coe_relRingOfIntegers,
    map_eq_zero_iff (algebraMap (𝓞 M) M) (IsFractionRing.injective (𝓞 M) M)]
  simp only [(hg.map _).ne_zero, ne_eq, not_false_eq_true, true_and]

/-- The roots of a monic `g ∈ 𝓞 F[X]` in `𝓞 M` and in `M` correspond. -/
noncomputable def relRootSetEquiv {g : (𝓞 F)[X]} (hg : g.Monic) :
    g.rootSet (𝓞 M) ≃ g.rootSet M where
  toFun a := ⟨(a.1 : M), (mem_rootSet_relRingOfIntegers_iff hg).1 a.2⟩
  invFun x := ⟨⟨x.1, isIntegral_int_of_aeval_eq_zero hg (mem_rootSet'.1 x.2).2⟩,
    (mem_rootSet_relRingOfIntegers_iff hg).2 x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- If `g` has `deg g` distinct roots in `M`, all of them lie in `𝓞 M`. -/
theorem card_aroots_relRingOfIntegers {g : (𝓞 F)[X]} (hg : g.Monic)
    (hsplit : Multiset.card (g.aroots M) = g.natDegree) (hnd : (g.aroots M).Nodup) :
    Multiset.card (g.aroots (𝓞 M)) = g.natDegree := by
  classical
  apply le_antisymm
  · calc Multiset.card (g.aroots (𝓞 M)) ≤ (g.map (algebraMap (𝓞 F) (𝓞 M))).natDegree :=
          card_roots' _
      _ = g.natDegree := hg.natDegree_map _
  · have hsub : (g.aroots M).toFinset ⊆ (g.aroots (𝓞 M)).toFinset.image (algebraMap (𝓞 M) M) := by
      intro x hx
      have hx' : x ∈ g.rootSet M := mem_rootSet_iff_mem_aroots.2 (Multiset.mem_toFinset.1 hx)
      set e := relRootSetEquiv (M := M) hg
      refine Finset.mem_image.2 ⟨(e.symm ⟨x, hx'⟩ : 𝓞 M), ?_, rfl⟩
      exact Multiset.mem_toFinset.2 (mem_rootSet_iff_mem_aroots.1 (e.symm ⟨x, hx'⟩).2)
    calc g.natDegree = (g.aroots M).toFinset.card := by
          rw [Multiset.toFinset_card_of_nodup hnd, hsplit]
      _ ≤ ((g.aroots (𝓞 M)).toFinset.image (algebraMap (𝓞 M) M)).card := Finset.card_le_card hsub
      _ ≤ (g.aroots (𝓞 M)).toFinset.card := Finset.card_image_le
      _ ≤ Multiset.card (g.aroots (𝓞 M)) := Multiset.toFinset_card_le _

/-- The roots of `g ∈ 𝓞 F[X]` and of its image in `F[X]` coincide. -/
theorem aroots_map_relRingOfIntegers (g : (𝓞 F)[X]) :
    (g.map (algebraMap (𝓞 F) F)).aroots M = g.aroots M :=
  aroots_map (S := F) (R := M) g

/-- Every nonzero prime of `𝓞 F` has a prime of `𝓞 M` above it. -/
theorem exists_prime_over_rel (𝔭 : Ideal (𝓞 F)) [𝔭.IsPrime] :
    ∃ Q : Ideal (𝓞 M), Q.IsPrime ∧ Q.under (𝓞 F) = 𝔭 := by
  obtain ⟨Q, -, hQ, hQu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 M) 𝔭 ⊥
    (by
      show Ideal.comap (algebraMap (𝓞 F) (𝓞 M)) ⊥ ≤ 𝔭
      rw [Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 M))]
      exact bot_le)
  exact ⟨Q, hQ, hQu⟩

theorem ne_bot_of_under_ne_bot {Q : Ideal (𝓞 M)} {𝔭 : Ideal (𝓞 F)}
    (hQu : Q.under (𝓞 F) = 𝔭) (h𝔭 : 𝔭 ≠ ⊥) : Q ≠ ⊥ := by
  rintro rfl
  apply h𝔭
  rw [← hQu]
  show Ideal.comap (algebraMap (𝓞 F) (𝓞 M)) ⊥ = ⊥
  exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 M))

end RelRoots

end GaloisGroups.E2E.NumberTheory
