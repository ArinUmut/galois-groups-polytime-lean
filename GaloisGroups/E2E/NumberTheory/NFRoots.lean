import GaloisGroups.E2E.NumberTheory.Reduction

/-!
# Roots of monic integral polynomials in rings of integers

For a number field `L` and a monic `f : ℤ[X]`, the roots of `f` in `L` are algebraic integers, so
the roots of `f` in `𝓞 L` and in `L` correspond, compatibly with the action of `Gal(L/ℚ)`. When
`f` splits in `L` with distinct roots, all `deg f` roots lie in `𝓞 L`; this is the hypothesis
`hsplit` of `FrobCycle` and `Reduction` for `S = 𝓞 L`.

Paper reference: §2.3 of the plan ("roots of the monic integral `f` lie in `𝓞 L`"), used in
D.22, E.5, G.29.
-/

open Polynomial NumberField

namespace GaloisGroups.E2E.NumberTheory

section IntegralRoots

variable {L : Type*} [Field L] [NumberField L]

theorem isIntegral_of_aeval_eq_zero {f : ℤ[X]} (hf : f.Monic) {x : L} (hx : aeval x f = 0) :
    IsIntegral ℤ x :=
  ⟨f, hf, by rwa [← aeval_def]⟩

theorem aeval_coe_ringOfIntegers (f : ℤ[X]) (a : 𝓞 L) :
    aeval (a : L) f = ((aeval a f : 𝓞 L) : L) :=
  Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ (𝓞 L) L) a f

theorem coe_ringOfIntegers_eq_zero_iff (a : 𝓞 L) : (a : L) = 0 ↔ a = 0 :=
  map_eq_zero_iff (algebraMap (𝓞 L) L) (IsFractionRing.injective (𝓞 L) L)

theorem mem_rootSet_ringOfIntegers_iff {f : ℤ[X]} (hf : f.Monic) {a : 𝓞 L} :
    a ∈ f.rootSet (𝓞 L) ↔ (a : L) ∈ f.rootSet L := by
  rw [mem_rootSet', mem_rootSet', aeval_coe_ringOfIntegers, coe_ringOfIntegers_eq_zero_iff]
  simp only [(hf.map _).ne_zero, ne_eq, not_false_eq_true, true_and]

/-- The roots of a monic `f : ℤ[X]` in `𝓞 L` and in `L` correspond. -/
noncomputable def rootSetRingOfIntegersEquiv {f : ℤ[X]} (hf : f.Monic) :
    f.rootSet (𝓞 L) ≃ f.rootSet L where
  toFun a := ⟨(a.1 : L), (mem_rootSet_ringOfIntegers_iff hf).1 a.2⟩
  invFun x := ⟨⟨x.1, isIntegral_of_aeval_eq_zero hf (mem_rootSet'.1 x.2).2⟩,
    (mem_rootSet_ringOfIntegers_iff hf).2 x.2⟩
  left_inv a := rfl
  right_inv x := rfl

@[simp] theorem rootSetRingOfIntegersEquiv_coe {f : ℤ[X]} (hf : f.Monic) (a : f.rootSet (𝓞 L)) :
    (rootSetRingOfIntegersEquiv hf a : L) = ((a : 𝓞 L) : L) := rfl

/-- If `f` has `deg f` distinct roots in `L`, all of them lie in `𝓞 L`. -/
theorem card_aroots_ringOfIntegers {f : ℤ[X]} (hf : f.Monic)
    (hsplit : Multiset.card (f.aroots L) = f.natDegree) (hnd : (f.aroots L).Nodup) :
    Multiset.card (f.aroots (𝓞 L)) = f.natDegree := by
  classical
  apply le_antisymm
  · calc Multiset.card (f.aroots (𝓞 L)) ≤ (f.map (algebraMap ℤ (𝓞 L))).natDegree :=
          card_roots' _
      _ = f.natDegree := hf.natDegree_map _
  · have hsub : (f.aroots L).toFinset ⊆ (f.aroots (𝓞 L)).toFinset.image (algebraMap (𝓞 L) L) := by
      intro x hx
      have hx' : x ∈ f.rootSet L := mem_rootSet_iff_mem_aroots.2 (Multiset.mem_toFinset.1 hx)
      set e := rootSetRingOfIntegersEquiv (L := L) hf
      refine Finset.mem_image.2 ⟨(e.symm ⟨x, hx'⟩ : 𝓞 L), ?_, rfl⟩
      exact Multiset.mem_toFinset.2 (mem_rootSet_iff_mem_aroots.1 (e.symm ⟨x, hx'⟩).2)
    calc f.natDegree = (f.aroots L).toFinset.card := by
          rw [Multiset.toFinset_card_of_nodup hnd, hsplit]
      _ ≤ ((f.aroots (𝓞 L)).toFinset.image (algebraMap (𝓞 L) L)).card := Finset.card_le_card hsub
      _ ≤ (f.aroots (𝓞 L)).toFinset.card := Finset.card_image_le
      _ ≤ Multiset.card (f.aroots (𝓞 L)) := Multiset.toFinset_card_le _

variable {G : Type*} [Group G] [MulSemiringAction G L]

theorem coe_smul_ringOfIntegers (g : G) (a : 𝓞 L) : ((g • a : 𝓞 L) : L) = g • (a : L) := rfl

/-- The correspondence of roots commutes with the action of `G`. -/
theorem rootSetRingOfIntegersEquiv_rootPerm {f : ℤ[X]} (hf : f.Monic) (g : G)
    (a : f.rootSet (𝓞 L)) :
    rootSetRingOfIntegersEquiv hf (rootPerm G f g a) =
      rootPerm G f g (rootSetRingOfIntegersEquiv hf a) := rfl

end IntegralRoots

/-- The roots of `f : ℤ[X]` and of its image in `ℚ[X]` coincide. -/
theorem rootSet_map_int (f : ℤ[X]) (L : Type*) [Field L] [CharZero L] :
    (f.map (Int.castRingHom ℚ)).rootSet L = f.rootSet L := by
  classical
  rw [rootSet_def, rootSet_def, show Int.castRingHom ℚ = algebraMap ℤ ℚ from RingHom.ext_int _ _,
    aroots_map]

/-- The roots of  : ℤ[X] and of its image in ℚ[X], as multisets. -/
theorem aroots_map_int (f : ℤ[X]) (K : Type*) [Field K] [CharZero K] :
    (f.map (Int.castRingHom ℚ)).aroots K = f.aroots K := by
  rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from RingHom.ext_int _ _, aroots_map]

section Transport

variable {R A B : Type*} [CommRing R] [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
  [Algebra R A] [Algebra R B]

/-- An `R`-algebra isomorphism of domains identifies the roots of a monic `f : R[X]`. -/
noncomputable def rootSetAlgEquiv {f : R[X]} (hf : f.Monic) (e : A ≃ₐ[R] B) :
    f.rootSet A ≃ f.rootSet B where
  toFun x := ⟨e x, by
    rw [mem_rootSet']
    exact ⟨(hf.map _).ne_zero, by
      rw [show e (x : A) = e.toAlgHom x from rfl, Polynomial.aeval_algHom_apply,
        (mem_rootSet'.1 x.2).2, map_zero]⟩⟩
  invFun y := ⟨e.symm y, by
    rw [mem_rootSet']
    exact ⟨(hf.map _).ne_zero, by
      rw [show e.symm (y : B) = e.symm.toAlgHom y from rfl, Polynomial.aeval_algHom_apply,
        (mem_rootSet'.1 y.2).2, map_zero]⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)

end Transport

section ResidueInt

variable {S : Type*} [CommRing S] [Algebra ℤ S]

/-- The residue ring `ℤ ⧸ (Q ∩ ℤ)` at a prime over `q` is `ZMod q`, as a `ℤ`-algebra. -/
noncomputable def residueIntAlgEquiv (Q : Ideal S) (q : ℕ)
    (hQ : Q.under ℤ = Ideal.span {(q : ℤ)}) : (ℤ ⧸ Q.under ℤ) ≃ₐ[ℤ] ZMod q :=
  AlgEquiv.ofRingEquiv (f := (Ideal.quotEquivOfEq hQ).trans (Int.quotientSpanNatEquivZMod q))
    (fun x => by simp)

theorem natCard_residue_int (Q : Ideal S) (q : ℕ) [NeZero q]
    (hQ : Q.under ℤ = Ideal.span {(q : ℤ)}) : Nat.card (ℤ ⧸ Q.under ℤ) = q := by
  rw [Nat.card_congr (residueIntAlgEquiv Q q hQ).toEquiv, Nat.card_eq_fintype_card, ZMod.card]

theorem natCard_rootSet_residue_int (Q : Ideal S) [Q.IsPrime] (q : ℕ) [Fact q.Prime]
    (hQ : Q.under ℤ = Ideal.span {(q : ℤ)}) {f : ℤ[X]} (hf : f.Monic) :
    Nat.card (f.rootSet (ℤ ⧸ Q.under ℤ)) = Nat.card (f.rootSet (ZMod q)) := by
  exact Nat.card_congr (rootSetAlgEquiv hf (residueIntAlgEquiv Q q hQ))

end ResidueInt

end GaloisGroups.E2E.NumberTheory
