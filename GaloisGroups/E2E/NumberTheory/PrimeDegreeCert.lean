import GaloisGroups.E2E.NumberTheory.NFRoots
import GaloisGroups.PrimeDegree

/-!
# Theorem C2 (1): a single prime certifies that the Galois group is not solvable

Paper reference: Theorem C2 (1), §6.5. Let `f ∈ ℤ[X]` be monic and irreducible of prime degree `p`,
and let `q ∤ disc f` be a prime with `2 ≤ #{x ∈ F_q : f(x) = 0} ≤ p - 1`. Then `Gal(f/ℚ)` is not
solvable.

The proof follows the paper: the roots of `f` in `F_q` are the reductions of the roots fixed by a
Frobenius element at a prime of `𝓞 L` above `q` (`card_frob_fixed`, with `L` the splitting field),
so that Frobenius element has between `2` and `p - 1` fixed points, and the repository's
`certificate_not_solvable'` (Galois' theorem on solvable groups of prime degree) applies to the
Galois group on labelled roots.
-/

open Polynomial NumberField

namespace GaloisGroups.E2E.NumberTheory

theorem under_bot_int (L : Type*) [Field L] [NumberField L] :
    (⊥ : Ideal (𝓞 L)).under ℤ = ⊥ :=
  Ideal.comap_bot_of_injective _ (algebraMap ℤ (𝓞 L)).injective_int

/-- Every rational prime `q` has a prime of `𝓞 L` above it. -/
theorem exists_prime_over_int (L : Type*) [Field L] [NumberField L] (q : ℕ) [hq : Fact q.Prime] :
    ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Q.under ℤ = Ideal.span {(q : ℤ)} := by
  haveI : (Ideal.span {(q : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hq.out.ne_zero)).2
      (Nat.prime_iff_prime_int.1 hq.out)
  obtain ⟨Q, -, hQ, hQu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 L)
    (Ideal.span {(q : ℤ)}) ⊥ (by rw [under_bot_int]; exact bot_le)
  exact ⟨Q, hQ, hQu⟩

theorem ne_bot_of_under_eq_span {L : Type*} [Field L] [NumberField L] {Q : Ideal (𝓞 L)} {q : ℕ}
    [hq : Fact q.Prime] (hQu : Q.under ℤ = Ideal.span {(q : ℤ)}) : Q ≠ ⊥ := by
  rintro rfl
  have h : (q : ℤ) ∈ (⊥ : Ideal (𝓞 L)).under ℤ := by rw [hQu]; exact Ideal.subset_span rfl
  rw [under_bot_int, Ideal.mem_bot] at h
  exact hq.out.ne_zero (by exact_mod_cast h)

/-- `q ∤ disc f` makes `f` separable over `ℚ`. -/
theorem separable_of_not_dvd_discr {f : ℤ[X]} (hf : f.Monic) {q : ℕ} (hq : ¬ (q : ℤ) ∣ f.discr) :
    (f.map (Int.castRingHom ℚ)).Separable :=
  separable_map_of_discr hf _ (by
    rw [eq_intCast, Int.cast_ne_zero]
    rintro h0
    exact hq (h0 ▸ dvd_zero _))

/-- **Frobenius on the roots over `ℚ` (G.29).** Let `f ∈ ℤ[X]` be monic and `q ∤ disc f` prime.
In every field `E` in which `f` splits, some element of `Gal(f/ℚ)` (a Frobenius element at a prime
above `q`) fixes exactly as many roots of `f` in `E` as `f` has roots in `F_q`. -/
theorem exists_gal_natCard_fixed {f : ℤ[X]} (hf : f.Monic) {q : ℕ} [Fact q.Prime]
    (hq : ¬ (q : ℤ) ∣ f.discr) (E : Type*) [Field E] [Algebra ℚ E]
    [Fact (((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ E)).Splits)] :
    ∃ g : (f.map (Int.castRingHom ℚ)).Gal,
      Nat.card {x : (f.map (Int.castRingHom ℚ)).rootSet E //
          Polynomial.Gal.galActionHom _ E g x = x} = Nat.card (f.rootSet (ZMod q)) := by
  set fQ := f.map (Int.castRingHom ℚ) with hfQ
  set L := fQ.SplittingField
  have hsep : fQ.Separable := separable_of_not_dvd_discr hf hq
  haveI : NumberField L := ⟨⟩
  haveI : IsGalois ℚ L := IsGalois.of_separable_splitting_field hsep
  haveI hfact : Fact ((fQ.map (algebraMap ℚ L)).Splits) := ⟨SplittingField.splits fQ⟩
  have hrootsL : f.aroots L = fQ.aroots L := (aroots_map_int f L).symm
  have hfQdeg : fQ.natDegree = f.natDegree := hf.natDegree_map _
  have hcardL : Multiset.card (f.aroots L) = f.natDegree := by
    rw [hrootsL, splits_iff_card_roots.1 hfact.out, natDegree_map, hfQdeg]
  have hnd : (f.aroots L).Nodup := by
    rw [hrootsL]; exact nodup_roots (hsep.map)
  have hsplit := card_aroots_ringOfIntegers hf hcardL hnd
  obtain ⟨Q, hQ, hQu⟩ := exists_prime_over_int L q
  haveI := hQ
  haveI : Finite (𝓞 L ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q (ne_bot_of_under_eq_span hQu)
  haveI := IsGaloisGroup.of_isFractionRing (L ≃ₐ[ℚ] L) ℤ (𝓞 L) ℚ L
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (L ≃ₐ[ℚ] L) Q
  have hdisc : f.discr ∉ Q.under ℤ := by
    rw [hQu, Ideal.mem_span_singleton]; exact hq
  have hnodup := nodup_map_mk_of_discr Q hf hsplit hdisc
  have hfix := card_frob_fixed Q hf hsplit hnodup hσ
  rw [natCard_rootSet_residue_int Q q hQu hf] at hfix
  set g : fQ.Gal := Polynomial.Gal.restrict fQ L σ
  have hπ : ∀ x : fQ.rootSet L, (Polynomial.Gal.galActionHom fQ L g x : L) = σ x := fun x =>
    Polynomial.Gal.galActionHom_restrict fQ L σ x
  let EL : f.rootSet (𝓞 L) ≃ fQ.rootSet L :=
    (rootSetRingOfIntegersEquiv (L := L) hf).trans
      (Equiv.subtypeEquivRight fun x => by rw [rootSet_map_int])
  have hEL : ∀ a, EL (rootPerm (L ≃ₐ[ℚ] L) f σ a) = Polynomial.Gal.galActionHom fQ L g (EL a) :=
    fun a => Subtype.ext (by rw [hπ]; rfl)
  have hEE : ∀ x, Polynomial.Gal.rootsEquivRoots fQ L E (Polynomial.Gal.galActionHom fQ L g x) =
      Polynomial.Gal.galActionHom fQ E g (Polynomial.Gal.rootsEquivRoots fQ L E x) := fun x =>
    (Polynomial.Gal.smul_rootsEquivRoots fQ L E g x).symm
  refine ⟨g, ?_⟩
  rw [← hfix, natCard_fixed_congr EL _ _ hEL,
    natCard_fixed_congr (Polynomial.Gal.rootsEquivRoots fQ L E) _ _ hEE]

/-- **Theorem C2 (1) and (2) on labelled roots.** Let `f ∈ ℤ[X]` be monic of prime degree `p`,
irreducible over `ℚ`, let `E` be a field in which `f` splits (for instance `ℂ`), and label the
roots of `f` in `E` by `ZMod p`. If a prime `q ∤ disc f` is a certificate
(`2 ≤ #{x ∈ F_q : f(x) = 0} ≤ p - 1`), then the Galois group on these labels is not solvable, and
under the CFSG dichotomy for prime degree (`PrimeDegreeDichotomy p`, [JZ23]) it contains `A_p`. -/
theorem certificate_labelled {p : ℕ} [Fact p.Prime] {f : ℤ[X]} (hf : f.Monic)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) {q : ℕ} [Fact q.Prime]
    (hq : ¬ (q : ℤ) ∣ f.discr)
    (h2 : 2 ≤ Nat.card (f.rootSet (ZMod q))) (hle : Nat.card (f.rootSet (ZMod q)) ≤ p - 1)
    (E : Type*) [Field E] [Algebra ℚ E]
    [Fact (((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ E)).Splits)]
    (e : (f.map (Int.castRingHom ℚ)).rootSet E ≃ ZMod p) :
    ¬ Group.IsSolvable ((Polynomial.Gal.galActionHom (f.map (Int.castRingHom ℚ)) E).range.map
        (Equiv.permCongrHom e).toMonoidHom) ∧
      (GaloisGroups.PrimeDegreeDichotomy p → alternatingGroup (ZMod p) ≤
        (Polynomial.Gal.galActionHom (f.map (Int.castRingHom ℚ)) E).range.map
          (Equiv.permCongrHom e).toMonoidHom) := by
  have hφ : ∀ (τ : (f.map (Int.castRingHom ℚ)).Gal) x, (Equiv.permCongrHom e).toMonoidHom
      (Polynomial.Gal.galActionHom (f.map (Int.castRingHom ℚ)) E τ) x = e (τ • e.symm x) :=
    fun τ x => rfl
  have hmem : ∀ τ : (f.map (Int.castRingHom ℚ)).Gal, (Equiv.permCongrHom e).toMonoidHom
      (Polynomial.Gal.galActionHom (f.map (Int.castRingHom ℚ)) E τ) ∈
        ((Polynomial.Gal.galActionHom (f.map (Int.castRingHom ℚ)) E).range.map
          (Equiv.permCongrHom e).toMonoidHom) := fun τ =>
    Subgroup.mem_map_of_mem _ ⟨τ, rfl⟩
  have htrans : ∀ x y : ZMod p, ∃ h ∈
      ((Polynomial.Gal.galActionHom (f.map (Int.castRingHom ℚ)) E).range.map
        (Equiv.permCongrHom e).toMonoidHom), h x = y := by
    intro x y
    haveI := Polynomial.Gal.galAction_isPretransitive (f.map (Int.castRingHom ℚ)) E hirr
    obtain ⟨τ, hτ⟩ :=
      MulAction.exists_smul_eq (f.map (Int.castRingHom ℚ)).Gal (e.symm x) (e.symm y)
    exact ⟨_, hmem τ, by rw [hφ, hτ, Equiv.apply_symm_apply]⟩
  obtain ⟨g, hg⟩ := exists_gal_natCard_fixed hf hq E
  have hfc : GaloisGroups.fixCount ((Equiv.permCongrHom e).toMonoidHom
      (Polynomial.Gal.galActionHom (f.map (Int.castRingHom ℚ)) E g)) =
        Nat.card (f.rootSet (ZMod q)) := by
    rw [GaloisGroups.fixCount, ← Nat.card_eq_fintype_card, ← hg]
    exact (natCard_fixed_congr e (Polynomial.Gal.galActionHom _ E g) _ (fun a => by
      rw [hφ, Equiv.symm_apply_apply]; rfl)).symm
  exact ⟨certificate_not_solvable' _ htrans (hmem g) (by omega) (by omega),
    fun hCFSG => certificate_alternating' hCFSG _ htrans (hmem g) (by omega) (by omega)⟩

/-- **Theorem C2 (1).** Let `f ∈ ℤ[X]` be monic of prime degree `p`, irreducible over `ℚ`, and let
`q ∤ disc f` be a prime such that `f` has between `2` and `p - 1` roots in `F_q`. Then the Galois
group of `f` over `ℚ` is not solvable. -/
theorem galois_not_solvable_of_certificate {p : ℕ} [Fact p.Prime] {f : ℤ[X]} (hf : f.Monic)
    (hdeg : f.natDegree = p) (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    {q : ℕ} [Fact q.Prime] (hq : ¬ (q : ℤ) ∣ f.discr)
    (h2 : 2 ≤ Nat.card (f.rootSet (ZMod q))) (hle : Nat.card (f.rootSet (ZMod q)) ≤ p - 1) :
    ¬ Group.IsSolvable (f.map (Int.castRingHom ℚ)).Gal := by
  set fQ := f.map (Int.castRingHom ℚ) with hfQ
  set L := fQ.SplittingField
  haveI hfact : Fact ((fQ.map (algebraMap ℚ L)).Splits) := ⟨SplittingField.splits fQ⟩
  have hcardR : Fintype.card (fQ.rootSet L) = Fintype.card (ZMod p) := by
    rw [card_rootSet_eq_natDegree hirr.separable hfact.out, hf.natDegree_map, hdeg, ZMod.card]
  intro hsol
  apply (certificate_labelled hf hirr hq h2 hle L (Fintype.equivOfCardEq hcardR)).1
  rw [MonoidHom.map_range]
  exact Group.isSolvable_of_surjective (MonoidHom.rangeRestrict_surjective _)

end GaloisGroups.E2E.NumberTheory