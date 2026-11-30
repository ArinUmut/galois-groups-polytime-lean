import GaloisGroups.E2E.NumberTheory.C2Count
import GaloisGroups.E2E.NumberTheory.C2Bridge
import GaloisGroups.E2E.NumberTheory.PrimeDegreeCert
import GaloisGroups.E2E.NumberTheory.Unramified
import GaloisGroups.PrimeDegreeAverage

/-!
# Theorem C2 (3) for an actual polynomial

Paper reference: Theorem C2 (3) and its proof (G.31). For `f ∈ ℤ[X]` monic irreducible of prime
degree `p` with splitting field `L` and group `G = Gal(L/ℚ)`, the `k`-point algebra (`k = 2, 3`)
is the product of the fixed fields `L^{H_j}` of the stabilizers `H_j` of representatives of the
`G`-orbits on injective `k`-tuples of roots. This file builds the `KPointCount` data of the towers
package from these fields and proves Theorem C2 (3).

* `natCard_fixed_of_frob`, `rootCountMod_eq_natCard`: the Frobenius element at
  `q ∤ disc f` fixes `#{roots of f in 𝔽_q}` roots.
-/

open Polynomial NumberField IntermediateField

open scoped Pointwise

namespace GaloisGroups.E2E.NumberTheory

section Aux

/-- The Frobenius element at a prime `Q` above `q ∤ disc f` fixes as many roots of `f` as `f`
has roots in `𝔽_q`. -/
theorem natCard_fixed_of_frob {f : ℤ[X]} (hf : f.Monic) {q : ℕ} [Fact q.Prime]
    (hq : ¬ (q : ℤ) ∣ f.discr) [Fact (((fQ f).map (algebraMap ℚ (fQ f).SplittingField)).Splits)]
    (Q : Ideal (𝓞 (fQ f).SplittingField)) [Q.IsPrime]
    (hQu : Q.under ℤ = Ideal.span {(q : ℤ)})
    (σ : (fQ f).SplittingField ≃ₐ[ℚ] (fQ f).SplittingField)
    (hσ : ∀ y : 𝓞 (fQ f).SplittingField, σ • y - y ^ q ∈ Q) :
    Nat.card {x : (fQ f).rootSet (fQ f).SplittingField //
        Polynomial.Gal.galActionHom _ _ (Polynomial.Gal.restrict _ _ σ) x = x} =
      Nat.card (f.rootSet (ZMod q)) := by
  set L := (fQ f).SplittingField
  have hsep : (fQ f).Separable := separable_of_not_dvd_discr hf hq
  haveI : NumberField L := ⟨⟩
  haveI : IsGalois ℚ L := IsGalois.of_separable_splitting_field hsep
  have hfact : Fact (((fQ f).map (algebraMap ℚ L)).Splits) := inferInstance
  have hrootsL : f.aroots L = (fQ f).aroots L := (aroots_map_int f L).symm
  have hfQdeg : (fQ f).natDegree = f.natDegree := hf.natDegree_map _
  have hcardL : Multiset.card (f.aroots L) = f.natDegree := by
    rw [hrootsL, splits_iff_card_roots.1 hfact.out, natDegree_map, hfQdeg]
  have hnd : (f.aroots L).Nodup := by
    rw [hrootsL]; exact nodup_roots (hsep.map)
  have hsplit := card_aroots_ringOfIntegers hf hcardL hnd
  haveI := IsGaloisGroup.of_isFractionRing (L ≃ₐ[ℚ] L) ℤ (𝓞 L) ℚ L
  have hcardq : Nat.card (ℤ ⧸ Q.under ℤ) = q := natCard_residue_int Q q hQu
  have hF : IsArithFrobAt ℤ σ Q := fun y => by rw [hcardq]; exact hσ y
  have hdisc : f.discr ∉ Q.under ℤ := by
    rw [hQu, Ideal.mem_span_singleton]; exact hq
  have hnodup := nodup_map_mk_of_discr Q hf hsplit hdisc
  have hfix := card_frob_fixed Q hf hsplit hnodup hF
  rw [natCard_rootSet_residue_int Q q hQu hf] at hfix
  have hπ : ∀ x : (fQ f).rootSet L,
      (Polynomial.Gal.galActionHom (fQ f) L (Polynomial.Gal.restrict (fQ f) L σ) x : L) = σ x :=
    fun x => Polynomial.Gal.galActionHom_restrict (fQ f) L σ x
  let EL : f.rootSet (𝓞 L) ≃ (fQ f).rootSet L :=
    (rootSetRingOfIntegersEquiv (L := L) hf).trans
      (Equiv.subtypeEquivRight fun x => by rw [rootSet_map_int])
  have hEL : ∀ a, EL (rootPerm (L ≃ₐ[ℚ] L) f σ a) =
      Polynomial.Gal.galActionHom (fQ f) L (Polynomial.Gal.restrict (fQ f) L σ) (EL a) :=
    fun a => Subtype.ext (by rw [hπ]; rfl)
  rw [← hfix, natCard_fixed_congr EL _ _ hEL]

theorem rootCountMod_eq_natCard (f : ℤ[X]) (q : ℕ) [Fact q.Prime] :
    rootCountMod f q = Nat.card (f.rootSet (ZMod q)) := by
  rw [rootCountMod, Polynomial.rootSet_def, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Polynomial.aroots, algebraMap_int_eq]

/-- **`|disc f| ≥ 2`** when the splitting field is not `ℚ`: a prime dividing `disc L` divides
`disc f`, and `|disc L| > 2` by Minkowski. -/
theorem two_le_natAbs_discr {f : ℤ[X]} (hf : f.Monic) (hpos : 0 < f.natDegree)
    (hsep : (fQ f).Separable) (hL : 1 < Module.finrank ℚ (fQ f).SplittingField) :
    2 ≤ f.discr.natAbs := by
  set L := (fQ f).SplittingField
  haveI : NumberField L := ⟨⟩
  haveI : IsGalois ℚ L := IsGalois.of_separable_splitting_field hsep
  have hd : f.discr ≠ 0 := by
    have := discr_map_ne_zero_of_separable hf (Int.castRingHom ℚ) hsep hpos
    intro h; apply this; rw [h, map_zero]
  by_contra hlt
  have h1 : f.discr.natAbs = 1 := by
    have := Int.natAbs_ne_zero.2 hd
    omega
  have hnd : ∀ q : ℕ, q.Prime → ¬ (q : ℤ) ∣ NumberField.discr L := by
    intro q hq
    apply not_dvd_discr_of_not_dvd_discr_poly L hf (splittingField_aroots_card hf)
      (splittingField_aroots_nodup hsep) (fun σ h => splittingField_faithful σ h) hq
    intro hdvd
    have := Int.natAbs_dvd_natAbs.2 hdvd
    rw [h1, Int.natAbs_natCast] at this
    exact hq.one_lt.ne' (Nat.dvd_one.1 this)
  have hone : (NumberField.discr L).natAbs = 1 := by
    rw [Nat.eq_one_iff_not_exists_prime_dvd]
    intro q hq hdvd
    exact hnd q hq (Int.natCast_dvd.2 hdvd)
  have := NumberField.abs_discr_gt_two hL
  rw [← Int.natCast_natAbs, hone] at this
  norm_num at this

theorem descFactorial_fixCount_eq {p : ℕ} [Fact p.Prime] (g : Equiv.Perm (ZMod p)) (k : ℕ) :
    (GaloisGroups.fixCount g).descFactorial k = Nat.card {t : Fin k ↪ ZMod p // g • t = t} := by
  classical
  rw [GaloisGroups.card_fixed_embeddings]
  congr 1
  rw [GaloisGroups.fixCount, GaloisGroups.numFixedPoints, Fintype.card_subtype]
  rfl

end Aux

section Build

open MulAction

variable {f : ℤ[X]} {p : ℕ} [Fact p.Prime]

/-- **The `k`-point data of `f`.** For a homomorphism `ρ : Gal(L/ℚ) → Sym(ℤ/p)` (the action on
the labelled roots) and Frobenius elements `σ q` at primes `𝔓 q ∋ q` unramified for `q ∤ D`, the
fixed fields `L^{H_j}` of the stabilizers `H_j` of representatives of the orbits on injective
`k`-tuples form a `KPointCount` for `G = ρ(Gal(L/ℚ))` and `Frob q = ρ(σ q)`, with components
inside `L`. -/
theorem exists_kPointFieldsIn (hsep : (fQ f).Separable)
    (ρ : ((fQ f).SplittingField ≃ₐ[ℚ] (fQ f).SplittingField) →* Equiv.Perm (ZMod p))
    {D : ℕ} (hD : D ≠ 0)
    (𝔓 : ℕ → Ideal (𝓞 (fQ f).SplittingField))
    (σ : ℕ → ((fQ f).SplittingField ≃ₐ[ℚ] (fQ f).SplittingField))
    (h𝔓 : ∀ q, q.Prime → (𝔓 q).IsMaximal ∧ 𝔓 q ≠ ⊥ ∧ (q : 𝓞 (fQ f).SplittingField) ∈ 𝔓 q)
    (hσ : ∀ q, q.Prime → ¬ q ∣ D → ∀ y : 𝓞 (fQ f).SplittingField, σ q • y - y ^ q ∈ 𝔓 q)
    (hunr : ∀ q, q.Prime → ¬ q ∣ D → ∀ P : Ideal (𝓞 (fQ f).SplittingField), P.IsPrime →
      (q : 𝓞 (fQ f).SplittingField) ∈ P → P.ramificationIdx ℤ = 1)
    (k : ℕ) (hk : k ≤ 3) :
    ∃ T : GaloisGroups.KPointCount ρ.range (fun q => ρ (σ q)) D k,
      Nonempty (KPointFieldsIn f T) := by
  classical
  set L := (fQ f).SplittingField
  haveI : IsGalois ℚ L := IsGalois.of_separable_splitting_field hsep
  letI : MulAction (L ≃ₐ[ℚ] L) (Fin k ↪ ZMod p) := MulAction.compHom _ ρ
  letI hJ : Fintype (Quotient (orbitRel (L ≃ₐ[ℚ] L) (Fin k ↪ ZMod p))) := Fintype.ofFinite _
  let H : Quotient (orbitRel (L ≃ₐ[ℚ] L) (Fin k ↪ ZMod p)) → Subgroup (L ≃ₐ[ℚ] L) :=
    fun j => stabilizer (L ≃ₐ[ℚ] L) j.out
  have horb : ∀ a b : Fin k ↪ ZMod p,
      a ∈ orbit (L ≃ₐ[ℚ] L) b ↔ a ∈ orbit ρ.range b := fun a b => by
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨⟨ρ g, g, rfl⟩, hg⟩
    · rintro ⟨⟨_, g, rfl⟩, hg⟩
      exact ⟨g, hg⟩
  have hdeg : ∀ j, Module.finrank ℚ (fixedField (H j)) ≤ p ^ 3 := fun j => by
    rw [finrank_fixedField_eq_index, index_stabilizer]
    calc (orbit (L ≃ₐ[ℚ] L) j.out).ncard ≤ Nat.card (Fin k ↪ ZMod p) := Set.ncard_le_card _
      _ = p.descFactorial k := by
          rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin, ZMod.card]
      _ ≤ p ^ k := Nat.descFactorial_le_pow p k
      _ ≤ p ^ 3 := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hk
  have hfix : ∀ q, ((GaloisGroups.fixCount (ρ (σ q))).descFactorial k : ℝ) =
      ∑ j, (Nat.card {c : (L ≃ₐ[ℚ] L) ⧸ H j // σ q • c = c} : ℝ) := fun q => by
    rw [descFactorial_fixCount_eq]
    have := natCard_fixed_eq_sum_orbits (Γ := L ≃ₐ[ℚ] L) (X := Fin k ↪ ZMod p) (σ q)
    exact_mod_cast this
  let T : GaloisGroups.KPointCount ρ.range (fun q => ρ (σ q)) D k :=
    { J := Quotient (orbitRel (L ≃ₐ[ℚ] L) (Fin k ↪ ZMod p))
      fin := hJ
      card_J := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
        exact Nat.card_congr (Quotient.congr (Equiv.refl _) fun a b => horb a b)
      deg := fun j => Module.finrank ℚ (fixedField (H j))
      deg_le := hdeg
      logDisc := fun j => Real.log (absDisc (fixedField (H j)))
      count := fun j x => ({𝔭 : Ideal (𝓞 (fixedField (H j))) |
        𝔭.IsMaximal ∧ 𝔭 ≠ ⊥ ∧ (Ideal.absNorm 𝔭 : ℝ) ≤ x}.ncard : ℝ)
      sum_approx := by
        intro x hx
        have hx0 : (0 : ℝ) ≤ x := by linarith
        unfold GaloisGroups.primeSum
        rw [Finset.sum_congr rfl fun q _ => hfix q, Finset.sum_comm, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        exact abs_sum_fixed_sub_primeCount_le (H j) hD 𝔓 σ h𝔓 hσ hunr hx0 }
  exact ⟨T, ⟨{ M := fun j => fixedField (H j)
               deg_eq := fun j => rfl
               logDisc_eq := fun j => rfl
               count_eq := fun j x => rfl
               alg := fun j => inferInstance }⟩⟩

end Build

section Theorem

/-- **Theorem C2 (3)**, with the constant chosen after `δ`. The interface states [FSW26] (a) with
a constant `c₁` that may depend on `δ` (`FSWChebotarev`), so the exponent constant `C` of the
certificate bound depends on `δ` here; `C2Spec` quantifies `C` before `δ`. -/
def C2SpecDelta : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → QRH δ → AnalyticLiterature → ∃ C : ℝ,
    ∀ (f : ℤ[X]) (ℓ : Labelling f), f.Monic → Irreducible f → f.natDegree.Prime →
      ¬ Group.IsSolvable (GalLab f ℓ) →
        ∃ (q : ℕ) (_ : Fact q.Prime), ¬ (q : ℤ) ∣ f.discr ∧ 2 ≤ rootCountMod f q ∧
          rootCountMod f q ≤ f.natDegree - 1 ∧
          (q : ℝ) ≤ (δ⁻¹ * f.natDegree * Real.log |(f.discr : ℝ)|) ^ (C / δ)

open MulAction in
/-- **From the certificate count to an actual `f`.** If the count of `certC2_of_literature` holds
with the exponent constant `C`, then every monic irreducible `f ∈ ℤ[X]` of prime degree with
non-solvable Galois group has a certificate `q ∤ disc f`, `2 ≤ #{roots in 𝔽_q} ≤ p - 1`,
`q ≤ (δ^{-1} p log |disc f|)^{C/δ}`. -/
theorem c2_of_cert {δ C : ℝ}
    (hC : ∀ (p : ℕ) [Fact p.Prime] (f : ℤ[X]), f.Monic → f.natDegree = p →
      ∀ (G : Subgroup (Equiv.Perm (ZMod p))), (∀ x y : ZMod p, ∃ g ∈ G, g x = y) →
      ¬ Group.IsSolvable G → ∀ (Frob : ℕ → Equiv.Perm (ZMod p)) (D : ℕ), D = f.discr.natAbs →
      2 ≤ D → ∀ (T2 : GaloisGroups.KPointCount G Frob D 2)
        (T3 : GaloisGroups.KPointCount G Frob D 3),
      KPointFieldsIn f T2 → KPointFieldsIn f T3 →
        ∃ q, q.Prime ∧ ¬ q ∣ D ∧ (q : ℝ) ≤ ((p : ℝ) * Real.log D / δ) ^ (C / δ) ∧
          2 ≤ GaloisGroups.fixCount (Frob q) ∧ GaloisGroups.fixCount (Frob q) ≤ p - 1)
    (f : ℤ[X]) (ℓ : Labelling f) (hf : f.Monic) (hirr : Irreducible f)
    (hprime : f.natDegree.Prime) (hns : ¬ Group.IsSolvable (GalLab f ℓ)) :
    ∃ (q : ℕ) (_ : Fact q.Prime), ¬ (q : ℤ) ∣ f.discr ∧ 2 ≤ rootCountMod f q ∧
      rootCountMod f q ≤ f.natDegree - 1 ∧
      (q : ℝ) ≤ (δ⁻¹ * f.natDegree * Real.log |(f.discr : ℝ)|) ^ (C / δ) := by
  classical
  haveI : Fact f.natDegree.Prime := ⟨hprime⟩
  have hirrQ : Irreducible (fQ f) := by
    have := (hf.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 hirr
    rwa [algebraMap_int_eq] at this
  have hsep : (fQ f).Separable := hirrQ.separable
  set L := (fQ f).SplittingField
  haveI : NumberField L := ⟨⟩
  haveI : IsGalois ℚ L := IsGalois.of_separable_splitting_field hsep
  haveI hfact : Fact (((fQ f).map (algebraMap ℚ L)).Splits) := ⟨SplittingField.splits _⟩
  have hcardR : Fintype.card ((fQ f).rootSet L) = Fintype.card (ZMod f.natDegree) := by
    rw [card_rootSet_eq_natDegree hsep hfact.out, hf.natDegree_map, ZMod.card]
  set e := Fintype.equivOfCardEq hcardR
  set ρ0 : (fQ f).Gal →* Equiv.Perm (ZMod f.natDegree) :=
    (Equiv.permCongrHom e).toMonoidHom.comp (Polynomial.Gal.galActionHom (fQ f) L)
  set ρ : (L ≃ₐ[ℚ] L) →* Equiv.Perm (ZMod f.natDegree) :=
    ρ0.comp (Polynomial.Gal.restrict (fQ f) L)
  have hρ : ∀ (τ : (fQ f).Gal) x, ρ0 τ x = e (Polynomial.Gal.galActionHom (fQ f) L τ (e.symm x)) :=
    fun τ x => rfl
  have hrange : ρ.range = ρ0.range := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 (Polynomial.Gal.restrict_surjective _ _),
      ← MonoidHom.range_eq_map]
  have hsolGal : ¬ Group.IsSolvable (fQ f).Gal := fun h =>
    hns (solvable_of_surjective (galLabEquiv ℓ).surjective)
  have hinj : Function.Injective ρ0 :=
    (Equiv.permCongrHom e).injective.comp (Polynomial.Gal.galActionHom_injective _ _)
  have hns' : ¬ Group.IsSolvable ρ.range := by
    intro hsol
    rw [hrange] at hsol
    exact hsolGal (solvable_of_solvable_injective (MonoidHom.rangeRestrict_injective_iff.2 hinj))
  have htrans : ∀ x y : ZMod f.natDegree, ∃ g ∈ ρ.range, g x = y := by
    intro x y
    haveI := Polynomial.Gal.galAction_isPretransitive (fQ f) L hirrQ
    obtain ⟨τ, hτ⟩ := exists_smul_eq (fQ f).Gal (e.symm x) (e.symm y)
    refine ⟨ρ0 τ, hrange ▸ ⟨τ, rfl⟩, ?_⟩
    rw [hρ]
    exact (congrArg e hτ).trans (e.apply_symm_apply y)
  -- the discriminant
  set D := f.discr.natAbs with hDdef
  have hL : 1 < Module.finrank ℚ L := by
    rw [← Polynomial.Gal.card_of_separable hsep]
    by_contra hle
    haveI : Subsingleton (fQ f).Gal :=
      (Finite.card_le_one_iff_subsingleton).1 (by omega)
    exact hsolGal inferInstance
  have hD2 : 2 ≤ D := two_le_natAbs_discr hf hprime.pos hsep hL
  have hdvd : ∀ q : ℕ, ¬ q ∣ D → ¬ (q : ℤ) ∣ f.discr := fun q h h' => h (Int.natCast_dvd.1 h')
  -- Frobenius elements
  have hex : ∀ q : ℕ, ∃ (P : Ideal (𝓞 L)) (τ : L ≃ₐ[ℚ] L), q.Prime →
      P.IsMaximal ∧ P ≠ ⊥ ∧ (q : 𝓞 L) ∈ P ∧ P.under ℤ = Ideal.span {(q : ℤ)} ∧
        ∀ y : 𝓞 L, τ • y - y ^ q ∈ P := by
    intro q
    by_cases hq : q.Prime
    · haveI : Fact q.Prime := ⟨hq⟩
      haveI : NeZero q := ⟨hq.ne_zero⟩
      obtain ⟨Q, hQ, hQu⟩ := exists_prime_over_int L q
      haveI := hQ
      have hne := ne_bot_of_under_eq_span hQu
      haveI : Finite (𝓞 L ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q hne
      haveI := IsGaloisGroup.of_isFractionRing (L ≃ₐ[ℚ] L) ℤ (𝓞 L) ℚ L
      obtain ⟨τ, hτ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (L ≃ₐ[ℚ] L) Q
      have hcard : Nat.card (ℤ ⧸ Q.under ℤ) = q := natCard_residue_int Q q hQu
      refine ⟨Q, τ, fun _ => ⟨hQ.isMaximal hne, hne, ?_, hQu, fun y => ?_⟩⟩
      · have : (q : ℤ) ∈ Q.under ℤ := by rw [hQu]; exact Ideal.subset_span rfl
        rw [Ideal.under, Ideal.mem_comap, map_natCast] at this
        exact this
      · have := hτ y
        rwa [hcard] at this
    · exact ⟨⊥, 1, fun h => absurd h hq⟩
  choose P τ hPτ using hex
  have h𝔓 : ∀ q, q.Prime → (P q).IsMaximal ∧ P q ≠ ⊥ ∧ (q : 𝓞 L) ∈ P q := fun q hq =>
    ⟨(hPτ q hq).1, (hPτ q hq).2.1, (hPτ q hq).2.2.1⟩
  have hσ : ∀ q, q.Prime → ¬ q ∣ D → ∀ y : 𝓞 L, τ q • y - y ^ q ∈ P q := fun q hq _ =>
    (hPτ q hq).2.2.2.2
  have hunr : ∀ q, q.Prime → ¬ q ∣ D → ∀ Q : Ideal (𝓞 L), Q.IsPrime → (q : 𝓞 L) ∈ Q →
      Q.ramificationIdx ℤ = 1 := fun q hq hqD Q hQ hmem => by
    haveI := hQ
    exact ramificationIdx_eq_one_of_not_dvd_discr hf (splittingField_aroots_card hf)
      (splittingField_aroots_nodup hsep) (fun σ h => splittingField_faithful σ h) hq
      (hdvd q hqD) Q hmem
  have hD0 : D ≠ 0 := by omega
  obtain ⟨T2, ⟨F2⟩⟩ := exists_kPointFieldsIn hsep ρ hD0 P τ h𝔓 hσ hunr 2 (by norm_num)
  obtain ⟨T3, ⟨F3⟩⟩ := exists_kPointFieldsIn hsep ρ hD0 P τ h𝔓 hσ hunr 3 le_rfl
  obtain ⟨q, hq, hqD, hbound, h2, hle⟩ := hC f.natDegree f hf rfl ρ.range htrans hns'
    (fun q => ρ (τ q)) D rfl hD2 T2 T3 F2 F3
  haveI : Fact q.Prime := ⟨hq⟩
  obtain ⟨hmax, -, -, hu, hfrob⟩ := hPτ q hq
  haveI := hmax.isPrime
  have hdisc := hdvd q hqD
  have hnat := natCard_fixed_of_frob hf hdisc (P q) hu (τ q) hfrob
  have hfc : GaloisGroups.fixCount (ρ (τ q)) = rootCountMod f q := by
    rw [rootCountMod_eq_natCard, ← hnat, GaloisGroups.fixCount, ← Nat.card_eq_fintype_card]
    exact (natCard_fixed_congr e _ _ (fun a => by
      show e _ = ρ0 _ (e a)
      rw [hρ, Equiv.symm_apply_apply])).symm
  refine ⟨q, ⟨hq⟩, hdisc, hfc ▸ h2, hfc ▸ hle, ?_⟩
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, ← hDdef]
  convert hbound using 2
  ring

/-- **Theorem C2 (3)** (`C2SpecDelta`). -/
theorem c2SpecDelta : C2SpecDelta := fun δ hδ0 hδ hQRH hlit => by
  obtain ⟨C, hC⟩ := certC2_of_literature hδ0 hδ hQRH hlit
  exact ⟨C, fun f ℓ hf hirr hprime hns => c2_of_cert hC f ℓ hf hirr hprime hns⟩

/-- [FSW26] (a) with one constant `c₁` for all `δ ∈ (0, 1/2]`, as [FSW26] states it. -/
def FSWUniform : Prop := ∃ c₁ : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → FSWPartA δ c₁

/-- **`C2Spec`** under `FSWUniform`: the exponent constant depends only on `c₁`. -/
theorem c2Spec_of_uniform (hU : FSWUniform) : C2Spec := by
  obtain ⟨c, hc⟩ := hU
  exact ⟨((7 + 7 + 4 + 8 * (⌈4 * (2 * (max c 1 + 2))⌉₊ + (7 + 7) + 4) : ℕ) : ℝ),
    fun δ hδ0 hδ hQRH hlit f ℓ hf hirr hprime hns =>
      c2_of_cert (certC2_of_constant hδ0 hδ hQRH hlit.serre (le_max_right c 1)
        (fswComponents_of_partA hδ0 (hc δ hδ0 hδ))) f ℓ hf hirr hprime hns⟩

end Theorem

end GaloisGroups.E2E.NumberTheory