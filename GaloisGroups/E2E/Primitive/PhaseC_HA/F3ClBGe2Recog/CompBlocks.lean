import Mathlib
import GaloisGroups.E2E.Core.Basic
import GaloisGroups.E2E.Core.LandauProg
import GaloisGroups.E2E.Core.Primitivity
import GaloisGroups.E2E.Core.TransTest
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Prog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldLinAlg
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldSound
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundBlocks
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompPolarBase

/-!
# Stage 3 Completeness Part 5: Projective Block Systems, Higman Primitivity, and C₃ Subfield Check

Proves:
1. `c2_galLab_resolvent_eq`: exact identification `GalLab H (labelOfProd hv hH) = im(GalLab f ℓ)`
   for `lemmaBResolventsP` via `AlgEquiv.liftNormal` on `Core.rootField (fQ f) ℂ`;
2. `c2_irreducible_of_galLab_trans`: monic separable `H` with transitive `GalLab H ℓH` is
   irreducible and `(Core.factorQP H).run O = [H]`;
3. `c2BuildProjBlocksAux_complete`: completeness of `c2BuildProjBlocksAux` on both `saQ` and `saBig`;
4. `c2CheckG0PrimOnProj_complete`: Higman connectivity completeness from `IsPreprimitive`;
5. `c2CheckC3SubfieldP_complete`: completeness of `c2CheckC3SubfieldP` (both `k = 1` and `k > 1`)
   and `(Core.landauLabP hBig aBig (hBig.natDegree ^ 8)).run O = none`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Polynomial Pointwise
open IntermediateField Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

/-! ### Section 1: Exact Galois group and irreducibility of `lemmaBResolventsP` -/

/-- Exact Galois group of the resolvent returned by `lemmaBResolventsP`: `GalLab H ℓH` equals
the image of `GalLab f ℓ` acting on `parts` via `permOnTupleBlocks`. -/
lemma c2_galLab_resolvent_eq {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) {t : ℕ}
    {O_orb : List (Fin t ↪ Fin f.natDegree)} {parts : List (List (Fin t ↪ Fin f.natDegree))}
    (hsys : IsTupleBlockSystem O_orb parts (GalLab f ℓ))
    {c₀ : ℕ} {c₁ : ℤ} {H : ℤ[X]} {b : List (ℚ × ℚ)}
    (hres : (lemmaBResolventsP f a t O_orb parts).run O = some (c₀, c₁, H, b)) :
    let E : Fin parts.length → SLP f.natDegree := fun i =>
      blockSymSLP f.natDegree t c₀ c₁ (parts.get i)
    ∃ (hv : Function.Injective (fun i => slpVal ℓ (E i)))
      (hH : H.map (Int.castRingHom ℂ) = ∏ i, (Polynomial.X - Polynomial.C (slpVal ℓ (E i)))),
      H.Monic ∧ (fQ H).Separable ∧ H.natDegree = parts.length ∧
      LabelledBy (fQ H) b (labelOfProd hv hH) ∧
      ∀ σ : Perm (Fin H.natDegree),
        σ ∈ GalLab H (labelOfProd hv hH) ↔
          ∃ (π : Perm (Fin f.natDegree)) (hπ : π ∈ GalLab f ℓ),
            σ = Equiv.permCongr (finCongr (natDegree_of_prod hH)).symm
              (permOnTupleBlocks hsys.1 hsys.2.2.2.1 π (hsys.2.2.2.2 π hπ)
                (hsys.2.2.2.2 π⁻¹ ((GalLab f ℓ).inv_mem hπ))) := by
  classical
  intro E
  obtain ⟨hv, hH, hmon, hsep, hdeg, _, hlab⟩ := lemmaBResolventsP_sound hO hg hsys hres
  obtain ⟨hv', hH', hhom⟩ := lemmaBResolventsP_galois_hom hO hg hsys hres
  have hℓ_eq : labelOfProd hv hH = labelOfProd hv' hH' := Equiv.ext fun _ => Subtype.ext rfl
  refine ⟨hv, hH, hmon, hsep, hdeg, hlab, fun σ => ⟨fun hσ => ?_, ?_⟩⟩
  · -- Reverse direction: lift `φH : R_H ≃ₐ[ℚ] R_H` to `φf : R_f ≃ₐ[ℚ] R_f`!
    let R_f := Core.rootField (fQ f) ℂ
    let R_H := Core.rootField (fQ H) ℂ
    haveI : Fact (((fQ H).map (algebraMap ℚ ℂ)).Splits) := fact_splits_complex' _
    haveI : Fact (((fQ f).map (algebraMap ℚ ℂ)).Splits) := fact_splits_complex' _
    have haeval_mem : ∀ P : MvPolynomial (Fin f.natDegree) ℚ,
        MvPolynomial.aeval (fun k => (ℓ k : ℂ)) P ∈ R_f := fun P => by
      induction P using MvPolynomial.induction_on with
      | C q => simpa using IntermediateField.algebraMap_mem R_f q
      | add p q ihp ihq => rw [map_add]; exact R_f.add_mem ihp ihq
      | mul_X p i ihp => rw [map_mul, MvPolynomial.aeval_X]; exact R_f.mul_mem ihp (Core.mem_rootField (fQ f) ℂ (ℓ i).2)
    have hE_eq : ∀ j : Fin parts.length,
        slpVal ℓ (E j) = MvPolynomial.aeval (fun k => (ℓ k : ℂ)) ((E j).toMvPolynomial.map (Int.castRingHom ℚ)) := fun j => by
      change slpVal ℓ (E j) = MvPolynomial.aeval (fun k => (ℓ k : ℂ)) ((E j).toMvPolynomial.map (algebraMap ℤ ℚ))
      rw [MvPolynomial.aeval_map_algebraMap]
      change (E j).eval (fun k => (ℓ k : ℂ)) = MvPolynomial.aeval (fun k => (ℓ k : ℂ)) (E j).toMvPolynomial
      exact (SLP.aeval_toMvPolynomial (E j) (fun k => (ℓ k : ℂ))).symm
    have hRH_le_Rf : R_H ≤ R_f := by
      show IntermediateField.adjoin ℚ ((fQ H).rootSet ℂ) ≤ R_f
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      obtain ⟨i, hi⟩ := (labelOfProd hv hH).surjective ⟨z, hz⟩
      have hz_eq : z = slpVal ℓ (E (finCongr (natDegree_of_prod hH) i)) := (congrArg Subtype.val hi).symm
      rw [hz_eq, hE_eq]; exact haeval_mem _
    letI : Algebra R_H R_f := (IntermediateField.inclusion hRH_le_Rf).toRingHom.toAlgebra
    haveI : IsScalarTower ℚ R_H R_f :=
      IsScalarTower.of_algebraMap_eq fun x => ((IntermediateField.inclusion hRH_le_Rf).commutes x).symm
    obtain ⟨φH, hφH⟩ := (Core.mem_galPermGroup_iff_adjoin (fQ H) ℂ (labelOfProd hv hH) σ).1 hσ
    let φH' : R_H ≃ₐ[ℚ] R_H := φH
    let φf : R_f ≃ₐ[ℚ] R_f := φH'.liftNormal R_f
    have hlift_comm : ∀ y : R_H, φf (algebraMap R_H R_f y) = algebraMap R_H R_f (φH' y) :=
      fun y => φH'.liftNormal_commutes R_f y
    -- `φf` restricts to a permutation `π` of `Fin f.natDegree`, so `π ∈ GalLab f ℓ`!
    have hφf_root : ∀ k : Fin f.natDegree, (φf ⟨ℓ k, Core.mem_rootField (fQ f) ℂ (ℓ k).2⟩ : ℂ) ∈ (fQ f).rootSet ℂ := fun k => by
      have hne : fQ f ≠ 0 := (hg.1.map _).ne_zero
      rw [Polynomial.mem_rootSet_of_ne hne]
      have h0 : Polynomial.aeval (⟨ℓ k, Core.mem_rootField (fQ f) ℂ (ℓ k).2⟩ : R_f) (fQ f) = 0 := by
        apply R_f.val.injective; rw [map_zero]
        exact (Polynomial.aeval_algHom_apply R_f.val _ _).symm.trans ((Polynomial.mem_rootSet_of_ne hne).1 (ℓ k).2)
      have h1 := Polynomial.aeval_algHom_apply φf.toAlgHom ⟨ℓ k, Core.mem_rootField (fQ f) ℂ (ℓ k).2⟩ (fQ f)
      rw [h0, map_zero] at h1
      change Polynomial.aeval (φf ⟨ℓ k, Core.mem_rootField (fQ f) ℂ (ℓ k).2⟩) (fQ f) = 0 at h1
      have h2 := Polynomial.aeval_algHom_apply R_f.val (φf ⟨ℓ k, Core.mem_rootField (fQ f) ℂ (ℓ k).2⟩) (fQ f)
      rw [h1, map_zero] at h2; exact h2
    let πf : Fin f.natDegree → Fin f.natDegree := fun k =>
      ℓ.symm ⟨(φf ⟨ℓ k, Core.mem_rootField (fQ f) ℂ (ℓ k).2⟩ : ℂ), hφf_root k⟩
    have hπf_inj : Function.Injective πf := fun k₁ k₂ h => by
      have h1 := congrArg (fun x => (ℓ x : ℂ)) h
      simp only [πf, Equiv.apply_symm_apply] at h1
      have h2 : (⟨ℓ k₁, Core.mem_rootField (fQ f) ℂ (ℓ k₁).2⟩ : R_f) = ⟨ℓ k₂, Core.mem_rootField (fQ f) ℂ (ℓ k₂).2⟩ :=
        φf.injective (Subtype.ext h1)
      exact ℓ.injective (Subtype.ext (congrArg (fun x : R_f => (x : ℂ)) h2))
    let π : Perm (Fin f.natDegree) := Equiv.ofBijective πf (Finite.injective_iff_bijective.1 hπf_inj)
    have hφf_ℓ : ∀ k : Fin f.natDegree, (φf ⟨ℓ k, Core.mem_rootField (fQ f) ℂ (ℓ k).2⟩ : ℂ) = ℓ (π k) := fun k => by
      change _ = (ℓ (ℓ.symm ⟨_, hφf_root k⟩) : ℂ); rw [Equiv.apply_symm_apply]
    have hπ_mem : π ∈ GalLab f ℓ := (Core.mem_galPermGroup_iff_adjoin (fQ f) ℂ ℓ π).2 ⟨φf, hφf_ℓ⟩
    -- Action of `φf` on `MvPolynomial.aeval (ℓ ·) P`
    have hφf_aeval : ∀ P : MvPolynomial (Fin f.natDegree) ℚ,
        (φf ⟨MvPolynomial.aeval (fun k => (ℓ k : ℂ)) P, haeval_mem P⟩ : ℂ) =
          MvPolynomial.aeval (fun k => (ℓ (π k) : ℂ)) P := fun P => by
      induction P using MvPolynomial.induction_on with
      | C q =>
        have hq : (⟨MvPolynomial.aeval (fun k => (ℓ k : ℂ)) (MvPolynomial.C q), haeval_mem _⟩ : R_f) = algebraMap ℚ R_f q :=
          Subtype.ext (by simp)
        rw [hq, AlgEquiv.commutes]; simp
      | add p q ihp ihq =>
        have hadd : (⟨MvPolynomial.aeval (fun k => (ℓ k : ℂ)) (p + q), haeval_mem _⟩ : R_f) =
            ⟨MvPolynomial.aeval (fun k => (ℓ k : ℂ)) p, haeval_mem p⟩ +
            ⟨MvPolynomial.aeval (fun k => (ℓ k : ℂ)) q, haeval_mem q⟩ := Subtype.ext (by simp)
        rw [hadd, map_add, IntermediateField.coe_add, ihp, ihq, map_add]
      | mul_X p i ihp =>
        have hmul : (⟨MvPolynomial.aeval (fun k => (ℓ k : ℂ)) (p * MvPolynomial.X i), haeval_mem _⟩ : R_f) =
            ⟨MvPolynomial.aeval (fun k => (ℓ k : ℂ)) p, haeval_mem p⟩ *
            ⟨ℓ i, Core.mem_rootField (fQ f) ℂ (ℓ i).2⟩ := Subtype.ext (by simp)
        rw [hmul, map_mul, IntermediateField.coe_mul, ihp, hφf_ℓ i, map_mul, MvPolynomial.aeval_X]
    -- Compare `(φf ⟨v j, _⟩ : ℂ)` via `φH` and via `hφf_aeval`:
    set τ := permOnTupleBlocks hsys.1 hsys.2.2.2.1 π (hsys.2.2.2.2 π hπ_mem)
      (hsys.2.2.2.2 π⁻¹ ((GalLab f ℓ).inv_mem hπ_mem))
    refine ⟨π, hπ_mem, Equiv.ext fun i => ?_⟩
    let e := finCongr (natDegree_of_prod hH)
    let j : Fin parts.length := e i
    have hv_eq1 : (φf ⟨slpVal ℓ (E j), hE_eq j ▸ haeval_mem _⟩ : ℂ) = slpVal ℓ (E (e (σ i))) := by
      have hlab_i : (labelOfProd hv hH i : ℂ) = slpVal ℓ (E j) := rfl
      let yH : R_H := ⟨(labelOfProd hv hH i : ℂ), Core.mem_rootField (fQ H) ℂ (labelOfProd hv hH i).2⟩
      have hcoe_alg : ∀ z : R_H, ((algebraMap R_H R_f z : R_f) : ℂ) = (z : ℂ) := fun z => by
        change ((IntermediateField.inclusion hRH_le_Rf z : R_f) : ℂ) = (z : ℂ)
        exact IntermediateField.coe_inclusion hRH_le_Rf z
      have harg : algebraMap R_H R_f yH = (⟨slpVal ℓ (E j), hE_eq j ▸ haeval_mem _⟩ : R_f) :=
        Subtype.ext ((hcoe_alg yH).trans hlab_i)
      have h1 := congrArg (fun x : R_f => (x : ℂ)) (hlift_comm yH)
      rw [harg, hcoe_alg] at h1
      exact h1.trans (hφH i)
    have hv_eq2 : (φf ⟨slpVal ℓ (E j), hE_eq j ▸ haeval_mem _⟩ : ℂ) = slpVal ℓ (E (τ j)) := by
      have h0 : (⟨slpVal ℓ (E j), hE_eq j ▸ haeval_mem _⟩ : R_f) =
          ⟨MvPolynomial.aeval (fun k => (ℓ k : ℂ)) ((E j).toMvPolynomial.map (Int.castRingHom ℚ)), haeval_mem _⟩ :=
        Subtype.ext (hE_eq j)
      rw [h0, hφf_aeval]
      change MvPolynomial.aeval (fun k => (ℓ (π k) : ℂ)) ((E j).toMvPolynomial.map (algebraMap ℤ ℚ)) = _
      rw [MvPolynomial.aeval_map_algebraMap]
      have hval : slpVal ℓ ((E j).relabel π) = slpVal ℓ (E (τ j)) := by
        change slpVal ℓ ((blockSymSLP f.natDegree t c₀ c₁ (parts.get j)).relabel π) =
          slpVal ℓ (blockSymSLP f.natDegree t c₀ c₁ (parts.get (τ j)))
        rw [slpVal_relabel_blockSymSLP]
        refine slpVal_blockSymSLP_perm_eq ℓ c₀ c₁ ?_ (hsys.2.1 _ (List.get_mem _ _)) fun ω => ?_
        · refine List.Nodup.map (fun ω₁ ω₂ h => ?_) (hsys.2.1 _ (List.get_mem _ _))
          exact Function.Embedding.ext fun a => π.injective (congrArg (fun u : Fin t ↪ Fin f.natDegree => u a) h)
        · simp only [List.mem_map]
          rw [permOnTupleBlocks_spec hsys.1 hsys.2.2.2.1 π (hsys.2.2.2.2 π hπ_mem)
            (hsys.2.2.2.2 π⁻¹ ((GalLab f ℓ).inv_mem hπ_mem)) j ω]
          exact ⟨fun ⟨ω₀, h1, h2⟩ => ⟨ω₀, h1, h2.symm⟩, fun ⟨ω₀, h1, h2⟩ => ⟨ω₀, h1, h2.symm⟩⟩
      rw [← hval, slpVal_relabel]
      exact SLP.aeval_toMvPolynomial (E j) (fun k => (ℓ (π k) : ℂ))
    have hidx : e (σ i) = τ j := hv (hv_eq1.symm.trans hv_eq2)
    change σ i = e.symm (τ (e i))
    exact e.injective (by rw [Equiv.apply_symm_apply]; exact hidx)
  · rintro ⟨π, hπ, rfl⟩
    rw [hℓ_eq]; exact hhom π hπ

/-- A monic separable `H ∈ ℤ[X]` of positive degree whose `GalLab H ℓH` is pretransitive is
irreducible over `ℤ`, and `(Core.factorQP H).run O = [H]`. -/
lemma c2_irreducible_of_galLab_trans {O : GOracle} (hO : Level0Spec O)
    {H : ℤ[X]} (hm : H.Monic) (hsep : (fQ H).Separable) (hpos : 0 < H.natDegree)
    (ℓH : Labelling H) (htr : MulAction.IsPretransitive (GalLab H ℓH) (Fin H.natDegree)) :
    Irreducible H ∧ (Core.factorQP H).run O = [H] := by
  classical
  haveI : Fact (((fQ H).map (algebraMap ℚ ℂ)).Splits) := fact_splits_complex' _
  let L := Core.rootField (fQ H) ℂ
  have hH0 : fQ H ≠ 0 := (hm.map _).ne_zero
  have hdeg : (fQ H).natDegree = H.natDegree := hm.natDegree_map _
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root ((fQ H).map (algebraMap ℚ ℂ))
    (by rw [Polynomial.degree_map, Polynomial.degree_eq_natDegree hH0, hdeg]; exact_mod_cast hpos.ne')
  have hxr : x ∈ (fQ H).rootSet ℂ := by
    rw [Polynomial.mem_rootSet]; exact ⟨hH0, by rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]⟩
  have hint : IsIntegral ℚ x := (isAlgebraic_of_mem_rootSet hxr).isIntegral
  set q := minpoly ℚ x
  have hqd : q ∣ fQ H := minpoly.dvd ℚ x (Polynomial.mem_rootSet.1 hxr).2
  have hsub : (fQ H).rootSet ℂ ⊆ q.rootSet ℂ := by
    intro y hy
    obtain ⟨i, hi⟩ := ℓH.surjective ⟨x, hxr⟩
    obtain ⟨j, hj⟩ := ℓH.surjective ⟨y, hy⟩
    obtain ⟨⟨π, hπ⟩, hπij⟩ := htr.exists_smul_eq i j
    obtain ⟨ρ, hρ⟩ := (Core.mem_galPermGroup_iff_adjoin (fQ H) ℂ ℓH π).1 hπ
    have hρx : (ρ ⟨x, Core.mem_rootField (fQ H) ℂ hxr⟩ : ℂ) = y := by
      have hx_eq : (⟨x, Core.mem_rootField (fQ H) ℂ hxr⟩ : L) = ⟨ℓH i, Core.mem_rootField (fQ H) ℂ (ℓH i).2⟩ :=
        Subtype.ext (congrArg Subtype.val hi).symm
      rw [hx_eq, hρ i, show π i = j from hπij, hj]
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero hint, ?_⟩
    have h1 : Polynomial.aeval (⟨x, Core.mem_rootField (fQ H) ℂ hxr⟩ : L) q = 0 := by
      apply L.val.injective; rw [map_zero]
      exact (Polynomial.aeval_algHom_apply L.val _ q).symm.trans (minpoly.aeval ℚ x)
    have h2 := Polynomial.aeval_algHom_apply ρ.toAlgHom ⟨x, Core.mem_rootField (fQ H) ℂ hxr⟩ q
    rw [h1, map_zero] at h2
    change Polynomial.aeval (ρ ⟨x, Core.mem_rootField (fQ H) ℂ hxr⟩) q = 0 at h2
    have h3 := Polynomial.aeval_algHom_apply L.val (ρ ⟨x, Core.mem_rootField (fQ H) ℂ hxr⟩) q
    rw [h2, map_zero] at h3
    change Polynomial.aeval ((ρ ⟨x, Core.mem_rootField (fQ H) ℂ hxr⟩ : L) : ℂ) q = 0 at h3
    rwa [hρx] at h3
  have hq_card : Fintype.card (q.rootSet ℂ) ≤ q.natDegree := by
    rw [← Set.toFinset_card]
    calc (q.rootSet ℂ).toFinset.card ≤ (q.aroots ℂ).toFinset.card :=
          Finset.card_le_card fun z hz => by simpa [Polynomial.rootSet_def] using hz
      _ ≤ (q.aroots ℂ).card := Multiset.toFinset_card_le _
      _ ≤ q.natDegree := (Polynomial.card_roots' _).trans Polynomial.natDegree_map_le
  have hcard : (fQ H).natDegree ≤ q.natDegree := by
    have e1 := Polynomial.card_rootSet_eq_natDegree (K := ℂ) hsep (IsAlgClosed.splits _)
    calc (fQ H).natDegree = Fintype.card ((fQ H).rootSet ℂ) := e1.symm
      _ ≤ Fintype.card (q.rootSet ℂ) := Set.card_le_card hsub
      _ ≤ q.natDegree := hq_card
  have heq : fQ H = q := Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (hm.map _) hqd hcard
  have hirrQ : Irreducible (fQ H) := by rw [heq]; exact minpoly.irreducible hint
  have hirr : Irreducible H := (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).2 (by rwa [algebraMap_int_eq])
  refine ⟨hirr, ?_⟩
  rw [Core.run_factorQP]
  obtain ⟨hF1, hF2⟩ := hO.lll H hm
  cases hfac : ansFactorQ O H with
  | nil =>
    rw [hfac, List.prod_nil] at hF2
    exact absurd (congrArg Polynomial.natDegree hF2) (by simp; omega)
  | cons g rest =>
    cases rest with
    | nil =>
      rw [hfac, List.prod_singleton] at hF2; rw [hF2]
    | cons g₂ tl =>
      exfalso
      rw [hfac, List.prod_cons] at hF2
      have hg1 : g ∈ ansFactorQ O H := by rw [hfac]; exact List.mem_cons_self
      have hg2 : g₂ ∈ ansFactorQ O H := by rw [hfac]; exact List.mem_cons_of_mem _ List.mem_cons_self
      rcases hirr.isUnit_or_isUnit hF2.symm with hu1 | hu2
      · exact (hF1 g hg1).2.not_isUnit hu1
      · have hmon_prod : ∀ l : List ℤ[X], (∀ p ∈ l, p.Monic) → l.prod.Monic := fun l => by
          induction l with
          | nil => intro _; exact Polynomial.monic_one
          | cons a tl ih => intro h; rw [List.prod_cons]; exact (h a List.mem_cons_self).mul (ih fun p hp => h p (List.mem_cons_of_mem _ hp))
        have hm2 : (g₂ :: tl).prod.Monic := hmon_prod _ fun p hp =>
          (hF1 p (by rw [hfac]; exact List.mem_cons_of_mem _ hp)).1
        have hdeg2 : 1 ≤ g₂.natDegree := by
          by_contra h0; push Not at h0
          have hdeg0 : g₂.natDegree = 0 := by omega
          have h1 : g₂ = 1 := Polynomial.eq_one_of_monic_natDegree_zero (hF1 g₂ hg2).1 hdeg0
          exact (hF1 g₂ hg2).2.not_isUnit (h1 ▸ isUnit_one)
        have htl_m : tl.prod.Monic := hmon_prod _ fun p hp =>
          (hF1 p (by rw [hfac]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))).1
        have hdeg_prod : 1 ≤ (g₂ :: tl).prod.natDegree := by
          rw [List.prod_cons, Polynomial.natDegree_mul (hF1 g₂ hg2).1.ne_zero htl_m.ne_zero]; omega
        have hdeg0 : (g₂ :: tl).prod.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu2
        omega

/-! ### Section 2: Completeness of `c2BuildProjBlocksAux` -/

private lemma c2BuildProjBlocksAux_eq_some {n p e dQ a₀ b : ℕ} (F : C2FQFieldData p dQ) (f₀ : ℕ)
    (vecIdx : Fin n → Fin e → ZMod p) (idxVec : (Fin e → ZMod p) → Fin n)
    (orb3 : List (List (Fin 3 ↪ Fin n))) (src0 : Fin n) (n0 : List (Fin n))
    (coordsA : Fin n → Fin a₀ → Fin dQ → ZMod p)
    (toTensor : Fin n → Fin a₀ → Fin b → Fin dQ → ZMod p)
    (useSmall : Bool) (ptsA : List (List (Fin n)))
    (fibers : List (List (Fin n)))
    (hfib : fibers =
      let fqBasis := if useSmall then c2FQSubBasis p dQ f₀ F else []
      let sameLineA (u v : Fin a₀ → Fin dQ → ZMod p) : Bool :=
        if useSmall then
          match (List.finRange a₀).find? fun i => !(c2IsZeroQ (u i)) with
          | none => false
          | some i0 =>
            let ratio := c2FQMul F (v i0) (c2FQInv F (u i0))
            (c2CoordsInBasisZMod p dQ fqBasis ratio).isSome && (List.finRange a₀).all fun i =>
              let prod := c2FQMul F ratio (u i)
              (List.finRange dQ).all fun k => prod k == v i k
        else (c2FQRref F 2 ((List.finRange a₀).map fun i j => if j.1 == 0 then u i else v i)).1 == 1
      let tensorVecA (z : Fin n) : Option (Fin a₀ → Fin dQ → ZMod p) :=
        let tz := toTensor z
        ((List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (tz i m))).map fun m0 i => tz i m0
      ptsA.map fun P =>
        let c0 := coordsA (P.headD src0)
        n0.filter fun z => match tensorVecA z with | none => false | some cz => sameLineA c0 cz)
    (h1 : (fibers.map List.length).sum = n0.length) (h2 : fibers.any (·.isEmpty) = false)
    (fibArr : Array (Option ℕ))
    (hfibArr : fibArr = (fibers.mapIdx fun idx fib => (idx, fib)).foldl (fun arr (idx, fib) =>
      fib.foldl (fun a d => a.set! d.1 (some idx)) arr) (Array.replicate n none))
    (hokP : (n0.all (fun d => (fibArr.getD d.1 none).isSome) &&
      (fibers.mapIdx fun idx fib => (idx, fib)).all fun (idx, fib) =>
        fib.all fun d => fibArr.getD d.1 none == some idx) = true)
    (hokO : (orb3.all fun B => match B with
      | [] => true
      | t0 :: _ =>
        let fibOf (t : Fin 3 ↪ Fin n) : Option ℕ × Option ℕ :=
          (fibArr.getD (idxVec (fun k => vecIdx (t 1) k - vecIdx (t 0) k)).1 none,
           fibArr.getD (idxVec (fun k => vecIdx (t 2) k - vecIdx (t 0) k)).1 none)
        let sameFib (t : Fin 3 ↪ Fin n) : Bool :=
          match fibOf t with | (some j1, some j2) => j1 == j2 | _ => false
        match fibOf t0 with
        | (some _, some _) => B.all fun t => sameFib t == sameFib t0
        | _ => B.all fun t => let (f1, f2) := fibOf t; f1.isNone || f2.isNone) = true)
    (parts : List (List (Fin 2 ↪ Fin n)))
    (hparts : parts = fibers.map fun fib => (List.finRange n).flatMap fun x => fib.filterMap fun d =>
      let y := idxVec (fun k => vecIdx x k + vecIdx d k)
      if hne : x ≠ y then some ⟨![x, y], fun a1 a2 h => by
        fin_cases a1 <;> fin_cases a2 <;> first | rfl | exact absurd h hne | exact absurd h.symm hne⟩ else none) :
    c2BuildProjBlocksAux F f₀ vecIdx idxVec orb3 src0 n0 coordsA toTensor useSmall ptsA =
      some (parts.flatten, parts, fibArr) := by
  unfold c2BuildProjBlocksAux; dsimp only
  dsimp only at hfib hfibArr hokP hokO hparts
  erw [← hfib]; rw [if_neg (by rw [h1, h2]; simp)]
  erw [← hfibArr]; rw [if_neg (by erw [hokP, hokO]; decide)]
  erw [← hparts]

/-- Completeness of `c2BuildProjBlocksAux` on `saQ` (`useSmall = true`) and `saBig` (`useSmall = false`). -/
lemma c2BuildProjBlocksAux_complete {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {p e f₀ dQ a₀ b : ℕ} [hp : Fact p.Prime]
    (F : C2FQFieldData p dQ) (eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ)
    (he0 : eF (fun _ => 0) = 0)
    (heAdd : ∀ x y, eF (fun k => x k + y k) = eF x + eF y)
    (heMul : ∀ x y, eF (c2FQMul F x y) = eF x * eF y)
    (heInv : ∀ x, eF x ≠ 0 → eF (c2FQInv F x) = (eF x)⁻¹)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    (hSub : letI := alg; ∀ v : Fin dQ → ZMod p,
      (c2CoordsInBasisZMod p dQ (c2FQSubBasis p dQ f₀ F) v).isSome = true ↔
        eF v ∈ Set.range (algebraMap (GaloisField p f₀) (GaloisField p dQ)))
    {vecIdx : Fin f.natDegree → Fin e → ZMod p}
    {idxVec : (Fin e → ZMod p) → Fin f.natDegree}
    (hvi : ∀ x, idxVec (vecIdx x) = x) (hiv : ∀ v, vecIdx (idxVec v) = v)
    {src0 : Fin f.natDegree} (hsrc0_zero : vecIdx src0 = 0)
    (hAGL : ∀ g ∈ GalLab f ℓ, ∀ u v : Fin e → ZMod p,
      vecIdx (g (idxVec (u + v))) =
        vecIdx (g (idxVec u)) + vecIdx (g (idxVec v)) - vecIdx (g (idxVec 0)))
    {orb3 : List (List (Fin 3 ↪ Fin f.natDegree))}
    (horb3 : orb3 = (tupleOrbBoundedP f a 3 (by decide)).run O)
    (ι : letI := alg; (Fin e → ZMod p) ≃+
      TensorProduct (GaloisField p f₀) (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀))
    {toTensor : Fin f.natDegree → Fin a₀ → Fin b → Fin dQ → ZMod p}
    (hι_mat : letI := alg; ∀ (v : Fin e → ZMod p) (i : Fin a₀) (m : Fin b),
      (c2MatTensorEquiv a₀ b).symm (ι v) i m = eF (toTensor (idxVec v) i m))
    {SA : Set (Fin a₀ → GaloisField p dQ)}
    (hSA_nz : (0 : Fin a₀ → GaloisField p dQ) ∉ SA)
    (hSA_smul : ∀ c : GaloisField p dQ, c ≠ 0 → ∀ u ∈ SA, c • u ∈ SA)
    {WB : Set (Fin b → GaloisField p f₀)}
    (hWB_nz : (0 : Fin b → GaloisField p f₀) ∉ WB)
    {n0 r0 : List (Fin f.natDegree)} {coordsA : Fin f.natDegree → Fin a₀ → Fin dQ → ZMod p}
    (hn0_nd : n0.Nodup) (hn0_nz : src0 ∉ n0)
    (hn0_spec : letI := alg; ∀ d : Fin f.natDegree, d ∈ n0 ↔
      ∃ (u : Fin a₀ → GaloisField p dQ) (w : Fin b → GaloisField p f₀),
        u ∈ SA ∧ w ∈ WB ∧ ι (vecIdx d) = u ⊗ₜ[GaloisField p f₀] w)
    (hr0_spec : letI := alg; ∀ v : Fin f.natDegree, v ∈ r0 →
      v ∈ n0 ∧ (fun i => eF (coordsA v i)) ∈ SA ∧
      ∃ w : Fin b → GaloisField p f₀, w ∈ WB ∧ ι (vecIdx v) = (fun i => eF (coordsA v i)) ⊗ₜ[GaloisField p f₀] w)
    (hr0_cover : ∀ u ∈ SA, ∃ v ∈ r0, (fun i => eF (coordsA v i)) = u)
    (hG_split : letI := alg; ∀ g : GalLab f ℓ,
      ∃ (σ : GaloisField p dQ ≃+* GaloisField p dQ)
        (σB : GaloisField p f₀ ≃+* GaloisField p f₀)
        (gA : Perm (Fin a₀ → GaloisField p dQ)) (gB : Perm (Fin b → GaloisField p f₀)),
        (∀ c, algebraMap (GaloisField p f₀) (GaloisField p dQ) (σB c) =
          σ (algebraMap (GaloisField p f₀) (GaloisField p dQ) c)) ∧
        (∀ u₁ u₂, gA (u₁ + u₂) = gA u₁ + gA u₂) ∧
        (∀ (c : GaloisField p dQ) u, gA (c • u) = σ c • gA u) ∧
        (∀ w₁ w₂, gB (w₁ + w₂) = gB w₁ + gB w₂) ∧
        (∀ (c : GaloisField p f₀) w, gB (c • w) = σB c • gB w) ∧
        (∀ u, u ∈ SA ↔ gA u ∈ SA) ∧
        (∀ w, w ∈ WB ↔ gB w ∈ WB) ∧
        ∀ u w, ι (c2LinPartHom hvi hiv hAGL g (ι.symm (u ⊗ₜ[GaloisField p f₀] w))) =
          gA u ⊗ₜ[GaloisField p f₀] gB w)
    (useSmall : Bool) (ptsA : List (List (Fin f.natDegree)))
    (hpts_ne_sub : ∀ C ∈ ptsA, C ≠ [] ∧ ∀ v ∈ C, v ∈ r0)
    (hpts_uniq : ∀ v ∈ r0, ∃! idx : Fin ptsA.length, v ∈ ptsA[idx.1]'idx.2)
    (hpts_same : ∀ (idx : Fin ptsA.length) (v : Fin f.natDegree), v ∈ ptsA[idx.1]'idx.2 →
      ∀ h ∈ (ptsA[idx.1]'idx.2).head?,
        if useSmall then ∃ c : GaloisField p f₀, c ≠ 0 ∧ ∀ i : Fin a₀, eF (coordsA v i) = algebraMap (GaloisField p f₀) (GaloisField p dQ) c * eF (coordsA h i)
        else ∃ c : GaloisField p dQ, c ≠ 0 ∧ ∀ i : Fin a₀, eF (coordsA v i) = c * eF (coordsA h i))
    (hpts_diff : ∀ (idx₁ idx₂ : Fin ptsA.length), idx₁ ≠ idx₂ →
      ∀ h₁ ∈ (ptsA[idx₁.1]'idx₁.2).head?, ∀ h₂ ∈ (ptsA[idx₂.1]'idx₂.2).head?,
        if useSmall then ¬ ∃ c : GaloisField p f₀, c ≠ 0 ∧ ∀ i : Fin a₀, eF (coordsA h₂ i) = algebraMap (GaloisField p f₀) (GaloisField p dQ) c * eF (coordsA h₁ i)
        else ¬ ∃ c : GaloisField p dQ, c ≠ 0 ∧ ∀ i : Fin a₀, eF (coordsA h₂ i) = c * eF (coordsA h₁ i)) :
    letI := alg
    let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
    let A := Fin a₀ → K_Q; let B := Fin b → K_q
    ∃ (orbO : List (Fin 2 ↪ Fin f.natDegree)) (parts : List (List (Fin 2 ↪ Fin f.natDegree)))
      (fibArr : Array (Option ℕ)),
      c2BuildProjBlocksAux F f₀ vecIdx idxVec orb3 src0 n0 coordsA toTensor useSmall ptsA =
        some (orbO, parts, fibArr) ∧
      parts.length = ptsA.length ∧
      IsTupleBlockSystem orbO parts (GalLab f ℓ) ∧
      (∀ (d : Fin f.natDegree) (idx : Fin ptsA.length),
        fibArr.getD d.1 none = some idx.1 ↔
          ∃ (u : A) (w : B), u ∈ SA ∧ w ∈ WB ∧ ι (vecIdx d) = u ⊗ₜ[K_q] w ∧
            if useSmall then ∃ c : K_q, c ≠ 0 ∧ ∀ i : Fin a₀, u i = algebraMap K_q K_Q c * eF (coordsA ((ptsA[idx.1]'idx.2).headD src0) i)
            else ∃ c : K_Q, c ≠ 0 ∧ ∀ i : Fin a₀, u i = c * eF (coordsA ((ptsA[idx.1]'idx.2).headD src0) i)) := by
  classical
  letI := alg
  let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
  let A := Fin a₀ → K_Q; let B := Fin b → K_q
  let fqBasis := if useSmall then c2FQSubBasis p dQ f₀ F else []
  let sameLineA (u v : Fin a₀ → Fin dQ → ZMod p) : Bool :=
    if useSmall then
      match (List.finRange a₀).find? fun i => !(c2IsZeroQ (u i)) with
      | none => false
      | some i0 =>
        let ratio := c2FQMul F (v i0) (c2FQInv F (u i0))
        (c2CoordsInBasisZMod p dQ fqBasis ratio).isSome && (List.finRange a₀).all fun i =>
          let prod := c2FQMul F ratio (u i); (List.finRange dQ).all fun k => prod k == v i k
    else (c2FQRref F 2 ((List.finRange a₀).map fun i j => if j.1 == 0 then u i else v i)).1 == 1
  let tensorVecA (z : Fin f.natDegree) : Option (Fin a₀ → Fin dQ → ZMod p) :=
    let tz := toTensor z
    ((List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (tz i m))).map fun m0 i => tz i m0
  let fibers := ptsA.map fun P =>
    let c0 := coordsA (P.headD src0)
    n0.filter fun z => match tensorVecA z with | none => false | some cz => sameLineA c0 cz
  have hι_mat_x : ∀ (x : Fin f.natDegree) (i : Fin a₀) (m : Fin b),
      (c2MatTensorEquiv a₀ b).symm (ι (vecIdx x)) i m = eF (toTensor x i m) := fun x i m => by
    simpa [hvi x] using hι_mat (vecIdx x) i m
  have hhead_r0 : ∀ idx : Fin ptsA.length, (ptsA[idx.1]'idx.2).headD src0 ∈ r0 ∧
      (ptsA[idx.1]'idx.2).headD src0 ∈ (ptsA[idx.1]'idx.2).head? := fun idx => by
    cases hC : ptsA[idx.1]'idx.2 with
    | nil => exact absurd hC (hpts_ne_sub _ (List.getElem_mem idx.2)).1
    | cons hd tl =>
      exact ⟨(hpts_ne_sub _ (List.getElem_mem idx.2)).2 hd (by simp [hC]), by simp⟩
  have hhead_nz : ∀ idx : Fin ptsA.length, ∃ i : Fin a₀, eF (coordsA ((ptsA[idx.1]'idx.2).headD src0) i) ≠ 0 := fun idx => by
    have hSA := (hr0_spec _ (hhead_r0 idx).1).2.1
    by_contra hall; push Not at hall
    have h0 : (fun i => eF (coordsA ((ptsA[idx.1]'idx.2).headD src0) i)) = 0 := funext hall
    exact hSA_nz (h0 ▸ hSA)
  -- Characterize `tensorVecA z` on `z ∈ n0`!
  have htensorVecA_n0 : ∀ (z : Fin f.natDegree) (u : A) (w : B), u ∈ SA → w ≠ 0 →
      ι (vecIdx z) = u ⊗ₜ[K_q] w →
      ∃ (cz : Fin a₀ → Fin dQ → ZMod p) (c : K_q),
        tensorVecA z = some cz ∧ c ≠ 0 ∧ ∀ i : Fin a₀, eF (cz i) = algebraMap K_q K_Q c * u i := by
    intro z u w huSA hw hιz
    have hu_nz : u ≠ 0 := fun h0 => hSA_nz (h0 ▸ huSA)
    obtain ⟨i1, hi1⟩ : ∃ i, u i ≠ 0 := by by_contra h; push Not at h; exact hu_nz (funext h)
    obtain ⟨m1, hm1⟩ : ∃ m, w m ≠ 0 := by by_contra h; push Not at h; exact hw (funext h)
    cases hf : (List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (toTensor z i m)) with
    | none =>
      exfalso; have hn := List.find?_eq_none.1 hf m1 (List.mem_finRange m1)
      have hnz : eF (toTensor z i1 m1) ≠ 0 := by rw [← hι_mat_x, hιz, c2MatTensorEquiv_symm_tmul]; exact mul_ne_zero ((map_ne_zero _).2 hm1) hi1
      have hany : ((List.finRange a₀).any fun i => !(c2IsZeroQ (toTensor z i m1))) = true :=
        List.any_eq_true.2 ⟨i1, List.mem_finRange i1, by simp [Bool.eq_false_iff.2 fun hz => hnz ((c2IsZeroQ_iff he0 _).1 hz)]⟩
      simp [hany] at hn
    | some m0 =>
      have hfs := List.find?_some (p := fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (toTensor z i m))) hf
      obtain ⟨i0, _, hi0⟩ := List.any_eq_true.1 hfs
      have hi0_nz : eF (toTensor z i0 m0) ≠ 0 := fun h0 => by rw [(c2IsZeroQ_iff he0 _).2 h0] at hi0; simp at hi0
      have hwm0 : w m0 ≠ 0 := fun h0 => hi0_nz (by rw [← hι_mat_x, hιz, c2MatTensorEquiv_symm_tmul, h0, map_zero, zero_mul])
      refine ⟨fun i => toTensor z i m0, w m0, by simp [tensorVecA, hf], hwm0, fun i => ?_⟩
      rw [← hι_mat_x, hιz, c2MatTensorEquiv_symm_tmul]
  -- Characterize `sameLineA` on nonzero vectors!
  have hsameLineA_iff : ∀ (u v : Fin a₀ → Fin dQ → ZMod p),
      (∃ i : Fin a₀, eF (u i) ≠ 0) → (∃ i : Fin a₀, eF (v i) ≠ 0) →
      (sameLineA u v = true ↔
        if useSmall then ∃ c : K_q, c ≠ 0 ∧ ∀ i : Fin a₀, eF (v i) = algebraMap K_q K_Q c * eF (u i)
        else ∃ c : K_Q, c ≠ 0 ∧ ∀ i : Fin a₀, eF (v i) = c * eF (u i)) := by
    intro u v ⟨iu, hiu⟩ ⟨iv, hiv_⟩
    dsimp only [sameLineA, fqBasis]
    cases useSmall with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
      simpa using c2FQRref_two_rank_one_iff he0 heAdd heMul heInv u v ⟨iu, hiu⟩ ⟨iv, hiv_⟩
    | true =>
      simp only [↓reduceIte]
      cases hf : (List.finRange a₀).find? fun i => !(c2IsZeroQ (u i)) with
      | none =>
        exfalso; have hn := List.find?_eq_none.1 hf iu (List.mem_finRange iu)
        have hnz : c2IsZeroQ (u iu) = false := Bool.eq_false_iff.2 fun h => hiu ((c2IsZeroQ_iff he0 _).1 h)
        simp [hnz] at hn
      | some i0 =>
        have hi0_nz : eF (u i0) ≠ 0 := fun h0 => by
          have := List.find?_some (p := fun i => !(c2IsZeroQ (u i))) hf
          rw [(c2IsZeroQ_iff he0 _).2 h0] at this; simp at this
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq, hSub, heMul, heInv _ hi0_nz]
        constructor
        · rintro ⟨⟨c, hc⟩, hall⟩
          have hveq : ∀ i : Fin a₀, eF (v i) = algebraMap K_q K_Q c * eF (u i) := fun i => by
            have h1 := congrArg eF (funext (hall i)); rw [heMul, heMul, heInv _ hi0_nz, ← hc] at h1; exact h1.symm
          have hc_nz : c ≠ 0 := fun h0 => hiv_ (by rw [hveq iv, h0, map_zero, zero_mul])
          exact ⟨c, hc_nz, hveq⟩
        · rintro ⟨c, _, hveq⟩
          refine ⟨⟨c, ?_⟩, fun i k => congrFun (eF.injective ?_) k⟩
          · rw [hveq i0, mul_assoc, mul_inv_cancel₀ hi0_nz, mul_one]
          · rw [heMul, heMul, heInv _ hi0_nz, hveq i0, hveq i]
            have hinv := mul_inv_cancel₀ hi0_nz
            linear_combination algebraMap K_q K_Q c * eF (u i) * hinv
  -- Exact membership of `z ∈ n0` in `fibers[idx]`!
  let relIdx (z : Fin f.natDegree) (idx : Fin ptsA.length) : Prop :=
    ∃ (u : A) (w : B), u ∈ SA ∧ w ∈ WB ∧ ι (vecIdx z) = u ⊗ₜ[K_q] w ∧
      if useSmall then ∃ c : K_q, c ≠ 0 ∧ ∀ i : Fin a₀, u i = algebraMap K_q K_Q c * eF (coordsA ((ptsA[idx.1]'idx.2).headD src0) i)
      else ∃ c : K_Q, c ≠ 0 ∧ ∀ i : Fin a₀, u i = c * eF (coordsA ((ptsA[idx.1]'idx.2).headD src0) i)
  have hmem_fiber : ∀ (idx : Fin ptsA.length) (z : Fin f.natDegree),
      z ∈ fibers[idx.1]'(by simp [fibers]) ↔ relIdx z idx := fun idx z => by
    simp only [fibers, List.getElem_map, List.mem_filter]
    constructor
    · rintro ⟨hz_n0, hmatch⟩
      obtain ⟨u, w, huSA, hw, hιz⟩ := (hn0_spec z).1 hz_n0
      obtain ⟨cz, c_w, htv, hc_w, hcz⟩ := htensorVecA_n0 z u w huSA (fun h0 => hWB_nz (h0 ▸ hw)) hιz
      rw [htv] at hmatch; dsimp only at hmatch
      have hcz_nz : ∃ i, eF (cz i) ≠ 0 := by
        obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by by_contra h; push Not at h; have hu0 : u = 0 := funext h; exact hSA_nz (hu0 ▸ huSA)
        exact ⟨i, by rw [hcz i]; exact mul_ne_zero ((map_ne_zero _).2 hc_w) hi⟩
      have hs := (hsameLineA_iff _ _ (hhead_nz idx) hcz_nz).1 hmatch
      refine ⟨u, w, huSA, hw, hιz, ?_⟩
      cases useSmall with
      | true =>
        simp only [↓reduceIte] at hs ⊢
        obtain ⟨c, hc, hceq⟩ := hs
        refine ⟨c_w⁻¹ * c, mul_ne_zero (inv_ne_zero hc_w) hc, fun i => ?_⟩
        have h1 := hceq i; rw [hcz i] at h1
        have hcw := (map_ne_zero (algebraMap K_q K_Q)).2 hc_w
        rw [map_mul, map_inv₀, mul_assoc, ← h1, ← mul_assoc, inv_mul_cancel₀ hcw, one_mul]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
        obtain ⟨c, hc, hceq⟩ := hs
        refine ⟨(algebraMap K_q K_Q c_w)⁻¹ * c, mul_ne_zero (inv_ne_zero ((map_ne_zero _).2 hc_w)) hc, fun i => ?_⟩
        have h1 := hceq i; rw [hcz i] at h1
        have hcw := (map_ne_zero (algebraMap K_q K_Q)).2 hc_w
        rw [mul_assoc, ← h1, ← mul_assoc, inv_mul_cancel₀ hcw, one_mul]
    · rintro ⟨u, w, huSA, hw, hιz, hline⟩
      have hz_n0 : z ∈ n0 := (hn0_spec z).2 ⟨u, w, huSA, hw, hιz⟩
      obtain ⟨cz, c_w, htv, hc_w, hcz⟩ := htensorVecA_n0 z u w huSA (fun h0 => hWB_nz (h0 ▸ hw)) hιz
      refine ⟨hz_n0, ?_⟩; rw [htv]; dsimp only
      have hcz_nz : ∃ i, eF (cz i) ≠ 0 := by
        obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by by_contra h; push Not at h; have hu0 : u = 0 := funext h; exact hSA_nz (hu0 ▸ huSA)
        exact ⟨i, by rw [hcz i]; exact mul_ne_zero ((map_ne_zero _).2 hc_w) hi⟩
      refine (hsameLineA_iff _ _ (hhead_nz idx) hcz_nz).2 ?_
      cases useSmall with
      | true =>
        simp only [↓reduceIte] at hline ⊢
        obtain ⟨c, hc, hceq⟩ := hline
        exact ⟨c_w * c, mul_ne_zero hc_w hc, fun i => by rw [hcz i, hceq i, map_mul, mul_assoc]⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hline ⊢
        obtain ⟨c, hc, hceq⟩ := hline
        exact ⟨algebraMap K_q K_Q c_w * c, mul_ne_zero ((map_ne_zero _).2 hc_w) hc, fun i => by rw [hcz i, hceq i, mul_assoc]⟩
  -- Every `z ∈ n0` belongs to a UNIQUE `idx : Fin ptsA.length`!
  have huniq_n0 : ∀ z ∈ n0, ∃! idx : Fin ptsA.length, z ∈ fibers[idx.1]'(by simp [fibers]) := fun z hz => by
    obtain ⟨u, w, huSA, hw, hιz⟩ := (hn0_spec z).1 hz
    obtain ⟨v0, hv0_r0, hv0_u⟩ := hr0_cover u huSA
    obtain ⟨idx, hidx_mem, _⟩ := hpts_uniq v0 hv0_r0
    have hline_idx : if useSmall then ∃ c : K_q, c ≠ 0 ∧ ∀ i : Fin a₀, u i = algebraMap K_q K_Q c * eF (coordsA ((ptsA[idx.1]'idx.2).headD src0) i)
        else ∃ c : K_Q, c ≠ 0 ∧ ∀ i : Fin a₀, u i = c * eF (coordsA ((ptsA[idx.1]'idx.2).headD src0) i) := by
      have hs := hpts_same idx v0 hidx_mem _ (hhead_r0 idx).2
      cases useSmall with
      | true =>
        simp only [↓reduceIte] at hs ⊢
        obtain ⟨c, hc, hceq⟩ := hs; exact ⟨c, hc, fun i => by rw [← congrFun hv0_u i, hceq i]⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
        obtain ⟨c, hc, hceq⟩ := hs; exact ⟨c, hc, fun i => by rw [← congrFun hv0_u i, hceq i]⟩
    refine ⟨idx, (hmem_fiber idx z).2 ⟨u, w, huSA, hw, hιz, hline_idx⟩, fun idx' hidx' => ?_⟩
    by_contra hne
    obtain ⟨u', w', hu'SA, hw', hιz', hline'⟩ := (hmem_fiber idx' z).1 hidx'
    have hmat := congrArg (c2MatTensorEquiv a₀ b).symm (hιz.symm.trans hιz')
    obtain ⟨m1, hm1⟩ : ∃ m, w' m ≠ 0 := by by_contra h; push Not at h; have hw0 : w' = 0 := funext h; exact hWB_nz (hw0 ▸ hw')
    have hwm1 : w m1 ≠ 0 := fun h0 => by
      obtain ⟨i1, hi1⟩ : ∃ i, u' i ≠ 0 := by by_contra h; push Not at h; have hu0 : u' = 0 := funext h; exact hSA_nz (hu0 ▸ hu'SA)
      have h1 := congrFun (congrFun hmat i1) m1
      rw [c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul, h0, map_zero, zero_mul] at h1
      exact mul_ne_zero ((map_ne_zero _).2 hm1) hi1 h1.symm
    let r_q : K_q := w m1 * (w' m1)⁻¹
    have hr_q_nz : r_q ≠ 0 := mul_ne_zero hwm1 (inv_ne_zero hm1)
    have hu'_eq : ∀ i : Fin a₀, u' i = algebraMap K_q K_Q r_q * u i := fun i => by
      have h1 := congrFun (congrFun hmat i) m1
      rw [c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul] at h1
      have hwm1' := (map_ne_zero (algebraMap K_q K_Q)).2 hm1
      rw [map_mul, map_inv₀, mul_comm (algebraMap K_q K_Q (w m1)), mul_assoc, h1, ← mul_assoc, inv_mul_cancel₀ hwm1', one_mul]
    have hdiff := hpts_diff idx idx' (Ne.symm hne) _ (hhead_r0 idx).2 _ (hhead_r0 idx').2
    cases useSmall with
    | true =>
      simp only [↓reduceIte] at hline_idx hline' hdiff
      obtain ⟨c1, hc1, h1⟩ := hline_idx; obtain ⟨c2, hc2, h2⟩ := hline'
      exact hdiff ⟨c2⁻¹ * r_q * c1, mul_ne_zero (mul_ne_zero (inv_ne_zero hc2) hr_q_nz) hc1, fun i => by
        have ha := hu'_eq i; rw [h1 i, h2 i] at ha
        have hc2' := (map_ne_zero (algebraMap K_q K_Q)).2 hc2
        rw [map_mul, map_mul, map_inv₀, mul_assoc, mul_assoc, ← ha, ← mul_assoc, inv_mul_cancel₀ hc2', one_mul]⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hline_idx hline' hdiff
      obtain ⟨c1, hc1, h1⟩ := hline_idx; obtain ⟨c2, hc2, h2⟩ := hline'
      exact hdiff ⟨c2⁻¹ * algebraMap K_q K_Q r_q * c1, mul_ne_zero (mul_ne_zero (inv_ne_zero hc2) ((map_ne_zero _).2 hr_q_nz)) hc1, fun i => by
        have ha := hu'_eq i; rw [h1 i, h2 i] at ha
        rw [mul_assoc, mul_assoc, ← ha, ← mul_assoc, inv_mul_cancel₀ hc2, one_mul]⟩
  -- 1. `(fibers.map List.length).sum = n0.length` and `fibers.any (·.isEmpty) = false`
  have hsum_len : (fibers.map List.length).sum = n0.length := by
    have h1 : (fibers.map List.length).sum = ∑ idx : Fin ptsA.length, (fibers[idx.1]'(by simp [fibers])).length := by
      have hlen : fibers.length = ptsA.length := by simp [fibers]
      rw [← Fin.sum_univ_getElem (l := fibers.map List.length)]
      refine Finset.sum_bij (fun i _ => ⟨i.1, by have := i.2; simp [fibers] at this; exact this⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (congrArg (fun x : Fin ptsA.length => x.1) h))
        (fun j _ => ⟨⟨j.1, by simp [fibers]⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => by simp [fibers])
    rw [h1]
    have hcard : ∀ idx : Fin ptsA.length, (fibers[idx.1]'(by simp [fibers])).length =
        (n0.toFinset.filter fun z => decide (z ∈ fibers[idx.1]'(by simp [fibers]))).card := fun idx => by
      rw [← List.toFinset_card_of_nodup (by dsimp only [fibers]; rw [List.getElem_map]; exact hn0_nd.filter _)]
      congr 1; ext z; simp only [Finset.mem_filter, List.mem_toFinset, decide_eq_true_eq]
      exact ⟨fun h => ⟨(hn0_spec z).2 (let ⟨u, w, hu, hw, hιz, _⟩ := (hmem_fiber idx z).1 h; ⟨u, w, hu, hw, hιz⟩), h⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl fun idx _ => hcard idx, ← Finset.card_biUnion (by
      intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [Finset.mem_filter, List.mem_toFinset, decide_eq_true_eq] at hz1 hz2
      exact hij (((huniq_n0 z hz1.1).unique hz1.2 hz2.2)))]
    have hunion : Finset.univ.biUnion (fun idx : Fin ptsA.length =>
        n0.toFinset.filter fun z => decide (z ∈ fibers[idx.1]'(by simp [fibers]))) = n0.toFinset := by
      ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, List.mem_toFinset, decide_eq_true_eq]
      exact ⟨fun ⟨_, h, _⟩ => h, fun h => let ⟨idx, hidx, _⟩ := huniq_n0 z h; ⟨idx, h, hidx⟩⟩
    rw [hunion, List.toFinset_card_of_nodup hn0_nd]
  have hno_empty : fibers.any (·.isEmpty) = false := by
    rw [Bool.eq_false_iff]; intro h; obtain ⟨fib, hfib, hemp⟩ := List.any_eq_true.1 h
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hfib
    have hidx' : idx < ptsA.length := by simpa [fibers] using hidx
    let hd := (ptsA[idx]'hidx').headD src0
    obtain ⟨_, hSA, w, hw, hιhd⟩ := hr0_spec hd (hhead_r0 ⟨idx, hidx'⟩).1
    have hmem : hd ∈ fibers[idx]'hidx := (hmem_fiber ⟨idx, hidx'⟩ hd).2 ⟨_, w, hSA, hw, hιhd, by
      cases useSmall with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨1, one_ne_zero, fun _ => by simp [hd]⟩
      | true => simp only [↓reduceIte]; exact ⟨1, one_ne_zero, fun _ => by rw [map_one, one_mul]⟩⟩
    rw [List.isEmpty_iff.1 hemp] at hmem; cases hmem
  -- 2. Exact `fibArr` characterization!
  let fibArr := (fibers.mapIdx fun idx fib => (idx, fib)).foldl (fun arr (idx, fib) =>
    fib.foldl (fun a d => a.set! d.1 (some idx)) arr) (Array.replicate f.natDegree none)
  have hfibArr_spec : ∀ (d : Fin f.natDegree) (idx : ℕ),
      fibArr.getD d.1 none = some idx ↔ ∃ h : idx < ptsA.length, d ∈ fibers[idx]'(by simp [fibers, h]) := by
    -- Track foldl over pairwise disjoint lists `fibers`!
    have hinner : ∀ (l : List (Fin f.natDegree)) (idx : ℕ) (arr : Array (Option ℕ)), arr.size = f.natDegree →
        let arr' := l.foldl (fun a d => a.set! d.1 (some idx)) arr
        arr'.size = f.natDegree ∧ ∀ d : Fin f.natDegree,
          arr'.getD d.1 none = if d ∈ l then some idx else arr.getD d.1 none := fun l idx => by
      induction l with
      | nil => intro arr hsz; exact ⟨hsz, fun d => by simp⟩
      | cons x rest ih =>
        intro arr hsz; rw [List.foldl_cons]
        have h1 : (arr.set! x.1 (some idx)).size = f.natDegree := by simp [hsz]
        have hrec := ih _ h1
        refine ⟨hrec.1, fun d => ?_⟩
        rw [hrec.2 d]
        by_cases hdr : d ∈ rest
        · simp [hdr]
        · rw [if_neg hdr]
          have hx_lt : x.1 < arr.size := hsz.symm ▸ x.2
          have hd_lt : d.1 < arr.size := hsz.symm ▸ d.2
          by_cases hdx : d = x
          · subst hdx; simp [Array.getD, Array.set!, Array.setIfInBounds, hx_lt]
          · simp only [List.mem_cons, hdx, hdr, or_self, ↓reduceIte]
            simp only [Array.getD, Array.set!, Array.setIfInBounds, hx_lt, ↓reduceDIte, Array.size_set, hd_lt]
            exact Array.getElem_set_ne hx_lt hd_lt (fun h => hdx (Fin.ext h.symm))
    -- Track foldl over pairwise-disjoint `fibers` using `List.Pairwise`:
    have houter' : ∀ (l : List (ℕ × List (Fin f.natDegree))) (arr : Array (Option ℕ)), arr.size = f.natDegree →
        l.Pairwise (fun p₁ p₂ => ∀ d, d ∈ p₁.2 → d ∉ p₂.2) →
        let arr' := l.foldl (fun a pr => pr.2.foldl (fun a' d => a'.set! d.1 (some pr.1)) a) arr
        arr'.size = f.natDegree ∧ ∀ d : Fin f.natDegree,
          (∀ p ∈ l, d ∈ p.2 → arr'.getD d.1 none = some p.1) ∧
          ((∀ p ∈ l, d ∉ p.2) → arr'.getD d.1 none = arr.getD d.1 none) := fun l => by
      induction l with
      | nil => intro arr hsz _; exact ⟨hsz, fun d => ⟨(fun _ h => by cases h), fun _ => rfl⟩⟩
      | cons hd tl ih =>
        intro arr hsz hpw; rw [List.foldl_cons]
        rw [List.pairwise_cons] at hpw
        have hin := hinner hd.2 hd.1 arr hsz
        have hrec := ih _ hin.1 hpw.2
        refine ⟨hrec.1, fun d => ⟨fun p hp hd_p => ?_, fun hall => ?_⟩⟩
        · rcases List.mem_cons.1 hp with rfl | hp'
          · rw [(hrec.2 d).2 (fun q hq => hpw.1 q hq d hd_p), hin.2 d, if_pos hd_p]
          · exact (hrec.2 d).1 p hp' hd_p
        · rw [(hrec.2 d).2 (fun q hq => hall q (List.mem_cons_of_mem _ hq)), hin.2 d,
            if_neg (hall hd List.mem_cons_self)]
    have hpw_map : (fibers.mapIdx fun idx fib => (idx, fib)).Pairwise (fun p₁ p₂ => ∀ d, d ∈ p₁.2 → d ∉ p₂.2) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij d hd1 hd2
      simp only [List.length_mapIdx] at hi hj
      simp only [List.getElem_mapIdx] at hd1 hd2
      have hi' : i < ptsA.length := by simpa [fibers] using hi
      have hj' : j < ptsA.length := by simpa [fibers] using hj
      have hd_n0 : d ∈ n0 := (hn0_spec d).2 (let ⟨u, w, hu, hw, hιd, _⟩ := (hmem_fiber ⟨i, hi'⟩ d).1 hd1; ⟨u, w, hu, hw, hιd⟩)
      have heq : (⟨i, hi'⟩ : Fin ptsA.length) = ⟨j, hj'⟩ := (huniq_n0 d hd_n0).unique hd1 hd2
      exact absurd (congrArg Fin.val heq) (ne_of_lt hij)
    have ho := (houter' (fibers.mapIdx fun idx fib => (idx, fib)) (Array.replicate f.natDegree none) (by simp) hpw_map).2
    intro d idx
    constructor
    · intro hget
      by_cases hmem : ∃ p ∈ fibers.mapIdx (fun idx fib => (idx, fib)), d ∈ p.2
      · obtain ⟨p, hp, hdp⟩ := hmem
        have h1 := (ho d).1 p hp hdp
        rw [hget] at h1; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
        simp only [List.length_mapIdx] at hi; simp only [List.getElem_mapIdx] at h1 hdp
        have hi' : i < ptsA.length := by simpa [fibers] using hi
        obtain rfl := Option.some.inj h1.symm; exact ⟨hi', hdp⟩
      · push Not at hmem
        have hnone := (ho d).2 hmem
        rw [hget] at hnone; simp [Array.getD, d.2] at hnone
    · rintro ⟨hidx, hd_fib⟩
      refine (ho d).1 (idx, fibers[idx]'(by simp [fibers, hidx])) ?_ hd_fib
      exact List.mem_iff_getElem.2 ⟨idx, by simp [fibers, hidx], by simp⟩
  have hokPart : (n0.all (fun d => (fibArr.getD d.1 none).isSome) &&
      (fibers.mapIdx fun idx fib => (idx, fib)).all fun (idx, fib) =>
        fib.all fun d => fibArr.getD d.1 none == some idx) = true := by
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
    refine ⟨fun d hd => ?_, fun p hp => List.all_eq_true.2 fun d hd => beq_iff_eq.2 ?_⟩
    · obtain ⟨idx, hidx, _⟩ := huniq_n0 d hd
      rw [(hfibArr_spec d idx.1).2 ⟨idx.2, hidx⟩]; rfl
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
      simp only [List.length_mapIdx] at hi; simp only [List.getElem_mapIdx] at hd ⊢
      exact (hfibArr_spec d i).2 ⟨by simpa [fibers] using hi, hd⟩
  -- 3. `okOrb3 = true` (since every `g ∈ GalLab f ℓ` preserves `n0` and both `K_q`-lines and `K_Q`-lines!)
  obtain ⟨_, horb3_spec⟩ := tupleOrbBoundedP_spec hO hg 3 (by decide)
  rw [← horb3] at horb3_spec
  have hokOrb3 : (orb3.all fun B => match B with
      | [] => true
      | t0 :: _ =>
        let fibOf (t : Fin 3 ↪ Fin f.natDegree) : Option ℕ × Option ℕ :=
          (fibArr.getD (idxVec (fun k => vecIdx (t 1) k - vecIdx (t 0) k)).1 none,
           fibArr.getD (idxVec (fun k => vecIdx (t 2) k - vecIdx (t 0) k)).1 none)
        let sameFib (t : Fin 3 ↪ Fin f.natDegree) : Bool :=
          match fibOf t with | (some j1, some j2) => j1 == j2 | _ => false
        match fibOf t0 with
        | (some _, some _) => B.all fun t => sameFib t == sameFib t0
        | _ => B.all fun t => let (f1, f2) := fibOf t; f1.isNone || f2.isNone) = true := by
    refine List.all_eq_true.2 fun B_orb hB => ?_
    cases hBeq : B_orb with
    | nil => rfl
    | cons t0 rest =>
      have hact_d : ∀ (g : GalLab f ℓ) (d : Fin f.natDegree),
          (fibArr.getD d.1 none).isSome = (fibArr.getD (idxVec (c2LinPartHom hvi hiv hAGL g (vecIdx d))).1 none).isSome := fun g d => by
        obtain ⟨σ, σB, gA, gB, hσc, haA, hsA, haB, hsB, hSA_g, hWB_g, htm⟩ := hG_split g
        have hlin_iff : ∀ d' : Fin f.natDegree, (fibArr.getD d'.1 none).isSome = true ↔ d' ∈ n0 := fun d' => by
          rw [Option.isSome_iff_exists]
          exact ⟨fun ⟨idx, hidx⟩ => let ⟨hi, hmem⟩ := (hfibArr_spec d' idx).1 hidx;
              (hn0_spec d').2 (let ⟨u, w, hu, hw, hιd, _⟩ := (hmem_fiber ⟨idx, hi⟩ d').1 hmem; ⟨u, w, hu, hw, hιd⟩),
            fun hd' => let ⟨idx, hidx, _⟩ := huniq_n0 d' hd'; ⟨idx.1, (hfibArr_spec d' idx.1).2 ⟨idx.2, hidx⟩⟩⟩
        rw [Bool.eq_iff_iff, hlin_iff, hlin_iff, hn0_spec, hn0_spec]
        constructor
        · rintro ⟨u, w, huSA, hw, hιd⟩
          refine ⟨gA u, gB w, (hSA_g u).1 huSA, (hWB_g w).1 hw, ?_⟩
          rw [hiv, ← htm u w, ← hιd, AddEquiv.symm_apply_apply]
        · rintro ⟨u', w', hu'SA, hw', hιgd⟩
          have hι1 : ι (c2LinPartHom hvi hiv hAGL g (vecIdx d)) =
              ι (c2LinPartHom hvi hiv hAGL g (ι.symm (gA.symm u' ⊗ₜ[K_q] gB.symm w'))) := by
            rw [htm, gA.apply_symm_apply, gB.apply_symm_apply, ← hiv (c2LinPartHom hvi hiv hAGL g (vecIdx d)), hιgd]
          exact ⟨gA.symm u', gB.symm w', (hSA_g _).2 (by simpa using hu'SA), (hWB_g _).2 (by simpa using hw'),
            by rw [(c2LinPartHom hvi hiv hAGL g).injective (ι.injective hι1)]; exact ι.apply_symm_apply _⟩
      have hsame_g : ∀ (g : GalLab f ℓ) (d₁ d₂ : Fin f.natDegree) (j1 j2 k1 k2 : ℕ),
          fibArr.getD d₁.1 none = some j1 → fibArr.getD d₂.1 none = some j2 →
          fibArr.getD (idxVec (c2LinPartHom hvi hiv hAGL g (vecIdx d₁))).1 none = some k1 →
          fibArr.getD (idxVec (c2LinPartHom hvi hiv hAGL g (vecIdx d₂))).1 none = some k2 →
          (j1 = j2 ↔ k1 = k2) := fun g d₁ d₂ j1 j2 k1 k2 hj1 hj2 hk1 hk2 => by
        obtain ⟨σ, σB, gA, gB, hσc, haA, hsA, haB, hsB, hSA_g, hWB_g, htm⟩ := hG_split g
        obtain ⟨hj1_lt, hm1⟩ := (hfibArr_spec d₁ j1).1 hj1
        obtain ⟨hj2_lt, hm2⟩ := (hfibArr_spec d₂ j2).1 hj2
        obtain ⟨hk1_lt, hmk1⟩ := (hfibArr_spec _ k1).1 hk1
        obtain ⟨hk2_lt, hmk2⟩ := (hfibArr_spec _ k2).1 hk2
        obtain ⟨u1, w1, hu1, hw1, hι1, hl1⟩ := (hmem_fiber ⟨j1, hj1_lt⟩ d₁).1 hm1
        obtain ⟨u2, w2, hu2, hw2, hι2, hl2⟩ := (hmem_fiber ⟨j2, hj2_lt⟩ d₂).1 hm2
        obtain ⟨u1', w1', hu1', hw1', hι1', hlk1⟩ := (hmem_fiber ⟨k1, hk1_lt⟩ _).1 hmk1
        obtain ⟨u2', w2', hu2', hw2', hι2', hlk2⟩ := (hmem_fiber ⟨k2, hk2_lt⟩ _).1 hmk2
        have hgu1 : ι (vecIdx (idxVec (c2LinPartHom hvi hiv hAGL g (vecIdx d₁)))) = gA u1 ⊗ₜ[K_q] gB w1 := by
          rw [hiv, ← htm u1 w1, ← hι1, AddEquiv.symm_apply_apply]
        have hgu2 : ι (vecIdx (idxVec (c2LinPartHom hvi hiv hAGL g (vecIdx d₂)))) = gA u2 ⊗ₜ[K_q] gB w2 := by
          rw [hiv, ← htm u2 w2, ← hι2, AddEquiv.symm_apply_apply]
        have hscale_q : ∀ (x₁ x₂ : A) (y₁ y₂ : B), x₁ ≠ 0 → x₂ ≠ 0 → y₁ ≠ 0 → y₂ ≠ 0 →
            x₁ ⊗ₜ[K_q] y₁ = x₂ ⊗ₜ[K_q] y₂ → ∃ r : K_q, r ≠ 0 ∧ ∀ i, x₂ i = algebraMap K_q K_Q r * x₁ i := fun x₁ x₂ y₁ y₂ _ hx₂ _ hy₂ heq => by
          have hm := congrArg (c2MatTensorEquiv a₀ b).symm heq
          obtain ⟨m0, hm0⟩ : ∃ m, y₂ m ≠ 0 := by by_contra h; push Not at h; exact hy₂ (funext h)
          have hy1m : y₁ m0 ≠ 0 := fun h0 => by
            obtain ⟨i0, hi0⟩ : ∃ i, x₂ i ≠ 0 := by by_contra h; push Not at h; exact hx₂ (funext h)
            have h1 := congrFun (congrFun hm i0) m0
            rw [c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul, h0, map_zero, zero_mul] at h1
            exact mul_ne_zero ((map_ne_zero _).2 hm0) hi0 h1.symm
          refine ⟨y₁ m0 * (y₂ m0)⁻¹, mul_ne_zero hy1m (inv_ne_zero hm0), fun i => ?_⟩
          have h1 := congrFun (congrFun hm i) m0
          rw [c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul] at h1
          have hm0' := (map_ne_zero (algebraMap K_q K_Q)).2 hm0
          rw [map_mul, map_inv₀, mul_comm (algebraMap K_q K_Q (y₁ m0)), mul_assoc, h1, ← mul_assoc, inv_mul_cancel₀ hm0', one_mul]
        have hgB0 : gB 0 = 0 := add_left_cancel (a := gB 0) (by have := haB 0 0; rw [add_zero] at this; rw [add_zero]; exact this.symm)
        obtain ⟨r1, hr1, hru1⟩ := hscale_q (gA u1) u1' (gB w1) w1' (fun h0 => hSA_nz (h0 ▸ (hSA_g u1).1 hu1))
          (fun h0 => hSA_nz (h0 ▸ hu1')) (fun h0 => hWB_nz (h0 ▸ (hWB_g w1).1 hw1)) (fun h0 => hWB_nz (h0 ▸ hw1')) (hgu1.symm.trans hι1')
        obtain ⟨r2, hr2, hru2⟩ := hscale_q (gA u2) u2' (gB w2) w2' (fun h0 => hSA_nz (h0 ▸ (hSA_g u2).1 hu2))
          (fun h0 => hSA_nz (h0 ▸ hu2')) (fun h0 => hWB_nz (h0 ▸ (hWB_g w2).1 hw2)) (fun h0 => hWB_nz (h0 ▸ hw2')) (hgu2.symm.trans hι2')
        -- Both `j1 = j2` and `k1 = k2` are equivalent to `u1, u2` lying on the same `K_q`/`K_Q`-line!
        have hline_j : j1 = j2 ↔ (if useSmall then ∃ c : K_q, c ≠ 0 ∧ u2 = algebraMap K_q K_Q c • u1 else ∃ c : K_Q, c ≠ 0 ∧ u2 = c • u1) := by
          constructor
          · rintro rfl
            cases useSmall with
            | true =>
              simp only [↓reduceIte] at hl1 hl2 ⊢
              obtain ⟨c1, hc1, h1⟩ := hl1; obtain ⟨c2, hc2, h2⟩ := hl2
              refine ⟨c2 * c1⁻¹, mul_ne_zero hc2 (inv_ne_zero hc1), funext fun i => ?_⟩
              change u2 i = algebraMap K_q K_Q (c2 * c1⁻¹) * u1 i
              rw [h1 i, h2 i, map_mul, map_inv₀]; field_simp [(map_ne_zero (algebraMap K_q K_Q)).2 hc1]
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hl1 hl2 ⊢
              obtain ⟨c1, hc1, h1⟩ := hl1; obtain ⟨c2, hc2, h2⟩ := hl2
              refine ⟨c2 * c1⁻¹, mul_ne_zero hc2 (inv_ne_zero hc1), funext fun i => ?_⟩
              change u2 i = (c2 * c1⁻¹) * u1 i; rw [h1 i, h2 i]; field_simp [hc1]
          · intro hcu; by_contra hne
            have hdiff := hpts_diff ⟨j1, hj1_lt⟩ ⟨j2, hj2_lt⟩ (fun h => hne (congrArg Fin.val h)) _ (hhead_r0 ⟨j1, hj1_lt⟩).2 _ (hhead_r0 ⟨j2, hj2_lt⟩).2
            cases useSmall with
            | true =>
              simp only [↓reduceIte] at hl1 hl2 hcu hdiff
              obtain ⟨c1, hc1, h1⟩ := hl1; obtain ⟨c2, hc2, h2⟩ := hl2; obtain ⟨c, hc, hce⟩ := hcu
              exact hdiff ⟨c2⁻¹ * c * c1, mul_ne_zero (mul_ne_zero (inv_ne_zero hc2) hc) hc1, fun i => by
                have hi := congrFun hce i; change u2 i = algebraMap K_q K_Q c * u1 i at hi; rw [h1 i, h2 i] at hi
                have hc2' := (map_ne_zero (algebraMap K_q K_Q)).2 hc2
                rw [map_mul, map_mul, map_inv₀, mul_assoc, mul_assoc, ← hi, ← mul_assoc, inv_mul_cancel₀ hc2', one_mul]⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hl1 hl2 hcu hdiff
              obtain ⟨c1, hc1, h1⟩ := hl1; obtain ⟨c2, hc2, h2⟩ := hl2; obtain ⟨c, hc, hce⟩ := hcu
              exact hdiff ⟨c2⁻¹ * c * c1, mul_ne_zero (mul_ne_zero (inv_ne_zero hc2) hc) hc1, fun i => by
                have hi := congrFun hce i; change u2 i = c * u1 i at hi; rw [h1 i, h2 i] at hi
                rw [mul_assoc, mul_assoc, ← hi, ← mul_assoc, inv_mul_cancel₀ hc2, one_mul]⟩
        have hline_k : k1 = k2 ↔ (if useSmall then ∃ c : K_q, c ≠ 0 ∧ u2' = algebraMap K_q K_Q c • u1' else ∃ c : K_Q, c ≠ 0 ∧ u2' = c • u1') := by
          constructor
          · rintro rfl
            cases useSmall with
            | true =>
              simp only [↓reduceIte] at hlk1 hlk2 ⊢
              obtain ⟨c1, hc1, h1⟩ := hlk1; obtain ⟨c2, hc2, h2⟩ := hlk2
              refine ⟨c2 * c1⁻¹, mul_ne_zero hc2 (inv_ne_zero hc1), funext fun i => ?_⟩
              change u2' i = algebraMap K_q K_Q (c2 * c1⁻¹) * u1' i
              rw [h1 i, h2 i, map_mul, map_inv₀]; field_simp [(map_ne_zero (algebraMap K_q K_Q)).2 hc1]
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hlk1 hlk2 ⊢
              obtain ⟨c1, hc1, h1⟩ := hlk1; obtain ⟨c2, hc2, h2⟩ := hlk2
              refine ⟨c2 * c1⁻¹, mul_ne_zero hc2 (inv_ne_zero hc1), funext fun i => ?_⟩
              change u2' i = (c2 * c1⁻¹) * u1' i; rw [h1 i, h2 i]; field_simp [hc1]
          · intro hcu; by_contra hne
            have hdiff := hpts_diff ⟨k1, hk1_lt⟩ ⟨k2, hk2_lt⟩ (fun h => hne (congrArg Fin.val h)) _ (hhead_r0 ⟨k1, hk1_lt⟩).2 _ (hhead_r0 ⟨k2, hk2_lt⟩).2
            cases useSmall with
            | true =>
              simp only [↓reduceIte] at hlk1 hlk2 hcu hdiff
              obtain ⟨c1, hc1, h1⟩ := hlk1; obtain ⟨c2, hc2, h2⟩ := hlk2; obtain ⟨c, hc, hce⟩ := hcu
              exact hdiff ⟨c2⁻¹ * c * c1, mul_ne_zero (mul_ne_zero (inv_ne_zero hc2) hc) hc1, fun i => by
                have hi := congrFun hce i; change u2' i = algebraMap K_q K_Q c * u1' i at hi; rw [h1 i, h2 i] at hi
                have hc2' := (map_ne_zero (algebraMap K_q K_Q)).2 hc2
                rw [map_mul, map_mul, map_inv₀, mul_assoc, mul_assoc, ← hi, ← mul_assoc, inv_mul_cancel₀ hc2', one_mul]⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hlk1 hlk2 hcu hdiff
              obtain ⟨c1, hc1, h1⟩ := hlk1; obtain ⟨c2, hc2, h2⟩ := hlk2; obtain ⟨c, hc, hce⟩ := hcu
              exact hdiff ⟨c2⁻¹ * c * c1, mul_ne_zero (mul_ne_zero (inv_ne_zero hc2) hc) hc1, fun i => by
                have hi := congrFun hce i; change u2' i = c * u1' i at hi; rw [h1 i, h2 i] at hi
                rw [mul_assoc, mul_assoc, ← hi, ← mul_assoc, inv_mul_cancel₀ hc2, one_mul]⟩
        rw [hline_j, hline_k]
        cases useSmall with
        | true =>
          simp only [↓reduceIte]
          constructor
          · rintro ⟨c, hc, hce⟩
            refine ⟨r2 * σB c * r1⁻¹, mul_ne_zero (mul_ne_zero hr2 ((map_ne_zero σB).2 hc)) (inv_ne_zero hr1), funext fun i => ?_⟩
            have h1 := hru1 i; have h2 := hru2 i
            have hga := congrFun (hsA (algebraMap K_q K_Q c) u1) i; rw [← hce, ← hσc c] at hga
            change u2' i = algebraMap K_q K_Q (r2 * σB c * r1⁻¹) * u1' i
            have hr1' := (map_ne_zero (algebraMap K_q K_Q)).2 hr1
            rw [h2, h1, hga, map_mul, map_mul, map_inv₀]
            calc algebraMap K_q K_Q r2 * (algebraMap K_q K_Q (σB c) * gA u1 i)
                = algebraMap K_q K_Q r2 * algebraMap K_q K_Q (σB c) * ((algebraMap K_q K_Q r1)⁻¹ * algebraMap K_q K_Q r1) * gA u1 i := by
                  rw [inv_mul_cancel₀ hr1', mul_one, mul_assoc]
              _ = algebraMap K_q K_Q r2 * algebraMap K_q K_Q (σB c) * (algebraMap K_q K_Q r1)⁻¹ * (algebraMap K_q K_Q r1 * gA u1 i) := by ring
          · rintro ⟨c', hc', hce'⟩
            refine ⟨σB.symm (r2⁻¹ * c' * r1), (map_ne_zero σB.symm).2 (mul_ne_zero (mul_ne_zero (inv_ne_zero hr2) hc') hr1), gA.injective ?_⟩
            rw [hsA, ← hσc, RingEquiv.apply_symm_apply]
            funext i; have h1 := hru1 i; have h2 := hru2 i; have hi' := congrFun hce' i
            change u2' i = algebraMap K_q K_Q c' * u1' i at hi'
            change gA u2 i = algebraMap K_q K_Q (r2⁻¹ * c' * r1) * gA u1 i
            rw [h1, h2] at hi'
            have hr2' := (map_ne_zero (algebraMap K_q K_Q)).2 hr2
            rw [map_mul, map_mul, map_inv₀, mul_assoc, mul_assoc, ← hi', ← mul_assoc, inv_mul_cancel₀ hr2', one_mul]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          constructor
          · rintro ⟨c, hc, hce⟩
            refine ⟨algebraMap K_q K_Q r2 * σ c * (algebraMap K_q K_Q r1)⁻¹,
              mul_ne_zero (mul_ne_zero ((map_ne_zero _).2 hr2) ((map_ne_zero σ).2 hc)) (inv_ne_zero ((map_ne_zero _).2 hr1)), funext fun i => ?_⟩
            have h1 := hru1 i; have h2 := hru2 i
            have hga := congrFun (hsA c u1) i; rw [← hce] at hga
            change u2' i = (algebraMap K_q K_Q r2 * σ c * (algebraMap K_q K_Q r1)⁻¹) * u1' i
            have hr1' := (map_ne_zero (algebraMap K_q K_Q)).2 hr1
            rw [h2, h1, hga]
            calc algebraMap K_q K_Q r2 * (σ c * gA u1 i)
                = algebraMap K_q K_Q r2 * σ c * ((algebraMap K_q K_Q r1)⁻¹ * algebraMap K_q K_Q r1) * gA u1 i := by
                  rw [inv_mul_cancel₀ hr1', mul_one, mul_assoc]
              _ = algebraMap K_q K_Q r2 * σ c * (algebraMap K_q K_Q r1)⁻¹ * (algebraMap K_q K_Q r1 * gA u1 i) := by ring
          · rintro ⟨c', hc', hce'⟩
            refine ⟨σ.symm ((algebraMap K_q K_Q r2)⁻¹ * c' * algebraMap K_q K_Q r1),
              (map_ne_zero σ.symm).2 (mul_ne_zero (mul_ne_zero (inv_ne_zero ((map_ne_zero _).2 hr2)) hc') ((map_ne_zero _).2 hr1)), gA.injective ?_⟩
            rw [hsA, RingEquiv.apply_symm_apply]
            funext i; have h1 := hru1 i; have h2 := hru2 i; have hi' := congrFun hce' i
            change u2' i = c' * u1' i at hi'; change gA u2 i = _ * gA u1 i
            rw [h1, h2] at hi'
            have hr2' := (map_ne_zero (algebraMap K_q K_Q)).2 hr2
            rw [mul_assoc, mul_assoc, ← hi', ← mul_assoc, inv_mul_cancel₀ hr2', one_mul]
      dsimp only
      let d01 := idxVec (fun k => vecIdx (t0 1) k - vecIdx (t0 0) k)
      let d02 := idxVec (fun k => vecIdx (t0 2) k - vecIdx (t0 0) k)
      have hdt : ∀ t ∈ t0 :: rest, ∃ g : GalLab f ℓ,
          idxVec (fun k => vecIdx (t 1) k - vecIdx (t 0) k) = idxVec (c2LinPartHom hvi hiv hAGL g (vecIdx d01)) ∧
          idxVec (fun k => vecIdx (t 2) k - vecIdx (t 0) k) = idxVec (c2LinPartHom hvi hiv hAGL g (vecIdx d02)) := fun t ht => by
        obtain ⟨g, hgG, hgt⟩ := (horb3_spec t0 t).1 ⟨t0 :: rest, hBeq ▸ hB, List.mem_cons_self, ht⟩
        refine ⟨⟨g, hgG⟩, congrArg idxVec ?_, congrArg idxVec ?_⟩
        · have h1 : t 1 = g (t0 1) := (congrArg (fun e : Fin 3 ↪ Fin f.natDegree => e 1) hgt).symm
          have h0 : t 0 = g (t0 0) := (congrArg (fun e : Fin 3 ↪ Fin f.natDegree => e 0) hgt).symm
          rw [h1, h0, hiv]; exact (c2LinPartHom_diff hvi hiv hAGL ⟨g, hgG⟩ (t0 0) (t0 1)).symm
        · have h2 : t 2 = g (t0 2) := (congrArg (fun e : Fin 3 ↪ Fin f.natDegree => e 2) hgt).symm
          have h0 : t 0 = g (t0 0) := (congrArg (fun e : Fin 3 ↪ Fin f.natDegree => e 0) hgt).symm
          rw [h2, h0, hiv]; exact (c2LinPartHom_diff hvi hiv hAGL ⟨g, hgG⟩ (t0 0) (t0 2)).symm
      cases hf1 : fibArr.getD d01.1 none with
      | none =>
        refine List.all_eq_true.2 fun t ht => ?_
        obtain ⟨g, hd1, _⟩ := hdt t ht
        have h1 := hact_d g d01; rw [hf1] at h1
        simp only [Bool.or_eq_true]
        exact Or.inl (Option.isSome_eq_false_iff.1 (by rw [← hd1] at h1; exact h1.symm))
      | some j1 =>
        cases hf2 : fibArr.getD d02.1 none with
        | none =>
          refine List.all_eq_true.2 fun t ht => ?_
          obtain ⟨g, _, hd2⟩ := hdt t ht
          have h2 := hact_d g d02; rw [hf2] at h2
          simp only [Bool.or_eq_true]
          exact Or.inr (Option.isSome_eq_false_iff.1 (by rw [← hd2] at h2; exact h2.symm))
        | some j2 =>
          refine List.all_eq_true.2 fun t ht => beq_iff_eq.2 ?_
          obtain ⟨g, hd1, hd2⟩ := hdt t ht
          have hs1 : (fibArr.getD (idxVec (fun k => vecIdx (t 1) k - vecIdx (t 0) k)).1 none).isSome = true := by
            rw [hd1, ← hact_d g d01, hf1]; rfl
          have hs2 : (fibArr.getD (idxVec (fun k => vecIdx (t 2) k - vecIdx (t 0) k)).1 none).isSome = true := by
            rw [hd2, ← hact_d g d02, hf2]; rfl
          obtain ⟨k1, hk1⟩ := Option.isSome_iff_exists.1 hs1
          obtain ⟨k2, hk2⟩ := Option.isSome_iff_exists.1 hs2
          change (match (fibArr.getD (idxVec (fun k => vecIdx (t 1) k - vecIdx (t 0) k)).1 none,
              fibArr.getD (idxVec (fun k => vecIdx (t 2) k - vecIdx (t 0) k)).1 none) with
              | (some a, some b) => a == b | _ => false) = (j1 == j2)
          rw [hk1, hk2]; dsimp only
          rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
          exact (hsame_g g d01 d02 j1 j2 k1 k2 hf1 hf2 (hd1 ▸ hk1) (hd2 ▸ hk2)).symm
  let parts := fibers.map fun fib => (List.finRange f.natDegree).flatMap fun x => fib.filterMap fun d =>
    let y := idxVec (fun k => vecIdx x k + vecIdx d k)
    if hne : x ≠ y then some (⟨![x, y], fun a1 a2 h => by
      fin_cases a1 <;> fin_cases a2 <;> first | rfl | exact absurd h hne | exact absurd h.symm hne⟩ : Fin 2 ↪ Fin f.natDegree) else none
  have haux : c2BuildProjBlocksAux F f₀ vecIdx idxVec orb3 src0 n0 coordsA toTensor useSmall ptsA =
      some (parts.flatten, parts, fibArr) := by
    refine c2BuildProjBlocksAux_eq_some F f₀ vecIdx idxVec orb3 src0 n0 coordsA toTensor useSmall ptsA
      fibers rfl hsum_len hno_empty fibArr rfl hokPart ?_ parts rfl
    refine List.all_eq_true.2 fun B hB => ?_
    have hB' := List.all_eq_true.1 hokOrb3 B hB
    cases B with
    | nil => rfl
    | cons t0 tl =>
      dsimp only at hB' ⊢
      cases h1 : fibArr.getD (idxVec fun k => vecIdx (t0 1) k - vecIdx (t0 0) k).1 none <;>
        cases h2 : fibArr.getD (idxVec fun k => vecIdx (t0 2) k - vecIdx (t0 0) k).1 none <;>
        (rw [h1, h2] at hB'; dsimp only at hB' ⊢; refine List.all_eq_true.2 fun t ht => ?_;
         have ht' := List.all_eq_true.1 hB' t ht;
         cases h3 : fibArr.getD (idxVec fun k => vecIdx (t 1) k - vecIdx (t 0) k).1 none <;>
           cases h4 : fibArr.getD (idxVec fun k => vecIdx (t 2) k - vecIdx (t 0) k).1 none <;>
           (rw [h3, h4] at ht'; exact ht'))
  have hn0_inv : ∀ g : GalLab f ℓ, ∀ d : Fin f.natDegree,
      d ∈ n0 ↔ idxVec (c2LinPartHom hvi hiv hAGL g (vecIdx d)) ∈ n0 := fun g d => by
    obtain ⟨σ, σB, gA, gB, _, _, _, haB, _, hSA_g, hWB_g, htm⟩ := hG_split g
    rw [hn0_spec, hn0_spec]
    constructor
    · rintro ⟨u, w, hu, hw, hιd⟩
      exact ⟨gA u, gB w, (hSA_g u).1 hu, (hWB_g w).1 hw,
        by rw [hiv, ← htm u w, ← hιd, AddEquiv.symm_apply_apply]⟩
    · rintro ⟨u', w', hu', hw', hιgd⟩
      have hι1 : ι (c2LinPartHom hvi hiv hAGL g (vecIdx d)) =
          ι (c2LinPartHom hvi hiv hAGL g (ι.symm (gA.symm u' ⊗ₜ[K_q] gB.symm w'))) := by
        rw [htm, gA.apply_symm_apply, gB.apply_symm_apply, ← hiv (c2LinPartHom hvi hiv hAGL g (vecIdx d)), hιgd]
      exact ⟨gA.symm u', gB.symm w', (hSA_g _).2 (by simpa using hu'), (hWB_g _).2 (by simpa using hw'),
        by rw [(c2LinPartHom hvi hiv hAGL g).injective (ι.injective hι1)]; exact ι.apply_symm_apply _⟩
  have hsnd := c2BuildProjBlocksAux_sound hO hg F hvi hiv hsrc0_zero hAGL horb3 hn0_nd hn0_nz hn0_inv haux
  refine ⟨parts.flatten, parts, fibArr, haux, hsnd.1, hsnd.2.1, fun d idx => ?_⟩
  rw [hfibArr_spec d idx.1]
  exact ⟨fun ⟨_, h⟩ => (hmem_fiber idx d).1 h, fun h => ⟨idx.2, (hmem_fiber idx d).2 h⟩⟩

/-! ### Section 3: Completeness of `c2CheckG0PrimOnProj` -/

/-- Completeness of `c2CheckG0PrimOnProj` from `IsPreprimitive act.range (Fin numPts)`. -/
lemma c2CheckG0PrimOnProj_complete {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {src0 : Fin f.natDegree} {numPts : ℕ} (hnum : 2 ≤ numPts)
    {fibArr : Array (Option ℕ)}
    {orb2 : List (List (Fin 2 ↪ Fin f.natDegree))}
    {orb3 : List (List (Fin 3 ↪ Fin f.natDegree))}
    (horb2 : orb2 = (tupleOrbBoundedP f a 2 (by decide)).run O)
    (horb3 : orb3 = (tupleOrbBoundedP f a 3 (by decide)).run O)
    (hfib_bound : ∀ (d : Fin f.natDegree) (idx : ℕ), fibArr.getD d.1 none = some idx → d ≠ src0 ∧ idx < numPts)
    (hfib_ne : ∀ i : Fin numPts, ∃ d : Fin f.natDegree, fibArr.getD d.1 none = some i.1)
    (act : MulAction.stabilizer (GalLab f ℓ) src0 →* Perm (Fin numPts))
    (hact_fib : ∀ (g : MulAction.stabilizer (GalLab f ℓ) src0) (d : Fin f.natDegree) (i : Fin numPts),
      fibArr.getD d.1 none = some i.1 → fibArr.getD (g.1.1 d).1 none = some (act g i).1)
    (hprim : IsPreprimitive act.range (Fin numPts)) :
    c2CheckG0PrimOnProj src0 numPts fibArr orb2 orb3 = true := by
  classical
  obtain ⟨_, horb2_blk⟩ := c2_tupleOrbBoundedP_block_spec hO hg 2 (by decide)
  obtain ⟨horb2_cov, _⟩ := tupleOrbBoundedP_spec hO hg 2 (by decide)
  obtain ⟨_, horb3_blk⟩ := c2_tupleOrbBoundedP_block_spec hO hg 3 (by decide)
  rw [← horb2] at horb2_blk horb2_cov
  rw [← horb3] at horb3_blk
  unfold c2CheckG0PrimOnProj; rw [if_neg (by omega), Bool.and_eq_true]
  constructor
  · -- `okTrans = true`
    refine List.all_eq_true.2 fun j hj => ?_
    have hj_lt : j < numPts := List.mem_range.1 hj
    obtain ⟨d0, hd0⟩ := hfib_ne ⟨0, by omega⟩
    have hd0_ne : d0 ≠ src0 := (hfib_bound d0 0 hd0).1
    obtain ⟨⟨_, ⟨g0, rfl⟩⟩, hgj⟩ := hprim.toIsPretransitive.exists_smul_eq (⟨0, by omega⟩ : Fin numPts) ⟨j, hj_lt⟩
    let t0 : Fin 2 ↪ Fin f.natDegree := ⟨![src0, d0], fun a1 a2 h => by
      fin_cases a1 <;> fin_cases a2 <;> first | rfl | exact absurd h.symm hd0_ne | exact absurd h hd0_ne⟩
    have ht00 : t0 0 = src0 := rfl
    have ht01 : t0 1 = d0 := rfl
    obtain ⟨B, hB, ht0B⟩ := horb2_cov t0
    have htgB : t0.trans g0.1.1.toEmbedding ∈ B := (horb2_blk B hB t0 ht0B _).2 ⟨g0.1.1, g0.1.2, rfl⟩
    refine List.any_eq_true.2 ⟨B, hB, Bool.and_eq_true_iff.2 ⟨List.any_eq_true.2 ⟨t0, ht0B, by simp [ht00, ht01, hd0]⟩,
      List.any_eq_true.2 ⟨t0.trans g0.1.1.toEmbedding, htgB, ?_⟩⟩⟩
    have hg0_src : g0.1.1 src0 = src0 := g0.2
    have hgd0 : fibArr.getD (g0.1.1 d0).1 none = some j := by
      have h1 := hact_fib g0 d0 ⟨0, by omega⟩ hd0
      have h2 : act g0 ⟨0, by omega⟩ = ⟨j, hj_lt⟩ := hgj
      rw [h2] at h1; exact h1
    simp [ht00, ht01, hg0_src, hgd0]
  · -- `okConn = true`
    refine List.all_eq_true.2 fun B hB => ?_
    dsimp only
    let pairs : List (ℕ × ℕ) := B.filterMap fun t =>
      if t 0 != src0 then none
      else match fibArr.getD (t 1).1 none, fibArr.getD (t 2).1 none with
        | some i, some j => if i != j then some (i, j) else none
        | _, _ => none
    change (if pairs.isEmpty then true else _) = true
    by_cases hemp : pairs.isEmpty = true
    · rw [if_pos hemp]
    · rw [if_neg hemp, beq_iff_eq]
      obtain ⟨⟨i0, j0⟩, hij0_mem⟩ := List.isEmpty_eq_false_iff_exists_mem.1 (Bool.eq_false_iff.2 hemp)
      obtain ⟨t0, ht0B, ht0_some⟩ := List.mem_filterMap.1 hij0_mem
      split_ifs at ht0_some with ht00
      cases h1 : fibArr.getD (t0 1).1 none with
      | none => rw [h1] at ht0_some; cases ht0_some
      | some a0 =>
        cases h2 : fibArr.getD (t0 2).1 none with
        | none => rw [h1, h2] at ht0_some; cases ht0_some
        | some b0 =>
          rw [h1, h2] at ht0_some; dsimp only at ht0_some
          split_ifs at ht0_some with hab_ne
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ht0_some).symm
          have ht0_src : t0 0 = src0 := by simpa [bne_iff_ne] using ht00
          have hi0_lt : i0 < numPts := (hfib_bound (t0 1) i0 h1).2
          have hj0_lt : j0 < numPts := (hfib_bound (t0 2) j0 h2).2
          have hij0_ne : (⟨i0, hi0_lt⟩ : Fin numPts) ≠ ⟨j0, hj0_lt⟩ := fun h => by
            have : i0 = j0 := congrArg Fin.val h; simp [this] at hab_ne
          let adjArr : Array (Array Bool) := pairs.foldl (fun mat (i, j) =>
            let mat1 := mat.set! i ((mat.getD i (Array.replicate numPts false)).set! j true)
            mat1.set! j ((mat1.getD j (Array.replicate numPts false)).set! i true))
            (Array.replicate numPts (Array.replicate numPts false))
          let G_B : GraphData := ⟨numPts, fun u v => (adjArr.getD u.1 #[]).getD v.1 false⟩
          have hgetD : ∀ {α} (a : Array α) (i : ℕ) (d : α) (hi : i < a.size), a.getD i d = a[i]'hi :=
            fun a i d hi => by simp [Array.getD, hi]
          have hset_eq : ∀ {α} (a : Array α) (i : ℕ) (v : α) (hi : i < a.size), a.set! i v = a.set i v hi :=
            fun a i v hi => by simp [Array.set!, Array.setIfInBounds, hi]
          have hset_out : ∀ {α} (a : Array α) (i : ℕ) (v : α), ¬ i < a.size → a.set! i v = a :=
            fun a i v h => by simp [Array.set!, Array.setIfInBounds, h]
          let step1 (m : Array (Array Bool)) (r c : ℕ) : Array (Array Bool) :=
            m.set! r ((m.getD r (Array.replicate numPts false)).set! c true)
          have hset1 : ∀ (m : Array (Array Bool)) (r c : ℕ),
              m.size = numPts → (∀ i (hi : i < m.size), (m[i]'hi).size = numPts) →
              (step1 m r c).size = numPts ∧ (∀ i (hi : i < (step1 m r c).size), ((step1 m r c)[i]'hi).size = numPts) ∧
              ∀ u v : Fin numPts, ((step1 m r c).getD u.1 #[]).getD v.1 false = true ↔
                (u.1 = r ∧ v.1 = c) ∨ (m.getD u.1 #[]).getD v.1 false = true := fun m r c hm1 hm2 => by
            have hsz' : (step1 m r c).size = numPts := by simp [step1, hm1]
            refine ⟨hsz', fun i hi => ?_, fun u v => ?_⟩
            · have hi_m : i < m.size := hm1.symm ▸ (hsz' ▸ hi)
              rw [← hgetD _ i #[] hi]; dsimp only [step1]
              by_cases hr : r < m.size
              · rw [hset_eq m r _ hr, hgetD _ i #[] (by simp [hi_m])]
                by_cases hir : i = r
                · subst hir; rw [Array.getElem_set_self, Array.size_set!, hgetD m i _ hr]; exact hm2 i hr
                · rw [Array.getElem_set_ne hr hi_m (Ne.symm hir)]; exact hm2 i hi_m
              · rw [hset_out m r _ hr, hgetD m i #[] hi_m]; exact hm2 i hi_m
            · have hu_m : u.1 < m.size := hm1.symm ▸ u.2
              dsimp only [step1]
              by_cases hr : r < m.size
              · rw [hset_eq m r _ hr, hgetD _ u.1 _ (by simp [hu_m]), hgetD m u.1 _ hu_m]
                by_cases hur : u.1 = r
                · subst hur
                  rw [Array.getElem_set_self, hgetD m u.1 _ hu_m]
                  have hv_r : v.1 < (m[u.1]'hu_m).size := (hm2 u.1 hu_m).symm ▸ v.2
                  rw [hgetD (m[u.1]'hu_m) v.1 _ hv_r]
                  by_cases hc : c < (m[u.1]'hu_m).size
                  · rw [hset_eq _ c true hc, hgetD _ v.1 _ (by simp [hv_r])]
                    by_cases hvc : v.1 = c
                    · subst hvc; simp [Array.getElem_set_self]
                    · rw [Array.getElem_set_ne hc hv_r (Ne.symm hvc)]; simp [hvc]
                  · rw [hset_out _ c true hc, hgetD _ v.1 _ hv_r]
                    have hne : v.1 ≠ c := by omega
                    simp [hne]
                · rw [Array.getElem_set_ne hr hu_m (Ne.symm hur)]; simp [hur]
              · rw [hset_out m r _ hr]
                have hne : u.1 ≠ r := by omega
                simp [hne]
          -- Exact characterization of `G_B.adj u v = true`: `(u.1, v.1) ∈ pairs ∨ (v.1, u.1) ∈ pairs`!
          have hfold_adj : ∀ (l : List (ℕ × ℕ)) (mat : Array (Array Bool)),
              mat.size = numPts → (∀ i (hi : i < mat.size), (mat[i]'hi).size = numPts) →
              let mat' := l.foldl (fun m pr => step1 (step1 m pr.1 pr.2) pr.2 pr.1) mat
              mat'.size = numPts ∧ (∀ i (hi : i < mat'.size), (mat'[i]'hi).size = numPts) ∧
              ∀ u v : Fin numPts, (mat'.getD u.1 #[]).getD v.1 false = true ↔
                (u.1, v.1) ∈ l ∨ (v.1, u.1) ∈ l ∨ (mat.getD u.1 #[]).getD v.1 false = true := fun l => by
            induction l with
            | nil => intro mat h1' h2'; exact ⟨h1', h2', fun _ _ => by simp⟩
            | cons pr tl ih =>
              rcases pr with ⟨r, c⟩
              intro mat h1' h2'
              have hs1 := hset1 mat r c h1' h2'
              have hs2 := hset1 (step1 mat r c) c r hs1.1 hs1.2.1
              have hrec := ih (step1 (step1 mat r c) c r) hs2.1 hs2.2.1
              refine ⟨hrec.1, hrec.2.1, fun u v => ?_⟩
              change ((tl.foldl (fun m pr => step1 (step1 m pr.1 pr.2) pr.2 pr.1)
                (step1 (step1 mat r c) c r)).getD u.1 #[]).getD v.1 false = true ↔ _
              rw [hrec.2.2 u v, hs2.2.2 u v, hs1.2.2 u v]
              simp only [List.mem_cons, Prod.mk.injEq]
              constructor
              · rintro (h | h | ⟨ha, hb⟩ | ⟨ha, hb⟩ | h)
                · exact Or.inl (Or.inr h)
                · exact Or.inr (Or.inl (Or.inr h))
                · exact Or.inr (Or.inl (Or.inl ⟨hb, ha⟩))
                · exact Or.inl (Or.inl ⟨ha, hb⟩)
                · exact Or.inr (Or.inr h)
              · rintro ((⟨ha, hb⟩ | h) | (⟨ha, hb⟩ | h) | h)
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb⟩)))
                · exact Or.inl h
                · exact Or.inr (Or.inr (Or.inl ⟨hb, ha⟩))
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
          have hadj_iff : ∀ u v : Fin numPts, G_B.adj u v = true ↔ (u.1, v.1) ∈ pairs ∨ (v.1, u.1) ∈ pairs := fun u v => by
            have h0 := (hfold_adj pairs (Array.replicate numPts (Array.replicate numPts false)) (by simp) (fun i hi => by simp)).2.2 u v
            have hbase : ((Array.replicate numPts (Array.replicate numPts false)).getD u.1 #[]).getD v.1 false = false := by
              rw [hgetD _ u.1 _ (by simp [u.2]), Array.getElem_replicate, hgetD _ v.1 _ (by simp [v.2]), Array.getElem_replicate]
            change (adjArr.getD u.1 #[]).getD v.1 false = true ↔ _
            rw [h0, hbase]; simp
          -- `pairs` is EXACTLY the `G₀`-orbit of `(i0, j0)`!
          have hpairs_iff : ∀ u v : Fin numPts, (u.1, v.1) ∈ pairs ↔
              ∃ g : MulAction.stabilizer (GalLab f ℓ) src0, act g ⟨i0, hi0_lt⟩ = u ∧ act g ⟨j0, hj0_lt⟩ = v := fun u v => by
            constructor
            · intro hp
              obtain ⟨t, htB, ht_s⟩ := List.mem_filterMap.1 hp
              split_ifs at ht_s with ht0'
              cases ha : fibArr.getD (t 1).1 none with
              | none => rw [ha] at ht_s; cases ht_s
              | some a1 =>
                cases hb' : fibArr.getD (t 2).1 none with
                | none => rw [ha, hb'] at ht_s; cases ht_s
                | some b1 =>
                  rw [ha, hb'] at ht_s; dsimp only at ht_s; split_ifs at ht_s
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ht_s)
                  obtain ⟨g, hgG, hgt⟩ := (horb3_blk B hB t0 ht0B t).1 htB
                  have ht_src : t 0 = src0 := by simpa [bne_iff_ne] using ht0'
                  let g0 : MulAction.stabilizer (GalLab f ℓ) src0 := ⟨⟨g, hgG⟩, by
                    have := congrArg (fun e : Fin 3 ↪ Fin f.natDegree => e 0) hgt
                    simpa [ht0_src, ht_src] using this⟩
                  refine ⟨g0, Fin.ext ?_, Fin.ext ?_⟩
                  · have hx := hact_fib g0 (t0 1) ⟨i0, hi0_lt⟩ h1
                    have h1' : g0.1.1 (t0 1) = t 1 := congrArg (fun e : Fin 3 ↪ Fin f.natDegree => e 1) hgt
                    rw [h1', ha] at hx; exact (Option.some.inj hx).symm
                  · have hx := hact_fib g0 (t0 2) ⟨j0, hj0_lt⟩ h2
                    have h2' : g0.1.1 (t0 2) = t 2 := congrArg (fun e : Fin 3 ↪ Fin f.natDegree => e 2) hgt
                    rw [h2', hb'] at hx; exact (Option.some.inj hx).symm
            · rintro ⟨g, hgu, hgv⟩
              have htB : t0.trans g.1.1.toEmbedding ∈ B := (horb3_blk B hB t0 ht0B _).2 ⟨g.1.1, g.1.2, rfl⟩
              refine List.mem_filterMap.2 ⟨t0.trans g.1.1.toEmbedding, htB, ?_⟩
              have h0 : g.1.1 (t0 0) = src0 := by rw [ht0_src]; exact g.2
              have ha := hact_fib g (t0 1) ⟨i0, hi0_lt⟩ h1; rw [hgu] at ha
              have hb' := hact_fib g (t0 2) ⟨j0, hj0_lt⟩ h2; rw [hgv] at hb'
              have huv_ne : u.1 ≠ v.1 := fun h => hij0_ne ((act g).injective (hgu.trans ((Fin.ext h).trans hgv.symm)))
              simp [h0, ha, hb', huv_ne]
          -- `G_B.toGraph` is `act.range`-invariant, so connected component of `⟨i0, hi0_lt⟩` is a nontrivial block ⇒ `= univ`!
          have hinv_G : ∀ g : act.range, ∀ u v : Fin numPts, G_B.toGraph.Adj (g • u) (g • v) ↔ G_B.toGraph.Adj u v := by
            rintro ⟨_, ⟨g, rfl⟩⟩ u v
            have hadj_g : ∀ x y : Fin numPts, G_B.adj (act g x) (act g y) = true ↔ G_B.adj x y = true := fun x y => by
              rw [hadj_iff, hadj_iff, hpairs_iff, hpairs_iff, hpairs_iff, hpairs_iff]
              constructor
              · rintro (⟨h, h1', h2'⟩ | ⟨h, h1', h2'⟩)
                · exact Or.inl ⟨g⁻¹ * h, by simp [map_mul, h1'], by simp [map_mul, h2']⟩
                · exact Or.inr ⟨g⁻¹ * h, by simp [map_mul, h1'], by simp [map_mul, h2']⟩
              · rintro (⟨h, h1', h2'⟩ | ⟨h, h1', h2'⟩)
                · exact Or.inl ⟨g * h, by simp [map_mul, h1'], by simp [map_mul, h2']⟩
                · exact Or.inr ⟨g * h, by simp [map_mul, h1'], by simp [map_mul, h2']⟩
            show (act g u ≠ act g v ∧ (G_B.adj (act g u) (act g v) = true ∨ G_B.adj (act g v) (act g u) = true)) ↔
              (u ≠ v ∧ (G_B.adj u v = true ∨ G_B.adj v u = true))
            rw [(act g).injective.ne_iff, hadj_g, hadj_g]
          have hreach_g : ∀ g : act.range, ∀ u v : Fin numPts, G_B.toGraph.Reachable (g • u) (g • v) ↔ G_B.toGraph.Reachable u v := by
            have hfwd : ∀ (g : act.range) (u v : Fin numPts), G_B.toGraph.Reachable u v → G_B.toGraph.Reachable (g • u) (g • v) := by
              intro g u v ⟨w⟩; induction w with
              | nil => exact SimpleGraph.Reachable.refl _
              | cons hadj _ ih => exact SimpleGraph.Reachable.trans ⟨SimpleGraph.Walk.cons ((hinv_G g _ _).2 hadj) SimpleGraph.Walk.nil⟩ ih
            intro g u v
            exact ⟨fun h => by simpa using hfwd g⁻¹ (g • u) (g • v) h, hfwd g u v⟩
          let C : Set (Fin numPts) := {v | G_B.toGraph.Reachable ⟨i0, hi0_lt⟩ v}
          have hC_blk : MulAction.IsBlock act.range C := MulAction.isBlock_iff_smul_eq_or_disjoint.2 fun g => by
            by_cases hne : (g • C ∩ C).Nonempty
            · left; obtain ⟨z, ⟨x, hx, hgx⟩, hz⟩ := hne
              ext w; constructor
              · rintro ⟨y, hy, rfl⟩
                have h1 : G_B.toGraph.Reachable (g • x) (g • y) := (hreach_g g x y).2 (hx.symm.trans hy)
                exact hz.trans (hgx ▸ h1)
              · intro hw
                refine ⟨g⁻¹ • w, ?_, by simp⟩
                have h1 : G_B.toGraph.Reachable x (g⁻¹ • w) := by
                  have hz' : g • x = z := hgx
                  have h2 : G_B.toGraph.Reachable (g • x) w := by rw [hz']; exact hz.symm.trans hw
                  simpa using (hreach_g g⁻¹ (g • x) w).2 h2
                exact hx.trans h1
            · exact Or.inr (Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 hne))
          have hC_nontriv : ¬ C.Subsingleton := fun hsub => hij0_ne (hsub (SimpleGraph.Reachable.refl _)
            ⟨SimpleGraph.Walk.cons ⟨hij0_ne, Or.inl ((hadj_iff ⟨i0, hi0_lt⟩ ⟨j0, hj0_lt⟩).2 (Or.inl hij0_mem))⟩ SimpleGraph.Walk.nil⟩)
          have hC_univ : C = Set.univ := (hprim.isTrivialBlock_of_isBlock hC_blk).resolve_left hC_nontriv
          have hmemC : ∀ w : Fin numPts, w ∈ C := fun w => hC_univ.symm ▸ Set.mem_univ w
          have hall_reach : ∀ u v : Fin numPts, G_B.toGraph.Reachable u v := fun u v =>
            (hmemC u).symm.trans (hmemC v)
          -- Hence `compReps G_B = [⟨0, _⟩]`, so `(graphComponents G_B).length = 1`!
          change (graphComponents G_B).length = 1
          rw [graphComponents_eq, List.length_map]
          have hGB_pos : 0 < G_B.N := by change 0 < numPts; omega
          have hreps : compReps G_B = [⟨0, hGB_pos⟩] := by
            have hnd : (compReps G_B).Nodup := (List.nodup_finRange _).filter _
            have h0_mem : (⟨0, hGB_pos⟩ : Fin G_B.N) ∈ compReps G_B := (mem_compReps_iff G_B _).2 fun _ _ => Nat.zero_le _
            have honly : ∀ x ∈ compReps G_B, x = ⟨0, hGB_pos⟩ := fun x hx =>
              Fin.ext (Nat.eq_zero_of_le_zero ((mem_compReps_iff G_B x).1 hx ⟨0, hGB_pos⟩ (hall_reach x ⟨0, hGB_pos⟩)))
            cases hcr : compReps G_B with
            | nil => rw [hcr] at h0_mem; cases h0_mem
            | cons hd tl =>
              have hhd : hd = ⟨0, hGB_pos⟩ := honly hd (by rw [hcr]; exact List.mem_cons_self)
              cases tl with
              | nil => rw [hhd]
              | cons b tl' =>
                exfalso; rw [hcr, List.nodup_cons] at hnd
                have hb_eq : b = ⟨0, hGB_pos⟩ := honly b (by rw [hcr]; exact List.mem_cons_of_mem _ List.mem_cons_self)
                exact hnd.1 (by simp [hhd, hb_eq])
          rw [hreps]; rfl

/-! ### Section 4: Completeness of `c2CheckC3SubfieldP` and `lHBig = none` -/

/-- Completeness of `c2CheckC3SubfieldP` (for both `k = 1` and `k > 1`) together with
`(Core.landauLabP hBig aBig (hBig.natDegree ^ 8)).run O = none`. -/
lemma c2CheckC3SubfieldP_complete {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {orbQ orbBig : List (Fin 2 ↪ Fin f.natDegree)}
    {partsQ partsBig : List (List (Fin 2 ↪ Fin f.natDegree))}
    (hsysQ : IsTupleBlockSystem orbQ partsQ (GalLab f ℓ))
    (hsysB : IsTupleBlockSystem orbBig partsBig (GalLab f ℓ))
    {c0A : ℕ} {c1A : ℤ} {hA : ℤ[X]} {aA : List (ℚ × ℚ)}
    {c0B : ℕ} {c1B : ℤ} {hBig : ℤ[X]} {aBig : List (ℚ × ℚ)}
    (hresA : (lemmaBResolventsP f a 2 orbQ partsQ).run O = some (c0A, c1A, hA, aA))
    (hresB : (lemmaBResolventsP f a 2 orbBig partsBig).run O = some (c0B, c1B, hBig, aBig))
    (k : ℕ) (hk1 : 1 ≤ k) (hB_ge2 : 2 ≤ partsBig.length)
    (actQ : GalLab f ℓ →* Perm (Fin partsQ.length))
    (hactQ_eq : ∀ g : GalLab f ℓ, actQ g =
      permOnTupleBlocks hsysQ.1 hsysQ.2.2.2.1 g.1 (hsysQ.2.2.2.2 g.1 g.2) (hsysQ.2.2.2.2 g.1⁻¹ ((GalLab f ℓ).inv_mem g.2)))
    (actB : GalLab f ℓ →* Perm (Fin partsBig.length))
    (hactB_eq : ∀ g : GalLab f ℓ, actB g =
      permOnTupleBlocks hsysB.1 hsysB.2.2.2.1 g.1 (hsysB.2.2.2.2 g.1 g.2) (hsysB.2.2.2.2 g.1⁻¹ ((GalLab f ℓ).inv_mem g.2)))
    (htransQ : MulAction.IsPretransitive actQ.range (Fin partsQ.length))
    (hprimB : IsPreprimitive actB.range (Fin partsBig.length))
    (hbigB : partsBig.length ^ 8 < Nat.card actB.range)
    (proj : Fin partsQ.length → Fin partsBig.length)
    (hproj_eq : ∀ (g : GalLab f ℓ) (i : Fin partsQ.length), proj (actQ g i) = actB g (proj i))
    (hproj_k1 : k = 1 → Function.Bijective proj)
    (hproj_kgt1 : k ≠ 1 → ∃ m : ℕ, 2 ≤ m ∧ ∀ j : Fin partsBig.length, (Finset.univ.filter fun i => proj i = j).card = m) :
    (c2CheckC3SubfieldP hA hBig k).run O = true ∧
    (Core.landauLabP hBig aBig (hBig.natDegree ^ 8)).run O = none := by
  classical
  obtain ⟨hvA, hHA, hmonA, hsepA, hdegA, hlabA, hgalA⟩ := c2_galLab_resolvent_eq hO hg hsysQ hresA
  obtain ⟨hvB, hHB, hmonB, hsepB, hdegB, hlabB, hgalB⟩ := c2_galLab_resolvent_eq hO hg hsysB hresB
  let eA := finCongr (natDegree_of_prod hHA)
  let eB := finCongr (natDegree_of_prod hHB)
  let ℓA := labelOfProd hvA hHA
  let ℓB := labelOfProd hvB hHB
  have hGalA_eq : GalLab hA ℓA = actQ.range.map (permCongrHom eA.symm).toMonoidHom := by
    ext σ; rw [hgalA σ]; simp only [Subgroup.mem_map, MonoidHom.mem_range]
    constructor
    · rintro ⟨π, hπ, rfl⟩; exact ⟨actQ ⟨π, hπ⟩, ⟨⟨π, hπ⟩, rfl⟩, congrArg eA.symm.permCongr (hactQ_eq ⟨π, hπ⟩)⟩
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨g.1, g.2, congrArg eA.symm.permCongr (hactQ_eq g)⟩
  have hGalB_eq : GalLab hBig ℓB = actB.range.map (permCongrHom eB.symm).toMonoidHom := by
    ext σ; rw [hgalB σ]; simp only [Subgroup.mem_map, MonoidHom.mem_range]
    constructor
    · rintro ⟨π, hπ, rfl⟩; exact ⟨actB ⟨π, hπ⟩, ⟨⟨π, hπ⟩, rfl⟩, congrArg eB.symm.permCongr (hactB_eq ⟨π, hπ⟩)⟩
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨g.1, g.2, congrArg eB.symm.permCongr (hactB_eq g)⟩
  -- `hA` and `hBig` are monic, separable, positive degree, with transitive Galois groups ⇒ irreducible!
  have hQ_pos : 0 < partsQ.length := by
    by_cases hk : k = 1
    · have := Fintype.card_congr (Equiv.ofBijective proj (hproj_k1 hk)); simp at this; omega
    · obtain ⟨m, hm, hfib⟩ := hproj_kgt1 hk
      have hcard := hfib ⟨0, by omega⟩
      have hne : (Finset.univ.filter fun i : Fin partsQ.length => proj i = ⟨0, by omega⟩).Nonempty :=
        Finset.card_pos.1 (by omega)
      obtain ⟨i, _⟩ := hne; exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  have htransA : MulAction.IsPretransitive (GalLab hA ℓA) (Fin hA.natDegree) := ⟨fun x y => by
    obtain ⟨⟨π, hπ⟩, hxy⟩ := htransQ.exists_smul_eq (eA x) (eA y)
    refine ⟨⟨eA.symm.permCongr π, by rw [hGalA_eq]; exact ⟨π, hπ, rfl⟩⟩, ?_⟩
    change eA.symm (π (eA x)) = y; rw [show π (eA x) = eA y from hxy, eA.symm_apply_apply]⟩
  have hprim_galB : IsPreprimitive (GalLab hBig ℓB) (Fin hBig.natDegree) := by
    rw [hGalB_eq]
    haveI : MulAction.IsPretransitive (actB.range.map (permCongrHom eB.symm).toMonoidHom) (Fin hBig.natDegree) := ⟨fun x y => by
      obtain ⟨⟨π, hπ⟩, hxy⟩ := hprimB.toIsPretransitive.exists_smul_eq (eB x) (eB y)
      refine ⟨⟨eB.symm.permCongr π, ⟨π, hπ, rfl⟩⟩, ?_⟩
      change eB.symm (π (eB x)) = y; rw [show π (eB x) = eB y from hxy, eB.symm_apply_apply]⟩
    refine ⟨fun {S} hS => ?_⟩
    have hblk : MulAction.IsBlock actB.range (eB '' S) := MulAction.isBlock_iff_smul_eq_or_disjoint.2 fun ⟨π, hπ⟩ => by
      rcases MulAction.isBlock_iff_smul_eq_or_disjoint.1 hS ⟨eB.symm.permCongr π, ⟨π, hπ, rfl⟩⟩ with heq | hdisj
      · left; ext y
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          have hmem : eB.symm (π (eB x)) ∈ S := by rw [← heq]; exact ⟨x, hx, rfl⟩
          exact ⟨eB.symm (π (eB x)), hmem, eB.apply_symm_apply _⟩
        · rintro ⟨x, hx, rfl⟩
          have hmem : x ∈ (⟨eB.symm.permCongr π, ⟨π, hπ, rfl⟩⟩ : actB.range.map (permCongrHom eB.symm).toMonoidHom) • S := by
            rw [heq]; exact hx
          obtain ⟨z, hz, hzx⟩ := hmem
          exact ⟨eB z, ⟨z, hz, rfl⟩, by change π (eB z) = eB x; rw [← hzx]; exact (eB.apply_symm_apply _).symm⟩
      · right; rw [Set.disjoint_left]; rintro y ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨z, hz, hzy⟩
        have hzy' : π (eB x) = eB z := hzy.symm
        exact Set.disjoint_left.1 hdisj ⟨x, hx, by change eB.symm (π (eB x)) = z; rw [hzy', eB.symm_apply_apply]⟩ hz
    rcases hprimB.isTrivialBlock_of_isBlock hblk with hsub | huniv
    · exact Or.inl fun x hx y hy => eB.injective (hsub ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)
    · exact Or.inr (Set.eq_univ_iff_forall.2 fun y => by
        obtain ⟨x, hx, hxy⟩ := (Set.eq_univ_iff_forall.1 huniv (eB y)); exact (eB.injective hxy) ▸ hx)
  obtain ⟨hirrA, hfacA⟩ := c2_irreducible_of_galLab_trans hO hmonA hsepA (hdegA ▸ hQ_pos) ℓA htransA
  obtain ⟨hirrB, hfacB⟩ := c2_irreducible_of_galLab_trans hO hmonB hsepB (hdegB ▸ (by omega)) ℓB hprim_galB.toIsPretransitive
  have hprim_iff : ∀ {H : ℤ[X]}, H.Monic → Irreducible H →
      ((Core.primTest H).run O = true ↔ IsPrimitiveGal H) ∧ (IsPrimitiveGal H ↔ (ansChain O H).length ≤ 2) := fun {H} hm hf => by
    have hirr : Irreducible (fQ H) := by
      have h1 := (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 hf
      rwa [algebraMap_int_eq] at h1
    have hdeg : (fQ H).degree ≠ 0 := by rw [Polynomial.degree_eq_natDegree hirr.ne_zero]; exact_mod_cast hirr.natDegree_pos.ne'
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ (fQ H) hdeg
    have hαr : α ∈ (fQ H).rootSet ℂ := (Polynomial.mem_rootSet_of_ne hirr.ne_zero).2 hα
    obtain ⟨h1, h2, h3⟩ := hO.landauMiller H hm hf α hαr
    have hlen := Core.isPrimitiveGal_iff_chain_length hm hf hαr _ h1 h2 h3
    rw [List.length_map] at hlen
    exact ⟨by change Core.chainShort (ansChain O H) = true ↔ _; rw [Core.chainShort_iff, hlen], hlen⟩
  have hprimBig : IsPrimitiveGal hBig := (isPrimitiveGal_iff ℓB).2 hprim_galB
  have hprimTestB : (Core.primTest hBig).run O = true := (hprim_iff hmonB hirrB).1.2 hprimBig
  -- `lHBig = none` via `Core.landauLab_spec`!
  have hcardB : hBig.natDegree ^ 8 < Nat.card (GalLab hBig ℓB) := by
    rw [show hBig.natDegree ^ 8 = partsBig.length ^ 8 by rw [hdegB], hGalB_eq]
    have h1 : Nat.card (actB.range.map (permCongrHom eB.symm).toMonoidHom) = Nat.card actB.range :=
      (Nat.card_congr (Equiv.ofBijective
        (fun x : actB.range => (⟨eB.symm.permCongr x.1, ⟨x.1, x.2, rfl⟩⟩ : ↥(actB.range.map (permCongrHom eB.symm).toMonoidHom)))
        ⟨fun _ _ h => Subtype.ext (eB.symm.permCongr.injective (congrArg Subtype.val h)),
         fun ⟨_, ⟨x, hx, rfl⟩⟩ => ⟨⟨x, hx⟩, rfl⟩⟩)).symm
    rw [h1]; exact hbigB
  have hlHBig : (Core.landauLabP hBig aBig (hBig.natDegree ^ 8)).run O = none :=
    (Core.landauLab_spec hO ⟨hmonB, hsepB, hlabB⟩ (Nat.pow_pos (by omega))).2 hcardB
  refine ⟨?_, hlHBig⟩
  -- `c2CheckC3SubfieldP hA hBig k`
  simp only [c2CheckC3SubfieldP, Prog.run_bind, run_stepsLinP, hprimTestB, hfacB, hfacA,
    Bool.not_true, List.length_singleton, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hchain_iff : IsPrimitiveGal hA ↔ (ansChain O hA).length ≤ 2 := (hprim_iff hmonA hirrA).2
  by_cases hk : k = 1
  · subst hk; simp only [beq_self_eq_true, ↓reduceIte, Prog.run_pure', decide_eq_true_eq]
    change (ansChain O hA).length ≤ 2
    refine hchain_iff.1 ((isPrimitiveGal_iff ℓA).2 ?_)
    -- Transport `IsPreprimitive` from `actB.range` to `GalLab hA ℓA` via `eA.trans (Equiv.ofBijective proj _)`!
    let eAB : Fin hA.natDegree ≃ Fin partsBig.length := eA.trans (Equiv.ofBijective proj (hproj_k1 rfl))
    haveI : MulAction.IsPretransitive (GalLab hA ℓA) (Fin hA.natDegree) := htransA
    refine ⟨fun {S} hS => ?_⟩
    have hblk : MulAction.IsBlock actB.range (eAB '' S) := by
      rw [MulAction.isBlock_iff_smul_eq_or_disjoint]
      rintro ⟨πB, ⟨g, rfl⟩⟩
      have hgA : eA.symm.permCongr (actQ g) ∈ GalLab hA ℓA := by rw [hGalA_eq]; exact ⟨actQ g, ⟨g, rfl⟩, rfl⟩
      rcases MulAction.isBlock_iff_smul_eq_or_disjoint.1 hS ⟨eA.symm.permCongr (actQ g), hgA⟩ with heq | hdisj
      · left; ext y; constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          have hmem : eA.symm (actQ g (eA x)) ∈ S := by rw [← heq]; exact ⟨x, hx, rfl⟩
          exact ⟨eA.symm (actQ g (eA x)), hmem, by change proj (eA (eA.symm (actQ g (eA x)))) = actB g (proj (eA x)); rw [eA.apply_symm_apply, hproj_eq]⟩
        · rintro ⟨x, hx, rfl⟩
          have hmem : x ∈ (⟨eA.symm.permCongr (actQ g), hgA⟩ : GalLab hA ℓA) • S := by rw [heq]; exact hx
          obtain ⟨z, hz, hzx⟩ := hmem
          have hzx' : eA.symm (actQ g (eA z)) = x := hzx
          refine ⟨eAB z, ⟨z, hz, rfl⟩, ?_⟩
          change actB g (proj (eA z)) = proj (eA x)
          rw [← hproj_eq g (eA z), ← hzx', eA.apply_symm_apply]
      · right; rw [Set.disjoint_left]; rintro y ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨z, hz, hzy⟩
        have hzy' : actB g (proj (eA x)) = proj (eA z) := hzy.symm
        have hzx : eA.symm (actQ g (eA x)) = z := eAB.injective (by
          change proj (eA (eA.symm (actQ g (eA x)))) = proj (eA z); rw [eA.apply_symm_apply, hproj_eq]; exact hzy')
        exact Set.disjoint_left.1 hdisj ⟨x, hx, hzx⟩ hz
    rcases hprimB.isTrivialBlock_of_isBlock hblk with hsub | huniv
    · exact Or.inl fun x hx y hy => eAB.injective (hsub ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)
    · exact Or.inr (Set.eq_univ_iff_forall.2 fun y => by
        obtain ⟨x, hx, hxy⟩ := Set.eq_univ_iff_forall.1 huniv (eAB y); exact (eAB.injective hxy) ▸ hx)
  · simp only [beq_eq_false_iff_ne.2 hk, Bool.false_eq_true, ↓reduceIte, Prog.run_pure', Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    change (3 ≤ (ansChain O hA).length ∧ hBig.natDegree < hA.natDegree) ∧ hA.natDegree % hBig.natDegree = 0
    obtain ⟨m, hm2, hfib⟩ := hproj_kgt1 hk
    have hdeg_mul : partsQ.length = partsBig.length * m := by
      have h1 : (Finset.univ : Finset (Fin partsQ.length)).card =
          ∑ j : Fin partsBig.length, (Finset.univ.filter fun i : Fin partsQ.length => proj i = j).card := by
        rw [← Finset.card_biUnion (by
          intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro i h1 h2
          exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2))]
        congr 1; ext i; simp
      simp only [Finset.card_univ, Fintype.card_fin, hfib, Finset.sum_const, smul_eq_mul] at h1
      exact h1
    have hnot_prim : ¬ IsPrimitiveGal hA := fun hP => by
      have hpp := (isPrimitiveGal_iff ℓA).1 hP
      let S : Set (Fin hA.natDegree) := {x | proj (eA x) = ⟨0, by omega⟩}
      have hS_blk : MulAction.IsBlock (GalLab hA ℓA) S := by
        rw [MulAction.isBlock_iff_smul_eq_or_disjoint]
        rintro ⟨σ, hσ⟩
        rw [hGalA_eq] at hσ; obtain ⟨_, ⟨g, rfl⟩, rfl⟩ := hσ
        by_cases hfix : actB g ⟨0, by omega⟩ = ⟨0, by omega⟩
        · left; ext x; constructor
          · rintro ⟨z, hz, rfl⟩; change proj (eA (eA.symm (actQ g (eA z)))) = ⟨0, by omega⟩
            rw [eA.apply_symm_apply, hproj_eq, hz, hfix]
          · intro hx
            refine ⟨eA.symm ((actQ g).symm (eA x)), ?_, by change eA.symm (actQ g (eA (eA.symm ((actQ g).symm (eA x))))) = x; simp⟩
            change proj (eA (eA.symm ((actQ g).symm (eA x)))) = ⟨0, by omega⟩
            rw [eA.apply_symm_apply]; apply (actB g).injective
            rw [← hproj_eq g, Equiv.apply_symm_apply, hx, hfix]
        · right; rw [Set.disjoint_left]; rintro x ⟨z, hz, rfl⟩ hx
          have h1 : proj (eA (eA.symm (actQ g (eA z)))) = ⟨0, by omega⟩ := hx
          rw [eA.apply_symm_apply, hproj_eq, hz] at h1; exact hfix h1
      rcases hpp.isTrivialBlock_of_isBlock hS_blk with hsub | huniv
      · have hcardS : (Finset.univ.filter fun i : Fin partsQ.length => proj i = ⟨0, by omega⟩).card = m := hfib ⟨0, by omega⟩
        have hgt1 : 1 < (Finset.univ.filter fun i : Fin partsQ.length => proj i = ⟨0, by omega⟩).card := by omega
        obtain ⟨i1, hi1, i2, hi2, hne⟩ := Finset.one_lt_card.1 hgt1
        exact hne (eA.symm.injective (hsub (show eA.symm i1 ∈ S by simp [S, (Finset.mem_filter.1 hi1).2])
          (show eA.symm i2 ∈ S by simp [S, (Finset.mem_filter.1 hi2).2])))
      · have hne1 : (Finset.univ.filter fun i : Fin partsQ.length => proj i = ⟨1, by omega⟩).Nonempty :=
          Finset.card_pos.1 (by rw [hfib ⟨1, by omega⟩]; omega)
        obtain ⟨i1, hi1⟩ := hne1
        have hmem : eA.symm i1 ∈ S := huniv ▸ Set.mem_univ _
        have h01 : (⟨1, by omega⟩ : Fin partsBig.length) = ⟨0, by omega⟩ :=
          (Finset.mem_filter.1 hi1).2.symm.trans (by simpa [S] using hmem)
        have h01' := congrArg Fin.val h01; dsimp at h01'; omega
    have hlen3 : 3 ≤ (ansChain O hA).length := by
      have hnot_le := mt hchain_iff.2 hnot_prim; omega
    exact ⟨⟨hlen3, by rw [hdegB, hdegA, hdeg_mul]; nlinarith⟩, by rw [hdegA, hdegB, hdeg_mul, Nat.mul_mod_right]⟩

end

end GaloisGroups.E2E.Primitive.PhaseC_HA
