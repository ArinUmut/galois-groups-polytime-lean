import Mathlib
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.CertAcVAlg
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.CertAcVBlocks
import GaloisGroups.E2E.Core.GiantTest

set_option autoImplicit false

/-!
# `F3.alt` Certification Driver (`GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.CertAcV`)

Computable `certAcVP` program certifying `A_c × 1 ≤ G₀` and `V ≤ G` uniformly for all `p ≥ 2` and
`b ≥ 1`, together with `certAcVP_sound`, `certAcVP_complete`, and `certAcVP_cost`.
-/

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial IntermediateField Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

/-! ### Section 1: Computable `certAcVP` program -/

/-- Computable `A_c × 1 ≤ G₀ ∧ V ≤ G` certifier over `K₀`.

Uncharged local steps:
* parameter checks and building `buildAcTupleBlocks`: charged by `stepsP (O_orb.length + 1)`;
* `lemmaBResolventsP`, `isIrredNFP`, `Core.giantP`, `landauLabRelP`: charged by their oracle queries. -/
def certAcVP (f : ℤ[X]) (a : List (ℚ × ℚ)) (K₀ : NFData) (p c b : ℕ)
    (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b)
    (_hn : f.natDegree = p ^ (altDim p c * b))
    (φ_inv : Fin (p ^ (altDim p c * b)) → Fin f.natDegree) : GProg Bool := do
  if !acvParamsOk p c b then
    pure false
  else
    let (O_orb, parts) := buildAcTupleBlocks p c b f.natDegree hp hc hb φ_inv
    stepsP (O_orb.length + 1)
    match ← lemmaBResolventsP f a 3 O_orb parts with
    | none => pure false
    | some (_, _, W_A, a_W) =>
      if !(W_A.natDegree == c) then
        pure false
      else
        let irred ← isIrredNFP K₀ (fNF W_A)
        if !irred then
          pure false
        else
          let gt ← Core.giantP W_A a_W
          if !gt.1 then
            pure false
          else
            let lan ← landauLabRelP K₀ (fNF W_A) a_W (4 ^ c)
            pure lan.isNone

section CertAcVComputable
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.certAcVP
end CertAcVComputable

/-! ### Section 2: Shared private helpers -/

noncomputable section CertAcVProofs

private lemma list_flatMap_length_le {α β : Type*} (l : List α) (g : α → List β) (M : ℕ)
    (hM : ∀ x ∈ l, (g x).length ≤ M) : (l.flatMap g).length ≤ l.length * M := by
  rw [List.length_flatMap]
  have h := List.sum_le_length_nsmul (l.map fun x => (g x).length) M fun k hk => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk
    exact hM x hx
  simpa [List.length_map, smul_eq_mul] using h

private lemma sum_fin_list_get_length {α : Type*} :
    ∀ L : List (List α), (∑ j : Fin L.length, (L.get j).length) = (L.map List.length).sum
  | [] => by simp
  | x :: xs => by
    simp [Fin.sum_univ_succ, sum_fin_list_get_length xs]

private lemma fNF_natDegree_eq {K₀ : NFData} (u : ℤ[X]) :
    ((fNF u).toK K₀).natDegree = u.natDegree := by
  rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap K₀.field ℂ).injective,
    NFPoly.map_toK, toC_fNF, Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective,
    fQ, Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ))]

private lemma fNF_irreducible_imp_int {K₀ : NFData} {W : ℤ[X]}
    (hmon : W.Monic) (hirr : Irreducible ((fNF W).toK K₀)) : Irreducible W := by
  have hdeg_pos : 0 < ((fNF W).toK K₀).natDegree := hirr.natDegree_pos
  have hW_deg : ((fNF W).toK K₀).natDegree = W.natDegree := fNF_natDegree_eq W
  refine ⟨fun hu => hirr.not_isUnit (by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega),
    fun u v huv => ?_⟩
  have hmap_eq : (fNF W).toK K₀ = (fNF u).toK K₀ * (fNF v).toK K₀ := by
    apply Polynomial.map_injective (algebraMap K₀.field ℂ) (algebraMap K₀.field ℂ).injective
    rw [Polynomial.map_mul, NFPoly.map_toK, NFPoly.map_toK, NFPoly.map_toK,
      toC_fNF, toC_fNF, toC_fNF, huv, fQ, Polynomial.map_mul, Polynomial.map_mul]
  rcases hirr.isUnit_or_isUnit hmap_eq with huK | hvK
  · left
    have hd0 : u.natDegree = 0 := by
      have h1 := Polynomial.natDegree_eq_zero_of_isUnit huK
      have h2 := fNF_natDegree_eq (K₀ := K₀) u
      omega
    have hlc : u.leadingCoeff * v.leadingCoeff = 1 := by
      have := congrArg Polynomial.leadingCoeff huv
      rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul] at this
      exact this.symm
    rw [Polynomial.leadingCoeff, hd0] at hlc
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
    exact Polynomial.isUnit_C.2 (isUnit_iff_exists_inv.2 ⟨v.leadingCoeff, hlc⟩)
  · right
    have hd0 : v.natDegree = 0 := by
      have h1 := Polynomial.natDegree_eq_zero_of_isUnit hvK
      have h2 := fNF_natDegree_eq (K₀ := K₀) v
      omega
    have hlc : u.leadingCoeff * v.leadingCoeff = 1 := by
      have := congrArg Polynomial.leadingCoeff huv
      rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul] at this
      exact this.symm
    have hvl : v.leadingCoeff = v.coeff 0 := by rw [Polynomial.leadingCoeff, hd0]
    rw [hvl] at hlc
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
    exact Polynomial.isUnit_C.2 (isUnit_iff_exists_inv'.2 ⟨u.leadingCoeff, hlc⟩)

private lemma monic_separable_transitive_gal_irreducible {K₀ : NFData} {gK : K₀.field[X]} {c : ℕ}
    (hc : 1 ≤ c) (hmon : gK.Monic) (hsep : gK.Separable) (hdeg : gK.natDegree = c)
    (e_K : Fin c ≃ gK.rootSet ℂ)
    [Fact ((gK.map (algebraMap K₀.field ℂ)).Splits)]
    (htr : MulAction.IsPretransitive (galPermGroup gK ℂ e_K) (Fin c)) :
    Irreducible gK := by
  classical
  have htr_roots : MulAction.IsPretransitive gK.Gal (gK.rootSet ℂ) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨⟨π, hπ⟩, hsm⟩ := MulAction.exists_smul_eq (galPermGroup gK ℂ e_K) (e_K.symm x) (e_K.symm y)
    obtain ⟨σ, hσ⟩ := (mem_galPermGroup_iff gK ℂ e_K π).1 hπ
    refine ⟨σ, ?_⟩
    have h1 := hσ (e_K.symm x)
    rw [e_K.apply_symm_apply] at h1
    rw [h1]
    change e_K ((⟨π, hπ⟩ : galPermGroup gK ℂ e_K) • e_K.symm x) = y
    rw [hsm, e_K.apply_symm_apply]
  let r0 : gK.rootSet ℂ := e_K ⟨0, hc⟩
  have hmin_dvd : minpoly K₀.field (r0 : ℂ) ∣ gK :=
    minpoly.dvd K₀.field (r0 : ℂ) ((mem_rootSet_of_ne hmon.ne_zero).1 r0.2)
  have hmin_int : IsIntegral K₀.field (r0 : ℂ) :=
    ⟨gK, hmon, (mem_rootSet_of_ne hmon.ne_zero).1 r0.2⟩
  have hmin_irred : Irreducible (minpoly K₀.field (r0 : ℂ)) := minpoly.irreducible hmin_int
  have hall_roots : ∀ r : gK.rootSet ℂ, aeval (r : ℂ) (minpoly K₀.field (r0 : ℂ)) = 0 := by
    intro r
    obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq gK.Gal r0 r
    have h1 : aeval (r0 : ℂ) (minpoly K₀.field (r0 : ℂ)) = 0 := minpoly.aeval K₀.field (r0 : ℂ)
    let sf := splittingFieldLabel gK ℂ e_K
    have hsf_r0 : algebraMap gK.SplittingField ℂ (sf (e_K.symm r0)) = (r0 : ℂ) := by
      simpa using algebraMap_splittingFieldLabel gK ℂ e_K (e_K.symm r0)
    have hsf_r : algebraMap gK.SplittingField ℂ (σ (sf (e_K.symm r0))) = (r : ℂ) := by
      have h2 := splittingFieldLabel_galPerm gK ℂ e_K σ (e_K.symm r0)
      rw [← h2, algebraMap_splittingFieldLabel, galPerm_apply, e_K.apply_symm_apply, hσ]
    have h0_sf : aeval (sf (e_K.symm r0) : gK.SplittingField) (minpoly K₀.field (r0 : ℂ)) = 0 := by
      apply (algebraMap gK.SplittingField ℂ).injective
      rw [map_zero, ← Polynomial.aeval_algebraMap_apply, hsf_r0, h1]
    have hσ_sf := Polynomial.aeval_algHom_apply σ.toAlgHom (sf (e_K.symm r0) : gK.SplittingField) (minpoly K₀.field (r0 : ℂ))
    rw [h0_sf, map_zero] at hσ_sf
    rw [← hsf_r, Polynomial.aeval_algebraMap_apply]
    change algebraMap gK.SplittingField ℂ (aeval (σ.toAlgHom (sf (e_K.symm r0) : gK.SplittingField)) (minpoly K₀.field (r0 : ℂ))) = 0
    rw [hσ_sf, map_zero]
  have hle_deg : gK.natDegree ≤ (minpoly K₀.field (r0 : ℂ)).natDegree := by
    have hcard_r : Fintype.card (gK.rootSet ℂ) = gK.natDegree :=
      card_rootSet_eq_natDegree hsep Fact.out
    have hsub : gK.rootSet ℂ ⊆ (minpoly K₀.field (r0 : ℂ)).rootSet ℂ := fun z hz =>
      (mem_rootSet_of_ne (minpoly.ne_zero hmin_int)).2 (hall_roots ⟨z, hz⟩)
    let _ : Fintype ((minpoly K₀.field (r0 : ℂ)).rootSet ℂ) := Fintype.ofFinite _
    have hle1 : Fintype.card (gK.rootSet ℂ) ≤ Fintype.card ((minpoly K₀.field (r0 : ℂ)).rootSet ℂ) :=
      Set.card_le_card hsub
    have hle2 : Fintype.card ((minpoly K₀.field (r0 : ℂ)).rootSet ℂ) ≤ (minpoly K₀.field (r0 : ℂ)).natDegree := by
      have h1 := Multiset.toFinset_card_le ((minpoly K₀.field (r0 : ℂ)).aroots ℂ)
      have h2 := Polynomial.card_roots' ((minpoly K₀.field (r0 : ℂ)).map (algebraMap K₀.field ℂ))
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K₀.field ℂ).injective] at h2
      calc Fintype.card ((minpoly K₀.field (r0 : ℂ)).rootSet ℂ)
          = ((minpoly K₀.field (r0 : ℂ)).aroots ℂ).toFinset.card := by
              rw [← Set.toFinset_card]; congr 1; ext z
              rw [Set.mem_toFinset]; rfl
        _ ≤ ((minpoly K₀.field (r0 : ℂ)).aroots ℂ).card := h1
        _ ≤ (minpoly K₀.field (r0 : ℂ)).natDegree := h2
    omega
  obtain ⟨q, hq⟩ := hmin_dvd
  have hq0 : q ≠ 0 := fun h => by simp [h] at hq; exact hmon.ne_zero hq
  have hdeg_q : q.natDegree = 0 := by
    have := Polynomial.natDegree_mul (minpoly.ne_zero hmin_int) hq0
    rw [← hq] at this; omega
  have hq1 : q = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg_q] at hq ⊢
    have hlc := congrArg Polynomial.leadingCoeff hq
    rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul, (minpoly.monic hmin_int).leadingCoeff,
      one_mul, Polynomial.leadingCoeff_C] at hlc
    rw [← hlc, map_one]
  rw [hq, hq1, mul_one]; exact hmin_irred

private def mkBlockProjHom {f : ℤ[X]} {ℓ : Labelling f} {c : ℕ}
    {O_orb : List (Fin 3 ↪ Fin f.natDegree)} {parts : List (List (Fin 3 ↪ Fin f.natDegree))}
    (hplen : parts.length = c) (hsys : IsTupleBlockSystem O_orb parts (GalLab f ℓ)) :
    GalLab f ℓ →* Perm (Fin c) where
  toFun g := (finCongr hplen).permCongr
    (permOnTupleBlocks hsys.1 hsys.2.2.2.1 g.1 (hsys.2.2.2.2 g.1 g.2)
      (hsys.2.2.2.2 g.1⁻¹ ((GalLab f ℓ).inv_mem g.2)))
  map_one' := by
    apply Equiv.ext; intro i
    have hs := permOnTupleBlocks_spec hsys.1 hsys.2.2.2.1 1 (hsys.2.2.2.2 1 (GalLab f ℓ).one_mem)
      (hsys.2.2.2.2 1⁻¹ (GalLab f ℓ).one_mem) ((finCongr hplen).symm i)
    obtain ⟨ω₀, hω₀⟩ := List.exists_mem_of_ne_nil _ (hsys.1 _ (List.get_mem _ _))
    have hm1 := (hs ω₀).2 ⟨ω₀, hω₀, by ext t; rfl⟩
    by_contra hne
    exact hsys.2.2.2.1 _ _ (fun h => hne (by
      simp only [Equiv.permCongr_apply, Equiv.Perm.one_apply]
      change (finCongr hplen) ((permOnTupleBlocks hsys.1 hsys.2.2.2.1 1
        (hsys.2.2.2.2 1 (GalLab f ℓ).one_mem)
        (hsys.2.2.2.2 1⁻¹ (GalLab f ℓ).one_mem)) ((finCongr hplen).symm i)) = i
      rw [h]; exact (finCongr hplen).apply_symm_apply i)) ω₀ hm1 hω₀
  map_mul' g₁ g₂ := by
    apply Equiv.ext; intro i
    simp only [Equiv.permCongr_apply, Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
    have hs12 := permOnTupleBlocks_spec hsys.1 hsys.2.2.2.1 (g₁.1 * g₂.1)
      (hsys.2.2.2.2 _ ((GalLab f ℓ).mul_mem g₁.2 g₂.2))
      (hsys.2.2.2.2 _ ((GalLab f ℓ).inv_mem ((GalLab f ℓ).mul_mem g₁.2 g₂.2))) ((finCongr hplen).symm i)
    have hs2 := permOnTupleBlocks_spec hsys.1 hsys.2.2.2.1 g₂.1 (hsys.2.2.2.2 _ g₂.2)
      (hsys.2.2.2.2 _ ((GalLab f ℓ).inv_mem g₂.2)) ((finCongr hplen).symm i)
    have hs1 := permOnTupleBlocks_spec hsys.1 hsys.2.2.2.1 g₁.1 (hsys.2.2.2.2 _ g₁.2)
      (hsys.2.2.2.2 _ ((GalLab f ℓ).inv_mem g₁.2))
        (permOnTupleBlocks hsys.1 hsys.2.2.2.1 g₂.1 (hsys.2.2.2.2 _ g₂.2)
          (hsys.2.2.2.2 _ ((GalLab f ℓ).inv_mem g₂.2)) ((finCongr hplen).symm i))
    obtain ⟨ω₀, hω₀⟩ := List.exists_mem_of_ne_nil _ (hsys.1 _ (List.get_mem _ _))
    have hm1 := (hs12 _).2 ⟨ω₀, hω₀, rfl⟩
    have hm2a := (hs2 _).2 ⟨ω₀, hω₀, rfl⟩
    have hm2 := (hs1 _).2 ⟨_, hm2a, rfl⟩
    have heq_w : (ω₀.trans g₂.1.toEmbedding).trans g₁.1.toEmbedding =
        ω₀.trans (g₁.1 * g₂.1).toEmbedding := by ext t; rfl
    rw [heq_w] at hm2
    by_contra hne
    exact hsys.2.2.2.1 _ _ (fun h => hne (by
      change (finCongr hplen) ((permOnTupleBlocks hsys.1 hsys.2.2.2.1 (g₁.1 * g₂.1)
        (hsys.2.2.2.2 _ ((GalLab f ℓ).mul_mem g₁.2 g₂.2))
        (hsys.2.2.2.2 _ ((GalLab f ℓ).inv_mem ((GalLab f ℓ).mul_mem g₁.2 g₂.2)))) ((finCongr hplen).symm i)) = _
      exact congrArg (finCongr hplen) h)) _ hm1 hm2

private lemma mkBlockProjHom_slp {f : ℤ[X]} {ℓ : Labelling f} {c : ℕ}
    {O_orb : List (Fin 3 ↪ Fin f.natDegree)} {parts : List (List (Fin 3 ↪ Fin f.natDegree))}
    (hplen : parts.length = c) (hsys : IsTupleBlockSystem O_orb parts (GalLab f ℓ))
    (c₀ : ℕ) (c₁ : ℤ) (π : GalLab f ℓ) (i : Fin c) :
    slpVal ℓ ((blockSymSLP f.natDegree 3 c₀ c₁ (parts.get (finCongr hplen.symm i))).relabel π.1) =
      slpVal ℓ (blockSymSLP f.natDegree 3 c₀ c₁
        (parts.get (finCongr hplen.symm (mkBlockProjHom hplen hsys π i)))) := by
  rw [slpVal_relabel_blockSymSLP]
  refine slpVal_blockSymSLP_perm_eq ℓ c₀ c₁ ?_ (hsys.2.1 _ (List.get_mem _ _)) fun ω => ?_
  · refine List.Nodup.map (fun ω₁ ω₂ h => Function.Embedding.ext fun t =>
      π.1.injective (congrArg (fun u : Fin 3 ↪ Fin f.natDegree => u t) h))
      (hsys.2.1 _ (List.get_mem _ _))
  · simp only [List.mem_map]
    have hidx : finCongr hplen.symm (mkBlockProjHom hplen hsys π i) =
        permOnTupleBlocks hsys.1 hsys.2.2.2.1 π.1 (hsys.2.2.2.2 π.1 π.2)
          (hsys.2.2.2.2 π.1⁻¹ ((GalLab f ℓ).inv_mem π.2)) (finCongr hplen.symm i) := by
      simp [mkBlockProjHom, Equiv.permCongr_apply]
    rw [hidx, permOnTupleBlocks_spec hsys.1 hsys.2.2.2.1 π.1 (hsys.2.2.2.2 π.1 π.2)
      (hsys.2.2.2.2 π.1⁻¹ ((GalLab f ℓ).inv_mem π.2)) (finCongr hplen.symm i) ω]
    exact ⟨fun ⟨ω₀, h1, h2⟩ => ⟨ω₀, h1, h2.symm⟩, fun ⟨ω₀, h1, h2⟩ => ⟨ω₀, h1, h2.symm⟩⟩

/-! ### Section 3: Soundness, completeness, and polynomial cost of `certAcVP` -/

/-- Soundness of `certAcVP`: returning `true` certifies `A_c × 1 ≤ G₀` and `V ≤ G` uniformly for
all `p ≥ 2` and `b ≥ 1`. -/
theorem certAcVP_sound {O : GOracle} (hO : Level0Spec O) (hLit : Literature)
    (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) (hPrim : IsPrimitiveGal f)
    {p c b : ℕ} [Fact p.Prime] (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b)
    (hn : f.natDegree = p ^ (altDim p c * b))
    {φ : Fin f.natDegree → Fin (p ^ (altDim p c * b))}
    {φ_inv : Fin (p ^ (altDim p c * b)) → Fin f.natDegree}
    (hbij1 : ∀ u, φ_inv (φ u) = u) (hbij2 : ∀ x, φ (φ_inv x) = x)
    (hpos : 0 < f.natDegree) (hbase : φ ⟨0, hpos⟩ = zvecEquivFin p (altDim p c * b) hp 0)
    (hG_lin : ∀ g ∈ GalLab f ℓ, ∃ (v₀ : Fin (altDim p c * b) → ZMod p) (σ : Perm (Fin c))
      (T Tinv : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T Tinv) = true ∧
      isIdMatZMod p b (matMulZMod p b Tinv T) = true ∧
      g = conjPermVia φ φ_inv
        (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v₀ *
          modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv))
    (hres : (certAcVP f a ((mkK0P f a).run O) p c b hp hc hb hn φ_inv).run O = true) :
    let m := altDim p c * b
    let idB : Fin b → Fin b → ZMod p := fun i j => if i = j then 1 else 0
    acvParamsOk p c b = true ∧
    (∀ σ ∈ alternatingGroup (Fin c),
      conjPermVia φ φ_inv (modelLinPerm p c b (p ^ m) hp rfl σ idB idB) ∈ GalLab f ℓ) ∧
    (∀ v : Fin m → ZMod p,
      conjPermVia φ φ_inv (modelTransPerm p m (p ^ m) hp rfl v) ∈ GalLab f ℓ) := by
  classical
  let m := altDim p c * b
  let e := zvecEquivFin p m hp
  let idB : Fin b → Fin b → ZMod p := fun i j => if i = j then 1 else 0
  set K₀ := (mkK0P f a).run O
  obtain ⟨hK₀_valid, _, hpos', hK₀_gen, hK₀_field⟩ := mkK0P_valid hO hg
  unfold certAcVP at hres
  by_cases hok : acvParamsOk p c b = true
  swap
  · simp [hok] at hres
  rw [hok] at hres
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.run_bind] at hres
  set bp := buildAcTupleBlocks p c b f.natDegree hp hc hb φ_inv
  set O_orb := bp.1; set parts := bp.2
  cases hlem : (lemmaBResolventsP f a 3 O_orb parts).run O with
  | none => simp [O_orb, parts, bp, hlem] at hres
  | some res =>
    rcases res with ⟨c₀, c₁, W_A, a_W⟩
    simp only [O_orb, parts, bp, hlem, Prog.run_pure'] at hres
    by_cases hdeg : W_A.natDegree = c
    swap
    · simp [hdeg] at hres
    simp only [hdeg, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.run_bind] at hres
    by_cases hirr : (isIrredNFP K₀ (fNF W_A)).run O = true
    swap
    · simp [hirr] at hres
    simp only [hirr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.run_bind] at hres
    by_cases hgt : ((Core.giantP W_A a_W).run O).1 = true
    swap
    · simp [hgt] at hres
    simp only [hgt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.run_bind, Prog.run_pure'] at hres
    obtain ⟨hplen, hsys, hperm_eq⟩ := buildAcTupleBlocks_spec hp hc hb hn hbij1 hbij2 hG_lin
    obtain ⟨hv, hH, hW_mon, hW_sep, hW_deg, _, hlabW⟩ := lemmaBResolventsP_sound hO hg hsys hlem
    have hW_toK_mon : ((fNF W_A).toK K₀).Monic := by
      rw [← Polynomial.monic_map_iff (f := algebraMap K₀.field ℂ), NFPoly.map_toK, toC_fNF,
        Polynomial.monic_map_iff]
      exact hW_mon.map (Int.castRingHom ℚ)
    have hW_toK_sep : ((fNF W_A).toK K₀).Separable := by
      rw [toK_separable_iff, toC_fNF, Polynomial.separable_map]; exact hW_sep
    have hW_toK_irred : Irreducible ((fNF W_A).toK K₀) :=
      (isIrredNFP_spec hO hK₀_valid hW_toK_mon).1 hirr
    have hW_irred : Irreducible W_A := fNF_irreducible_imp_int hW_mon hW_toK_irred
    have hGiantW : IsGiant (GalLab W_A (labelOfProd hv hH)) :=
      (Core.giant_spec hO hLit.sixTransitive ⟨hW_mon, hW_irred, hlabW⟩ (by omega)).1.1 hgt
    have hrootSet_eq : ((fNF W_A).toK K₀).rootSet ℂ = (fQ W_A).rootSet ℂ := by
      ext z; simp only [rootSet, aroots, NFPoly.map_toK, toC_fNF]
    have haW_len : a_W.length = W_A.natDegree := hlabW.1
    let e_K_W : Fin a_W.length ≃ ((fNF W_A).toK K₀).rootSet ℂ :=
      ((finCongr haW_len).trans (labelOfProd hv hH)).trans (Equiv.subtypeEquivRight fun z => by rw [hrootSet_eq])
    have hlab_K : LabelledBy ((fNF W_A).toK K₀) a_W e_K_W :=
      ⟨rfl, fun i j hij => by simpa [e_K_W] using hlabW.2 (finCongr haW_len i) (finCongr haW_len j) ((finCongr haW_len).injective.ne hij)⟩
    have h4c_lt : 4 ^ c < Nat.card ((fNF W_A).toK K₀).Gal := by
      by_contra hle; push Not at hle
      obtain ⟨gens, hgens, _⟩ := (landauLabRel_spec hO hK₀_valid hW_toK_sep hlab_K (Nat.pow_pos (by norm_num : 0 < 4))).1 hle
      rw [hgens] at hres; simp at hres
    let φE : Fin f.natDegree ≃ Fin (p ^ m) := ⟨φ, φ_inv, hbij1, hbij2⟩
    let G_m : Subgroup (Perm (Fin (p ^ m))) := (GalLab f ℓ).map (Equiv.permCongrHom φE).toMonoidHom
    let isoG : G_m ≃* GalLab f ℓ :=
      { toFun := fun g => ⟨φE.symm.permCongr g.1, by
          obtain ⟨g₀, hg₀, hge⟩ := g.2
          have : φE.symm.permCongr g.1 = g₀ := by rw [← hge]; ext x; simp [Equiv.permCongr_apply]
          rwa [this]⟩
        invFun := fun g => ⟨φE.permCongr g.1, Subgroup.mem_map_of_mem _ g.2⟩
        left_inv := fun g => Subtype.ext (by ext x; simp [Equiv.permCongr_apply])
        right_inv := fun g => Subtype.ext (by ext x; simp [Equiv.permCongr_apply])
        map_mul' := fun x y => Subtype.ext (by ext u; simp [Equiv.permCongr_apply]) }
    have hPrim_m : MulAction.IsPreprimitive G_m (Fin (p ^ m)) := by
      have hP := (isPrimitiveGal_iff ℓ).1 hPrim
      let fAct : MulActionHom isoG.symm.toMonoidHom (Fin f.natDegree) (Fin (p ^ m)) :=
        ⟨φE, fun g x => by change φE (g.1 x) = φE.permCongr g.1 (φE x); simp [Equiv.permCongr_apply]⟩
      exact (MulAction.isPreprimitive_congr (f := fAct) isoG.symm.surjective φE.bijective).1 hP
    have hconj_eq : ∀ π : Perm (Fin (p ^ m)), conjPermVia φ φ_inv π = φE.symm.permCongr π := fun π =>
      Equiv.ext fun u => permOfTables_apply (fun x => by simp [hbij1, hbij2]) (fun x => by simp [hbij1, hbij2]) u
    have hlin_m : ∀ g ∈ G_m, ∃ (v₀ : Fin m → ZMod p) (σ : Perm (Fin c)) (T Tinv : Fin b → Fin b → ZMod p),
        isIdMatZMod p b (matMulZMod p b T Tinv) = true ∧
        isIdMatZMod p b (matMulZMod p b Tinv T) = true ∧
        g = modelTransPerm p m (p ^ m) hp rfl v₀ * modelLinPerm p c b (p ^ m) hp rfl σ T Tinv := by
      rintro g ⟨g₀, hg₀, rfl⟩
      obtain ⟨v₀, σ, T, Tinv, h1, h2, hgeq⟩ := hG_lin g₀ hg₀
      refine ⟨v₀, σ, T, Tinv, h1, h2, ?_⟩
      rw [hgeq, hconj_eq]; apply Equiv.ext; intro x
      change φE.permCongr (φE.symm.permCongr _) x = _
      simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]; rfl
    let πA_lab : GalLab f ℓ →* Perm (Fin c) := mkBlockProjHom hplen hsys
    let πA_m : G_m →* Perm (Fin c) := πA_lab.comp isoG.toMonoidHom
    have hπA_m_eq : ∀ (g : G_m) (v₀ : Fin m → ZMod p) (σ : Perm (Fin c)) (T Tinv : Fin b → Fin b → ZMod p),
        isIdMatZMod p b (matMulZMod p b T Tinv) = true →
        isIdMatZMod p b (matMulZMod p b Tinv T) = true →
        g.1 = modelTransPerm p m (p ^ m) hp rfl v₀ * modelLinPerm p c b (p ^ m) hp rfl σ T Tinv →
        πA_m g = σ := by
      intro g v₀ σ T Tinv h1 h2 hgeq
      have h1' : (isoG g).1 = conjPermVia φ φ_inv (modelTransPerm p m (p ^ m) hp rfl v₀ *
          modelLinPerm p c b (p ^ m) hp rfl σ T Tinv) := by
        rw [hconj_eq, ← hgeq]; rfl
      exact hperm_eq hsys (isoG g).1 (isoG g).2 v₀ σ T Tinv h1 h2 h1'
    let E_c : Fin c → SLP f.natDegree := fun i => blockSymSLP f.natDegree 3 c₀ c₁ (parts.get (finCongr hplen.symm i))
    have hτ_slp : ∀ (π : GalLab f ℓ) (i : Fin c),
        slpVal ℓ ((E_c i).relabel π.1) = slpVal ℓ (E_c (πA_lab π i)) :=
      fun π i => mkBlockProjHom_slp hplen hsys c₀ c₁ π i
    let e_c_Q : Fin c ≃ (fQ W_A).rootSet ℂ := (finCongr hdeg.symm).trans (labelOfProd hv hH)
    have he_c_Q_val : ∀ i : Fin c, (e_c_Q i : ℂ) = slpVal ℓ (E_c i) := fun i => by
      dsimp only [e_c_Q, E_c, Equiv.trans_apply]
      have h1 : (labelOfProd hv hH (finCongr hdeg.symm i) : ℂ) =
          slpVal ℓ (blockSymSLP f.natDegree 3 c₀ c₁ (parts.get (finCongr (natDegree_of_prod hH) (finCongr hdeg.symm i)))) := rfl
      exact h1
    let e_c_K : Fin c ≃ ((fNF W_A).toK K₀).rootSet ℂ :=
      e_c_Q.trans (Equiv.subtypeEquivRight fun z => by rw [hrootSet_eq])
    have he_c_K_val : ∀ i : Fin c, (e_c_K i : ℂ) = slpVal ℓ (E_c i) := fun i => he_c_Q_val i
    have hrel_eq := galPermGroup_toK_eq_stab_image hg.1.ne_zero hpos' hK₀_gen hK₀_field
      (fNF W_A) E_c e_c_K he_c_K_val πA_lab (fun π _ i => hτ_slp π i)
    have habs_eq := galPermGroup_fQ_eq_range hg.1.ne_zero W_A E_c e_c_Q he_c_Q_val πA_lab hτ_slp
    have hrange_eq : πA_m.range = πA_lab.range := by
      ext σ; simp only [MonoidHom.mem_range, πA_m, MonoidHom.comp_apply]
      exact ⟨fun ⟨g, hg⟩ => ⟨isoG g, hg⟩, fun ⟨g, hg⟩ => ⟨isoG.symm g, by simpa using hg⟩⟩
    have hGiant_m : IsGiant πA_m.range := by
      have : Fact (((fQ W_A).map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
      rw [hrange_eq, ← habs_eq]
      intro σ hσ
      have h1 : (finCongr hdeg.symm).permCongr σ ∈ GalLab W_A (labelOfProd hv hH) :=
        hGiantW (by rw [Perm.mem_alternatingGroup] at hσ ⊢; simpa using hσ)
      exact (mem_galPermGroup_trans_field (finCongr hdeg.symm) (labelOfProd hv hH) σ).2 h1
    let G₀_m : Subgroup (Perm (Fin (p ^ m))) := G_m ⊓ MulAction.stabilizer (Perm (Fin (p ^ m))) (e 0)
    let G₀_lab : Subgroup (GalLab f ℓ) :=
      (MulAction.stabilizer (Perm (Fin f.natDegree)) (⟨0, hpos'⟩ : Fin f.natDegree)).comap (GalLab f ℓ).subtype
    have hG0_map_eq : (G₀_m.subgroupOf G_m).map πA_m = G₀_lab.map πA_lab := by
      ext σ; simp only [Subgroup.mem_map, πA_m, MonoidHom.comp_apply]
      constructor
      · rintro ⟨g, hg, rfl⟩
        refine ⟨isoG g, ?_, rfl⟩
        change φ_inv (g.1 (φ ⟨0, hpos'⟩)) = ⟨0, hpos'⟩
        have hg0 : g.1 (e 0) = e 0 := hg.2
        have h0eq : (⟨0, hpos'⟩ : Fin f.natDegree) = ⟨0, hpos⟩ := rfl
        rw [h0eq, hbase, hg0, ← hbase, hbij1]
      · rintro ⟨g, hg, rfl⟩
        refine ⟨isoG.symm g, ⟨(isoG.symm g).2, ?_⟩, by simp⟩
        change φ (g.1 (φ_inv (e 0))) = e 0
        have hg_fix : g.1 ⟨0, hpos'⟩ = ⟨0, hpos'⟩ := hg
        have h0eq : (⟨0, hpos'⟩ : Fin f.natDegree) = ⟨0, hpos⟩ := rfl
        rw [← hbase, hbij1, ← h0eq, hg_fix, h0eq, hbase]
    have : Fact ((((fNF W_A).toK K₀).map (algebraMap K₀.field ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
    have hTr0_m : MulAction.IsPretransitive ((G₀_m.subgroupOf G_m).map πA_m) (Fin c) := by
      rw [hG0_map_eq, ← hrel_eq]
      exact galPermGroup_isPretransitive ((fNF W_A).toK K₀) ℂ hW_toK_irred e_c_K
    have hGt4c_m : 4 ^ c < Nat.card ((G₀_m.subgroupOf G_m).map πA_m) := by
      rw [hG0_map_eq, ← hrel_eq, ← Nat.card_congr (galPermGroupEquiv ((fNF W_A).toK K₀) ℂ e_c_K).toEquiv]
      exact h4c_lt
    obtain ⟨hpc, _, hpb2_fac, h2pb2_n, _, _⟩ := acvParamsOk_bounds hp hc hb hn hok
    obtain ⟨hAc_m, hV_m⟩ := certify_Ac_and_V hp hc hb hpc hpb2_fac (hn ▸ h2pb2_n) hPrimLit hPrim_m hlin_m
      πA_m hπA_m_eq hGiant_m hTr0_m hGt4c_m
    refine ⟨hok, fun σ hσ => ?_, fun v => ?_⟩
    · have hm := (hAc_m σ hσ).1
      rw [hconj_eq]; exact (isoG ⟨_, hm⟩).2
    · have hm := hV_m v
      rw [hconj_eq]; exact (isoG ⟨_, hm⟩).2

private lemma four_pow_lt_half_factorial (c : ℕ) (hc : 10 ≤ c) :
    4 ^ c < Nat.factorial c / 2 := by
  have hfac_gt : ∀ k : ℕ, 10 ≤ k → 2 * 4 ^ k + 1 < Nat.factorial k := by
    intro k hk
    induction k with
    | zero => omega
    | succ j ih =>
      rcases eq_or_lt_of_le (by omega : 10 ≤ j + 1) with heq | hlt
      · have hj : j = 9 := by omega
        subst hj
        norm_num [Nat.factorial]
      · have ihj := ih (by omega)
        rw [Nat.factorial_succ, pow_succ]
        have h4 : 4 ≤ j + 1 := by omega
        have h1 : 4 * (2 * 4 ^ j + 1) ≤ (j + 1) * (2 * 4 ^ j + 1) := Nat.mul_le_mul_right _ h4
        have h2 : (j + 1) * (2 * 4 ^ j + 1) < (j + 1) * Nat.factorial j := Nat.mul_lt_mul_of_pos_left ihj (by omega)
        omega
  have := hfac_gt c hc; omega

private lemma certAcVP_run_eq_true {O : GOracle} {f : ℤ[X]} {a : List (ℚ × ℚ)} {K₀ : NFData}
    {p c b : ℕ} {hp : 2 ≤ p} {hc : 10 ≤ c} {hb : 1 ≤ b} {hn : f.natDegree = p ^ (altDim p c * b)}
    {φ_inv : Fin (p ^ (altDim p c * b)) → Fin f.natDegree}
    (hok : acvParamsOk p c b = true) {c₀ : ℕ} {c₁ : ℤ} {W_A : ℤ[X]} {a_W : List (ℚ × ℚ)}
    (hlem : (lemmaBResolventsP f a 3 (buildAcTupleBlocks p c b f.natDegree hp hc hb φ_inv).1
      (buildAcTupleBlocks p c b f.natDegree hp hc hb φ_inv).2).run O = some (c₀, c₁, W_A, a_W))
    (hdeg : W_A.natDegree = c)
    (hirr : (isIrredNFP K₀ (fNF W_A)).run O = true)
    (hgt : ((Core.giantP W_A a_W).run O).1 = true)
    (hlan : (landauLabRelP K₀ (fNF W_A) a_W (4 ^ c)).run O = none) :
    (certAcVP f a K₀ p c b hp hc hb hn φ_inv).run O = true := by
  unfold certAcVP
  simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.run_bind, hlem, hdeg,
    beq_self_eq_true, hirr, hgt, hlan, Prog.run_pure', Option.isNone_none]

private lemma certAcVP_complete_ac_rel {f : ℤ[X]} {ℓ : Labelling f} {K₀ : NFData}
    (hf : f ≠ 0) (hpos' : 0 < f.natDegree)
    (hK₀_gen : K₀.gen = (ℓ ⟨0, hpos'⟩ : ℂ))
    (hK₀_field : K₀.field = IntermediateField.adjoin ℚ {((ℓ ⟨0, hpos'⟩ : (fQ f).rootSet ℂ) : ℂ)})
    {p c b : ℕ} [Fact p.Prime] (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b)
    (hn : f.natDegree = p ^ (altDim p c * b))
    {φ : Fin f.natDegree → Fin (p ^ (altDim p c * b))}
    {φ_inv : Fin (p ^ (altDim p c * b)) → Fin f.natDegree}
    (hbij1 : ∀ u, φ_inv (φ u) = u) (hbij2 : ∀ x, φ (φ_inv x) = x)
    (hbase : φ ⟨0, hpos'⟩ = zvecEquivFin p (altDim p c * b) hp 0)
    (hAc_in : ∀ σ ∈ alternatingGroup (Fin c),
      conjPermVia φ φ_inv (modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ
        (fun i j => if i = j then 1 else 0) (fun i j => if i = j then 1 else 0)) ∈ GalLab f ℓ)
    {O_orb : List (Fin 3 ↪ Fin f.natDegree)}
    {parts : List (List (Fin 3 ↪ Fin f.natDegree))}
    (hplen : parts.length = c) (hsys : IsTupleBlockSystem O_orb parts (GalLab f ℓ))
    (hperm_eq : ∀ (hsys' : IsTupleBlockSystem O_orb parts (GalLab f ℓ)) (g : Perm (Fin f.natDegree))
      (hg : g ∈ GalLab f ℓ) (v₀ : Fin (altDim p c * b) → ZMod p) (σ : Perm (Fin c))
      (T Tinv : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T Tinv) = true →
      isIdMatZMod p b (matMulZMod p b Tinv T) = true →
      g = conjPermVia φ φ_inv
        (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v₀ *
          modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv) →
      (finCongr hplen).permCongr
        (permOnTupleBlocks hsys'.1 hsys'.2.2.2.1 g (hsys'.2.2.2.2 g hg)
          (hsys'.2.2.2.2 g⁻¹ ((GalLab f ℓ).inv_mem hg))) = σ)
    (c₀ : ℕ) (c₁ : ℤ) (W_A : ℤ[X])
    (e_c_K : Fin c ≃ ((fNF W_A).toK K₀).rootSet ℂ)
    (he_c_K_val : ∀ i : Fin c, (e_c_K i : ℂ) =
      slpVal ℓ (blockSymSLP f.natDegree 3 c₀ c₁ (parts.get (finCongr hplen.symm i)))) :
    alternatingGroup (Fin c) ≤ galPermGroup ((fNF W_A).toK K₀) ℂ e_c_K := by
  classical
  let m := altDim p c * b
  let idB : Fin b → Fin b → ZMod p := fun i j => if i = j then 1 else 0
  have hidB_ok : isIdMatZMod p b (matMulZMod p b idB idB) = true := by
    simp only [isIdMatZMod, List.all_eq_true, List.mem_finRange, true_imp_iff, decide_eq_true_eq,
      matMulZMod, idB]
    intro i j; rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Ne.symm hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  let πA_lab : GalLab f ℓ →* Perm (Fin c) := mkBlockProjHom hplen hsys
  let E_c : Fin c → SLP f.natDegree := fun i => blockSymSLP f.natDegree 3 c₀ c₁ (parts.get (finCongr hplen.symm i))
  have hτ_slp : ∀ (π : GalLab f ℓ) (i : Fin c),
      slpVal ℓ ((E_c i).relabel π.1) = slpVal ℓ (E_c (πA_lab π i)) :=
    fun π i => mkBlockProjHom_slp hplen hsys c₀ c₁ π i
  have hrel_eq := galPermGroup_toK_eq_stab_image hf hpos' hK₀_gen hK₀_field
    (fNF W_A) E_c e_c_K he_c_K_val πA_lab (fun π _ i => hτ_slp π i)
  rw [hrel_eq]
  intro σ hσ
  let g : Perm (Fin f.natDegree) := conjPermVia φ φ_inv (modelLinPerm p c b (p ^ m) hp rfl σ idB idB)
  have hg_mem : g ∈ GalLab f ℓ := hAc_in σ hσ
  have hg0 : g ⟨0, hpos'⟩ = ⟨0, hpos'⟩ := by
    dsimp only [g]; unfold conjPermVia
    rw [permOfTables_apply (fun x => by simp [hbij1, hbij2]) (fun x => by simp [hbij1, hbij2]), hbase]
    have hlin0 := modelLinPerm_apply_vec (by omega) hb hp rfl σ idB idB hidB_ok hidB_ok 0
    have hta0 : tensorActVec p c b σ idB 0 = 0 := by
      have hta := tensorActVec_add (by omega) σ idB 0 0
      rw [add_zero] at hta
      exact add_left_cancel (a := tensorActVec p c b σ idB 0) (b := tensorActVec p c b σ idB 0) (c := 0)
        (by rw [add_zero]; exact hta.symm)
    simp only [finCongr_refl, Equiv.refl_apply, hta0] at hlin0
    rw [hlin0, ← hbase, hbij1]
  refine ⟨⟨g, hg_mem⟩, hg0, ?_⟩
  exact hperm_eq hsys g hg_mem 0 σ idB idB hidB_ok hidB_ok (by rw [modelTransPerm_zero, one_mul])

private lemma certAcVP_complete_irred {O : GOracle} (hO : Level0Spec O) {K₀ : NFData}
    (hK₀_valid : K₀.Valid) {c : ℕ} (hc : 10 ≤ c) (W_A : ℤ[X])
    (hW_mon : W_A.Monic) (hW_sep : (fQ W_A).Separable) (hdeg : W_A.natDegree = c)
    (e_c_K : Fin c ≃ ((fNF W_A).toK K₀).rootSet ℂ)
    (hAc_le_rel : alternatingGroup (Fin c) ≤ galPermGroup ((fNF W_A).toK K₀) ℂ e_c_K) :
    Irreducible ((fNF W_A).toK K₀) ∧ Irreducible W_A ∧ (isIrredNFP K₀ (fNF W_A)).run O = true := by
  have hW_toK_mon : ((fNF W_A).toK K₀).Monic := by
    rw [← Polynomial.monic_map_iff (f := algebraMap K₀.field ℂ), NFPoly.map_toK, toC_fNF,
      Polynomial.monic_map_iff]
    exact hW_mon.map (Int.castRingHom ℚ)
  have hW_toK_sep : ((fNF W_A).toK K₀).Separable := by
    rw [toK_separable_iff, toC_fNF, Polynomial.separable_map]; exact hW_sep
  have : Fact ((((fNF W_A).toK K₀).map (algebraMap K₀.field ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  have htr_gal : MulAction.IsPretransitive (galPermGroup ((fNF W_A).toK K₀) ℂ e_c_K) (Fin c) :=
    ⟨fun i j => by
      by_cases hij : i = j
      · exact ⟨1, by simp [hij]⟩
      · obtain ⟨σ, hσ, hsi, _⟩ := alternatingGroup_two_trans (by omega : 4 ≤ c) i j j i hij (Ne.symm hij)
        exact ⟨⟨σ, hAc_le_rel hσ⟩, hsi⟩⟩
  have hW_toK_irred : Irreducible ((fNF W_A).toK K₀) :=
    monic_separable_transitive_gal_irreducible (by omega) hW_toK_mon hW_toK_sep
      ((fNF_natDegree_eq W_A).trans hdeg) e_c_K htr_gal
  exact ⟨hW_toK_irred, fNF_irreducible_imp_int hW_mon hW_toK_irred,
    (isIrredNFP_spec hO hK₀_valid hW_toK_mon).2 hW_toK_irred⟩

private lemma certAcVP_complete_giant {O : GOracle} (hO : Level0Spec O) (hLit : Literature)
    {f : ℤ[X]} {ℓ : Labelling f} {p c b : ℕ} [Fact p.Prime]
    (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b)
    {φ : Fin f.natDegree → Fin (p ^ (altDim p c * b))}
    {φ_inv : Fin (p ^ (altDim p c * b)) → Fin f.natDegree}
    (hAc_in : ∀ σ ∈ alternatingGroup (Fin c),
      conjPermVia φ φ_inv (modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ
        (fun i j => if i = j then 1 else 0) (fun i j => if i = j then 1 else 0)) ∈ GalLab f ℓ)
    {O_orb : List (Fin 3 ↪ Fin f.natDegree)}
    {parts : List (List (Fin 3 ↪ Fin f.natDegree))}
    (hplen : parts.length = c) (hsys : IsTupleBlockSystem O_orb parts (GalLab f ℓ))
    (hperm_eq : ∀ (hsys' : IsTupleBlockSystem O_orb parts (GalLab f ℓ)) (g : Perm (Fin f.natDegree))
      (hg : g ∈ GalLab f ℓ) (v₀ : Fin (altDim p c * b) → ZMod p) (σ : Perm (Fin c))
      (T Tinv : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T Tinv) = true →
      isIdMatZMod p b (matMulZMod p b Tinv T) = true →
      g = conjPermVia φ φ_inv
        (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v₀ *
          modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv) →
      (finCongr hplen).permCongr
        (permOnTupleBlocks hsys'.1 hsys'.2.2.2.1 g (hsys'.2.2.2.2 g hg)
          (hsys'.2.2.2.2 g⁻¹ ((GalLab f ℓ).inv_mem hg))) = σ)
    {c₀ : ℕ} {c₁ : ℤ} {W_A : ℤ[X]} {a_W : List (ℚ × ℚ)}
    (hv : Function.Injective fun i : Fin parts.length => slpVal ℓ (blockSymSLP f.natDegree 3 c₀ c₁ (parts.get i)))
    (hH : W_A.map (Int.castRingHom ℂ) =
      ∏ i : Fin parts.length, (X - C (slpVal ℓ (blockSymSLP f.natDegree 3 c₀ c₁ (parts.get i)))))
    (hW_mon : W_A.Monic) (hW_irred : Irreducible W_A) (hdeg : W_A.natDegree = c)
    (hlabW : LabelledBy (fQ W_A) a_W (labelOfProd hv hH))
    (hgal_hom : ∀ (g : Perm (Fin f.natDegree)) (hg : g ∈ GalLab f ℓ),
      (finCongr (natDegree_of_prod hH)).symm.permCongr
        (permOnTupleBlocks hsys.1 hsys.2.2.2.1 g (hsys.2.2.2.2 g hg)
          (hsys.2.2.2.2 g⁻¹ ((GalLab f ℓ).inv_mem hg))) ∈ GalLab W_A (labelOfProd hv hH)) :
    ((Core.giantP W_A a_W).run O).1 = true := by
  let idB : Fin b → Fin b → ZMod p := fun i j => if i = j then 1 else 0
  have hidB_ok : isIdMatZMod p b (matMulZMod p b idB idB) = true := by
    simp only [isIdMatZMod, List.all_eq_true, List.mem_finRange, true_imp_iff, decide_eq_true_eq,
      matMulZMod, idB]
    intro i j; rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Ne.symm hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hGiantW : IsGiant (GalLab W_A (labelOfProd hv hH)) := by
    intro τ hτ
    let σ : Perm (Fin c) := (finCongr hdeg).permCongr τ
    have hσ : σ ∈ alternatingGroup (Fin c) := by
      rw [Perm.mem_alternatingGroup] at hτ ⊢; simpa [σ] using hτ
    let g : Perm (Fin f.natDegree) :=
      conjPermVia φ φ_inv (modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ idB idB)
    have hg_mem : g ∈ GalLab f ℓ := hAc_in σ hσ
    have hhom := hgal_hom g hg_mem
    have hpeq := hperm_eq hsys g hg_mem 0 σ idB idB hidB_ok hidB_ok (by rw [modelTransPerm_zero, one_mul])
    have hτ_eq : (finCongr (natDegree_of_prod hH)).symm.permCongr
        (permOnTupleBlocks hsys.1 hsys.2.2.2.1 g (hsys.2.2.2.2 g hg_mem)
          (hsys.2.2.2.2 g⁻¹ ((GalLab f ℓ).inv_mem hg_mem))) = τ := by
      apply Equiv.ext; intro j
      have h1 := congrArg (fun ρ : Perm (Fin c) => ρ (finCongr hdeg j)) hpeq
      simp only [Equiv.permCongr_apply, σ] at h1 ⊢
      have harg : (finCongr hplen).symm (finCongr hdeg j) = finCongr (natDegree_of_prod hH) j :=
        Fin.ext (by simp)
      rw [harg] at h1
      have h2 := congrArg (finCongr hdeg.symm) h1
      have h3 : (finCongr hdeg.symm) ((finCongr hplen)
          (permOnTupleBlocks hsys.1 hsys.2.2.2.1 g (hsys.2.2.2.2 g hg_mem)
            (hsys.2.2.2.2 g⁻¹ ((GalLab f ℓ).inv_mem hg_mem)) (finCongr (natDegree_of_prod hH) j))) =
          (finCongr (natDegree_of_prod hH)).symm
            (permOnTupleBlocks hsys.1 hsys.2.2.2.1 g (hsys.2.2.2.2 g hg_mem)
              (hsys.2.2.2.2 g⁻¹ ((GalLab f ℓ).inv_mem hg_mem)) (finCongr (natDegree_of_prod hH) j)) :=
        Fin.ext (by simp)
      rw [h3] at h2
      exact h2.trans (by simp)
    rwa [← hτ_eq]
  exact (Core.giant_spec hO hLit.sixTransitive ⟨hW_mon, hW_irred, hlabW⟩ (by omega)).1.2 hGiantW

private lemma certAcVP_complete_lan {O : GOracle} (hO : Level0Spec O) {K₀ : NFData}
    (hK₀_valid : K₀.Valid) {c : ℕ} (hc : 10 ≤ c)
    {W_A : ℤ[X]} {a_W : List (ℚ × ℚ)}
    (hW_sep : (fQ W_A).Separable)
    (e_Q : Fin W_A.natDegree ≃ (fQ W_A).rootSet ℂ)
    (hlabW : LabelledBy (fQ W_A) a_W e_Q)
    (e_c_K : Fin c ≃ ((fNF W_A).toK K₀).rootSet ℂ)
    (hAc_le_rel : alternatingGroup (Fin c) ≤ galPermGroup ((fNF W_A).toK K₀) ℂ e_c_K) :
    (landauLabRelP K₀ (fNF W_A) a_W (4 ^ c)).run O = none := by
  have hW_toK_sep : ((fNF W_A).toK K₀).Separable := by
    rw [toK_separable_iff, toC_fNF, Polynomial.separable_map]; exact hW_sep
  have hrootSet_eq : ((fNF W_A).toK K₀).rootSet ℂ = (fQ W_A).rootSet ℂ := by
    ext z; simp only [rootSet, aroots, NFPoly.map_toK, toC_fNF]
  have : Fact ((((fNF W_A).toK K₀).map (algebraMap K₀.field ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  have h4c_lt_fac : 4 ^ c < Nat.factorial c / 2 := four_pow_lt_half_factorial c hc
  have h4c_lt_gal : 4 ^ c < Nat.card ((fNF W_A).toK K₀).Gal := by
    have : Nontrivial (Fin c) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
    have hcard_eq : Nat.card ((fNF W_A).toK K₀).Gal = Nat.card (galPermGroup ((fNF W_A).toK K₀) ℂ e_c_K) :=
      Nat.card_congr (galPermGroupEquiv ((fNF W_A).toK K₀) ℂ e_c_K).toEquiv
    have hAc_le_card : Nat.card (alternatingGroup (Fin c)) ≤ Nat.card (galPermGroup ((fNF W_A).toK K₀) ℂ e_c_K) :=
      Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hAc_le_rel)
    have hAc_eq : 2 * Nat.card (alternatingGroup (Fin c)) = Nat.factorial c := by
      rw [two_mul_nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    omega
  have haW_len : a_W.length = W_A.natDegree := hlabW.1
  let e_K_W : Fin a_W.length ≃ ((fNF W_A).toK K₀).rootSet ℂ :=
    ((finCongr haW_len).trans e_Q).trans (Equiv.subtypeEquivRight fun z => by rw [hrootSet_eq])
  have hlab_K : LabelledBy ((fNF W_A).toK K₀) a_W e_K_W :=
    ⟨rfl, fun i j hij => by simpa [e_K_W] using hlabW.2 (finCongr haW_len i) (finCongr haW_len j) ((finCongr haW_len).injective.ne hij)⟩
  exact (landauLabRel_spec hO hK₀_valid hW_toK_sep hlab_K (Nat.pow_pos (by norm_num : 0 < 4))).2 h4c_lt_gal

private lemma certAcV_rootSet_iff (K₀ : NFData) (W_A : ℤ[X]) (z : ℂ) :
    z ∈ (fQ W_A).rootSet ℂ ↔ z ∈ ((fNF W_A).toK K₀).rootSet ℂ := by
  simp only [rootSet, aroots, NFPoly.map_toK, toC_fNF]

private def setCongrRootEquiv {n c : ℕ} {S₁ S₂ : Set ℂ}
    (hdeg : n = c) (hS : ∀ z, z ∈ S₁ ↔ z ∈ S₂) (e : Fin n ≃ S₁) : Fin c ≃ S₂ :=
  { toFun := fun i => ⟨(e (finCongr hdeg.symm i) : ℂ), (hS _).1 (e (finCongr hdeg.symm i)).2⟩
    invFun := fun z => finCongr hdeg (e.symm ⟨z.1, (hS _).2 z.2⟩)
    left_inv := fun i => by simp
    right_inv := fun z => by apply Subtype.ext; simp }

private lemma setCongrRootEquiv_apply {n c : ℕ} {S₁ S₂ : Set ℂ}
    (hdeg : n = c) (hS : ∀ z, z ∈ S₁ ↔ z ∈ S₂) (e : Fin n ≃ S₁) (i : Fin c) :
    (setCongrRootEquiv hdeg hS e i : ℂ) = (e (finCongr hdeg.symm i) : ℂ) :=
  rfl

private lemma certAcVRootEquiv_val {K₀ : NFData} {f W_A : ℤ[X]} {ℓ : Labelling f} {c : ℕ}
    {parts : List (List (Fin 3 ↪ Fin f.natDegree))} {c₀ : ℕ} {c₁ : ℤ}
    (hplen : parts.length = c) (hdeg : W_A.natDegree = c)
    (hv : Function.Injective fun i : Fin parts.length =>
      slpVal ℓ (blockSymSLP f.natDegree 3 c₀ c₁ (parts.get i)))
    (hH : W_A.map (Int.castRingHom ℂ) =
      ∏ i : Fin parts.length, (X - C (slpVal ℓ (blockSymSLP f.natDegree 3 c₀ c₁ (parts.get i)))))
    (i : Fin c) :
    (setCongrRootEquiv hdeg (certAcV_rootSet_iff K₀ W_A) (labelOfProd hv hH) i : ℂ) =
      slpVal ℓ (blockSymSLP f.natDegree 3 c₀ c₁ (parts.get (finCongr hplen.symm i))) := by
  have hidx : finCongr (natDegree_of_prod hH) (finCongr hdeg.symm i) = finCongr hplen.symm i :=
    Fin.ext (by simp)
  rw [setCongrRootEquiv_apply, labelOfProd_apply hv hH, hidx]

private lemma certAcVP_galois_hom_transfer {f W_A : ℤ[X]} {ℓ : Labelling f}
    {O_orb : List (Fin 3 ↪ Fin f.natDegree)} {parts : List (List (Fin 3 ↪ Fin f.natDegree))}
    (hsys : IsTupleBlockSystem O_orb parts (GalLab f ℓ)) {c₀ : ℕ} {c₁ : ℤ}
    {hv hv' : Function.Injective fun i : Fin parts.length =>
      slpVal ℓ (blockSymSLP f.natDegree 3 c₀ c₁ (parts.get i))}
    {hH hH' : W_A.map (Int.castRingHom ℂ) =
      ∏ i : Fin parts.length, (X - C (slpVal ℓ (blockSymSLP f.natDegree 3 c₀ c₁ (parts.get i))))}
    (hgal_hom' : ∀ (g : Perm (Fin f.natDegree)) (hg : g ∈ GalLab f ℓ),
      (finCongr (natDegree_of_prod hH')).symm.permCongr
        (permOnTupleBlocks hsys.1 hsys.2.2.2.1 g (hsys.2.2.2.2 g hg)
          (hsys.2.2.2.2 g⁻¹ (Subgroup.inv_mem (GalLab f ℓ) hg))) ∈ GalLab W_A (labelOfProd hv' hH')) :
    ∀ (g : Perm (Fin f.natDegree)) (hg : g ∈ GalLab f ℓ),
      (finCongr (natDegree_of_prod hH)).symm.permCongr
        (permOnTupleBlocks hsys.1 hsys.2.2.2.1 g (hsys.2.2.2.2 g hg)
          (hsys.2.2.2.2 g⁻¹ ((GalLab f ℓ).inv_mem hg))) ∈ GalLab W_A (labelOfProd hv hH) := by
  have h1 : hv' = hv := Subsingleton.elim _ _
  have h2 : hH' = hH := Subsingleton.elim _ _
  subst h1; subst h2
  exact hgal_hom'

private lemma certAcVP_complete_core {O : GOracle} (hO : Level0Spec O) (hLit : Literature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {K₀ : NFData}
    (hg : GoodInput f a ℓ) (hK₀_valid : K₀.Valid) (hpos' : 0 < f.natDegree)
    (hK₀_gen : K₀.gen = (ℓ ⟨0, hpos'⟩ : ℂ))
    (hK₀_field : K₀.field = IntermediateField.adjoin ℚ {((ℓ ⟨0, hpos'⟩ : (fQ f).rootSet ℂ) : ℂ)})
    {p c b : ℕ} [Fact p.Prime] (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b)
    (hn : f.natDegree = p ^ (altDim p c * b))
    {φ : Fin f.natDegree → Fin (p ^ (altDim p c * b))}
    {φ_inv : Fin (p ^ (altDim p c * b)) → Fin f.natDegree}
    (hbij1 : ∀ u, φ_inv (φ u) = u) (hbij2 : ∀ x, φ (φ_inv x) = x)
    (hbase : φ ⟨0, hpos'⟩ = zvecEquivFin p (altDim p c * b) hp 0)
    (hAc_in : ∀ σ ∈ alternatingGroup (Fin c),
      conjPermVia φ φ_inv (modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ
        (fun i j => if i = j then 1 else 0) (fun i j => if i = j then 1 else 0)) ∈ GalLab f ℓ)
    {O_orb : List (Fin 3 ↪ Fin f.natDegree)}
    {parts : List (List (Fin 3 ↪ Fin f.natDegree))}
    (hplen : parts.length = c) (hsys : IsTupleBlockSystem O_orb parts (GalLab f ℓ))
    (hperm_eq : ∀ (hsys' : IsTupleBlockSystem O_orb parts (GalLab f ℓ)) (g : Perm (Fin f.natDegree))
      (hg : g ∈ GalLab f ℓ) (v₀ : Fin (altDim p c * b) → ZMod p) (σ : Perm (Fin c))
      (T Tinv : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T Tinv) = true →
      isIdMatZMod p b (matMulZMod p b Tinv T) = true →
      g = conjPermVia φ φ_inv
        (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v₀ *
          modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv) →
      (finCongr hplen).permCongr
        (permOnTupleBlocks hsys'.1 hsys'.2.2.2.1 g (hsys'.2.2.2.2 g hg)
          (hsys'.2.2.2.2 g⁻¹ ((GalLab f ℓ).inv_mem hg))) = σ) :
    ∃ c₀ c₁ W_A a_W,
      (lemmaBResolventsP f a 3 O_orb parts).run O = some (c₀, c₁, W_A, a_W) ∧
      W_A.natDegree = c ∧
      (isIrredNFP K₀ (fNF W_A)).run O = true ∧
      ((Core.giantP W_A a_W).run O).1 = true ∧
      (landauLabRelP K₀ (fNF W_A) a_W (4 ^ c)).run O = none := by
  obtain ⟨⟨c₀, c₁, W_A, a_W⟩, hlem⟩ := Option.isSome_iff_exists.1 (lemmaBResolventsP_complete hO hg hsys)
  obtain ⟨hv, hH, hW_mon, hW_sep, hW_deg, _, hlabW⟩ := lemmaBResolventsP_sound hO hg hsys hlem
  obtain ⟨hv', hH', hgal_hom'⟩ := lemmaBResolventsP_galois_hom hO hg hsys hlem
  have hgal_hom := certAcVP_galois_hom_transfer hsys (hv := hv) (hH := hH) (hv' := hv') (hH' := hH') hgal_hom'
  have hdeg : W_A.natDegree = c := hW_deg.trans hplen
  have hAc_le_rel := certAcVP_complete_ac_rel hg.1.ne_zero hpos' hK₀_gen hK₀_field
    hp hc hb hn hbij1 hbij2 hbase hAc_in hplen hsys hperm_eq c₀ c₁ W_A
    (setCongrRootEquiv hdeg (certAcV_rootSet_iff K₀ W_A) (labelOfProd hv hH))
    (certAcVRootEquiv_val hplen hdeg hv hH)
  obtain ⟨_, hW_irred, hirr_run⟩ := certAcVP_complete_irred hO hK₀_valid hc W_A hW_mon hW_sep hdeg
    (setCongrRootEquiv hdeg (certAcV_rootSet_iff K₀ W_A) (labelOfProd hv hH)) hAc_le_rel
  have hgt_run := certAcVP_complete_giant hO hLit hp hc hb hAc_in hplen hsys hperm_eq
    hv hH hW_mon hW_irred hdeg hlabW hgal_hom
  have hlan_none := certAcVP_complete_lan hO hK₀_valid hc hW_sep (labelOfProd hv hH) hlabW
    (setCongrRootEquiv hdeg (certAcV_rootSet_iff K₀ W_A) (labelOfProd hv hH)) hAc_le_rel
  exact ⟨c₀, c₁, W_A, a_W, hlem, hdeg, hirr_run, hgt_run, hlan_none⟩

/-- Completeness of `certAcVP` whenever `A_c × 1 ≤ G₀`, `G ≤ V ⋊ (S_c × GL_b(p))`, and
`acvParamsOk p c b = true`. -/
theorem certAcVP_complete {O : GOracle} (hO : Level0Spec O) (hLit : Literature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {p c b : ℕ} [Fact p.Prime] (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b)
    (hn : f.natDegree = p ^ (altDim p c * b)) (hok : acvParamsOk p c b = true)
    {φ : Fin f.natDegree → Fin (p ^ (altDim p c * b))}
    {φ_inv : Fin (p ^ (altDim p c * b)) → Fin f.natDegree}
    (hbij1 : ∀ u, φ_inv (φ u) = u) (hbij2 : ∀ x, φ (φ_inv x) = x)
    (hpos : 0 < f.natDegree) (hbase : φ ⟨0, hpos⟩ = zvecEquivFin p (altDim p c * b) hp 0)
    (hG_lin : ∀ g ∈ GalLab f ℓ, ∃ (v₀ : Fin (altDim p c * b) → ZMod p) (σ : Perm (Fin c))
      (T Tinv : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T Tinv) = true ∧
      isIdMatZMod p b (matMulZMod p b Tinv T) = true ∧
      g = conjPermVia φ φ_inv
        (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v₀ *
          modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv))
    (hAc_in : ∀ σ ∈ alternatingGroup (Fin c),
      conjPermVia φ φ_inv (modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ
        (fun i j => if i = j then 1 else 0) (fun i j => if i = j then 1 else 0)) ∈ GalLab f ℓ) :
    (certAcVP f a ((mkK0P f a).run O) p c b hp hc hb hn φ_inv).run O = true := by
  obtain ⟨hK₀_valid, _, hpos', hK₀_gen, hK₀_field⟩ := mkK0P_valid hO hg
  obtain ⟨hplen, hsys, hperm_eq⟩ := buildAcTupleBlocks_spec hp hc hb hn hbij1 hbij2 hG_lin
  obtain ⟨c₀, c₁, W_A, a_W, hlem, hdeg, hirr, hgt, hlan⟩ :=
    certAcVP_complete_core hO hLit hg hK₀_valid hpos' hK₀_gen hK₀_field hp hc hb hn
      hbij1 hbij2 hbase hAc_in hplen hsys hperm_eq
  exact certAcVP_run_eq_true hok hlem hdeg hirr hgt hlan

/-- Polynomial cost of `certAcVP` (uniform in `f.natDegree + inSize f a + K₀.size`). -/
theorem certAcVP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (K₀ : NFData) (p c b : ℕ)
      (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b) (hn : f.natDegree = p ^ (altDim p c * b))
      (φ_inv : Fin (p ^ (altDim p c * b)) → Fin f.natDegree),
      (certAcVP f a K₀ p c b hp hc hb hn φ_inv).cost O ≤
        K * (f.natDegree + inSize f a + K₀.size + 2) ^ K := by
  obtain ⟨K₀c, hK₀c⟩ := hO.cost
  obtain ⟨KLB, hKLB⟩ := lemmaBResolventsP_cost hO hA 3
  obtain ⟨KLR, hKLR⟩ := labResFastP_cost hO hA
  obtain ⟨KI, hKI⟩ := isIrredNFP_cost hO
  obtain ⟨KG, hKG⟩ := Core.giant_cost hO hA
  obtain ⟨KL, hKL⟩ := landauLabRel_cost hO hA
  let OBnd : ℕ → ℕ := fun X => X ^ 5
  let C0B : ℕ → ℕ := fun X => (OBnd X) ^ 2 * 3 + 1
  let C1B : ℕ → ℕ := fun X => X ^ 2 * OBnd X + 1
  let SumM : ℕ → ℕ := fun X => OBnd X * (3 * (3 * C0B X + 13) + C1B X + 16) + 4 * X
  let OutB : ℕ → ℕ := fun X => KLR * (X + X + X + SumM X + 2) ^ KLR
  let FnfB : ℕ → ℕ := fun X => 4 * OutB X + 4
  let B : ℕ → ℕ := fun X =>
    (OBnd X + 1) * (K₀c * 3 ^ K₀c) +
    KLB * (X + X + OBnd X + X + OBnd X + 3 + 2) ^ KLB +
    KI * (X + FnfB X + 2) ^ KI +
    KG * (X + OutB X + 2) ^ KG +
    KL * (16 * X ^ 2 + X + FnfB X + OutB X + 2) ^ KL
  have hOB : PolyB OBnd := polyB_pow polyB_id 5
  have hC0 : PolyB C0B := polyB_add (polyB_mul (polyB_pow hOB 2) (polyB_const 3)) (polyB_const 1)
  have hC1 : PolyB C1B := polyB_add (polyB_mul (polyB_pow polyB_id 2) hOB) (polyB_const 1)
  have hSM : PolyB SumM := polyB_add (polyB_mul hOB (polyB_add (polyB_add
    (polyB_mul (polyB_const 3) (polyB_add (polyB_mul (polyB_const 3) hC0) (polyB_const 13))) hC1)
    (polyB_const 16))) (polyB_mul (polyB_const 4) polyB_id)
  have hOut : PolyB OutB := polyB_mul (polyB_const KLR)
    (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add polyB_id polyB_id) polyB_id) hSM) (polyB_const 2)) KLR)
  have hFnf : PolyB FnfB := polyB_add (polyB_mul (polyB_const 4) hOut) (polyB_const 4)
  have hB : PolyB B :=
    polyB_add (polyB_add (polyB_add (polyB_add
      (polyB_mul (polyB_add hOB (polyB_const 1)) (polyB_const (K₀c * 3 ^ K₀c)))
      (polyB_mul (polyB_const KLB) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add
        polyB_id polyB_id) hOB) polyB_id) hOB) (polyB_const 3)) (polyB_const 2)) KLB)))
      (polyB_mul (polyB_const KI) (polyB_pow (polyB_add (polyB_add polyB_id hFnf) (polyB_const 2)) KI)))
      (polyB_mul (polyB_const KG) (polyB_pow (polyB_add (polyB_add polyB_id hOut) (polyB_const 2)) KG)))
      (polyB_mul (polyB_const KL) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add
        (polyB_mul (polyB_const 16) (polyB_pow polyB_id 2)) polyB_id) hFnf) hOut) (polyB_const 2)) KL))
  obtain ⟨K, hK⟩ := hB
  refine ⟨K, fun f a K₀ p c b hp hc hb hn φ_inv => le_trans ?_ (hK (f.natDegree + inSize f a + K₀.size))⟩
  set X := f.natDegree + inSize f a + K₀.size
  unfold certAcVP
  by_cases hok : acvParamsOk p c b = true
  swap
  · simp [hok]
  rw [hok]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.cost_bind, Prog.cost_pure']
  obtain ⟨_, hpb, _, _, h4c, hcn⟩ := acvParamsOk_bounds hp hc hb hn hok
  set bp := buildAcTupleBlocks p c b f.natDegree hp hc hb φ_inv
  set O_orb := bp.1; set parts := bp.2
  have hplen : parts.length = c := by simp [parts, bp, buildAcTupleBlocks]
  have hOlen_eq : O_orb.length = (parts.map List.length).sum := by
    simp [O_orb, parts, bp, buildAcTupleBlocks, List.length_flatten]
  have hblock_len : ∀ i : Fin c, (parts.get (finCongr hplen.symm i)).length ≤ f.natDegree * c ^ 3 := by
    intro i
    have hget : parts.get (finCongr hplen.symm i) =
        ((List.finRange (p ^ (altDim p c * b))).map (finToZvec p (altDim p c * b) hp)).flatMap fun x =>
          ((List.finRange c).filter fun j => j != i).flatMap fun j =>
            ((List.finRange c).filter fun k => k != i && k != j).flatMap fun k =>
              (nonzeroBVecs p b hp).filterMap fun w =>
                mkTripleEmb (φ_inv (zvecEquivFin p (altDim p c * b) hp x))
                  (φ_inv (zvecEquivFin p (altDim p c * b) hp (x + tensorVec p (altDim p c) b (rootVecA p c i j) w)))
                  (φ_inv (zvecEquivFin p (altDim p c * b) hp (x + tensorVec p (altDim p c) b (rootVecA p c i k) w))) := by
      simp only [parts, bp, buildAcTupleBlocks, List.get_eq_getElem, List.getElem_map, List.getElem_finRange]
      rfl
    rw [hget]
    have hws_len : (nonzeroBVecs p b hp).length ≤ c := by
      unfold nonzeroBVecs
      calc (((List.finRange (p ^ b)).filter _).map _).length
          = ((List.finRange (p ^ b)).filter _).length := List.length_map _
        _ ≤ (List.finRange (p ^ b)).length := List.length_filter_le _ _
        _ = p ^ b := List.length_finRange
        _ ≤ c := hpb.le
    refine (list_flatMap_length_le _ _ (c * (c * c)) fun x _ => ?_).trans ?_
    · refine (list_flatMap_length_le _ _ (c * c) fun j _ => ?_).trans
        (Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans (by simp)))
      refine (list_flatMap_length_le _ _ c fun k _ => ?_).trans
        (Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans (by simp)))
      exact (List.length_filterMap_le _ _).trans hws_len
    · rw [List.length_map, List.length_finRange, ← hn]; nlinarith [show c * (c * c) = c ^ 3 by ring]
  have hOlen_le : O_orb.length ≤ OBnd X := by
    rw [hOlen_eq]
    have hsum : (parts.map List.length).sum ≤ parts.length * (f.natDegree * c ^ 3) := by
      have h1 := List.sum_le_length_nsmul (parts.map List.length) (f.natDegree * c ^ 3) fun k hk => by
        obtain ⟨B_p, hBp, rfl⟩ := List.mem_map.1 hk
        obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hBp
        have := hblock_len (finCongr hplen j)
        simpa using this
      simpa [List.length_map, smul_eq_mul] using h1
    rw [hplen] at hsum
    have hcX : c ≤ X := hcn.trans (by omega)
    have hnX : f.natDegree ≤ X := by omega
    calc (parts.map List.length).sum ≤ c * (f.natDegree * c ^ 3) := hsum
      _ ≤ X * (X * X ^ 3) := Nat.mul_le_mul hcX (Nat.mul_le_mul hnX (Nat.pow_le_pow_left hcX 3))
      _ = OBnd X := by dsimp [OBnd]; ring
  have hc_step : (stepsP (O_orb.length + 1)).cost O ≤ (OBnd X + 1) * (K₀c * 3 ^ K₀c) :=
    (cost_stepsP hK₀c (O_orb.length + 1)).trans (Nat.mul_le_mul_right _ (by omega))
  have hc_lem : (lemmaBResolventsP f a 3 O_orb parts).cost O ≤
      KLB * (X + X + OBnd X + X + OBnd X + 3 + 2) ^ KLB := by
    refine (hKLB f a O_orb parts).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    rw [← hOlen_eq, hplen]; omega
  have htail : (match (lemmaBResolventsP f a 3 O_orb parts).run O with
      | none => (pure false : GProg Bool)
      | some (_, _, W_A, a_W) =>
        if !(W_A.natDegree == c) then pure false
        else do
          let irred ← isIrredNFP K₀ (fNF W_A)
          if !irred then pure false
          else do
            let gt ← Core.giantP W_A a_W
            if !gt.1 then pure false
            else do
              let lan ← landauLabRelP K₀ (fNF W_A) a_W (4 ^ c)
              pure lan.isNone).cost O ≤
      KI * (X + FnfB X + 2) ^ KI +
      KG * (X + OutB X + 2) ^ KG +
      KL * (16 * X ^ 2 + X + FnfB X + OutB X + 2) ^ KL := by
    cases hlem : (lemmaBResolventsP f a 3 O_orb parts).run O with
    | none => simp
    | some res =>
      rcases res with ⟨c₀, c₁, W_A, a_W⟩
      dsimp only
      by_cases hdeg : W_A.natDegree = c
      swap
      · simp [hdeg]
      simp only [hdeg, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.cost_bind, Prog.cost_pure']
      have hout_sz : polySize W_A + approxListSize a_W ≤ OutB X := by
        unfold lemmaBResolventsP at hlem
        obtain ⟨pr, hpr_mem, hpr_run⟩ := firstSomeM_eq_some hlem
        simp only [Prog.run_bind, Prog.run_pure'] at hpr_run
        rcases Option.map_eq_some_iff.1 hpr_run with ⟨hb', hlab_run, heq⟩
        have hW_eq : hb'.1 = W_A := congrArg (fun q => q.2.2.1) heq
        have ha_eq : hb'.2 = a_W := congrArg (fun q => q.2.2.2) heq
        have hlab_run' : (labResFastP f a parts.length
            (fun i => blockSymSLP f.natDegree 3 pr.1 pr.2 (parts.get i))).run O = some (W_A, a_W) := by
          rw [← hW_eq, ← ha_eq]; exact hlab_run
        have hsz := (hKLR f a parts.length
          (fun i => blockSymSLP f.natDegree 3 pr.1 pr.2 (parts.get i))).1 W_A a_W hlab_run'
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hpr_mem
        obtain ⟨c0v, ⟨k0, hk0, rfl⟩, c1v, ⟨k1, hk1, rfl⟩, hpreq⟩ := hpr_mem
        have hc0_le : pr.1 ≤ C0B X := by
          have : pr.1 = k0 + 1 := (congrArg Prod.fst hpreq).symm
          have hsq : O_orb.length ^ 2 ≤ (OBnd X) ^ 2 := Nat.pow_le_pow_left hOlen_le 2
          dsimp only [C0B]; omega
        have hc1_le : pr.2.natAbs ≤ C1B X := by
          have : pr.2 = ((k1 + 1 : ℕ) : ℤ) := (congrArg Prod.snd hpreq).symm
          rw [this, Int.natAbs_natCast]
          have hsq : parts.length ^ 2 * O_orb.length ≤ X ^ 2 * OBnd X := by
            rw [hplen]; exact Nat.mul_le_mul (Nat.pow_le_pow_left (hcn.trans (by omega)) 2) hOlen_le
          dsimp only [C1B]; omega
        have hsum_meas : ∑ j : Fin parts.length, slpMeasure (blockSymSLP f.natDegree 3 pr.1 pr.2 (parts.get j)) ≤ SumM X := by
          have hterm : ∀ j : Fin parts.length,
              slpMeasure (blockSymSLP f.natDegree 3 pr.1 pr.2 (parts.get j)) ≤
                (parts.get j).length * (3 * (3 * C0B X + 13) + C1B X + 16) + 4 := fun j =>
            (slpMeasure_blockSymSLP_le pr.1 pr.2 (parts.get j)).trans (by
              have := Nat.mul_le_mul_left (parts.get j).length (show 3 * (3 * pr.1 + 13) + pr.2.natAbs + 16 ≤
                3 * (3 * C0B X + 13) + C1B X + 16 by omega)
              omega)
          calc ∑ j : Fin parts.length, slpMeasure (blockSymSLP f.natDegree 3 pr.1 pr.2 (parts.get j))
              ≤ ∑ j : Fin parts.length, ((parts.get j).length * (3 * (3 * C0B X + 13) + C1B X + 16) + 4) :=
                Finset.sum_le_sum fun j _ => hterm j
            _ = (∑ j : Fin parts.length, (parts.get j).length) * (3 * (3 * C0B X + 13) + C1B X + 16) +
                4 * parts.length := by
                rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, smul_eq_mul, mul_comm parts.length 4]
            _ = O_orb.length * (3 * (3 * C0B X + 13) + C1B X + 16) + 4 * parts.length := by
                rw [hOlen_eq, sum_fin_list_get_length parts]
            _ ≤ SumM X := by
                dsimp only [SumM]
                have := Nat.mul_le_mul_right (3 * (3 * C0B X + 13) + C1B X + 16) hOlen_le
                rw [hplen]; omega
        refine hsz.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
        have hplen_le : parts.length ≤ X := hplen.symm ▸ (hcn.trans (by omega))
        omega
      have hfnf_sz : (fNF W_A).size ≤ FnfB X :=
        (fNF_size_le W_A).trans (by dsimp only [FnfB]; omega)
      have hcI : (isIrredNFP K₀ (fNF W_A)).cost O ≤ KI * (X + FnfB X + 2) ^ KI :=
        (hKI K₀ (fNF W_A)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      have hcG : (Core.giantP W_A a_W).cost O ≤ KG * (X + OutB X + 2) ^ KG := by
        refine (hKG W_A a_W).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
        unfold inSize; rw [hdeg]; omega
      have hcL : (landauLabRelP K₀ (fNF W_A) a_W (4 ^ c)).cost O ≤
          KL * (16 * X ^ 2 + X + FnfB X + OutB X + 2) ^ KL := by
        refine (hKL K₀ (fNF W_A) a_W (4 ^ c)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
        have h4x : 4 ^ c ≤ 16 * X ^ 2 := h4c.trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 2))
        omega
      split_ifs
      · simp only [Prog.cost_pure', add_zero]; omega
      · simp only [Prog.cost_bind]
        split_ifs
        · simp only [Prog.cost_pure', add_zero]; omega
        · simp only [Prog.cost_bind, Prog.cost_pure', add_zero]; omega
  dsimp only [B]
  omega

end CertAcVProofs

end GaloisGroups.E2E.Primitive.PhaseC_HA
