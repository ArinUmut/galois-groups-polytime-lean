import GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.CDAlign
import GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.PolySliceLift
import GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.ProductAlgebra
import GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.TWHC

/-!
# Compound Diagonal (`CD`) Top Bounds, Product-Candidate Bridge, and Regime-2 Socle Program (`CDTopLift`)

Provides:
1. `IsCDPolyOrder` (`|H₀| ≤ m ^ 8`) and `IsCDRegime2` (`m ^ 4 < |H₀|`), plus `cd_of_not_polyOrder`.
2. `cd_two_pow_kl_le_deg`: proves `2 ^ (k * l) ≤ f.natDegree` for CD inputs (`|T| ≥ 60`, `k ≥ 2`, `l ≥ 1`).
3. `cd_findCartCandsP_of_cdWitness` and `coordCompGroup_map_eq_of_product_iso`: product-candidate
   discovery and exact component-group conjugation matching `coordCompGroup` with `prodCompGroup`.
4. `cdCandSocleP` and `cdRegime2SocleProg`: computable Regime CD-2 (`m ^ 4 < |H₀|`) socle-recovery
   program built on `CDAlign.{cdRecoverSlicesP, cdSocleGens}`, with soundness, completeness for
   `IsCDRegime2`, and uniform `PolyB (inSize f a)` runtime bound.
   (Lifting the remaining `(Out(T) × S_k) ≀ S_l` quotient above `cdSocleGens` when `m ^ 8 < |H₀|`
   is an explicit open item not covered by `WreathLift`.)
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD

open Equiv Polynomial GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.CartProdCore
open GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

section Predicates

/-- Regime CD-1 / poly-order `CD` predicate: primitive `CD` witness with `|H_{c₀}| ≤ m ^ 8`. -/
def IsCDPolyOrder (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  ∃ (T : Type) (_ : Group T) (_ : Fintype T) (_ : DecidableEq T) (k r : ℕ),
    IsSimpleGroup T ∧ (∃ x y : T, x * y ≠ y * x) ∧ 2 ≤ k ∧ 2 ≤ r ∧
    ∃ ι : Fin f.natDegree ≃ (Fin r → DiagSpace T k),
      let G' := (GalLab f ℓ).map (permCongrHom ι).toMonoidHom
      baseGroup (sdSocle T k) r ≤ G' ∧
      G' ≤ productGroup (sdTop T k) r ∧
      (∀ i j : Fin r, ∃ g ∈ G', ∃ τ : Perm (Fin r), ∃ σ : Fin r → Perm (DiagSpace T k),
        (∀ z l, g z (τ l) = σ l (z l)) ∧ τ i = j) ∧
      ∃ c₀ : Fin r, Nat.card (prodCompGroup G' c₀) ≤ Nat.card (DiagSpace T k) ^ 8

/-- Regime CD-2 predicate: primitive `CD` witness with `m ^ 4 < |H_{c₀}|` (where `cdRecoverSlicesP`
applies unconditionally via `CDAlign`). -/
def IsCDRegime2 (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  ∃ (T : Type) (_ : Group T) (_ : Fintype T) (_ : DecidableEq T) (k r : ℕ),
    IsSimpleGroup T ∧ (∃ x y : T, x * y ≠ y * x) ∧ 2 ≤ k ∧ 2 ≤ r ∧
    ∃ ι : Fin f.natDegree ≃ (Fin r → DiagSpace T k),
      let G' := (GalLab f ℓ).map (permCongrHom ι).toMonoidHom
      baseGroup (sdSocle T k) r ≤ G' ∧
      G' ≤ productGroup (sdTop T k) r ∧
      (∀ i j : Fin r, ∃ g ∈ G', ∃ τ : Perm (Fin r), ∃ σ : Fin r → Perm (DiagSpace T k),
        (∀ z l, g z (τ l) = σ l (z l)) ∧ τ i = j) ∧
      ∃ c₀ : Fin r, Nat.card (DiagSpace T k) ^ 4 < Nat.card (prodCompGroup G' c₀)

theorem isCDType_of_isCDPolyOrder {f : ℤ[X]} {ℓ : Labelling f} (h : IsCDPolyOrder f ℓ) :
    IsCDType (GalLab f ℓ) := by
  obtain ⟨T, hGrp, hFin, hDec, k, r, hS, hNA, hk, hr, ι, hBase, hTop, hTrans, -⟩ := h
  exact ⟨T, hGrp, hFin, hDec, k, r, hS, hNA, hk, hr, ι, hBase, hTop, hTrans⟩

theorem isCDType_of_isCDRegime2 {f : ℤ[X]} {ℓ : Labelling f} (h : IsCDRegime2 f ℓ) :
    IsCDType (GalLab f ℓ) := by
  obtain ⟨T, hGrp, hFin, hDec, k, r, hS, hNA, hk, hr, ι, hBase, hTop, hTrans, -⟩ := h
  exact ⟨T, hGrp, hFin, hDec, k, r, hS, hNA, hk, hr, ι, hBase, hTop, hTrans⟩

theorem cd_of_not_polyOrder {f : ℤ[X]} {ℓ : Labelling f}
    (hCD : IsCDType (GalLab f ℓ)) (hnpo : ¬ IsCDPolyOrder f ℓ) : IsCDRegime2 f ℓ := by
  obtain ⟨T, hGrp, hFin, hDec, k, r, hS, hNA, hk, hr, ι, hBase, hTop, hTrans⟩ := hCD
  let _ := hGrp; let _ := hFin; let _ := hDec
  let c₀ : Fin r := ⟨0, by omega⟩
  have hgt : Nat.card (DiagSpace T k) ^ 8 <
      Nat.card (prodCompGroup ((GalLab f ℓ).map (permCongrHom ι).toMonoidHom) c₀) := by
    by_contra hle
    exact hnpo ⟨T, hGrp, hFin, hDec, k, r, hS, hNA, hk, hr, ι, hBase, hTop, hTrans, c₀, by omega⟩
  have hntT : Nontrivial T := let ⟨x, y, hxy⟩ := hNA; ⟨⟨x, y, fun h => hxy (by rw [h])⟩⟩
  have hntD : Nontrivial (DiagSpace T k) := (Finite.one_lt_card_iff_nontrivial).1 (by
    rw [card_diagSpace T k (by omega)]
    exact one_lt_pow₀ (by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card_iff_nontrivial.2 hntT)
      (by omega))
  have hm1 : 1 ≤ Nat.card (DiagSpace T k) := Nat.lt_of_lt_of_le Nat.zero_lt_one
    (Finite.one_lt_card_iff_nontrivial.2 hntD).le
  have hm48 : Nat.card (DiagSpace T k) ^ 4 ≤ Nat.card (DiagSpace T k) ^ 8 :=
    Nat.pow_le_pow_right hm1 (by decide)
  exact ⟨T, hGrp, hFin, hDec, k, r, hS, hNA, hk, hr, ι, hBase, hTop, hTrans, c₀, lt_of_le_of_lt hm48 hgt⟩

/-- Exponential degree margin `2 ^ (k * l) ≤ f.natDegree` for CD inputs (`|T| ≥ 60`, `k ≥ 2`, `l ≥ 1`). -/
theorem cd_two_pow_kl_le_deg {n t k l : ℕ} (ht : 60 ≤ t) (hk : 2 ≤ k) (_hl : 1 ≤ l)
    (hdeg : n = (t ^ (k - 1)) ^ l) : 2 ^ (k * l) ≤ n := by
  have hstep : ∀ k', 2 ≤ k' → 2 ^ k' ≤ t ^ (k' - 1) := by
    intro k' hk'
    induction k' with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hk' with h2 | hgt
      · have hm1 : m = 1 := by omega
        subst hm1; norm_num; omega
      · have hm2 : 2 ≤ m := by omega
        have him := ih hm2
        have hm1 : m - 1 + 1 = m := by omega
        calc 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
          _ ≤ t * t ^ (m - 1) := Nat.mul_le_mul (by omega) him
          _ = t ^ ((m + 1) - 1) := by rw [Nat.succ_sub_one, ← pow_succ', hm1]
  calc 2 ^ (k * l) = (2 ^ k) ^ l := by rw [pow_mul]
    _ ≤ (t ^ (k - 1)) ^ l := Nat.pow_le_pow_left (hstep k hk) l
    _ = n := hdeg.symm

end Predicates

section ComputableDefs

/-- Candidate-level Regime CD-2 (`m ^ 4 < |H₀|`) socle-generator recovery via `cdRecoverSlicesP`. -/
def cdCandSocleP (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree) :
    GProg (Option (List (Equiv.Perm (Fin f.natDegree)))) := do
  match ← cdRecoverSlicesP f a cand with
  | none => pure none
  | some cd => pure (some (cdSocleGens cand cd))

/-- Global Regime CD-2 (`m ^ 4 < |H₀|`) socle-generator program over `coarsenCartCandsP f a 2`. -/
def cdRegime2SocleProg (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    GProg (Option (List (Equiv.Perm (Fin f.natDegree)))) := do
  if _hdeg : 0 < f.natDegree then
    let cands ← coarsenCartCandsP f a 2
    firstSomeM (cdCandSocleP f a) cands
  else pure none

#assert_computable GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.cdCandSocleP
#assert_computable GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.cdRegime2SocleProg

end ComputableDefs

noncomputable section Proofs

local macro "polyB_auto" : tactic =>
  `(tactic| repeat first
    | assumption | exact polyB_id | exact polyB_const _
    | apply polyB_add | apply polyB_mul | apply polyB_pow | apply polyB_cbd)

private theorem productGroup_le_wreathProd' {Δ : Type*} {l : ℕ} (H : Subgroup (Perm Δ)) :
    productGroup H l ≤ wreathProd Δ l :=
  fun _ ⟨τ, σ, _, hg⟩ => ⟨τ, σ, fun _ => trivial, hg⟩

theorem isPretransitive_sdSocle (T : Type*) [Group T] (k : ℕ) :
    MulAction.IsPretransitive (sdSocle T k) (DiagSpace T k) :=
  ⟨fun x y => by
    induction x using Quotient.inductionOn with | h u =>
    induction y using Quotient.inductionOn with | h v =>
    refine ⟨⟨sdPerm (fun i => v i * (u i)⁻¹) (MulEquiv.refl T) 1,
      ⟨fun i => v i * (u i)⁻¹, rfl⟩⟩, ?_⟩
    change sdPerm (fun i => v i * (u i)⁻¹) (MulEquiv.refl T) 1 ⟦u⟧ = ⟦v⟧
    rw [sdPerm_mk]
    congr 1; funext i; simp⟩

theorem coordCompGroup_map_eq_of_product_iso {n l : ℕ} {G : Subgroup (Perm (Fin n))}
    {cand : CartProdCand n} (hle : G ≤ cand.wrToPerm.range)
    {Δ : Type} [Nontrivial Δ] (ι : Fin n ≃ (Fin l → Δ))
    (τ : Fin cand.l ≃ Fin l) (ψ : Fin cand.l → Fin cand.m ≃ Δ)
    (hcoord : ∀ u c, ι u (τ c) = ψ c (cand.coord u c)) (c₀ : Fin cand.l) :
    (CartProdCore.coordCompGroup cand G c₀).map (permCongrHom (ψ c₀)).toMonoidHom =
      prodCompGroup (G.map (permCongrHom ι).toMonoidHom) (τ c₀) := by
  classical
  have hwr_form : ∀ (w : Wr cand.m cand.l) z k,
      ((permCongrHom ι).toMonoidHom (cand.wrToPerm w)) z ((τ.permCongr w.right) k) =
        ((ψ (τ.symm k)).symm.trans ((w.left (w.right (τ.symm k))).trans
          (ψ (w.right (τ.symm k))))) (z k) := by
    intro w z k
    have hz_c : ∀ j, cand.coord (ι.symm z) j = (ψ j).symm (z (τ j)) := fun j => by
      have h1 := hcoord (ι.symm z) j
      rw [ι.apply_symm_apply] at h1
      exact (ψ j).eq_symm_apply.2 h1.symm
    change ι (cand.wrToPerm w (ι.symm z)) (τ (w.right (τ.symm k))) = _
    rw [hcoord _ (w.right (τ.symm k))]
    have hwr : cand.coord (cand.wrToPerm w (ι.symm z)) (w.right (τ.symm k)) =
        w.left (w.right (τ.symm k)) (cand.coord (ι.symm z) (τ.symm k)) := by
      change cand.coord (cand.coordInv (vecHom cand.m cand.l w (cand.coord (ι.symm z))))
        (w.right (τ.symm k)) = _
      rw [cand.coord_coordInv]
      simp [vecHom_apply, vecAct]
    rw [hwr, hz_c (τ.symm k), τ.apply_symm_apply]
    rfl
  ext σ
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨σ₀, hσ₀, rfl⟩
    rw [CartProdCore.mem_coordCompGroup] at hσ₀
    obtain ⟨w, hwG, hwc, rfl⟩ := hσ₀
    refine ⟨(permCongrHom ι).toMonoidHom (cand.wrToPerm w), ⟨cand.wrToPerm w, hwG, rfl⟩,
      τ.permCongr w.right,
      fun k => (ψ (τ.symm k)).symm.trans ((w.left (w.right (τ.symm k))).trans
        (ψ (w.right (τ.symm k)))),
      fun z k => hwr_form w z k, ?_, ?_⟩
    · change τ (w.right (τ.symm (τ c₀))) = τ c₀
      rw [τ.symm_apply_apply, hwc]
    · ext x
      simp [hwc, permCongrHom, Equiv.permCongr_apply]
  · rintro ⟨_, ⟨g, hgG, rfl⟩, τ', σ', hform, hτc, rfl⟩
    obtain ⟨w, rfl⟩ := hle hgG
    obtain ⟨hτeq, hσeq⟩ := productForm_unique
      (τ₁ := τ.permCongr w.right)
      (σ₁ := fun k => (ψ (τ.symm k)).symm.trans ((w.left (w.right (τ.symm k))).trans
        (ψ (w.right (τ.symm k)))))
      (hwr_form w) hform
    have hwc : w.right c₀ = c₀ := by
      have h1 := congrArg (· (τ c₀)) hτeq
      change τ (w.right (τ.symm (τ c₀))) = τ' (τ c₀) at h1
      rw [τ.symm_apply_apply, hτc] at h1
      exact τ.injective h1
    refine ⟨w.left c₀, (CartProdCore.mem_coordCompGroup cand G c₀ _).2 ⟨w, hgG, hwc, rfl⟩, ?_⟩
    have h2 := congrFun hσeq (τ c₀)
    rw [← h2]
    ext x
    simp [hwc, permCongrHom, Equiv.permCongr_apply]

/-- Complete `coarsenCartCandsP f a 2` discovery for any primitive `CD` witness, returning a
candidate with matching `(τ, ψ)` coordinate alignment and `coordCompGroup` conjugation. -/
theorem cd_findCartCandsP_of_cdWitness {O : GOracle} (hO : Level0Spec O)
    (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f)
    {T : Type} [Group T] [Fintype T] [DecidableEq T]
    (hSimple : IsSimpleGroup T) (hNonab : ∃ x y : T, x * y ≠ y * x) {k l : ℕ}
    (hk : 2 ≤ k) (hl : 2 ≤ l) (ι : Fin f.natDegree ≃ (Fin l → DiagSpace T k))
    (hBase : baseGroup (sdSocle T k) l ≤ (GalLab f ℓ).map (permCongrHom ι).toMonoidHom)
    (hTop : (GalLab f ℓ).map (permCongrHom ι).toMonoidHom ≤ productGroup (sdTop T k) l)
    (hTrans : ∀ i j : Fin l, ∃ g ∈ (GalLab f ℓ).map (permCongrHom ι).toMonoidHom,
      ∃ τ : Perm (Fin l), ∃ σ : Fin l → Perm (DiagSpace T k),
        (∀ z c, g z (τ c) = σ c (z c)) ∧ τ i = j) :
    ∃ cand ∈ (coarsenCartCandsP f a 2).run O,
      GalLab f ℓ ≤ cand.wrToPerm.range ∧
      cand.l = l ∧ cand.m = Nat.card (DiagSpace T k) ∧
      ∃ (τ : Fin cand.l ≃ Fin l) (ψ : Fin cand.l → Fin cand.m ≃ DiagSpace T k),
        (∀ u c, ι u (τ c) = ψ c (cand.coord u c)) ∧
        ∀ c : Fin cand.l,
          (CartProdCore.coordCompGroup cand (GalLab f ℓ) c).map (permCongrHom (ψ c)).toMonoidHom =
            prodCompGroup ((GalLab f ℓ).map (permCongrHom ι).toMonoidHom) (τ c) := by
  classical
  have : Fintype (DiagSpace T k) := Fintype.ofFinite (DiagSpace T k)
  obtain ⟨h60, -⟩ := card_out_mul_two_lt_card_T hPrimLit.kohl hSimple hNonab
  have hT60 : 60 ≤ Fintype.card T := by rwa [← Nat.card_eq_fintype_card]
  have hntT : Nontrivial T := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hD_card : Nat.card (DiagSpace T k) = Nat.card T ^ (k - 1) := card_diagSpace T k (by omega)
  have hD_ge2 : 2 ≤ Fintype.card (DiagSpace T k) := by
    rw [← Nat.card_eq_fintype_card, hD_card, Nat.card_eq_fintype_card]
    have hpow := Nat.pow_le_pow_left hT60 (k - 1)
    have h60_le : 60 ≤ 60 ^ (k - 1) := Nat.le_self_pow (by omega) 60
    omega
  have : Nontrivial (DiagSpace T k) := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  set G' := (GalLab f ℓ).map (permCongrHom ι).toMonoidHom
  have hHc_prim := fun c => prodCompGroup_isPreprimitive_of_global
    (isPreprimitive_map_permCongr ι ((isPrimitiveGal_iff ℓ).1 hprim))
    (hTop.trans (productGroup_mono le_top l)) c
  have hHc_soc := fun c => le_prodCompGroup_of_baseGroup_le hBase c
  have hHc_top := fun c => prodCompGroup_le_of_le_productGroup hTop c
  have hprime : ∀ (c : Fin l) (x₀ y₀ : DiagSpace T k) (hne : x₀ ≠ y₀),
      GaloisGroups.E2E.IsPrimeGraph (symOrbGraph (prodCompGroup G' c) x₀ y₀ hne) :=
    fun c _ _ hne => cartPrime_of_sd_comp hPrimLit.bpsSocleInBase hSimple hNonab hk
      (hHc_prim c) (hHc_soc c) (hHc_top c) hne
  obtain ⟨cand, hcand_mem, hl_eq, hm_eq, τ, ψ, hcoord⟩ :=
    findCartCandsP_complete_of_product_iso (mMin := 2) hO hO.fhs hLit.sabidussi hg hl
      (by simpa using hD_ge2) ι (isPretransitive_sdSocle T k) hBase
      (hTop.trans (productGroup_le_wreathProd' (sdTop T k))) hTrans hprime
  have hle := (coarsenCartCandsP_sound hO hO.fhs hg 2 hcand_mem).2.2.2.2
  refine ⟨cand, hcand_mem, hle, hl_eq, hm_eq.trans (Nat.card_eq_fintype_card).symm,
    τ, ψ, hcoord, fun c => coordCompGroup_map_eq_of_product_iso hle ι τ ψ hcoord c⟩

theorem cdCandSocleP_sound {O : GOracle} (hO : Level0Spec O) (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {cand : CartProdCand f.natDegree}
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range) {gens : List (Perm (Fin f.natDegree))}
    (hrun : (cdCandSocleP f a cand).run O = some gens) :
    ∃ cd, (cdRecoverSlicesP f a cand).run O = some cd ∧ gens = cdSocleGens cand cd ∧
      genGroup gens ≤ GalLab f ℓ := by
  unfold cdCandSocleP at hrun
  rw [Prog.run_bind] at hrun
  have hrec_some : ((cdRecoverSlicesP f a cand).run O).isSome = true := by
    cases h : (cdRecoverSlicesP f a cand).run O with
    | none => rw [h] at hrun; cases hrun
    | some _ => rfl
  obtain ⟨cd, hrec⟩ := Option.isSome_iff_exists.1 hrec_some
  rw [hrec, Prog.run_pure', Option.some.injEq] at hrun
  subst hrun
  have hsp := (cdRecoverSlicesP_sound hO hO.fhs hPrimLit hg hprim hle hrec).2.2.2.2.2
  rcases hsp with ⟨_, _, _, _, _, _, hsub⟩
  exact ⟨cd, hrec, rfl, hsub⟩

/-- Soundness of `cdRegime2SocleProg` on all primitive `f`: every returned generator lies in
`GalLab f ℓ` (recovering the full aligned `CD` socle when `cdRecoverSlicesP` succeeds). -/
theorem cdRegime2SocleProg_sound {O : GOracle} (hO : Level0Spec O) (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {gens : List (Perm (Fin f.natDegree))}
    (hrun : (cdRegime2SocleProg f a).run O = some gens) :
    genGroup gens ≤ GalLab f ℓ := by
  unfold cdRegime2SocleProg at hrun
  split_ifs at hrun with hdeg
  · rw [Prog.run_bind] at hrun
    obtain ⟨cand, hcand_mem, hcand_run⟩ := firstSomeM_eq_some hrun
    have hle := (coarsenCartCandsP_sound hO hO.fhs hg 2 hcand_mem).2.2.2.2
    obtain ⟨_, _, _, hsub⟩ := cdCandSocleP_sound hO hPrimLit hg hprim hle hcand_run
    exact hsub
  · cases hrun

/-- Completeness of `cdRegime2SocleProg` for all `IsCDRegime2 f ℓ` (`m ^ 4 < |H_{c₀}|`). -/
theorem cdRegime2SocleProg_complete {O : GOracle} (hO : Level0Spec O)
    (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) (hreg2 : IsCDRegime2 f ℓ) :
    ∃ gens, (cdRegime2SocleProg f a).run O = some gens ∧ genGroup gens ≤ GalLab f ℓ := by
  have hdeg : 0 < f.natDegree := by
    have := (irreducible_map_rat hg.1.isPrimitive hg.2.1).natDegree_pos
    rwa [hg.1.natDegree_map (Int.castRingHom ℚ)] at this
  obtain ⟨T, hGrp, hFin, hDec, k, l, hSimple, hNonab, hk, hl, ι, hBase, hTop, hTrans, c₁, hord⟩ :=
    hreg2
  let _ := hGrp; let _ := hFin; let _ := hDec
  have hntT : Nontrivial T := let ⟨x, y, hxy⟩ := hNonab; ⟨⟨x, y, fun h => hxy (by rw [h])⟩⟩
  have : Nontrivial (DiagSpace T k) := (Finite.one_lt_card_iff_nontrivial).1 (by
    rw [card_diagSpace T k (by omega)]
    exact one_lt_pow₀ (by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card_iff_nontrivial.2 hntT)
      (by omega))
  obtain ⟨cand, hcand_mem, hle, _, hm_eq, τ, ψ, _, hmap_eq⟩ :=
    cd_findCartCandsP_of_cdWitness hO hLit hPrimLit hg hprim hSimple hNonab hk hl ι hBase hTop hTrans
  let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
  have hTop0 : (CartProdCore.coordCompGroup cand (GalLab f ℓ) c₀).map
      (permCongrHom (ψ c₀)).toMonoidHom ≤ sdTop T k := by
    rw [hmap_eq c₀]
    exact prodCompGroup_le_of_le_productGroup hTop (τ c₀)
  have hord_c0 : cand.m ^ 4 < Nat.card (CartProdCore.coordCompGroup cand (GalLab f ℓ) c₀) := by
    have hcard1 : Nat.card (CartProdCore.coordCompGroup cand (GalLab f ℓ) c₀) =
        Nat.card (CartProdCore.coordCompGroup cand (GalLab f ℓ) (τ.symm c₁)) :=
      card_coordCompGroup_eq_of_prim cand ((isPrimitiveGal_iff ℓ).1 hprim) hle (τ.symm c₁) c₀
    have hcard2 : Nat.card (CartProdCore.coordCompGroup cand (GalLab f ℓ) (τ.symm c₁)) =
        Nat.card (prodCompGroup ((GalLab f ℓ).map (permCongrHom ι).toMonoidHom) c₁) := by
      have hmap_c1 := hmap_eq (τ.symm c₁)
      rw [τ.apply_symm_apply] at hmap_c1
      rw [← hmap_c1, Subgroup.card_map_of_injective (permCongrHom (ψ (τ.symm c₁))).injective]
    rw [hcard1, hcard2, hm_eq]
    exact hord
  obtain ⟨cd, hrec⟩ := cdRecoverSlicesP_complete hO hO.fhs hPrimLit hg hprim hle hSimple hNonab hk
    (ψ c₀) hTop0 hord_c0
  have hcand_run : (cdCandSocleP f a cand).run O = some (cdSocleGens cand cd) := by
    unfold cdCandSocleP
    rw [Prog.run_bind, hrec, Prog.run_pure']
  obtain ⟨outGens, hout⟩ := firstSomeM_isSome hcand_mem hcand_run
  have hfull : (cdRegime2SocleProg f a).run O = some outGens := by
    unfold cdRegime2SocleProg
    rw [dite_eq_left hdeg, Prog.run_bind]
    exact hout
  exact ⟨outGens, hfull, cdRegime2SocleProg_sound hO hPrimLit hg hprim hfull⟩

/-- Unconditional uniform `PolyB (inSize f a)` cost bound for `cdRegime2SocleProg`. -/
theorem cdRegime2SocleProg_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a, (cdRegime2SocleProg f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kc, hKc⟩ := coarsenCartCandsP_cost hO hA
  obtain ⟨Kcd, hKcd⟩ := cdRecoverSlicesP_cost hO hA
  let Ucand : ℕ → ℕ := fun X => Kcd * (X + 2) ^ Kcd + 1
  have hUcand : PolyB Ucand := by dsimp only [Ucand]; polyB_auto
  obtain ⟨Kcand, hKcand⟩ := hUcand
  let U : ℕ → ℕ := fun X => Kc * (X + 2) ^ Kc + Kc * (X + 2) ^ Kc * (Kcand * (X + 2) ^ Kcand)
  have hU : PolyB U := by dsimp only [U]; polyB_auto
  obtain ⟨K, hK⟩ := hU
  refine ⟨K, fun f a => (le_trans ?_ (hK (inSize f a)))⟩
  by_cases hdeg : 0 < f.natDegree
  · unfold cdRegime2SocleProg
    rw [dite_eq_left hdeg, Prog.cost_bind]
    refine Nat.add_le_add (hKc f a 2).1 ?_
    refine (CartProdCore.cost_firstSomeM_le O _ _ fun cand _ => ?_).trans
      (Nat.mul_le_mul_right _ (hKc f a 2).2)
    refine le_trans ?_ (hKcand (inSize f a))
    unfold cdCandSocleP
    rw [Prog.cost_bind]
    have htail : ∀ opt : Option (CDAlignData f.natDegree cand), Prog.cost O (match opt with
        | none => (pure none : GProg (Option (List (Perm (Fin f.natDegree)))))
        | some cd => pure (some (cdSocleGens cand cd))) ≤ 1 := fun opt => by
      cases opt <;> simp [Prog.cost_pure']
    exact Nat.add_le_add (hKcd f a cand) (htail _)
  · unfold cdRegime2SocleProg
    rw [dite_eq_right hdeg, Prog.cost_pure']
    exact Nat.zero_le _

end Proofs

end GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD
