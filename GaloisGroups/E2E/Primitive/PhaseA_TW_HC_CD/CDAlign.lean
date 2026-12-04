import GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.ProductSetup
import GaloisGroups.E2E.Primitive.PhaseA_SD.Geometry
import GaloisGroups.E2E.Primitive.PhaseA_SD.RecoverComplete
import GaloisGroups.E2E.Primitive.PhaseA_SD.Aut

/-!
# Slice-Aligned `CD` Recovery and Socle Generators (`PhaseA_TW_HC_CD.CDAlign`)
Reuses `ProductSetup.{buildSliceTowerP, sliceLandauCompP}`, `CartProdCore.paIntraBlockOrbP`, and
`PhaseA_SD.{sdRelRecoverP, sdAutP}` to align `SD` tables/`Out(T)` across all `cand.l` slices
(`cand.m ^ 4 < |H₀|`) and build verified global `2 * k * l` socle generators `cdSocleGens`.
-/

set_option autoImplicit false
namespace GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CartProdCore
open scoped Polynomial
section ComputableDefs
/-- Aligned slicewise `SD` recovery data for Regime 2 (`cand.m ^ 4 < |H₀|`). -/
structure CDAlignData (n : ℕ) (cand : CartProdCand n) where
  st : SliceTowerData n cand
  t : ℕ
  k : ℕ
  ht : 60 ≤ t
  hk : 5 ≤ k
  h2tk : 2 * t < k
  hm : t ^ (k - 1) = cand.m
  slices : Fin cand.l → SDRecovery cand.m
  auts : Fin cand.l → SDAutData t
  ht_eq : ∀ c, (slices c).t = t
  hk_eq : ∀ c, (slices c).k = k

/-- `2 * rec.k` generating permutations of `sdSocle` on `Fin m` using `(t₁, t₂)`. -/
def cdSliceSocleGens {m : ℕ} (rec : SDRecovery m) (t₁ t₂ : Fin rec.t) : List (Perm (Fin m)) :=
  let e0 : Fin rec.t := ⟨0, by have := rec.ht; omega⟩; let idArr : Array (Fin rec.t) := ((List.finRange rec.t).map id).toArray
  (List.finRange rec.k).flatMap fun i => [sdPermFin rec (fun u => if u == i then t₁ else e0) idArr 1, sdPermFin rec (fun u => if u == i then t₂ else e0) idArr 1]

/-- Global `2 * k * l` socle generators in `Perm (Fin n)` lifted from all slices. -/
def cdSocleGens {n : ℕ} (cand : CartProdCand n) (cd : CDAlignData n cand) : List (Perm (Fin n)) :=
  (List.finRange cand.l).flatMap fun c =>
    (cdSliceSocleGens (cd.slices c) (Fin.cast (cd.ht_eq c).symm (cd.auts c).t₁) (Fin.cast (cd.ht_eq c).symm (cd.auts c).t₂)).map fun g =>
      cand.wrToPerm (SemidirectProduct.inl (Function.update 1 c g))

private def seqOptList {α : Type} : List (Option α) → Option (List α)
  | [] => some [] | none :: _ => none | some x :: xs => (seqOptList xs).map (x :: ·)

private def sdAutCast {m : ℕ} (r : SDRecovery m) (t₀ : ℕ) : GProg (Option (SDAutData t₀)) := do
  match ← sdAutP r with | none => pure none | some ac => if h : r.t = t₀ then pure (some (cast (congrArg SDAutData h) ac)) else pure none

/-- Recover aligned slicewise `SD` tables and `Out(T)` representatives across all `cand.l` slices. Uncharged local steps: `seqOptList` and alignment (`stepsLinP`). -/
def cdRecoverSlicesP (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree) : GProg (Option (CDAlignData f.natDegree cand)) := do
  if hdeg : ¬ 0 < f.natDegree then pure none else
  let hdeg' : 0 < f.natDegree := not_not.1 hdeg; let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
  match ← buildSliceTowerP f a cand with
  | none => pure none
  | some st => match ← sliceLandauCompP f a cand st c₀ (cand.m ^ 4) with
    | some _ => pure none
    | none =>
      let orbOpts ← (List.finRange cand.l).mapM fun c => do match ← paIntraBlockOrbP f a cand c ⟨0, hdeg'⟩ with | none => pure none | some d => pure (some d.orbitalGraphs)
      match seqOptList orbOpts with
      | none => pure none
      | some orbList => if hlenO : orbList.length ≠ cand.l then pure none else
        let recOpts ← (List.finRange cand.l).mapM fun c => sdRelRecoverP cand.m (orbList[c.1]'(by have := c.2; omega))
        match seqOptList recOpts with
        | none => pure none
        | some recList => if hlenR : recList.length ≠ cand.l then pure none else
          let recs : Fin cand.l → SDRecovery cand.m := fun c => recList[c.1]'(by have := c.2; omega); let r0 := recs c₀
          if htk : ((List.finRange cand.l).all fun c => (recs c).t == r0.t && (recs c).k == r0.k) = false then pure none else
          let autOpts ← (List.finRange cand.l).mapM fun c => sdAutCast (recs c) r0.t
          match seqOptList autOpts with
          | none => pure none
          | some autList => if hlenA : autList.length ≠ cand.l then pure none else
            stepsLinP (cand.l + 1); let htk' : (List.finRange cand.l).all (fun c => (recs c).t == r0.t && (recs c).k == r0.k) = true := Bool.eq_true_of_not_eq_false htk
            let ht_eq : ∀ c, (recs c).t = r0.t := fun c => beq_iff_eq.1 (by have h := List.all_eq_true.1 htk' c (List.mem_finRange c); simp only [Bool.and_eq_true] at h; exact h.1)
            let hk_eq : ∀ c, (recs c).k = r0.k := fun c => beq_iff_eq.1 (by have h := List.all_eq_true.1 htk' c (List.mem_finRange c); simp only [Bool.and_eq_true] at h; exact h.2)
            pure (some ⟨st, r0.t, r0.k, r0.ht, r0.hk, r0.h2tk, r0.hm, recs, fun c => autList[c.1]'(by have := c.2; omega), ht_eq, hk_eq⟩)

#assert_computable GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.cdSliceSocleGens
#assert_computable GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.cdSocleGens
#assert_computable GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.cdRecoverSlicesP
end ComputableDefs

noncomputable section Proofs
local macro "polyB_auto" : tactic => `(tactic| repeat first | assumption | exact polyB_id | exact polyB_const _ | apply polyB_add | apply polyB_mul | apply polyB_pow | apply polyB_cbd)
section AuxLemmas

private theorem seqOptList_iff {α : Type} : ∀ (l : List (Option α)) (r : List α), seqOptList l = some r ↔ l = r.map some
  | [], [] => by simp [seqOptList] | [], _ :: _ => by simp [seqOptList]
  | none :: _, _ => by simp only [seqOptList, reduceCtorEq, false_iff]; intro h; cases ‹List α› <;> simp at h
  | some _ :: _, [] => by simp [seqOptList]
  | some x :: xs, y :: ys => by simp only [seqOptList, Option.map_eq_some_iff, List.map_cons, List.cons.injEq, Option.some.injEq]; exact ⟨fun ⟨a, ha, hx, hay⟩ => ⟨hx, hay ▸ (seqOptList_iff xs a).1 ha⟩, fun ⟨hx, h2⟩ => ⟨ys, (seqOptList_iff xs ys).2 h2, hx, rfl⟩⟩

private theorem mapM_opt_sound {O : GOracle} {l : ℕ} {α : Type} (F : Fin l → GProg (Option α)) {res : List α} (hs : seqOptList (((List.finRange l).mapM F).run O) = some res) :
    ∃ hlen : res.length = l, ∀ c : Fin l, (F c).run O = some (res[c.1]'(hlen ▸ c.2)) := by
  have h1 := (seqOptList_iff _ _).1 hs; rw [Prog.run_mapM] at h1; have hlen : res.length = l := by have := congrArg List.length h1; simpa using this.symm
  refine ⟨hlen, fun c => ?_⟩; have hg := congrArg (fun L : List (Option α) => L[c.1]?) h1
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (hlen ▸ c.2), List.getElem_finRange] at hg; simpa using hg

private theorem mapM_opt_complete {O : GOracle} {l : ℕ} {α : Type} (F : Fin l → GProg (Option α)) (h : ∀ c, ∃ v, (F c).run O = some v) :
    ∃ res, seqOptList (((List.finRange l).mapM F).run O) = some res := by
  choose v hv using h; refine ⟨(List.finRange l).map v, (seqOptList_iff _ _).2 ?_⟩; rw [Prog.run_mapM, List.map_map]; exact List.map_congr_left fun c _ => hv c

private theorem sdGraphSpec_of_intraBlockOrbSpec {f : ℤ[X]} {ℓ : Labelling f} {cand : CartProdCand f.natDegree} {c : Fin cand.l}
    {z₀ : Fin f.natDegree} {d : IntraBlockOrbData f.natDegree cand c z₀} (hd : IntraBlockOrbSpec ℓ d) : SDGraphSpec cand.m (coordCompGroup cand (GalLab f ℓ) c) d.orbitalGraphs :=
  ⟨fun Γ hΓ => let ⟨p₀, hN, hs, hi, hv, ha⟩ := hd.orbitalGraphs_sound Γ hΓ; ⟨hN, hs, hi, hv, p₀, ha⟩,
   fun p₀ => let ⟨Γ, hΓ, hN, hs, hi, _hv, ha⟩ := hd.orbitalGraphs_complete p₀; ⟨Γ, hΓ, hN, hs, hi, ha⟩⟩

private theorem cdSliceTop_of_orb {O : GOracle} (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {cand : CartProdCand f.natDegree} (hle : GalLab f ℓ ≤ cand.wrToPerm.range) (hdeg : 0 < f.natDegree) {c : Fin cand.l} {orbs : List GraphData} {rec : SDRecovery cand.m}
    (horb : (do match ← paIntraBlockOrbP f a cand c ⟨0, hdeg⟩ with | none => pure none | some d => pure (some d.orbitalGraphs)).run O = some orbs) (hrec : (sdRelRecoverP cand.m orbs).run O = some rec) :
    ∃ htab hbij, let _ := sdGroupOfTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT htab
      IsSimpleGroup (SDCarrier rec.t) ∧ (∃ x y : SDCarrier rec.t, x * y ≠ y * x) ∧ Nat.card (SDCarrier rec.t) = rec.t ∧ (coordCompGroup cand (GalLab f ℓ) c).map (permCongrHom (rec.diagEquiv htab hbij)).toMonoidHom ≤ sdTop (SDCarrier rec.t) rec.k := by
  obtain ⟨htab, hbij, hS, hNA, hcard, -, htop⟩ := sdRelRecoverP_sound O cand.m orbs hrec; let _inst : Group (SDCarrier rec.t) := sdGroupOfTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT htab
  rw [Prog.run_bind] at horb; cases ho : (paIntraBlockOrbP f a cand c ⟨0, hdeg⟩).run O with
  | none => rw [ho, Prog.run_pure'] at horb; cases horb
  | some d => rw [ho, Prog.run_pure', Option.some.injEq] at horb; exact ⟨htab, hbij, hS, hNA, hcard, htop _ fun Γ hΓ _ g hg_m i j => ((sdGraphSpec_of_intraBlockOrbSpec (paIntraBlockOrbP_sound hO hg hle ho)).1 Γ (horb.symm ▸ hΓ)).2.2.2.1 g hg_m i j⟩

private theorem cdSliceSocleGens_genGroup {m : ℕ} (rec : SDRecovery m) (t₁ t₂ : Fin rec.t) (ht0 : 0 < rec.t)
    (htab : checkGroupTable rec.t ht0 rec.mulT rec.invT = true) (hbij : checkBij m (rec.hm ▸ Nat.pow_pos ht0) rec.phiArr rec.phiInvArr = true) :
    let _ := sdGroupOfTable rec.t ht0 rec.mulT rec.invT htab
    Subgroup.closure ({⟨t₁⟩, ⟨t₂⟩} : Set (SDCarrier rec.t)) = ⊤ → (genGroup (cdSliceSocleGens rec t₁ t₂)).map (permCongrHom (rec.diagEquiv htab hbij)).toMonoidHom = sdSocle (SDCarrier rec.t) rec.k := by
  intro _inst hgen; let ι := rec.diagEquiv htab hbij; have hid := (idArr_isAutArray ht0 rec.mulT).1
  have hid_aut : hid.toMulAut htab = MulEquiv.refl (SDCarrier rec.t) := MulEquiv.ext fun x => SDCarrier.ext (by change (((List.finRange rec.t).map id).toArray).getD x.1.1 ⟨0, ht0⟩ = x.1; simp)
  rw [sd_socle_eq_closure_coordGens (⟨t₁⟩ : SDCarrier rec.t) ⟨t₂⟩ hgen]; unfold genGroup; rw [MonoidHom.map_closure]; congr 1; ext g
  simp only [Set.mem_image, cdSliceSocleGens, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false, Set.mem_union, Set.mem_ofPred_eq, MulEquiv.coe_toMonoidHom]
  have hmk : ∀ (t : Fin rec.t) (i : Fin rec.k), ι.permCongr (sdPermFin rec (fun u => if u == i then t else ⟨0, ht0⟩) ((List.finRange rec.t).map id).toArray 1) =
      sdPerm (coordElem i ⟨t⟩) (MulEquiv.refl (SDCarrier rec.t)) 1 := fun t i => by rw [sdPermFin_eq_sdPerm rec htab hbij _ _ hid 1, hid_aut]; congr 1; funext u; by_cases hu : u = i <;> simp [coordElem, hu]; rfl
  exact ⟨by rintro ⟨σ, ⟨i, rfl | rfl⟩, rfl⟩; exact Or.inl ⟨i, hmk t₁ i⟩; exact Or.inr ⟨i, hmk t₂ i⟩, by rintro (⟨i, rfl⟩ | ⟨i, rfl⟩); exact ⟨_, ⟨i, Or.inl rfl⟩, hmk t₁ i⟩; exact ⟨_, ⟨i, Or.inr rfl⟩, hmk t₂ i⟩⟩

private theorem glob_sd_of_slice0 {n k : ℕ} {T : Type} [Group T] {cand : CartProdCand n} {G : Subgroup (Perm (Fin n))} (hprim : IsPreprimitive G (Fin n))
    (hle : G ≤ cand.wrToPerm.range) (c₀ : Fin cand.l) (ι₀ : Fin cand.m ≃ DiagSpace T k) (hTop0 : (coordCompGroup cand G c₀).map (permCongrHom ι₀).toMonoidHom ≤ sdTop T k) :
    ∃ π_c : Fin cand.l → Perm (Fin cand.m), π_c c₀ = 1 ∧ (∀ c, (coordCompGroup cand G c).map (permCongrHom (π_c c).symm).toMonoidHom = coordCompGroup cand G c₀) ∧
      let ι_glob := cand.coordVecEquiv.trans (Equiv.piCongrRight fun c => (π_c c).symm.trans ι₀)
      G.map (permCongrHom ι_glob).toMonoidHom ≤ productGroup (sdTop T k) cand.l ∧ ∀ c, (coordCompGroup cand G c).map (permCongrHom ((π_c c).symm.trans ι₀)).toMonoidHom = prodCompGroup (G.map (permCongrHom ι_glob).toMonoidHom) c := by
  classical
  let _instN : Nontrivial (Fin cand.m) := ⟨⟨⟨0, by have := cand.hm; omega⟩, ⟨1, by have := cand.hm; omega⟩, by simp [Fin.ext_iff]⟩⟩
  let G'' := G.map (permCongrHom cand.coordVecEquiv).toMonoidHom
  have hG''_wr : G'' ≤ wreathProd (Fin cand.m) cand.l := by rintro _ ⟨g, hgG, rfl⟩; obtain ⟨w, hw⟩ := hle hgG; rw [← hw]; exact mem_wreathProd.2 ⟨w.right, fun i => w.left (w.right i), fun z i => by simp [CartProdCand.wrToPerm, permCongrHom, Equiv.permCongr_apply, vecHom_apply, vecAct]⟩
  have hG''_prim := isPreprimitive_map_permCongr cand.coordVecEquiv hprim
  choose gC hgC τC σC hfC hτC using fun c : Fin cand.l => top_transitive_of_isPreprimitive (G := G'') (fun g hg => mem_wreathProd.1 (hG''_wr hg)) c₀ c
  let π_c : Fin cand.l → Perm (Fin cand.m) := fun c => if c = c₀ then 1 else σC c c₀; let gC' := fun c => if c = c₀ then 1 else gC c; let τC' := fun c => if c = c₀ then 1 else τC c; let σC' := fun c => if c = c₀ then 1 else σC c
  have hgC' : ∀ c, gC' c ∈ G'' := fun c => by dsimp [gC']; split_ifs; exact G''.one_mem; exact hgC c
  have hfC' : ∀ c z i, gC' c z (τC' c i) = σC' c i (z i) := fun c z i => by dsimp [gC', τC', σC']; split_ifs; rfl; exact hfC c z i
  have hτC' : ∀ c, τC' c c₀ = c := fun c => by dsimp [τC']; split_ifs with h; exact h.symm; exact hτC c
  have hπ_conj : ∀ (c₁ c₂ : Fin cand.l) {g : Perm (Fin cand.l → Fin cand.m)}, g ∈ G'' → ∀ {τ : Perm (Fin cand.l)} {ρ : Fin cand.l → Perm (Fin cand.m)}, (∀ z i, g z (τ i) = ρ i (z i)) → τ c₁ = c₂ → (π_c c₂)⁻¹ * ρ c₁ * π_c c₁ ∈ coordCompGroup cand G c₀ := fun c₁ c₂ {g} hg {τ ρ} hf hτ => by
    rw [coordCompGroup_eq_prodCompGroup cand hle c₀]
    refine ⟨(gC' c₂)⁻¹ * g * gC' c₁, G''.mul_mem (G''.mul_mem (G''.inv_mem (hgC' c₂)) hg) (hgC' c₁), (τC' c₂)⁻¹ * τ * τC' c₁, fun i => (σC' c₂ ((τC' c₂)⁻¹ (τ (τC' c₁ i))))⁻¹ * ρ (τC' c₁ i) * σC' c₁ i, fun z i => ?_, ?_, ?_⟩
    · have h1 := hfC' c₁ z i; have h2 := hf (gC' c₁ z) (τC' c₁ i); have h3 := hfC' c₂ ((gC' c₂)⁻¹ (g (gC' c₁ z))) ((τC' c₂)⁻¹ (τ (τC' c₁ i)))
      change (gC' c₂ ((gC' c₂).symm _)) (τC' c₂ ((τC' c₂).symm _)) = _ at h3; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h3
      have h4 := congrArg (fun u => (σC' c₂ ((τC' c₂)⁻¹ (τ (τC' c₁ i))))⁻¹ u) h3; change _ = (σC' c₂ _).symm ((σC' c₂ _) _) at h4; rw [Equiv.symm_apply_apply] at h4; simpa [Perm.mul_apply, h1, h2] using h4.symm
    · change (τC' c₂)⁻¹ (τ (τC' c₁ c₀)) = c₀; rw [hτC', hτ, Perm.inv_eq_iff_eq]; exact (hτC' c₂).symm
    · have hc2 : (τC' c₂)⁻¹ c₂ = c₀ := by rw [Perm.inv_eq_iff_eq]; exact (hτC' c₂).symm
      dsimp only; rw [hτC', hτ, hc2]; simp only [π_c, σC']; split_ifs <;> simp
  let ι_glob := cand.coordVecEquiv.trans (Equiv.piCongrRight fun c => (π_c c).symm.trans ι₀)
  refine ⟨π_c, by dsimp [π_c]; split_ifs <;> [rfl; contradiction], fun c => ?_, ?_, fun c => ?_⟩
  · ext h; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]; constructor
    · rintro ⟨_, hmem, rfl⟩; rw [coordCompGroup_eq_prodCompGroup cand hle c] at hmem; obtain ⟨_, ⟨g, hgG, rfl⟩, τ, ρ, hf, hτ, rfl⟩ := hmem; exact hπ_conj c c ⟨g, hgG, rfl⟩ hf hτ
    · intro hh; rw [coordCompGroup_eq_prodCompGroup cand hle c₀] at hh; obtain ⟨g, hgG, τ, ρ, hf, hτ, rfl⟩ := hh
      refine ⟨Equiv.permCongr (π_c c) (ρ c₀), ?_, by ext x; simp [permCongrHom]⟩; rw [coordCompGroup_eq_prodCompGroup cand hle c]
      refine ⟨gC' c * g * (gC' c)⁻¹, G''.mul_mem (G''.mul_mem (hgC' c) hgG) (G''.inv_mem (hgC' c)), τC' c * τ * (τC' c)⁻¹, fun i => σC' c (τ ((τC' c)⁻¹ i)) * ρ ((τC' c)⁻¹ i) * (σC' c ((τC' c)⁻¹ i))⁻¹, fun z i => ?_, ?_, ?_⟩
      · have h1 := congrArg (fun u => (σC' c ((τC' c)⁻¹ i))⁻¹ u) (hfC' c ((gC' c)⁻¹ z) ((τC' c)⁻¹ i))
        change (σC' c _).symm ((gC' c ((gC' c).symm _)) (τC' c ((τC' c).symm _))) = (σC' c _).symm ((σC' c _) _) at h1; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h1
        change gC' c (g ((gC' c)⁻¹ z)) (τC' c (τ ((τC' c)⁻¹ i))) = _; rw [hfC' c, hf _ _]; simpa [Perm.mul_apply] using congrArg (fun x => σC' c (τ ((τC' c)⁻¹ i)) (ρ ((τC' c)⁻¹ i) x)) h1.symm
      · change τC' c (τ ((τC' c)⁻¹ c)) = c; rw [show (τC' c)⁻¹ c = c₀ from by rw [Perm.inv_eq_iff_eq]; exact (hτC' c).symm, hτ, hτC']
      · have hi : (τC' c)⁻¹ c = c₀ := by rw [Perm.inv_eq_iff_eq]; exact (hτC' c).symm
        dsimp only; rw [hi, hτ]; simp only [π_c, σC']; split_ifs <;> simp
  · rintro _ ⟨g, hgG, rfl⟩; obtain ⟨τ', ρ', hf'⟩ := mem_wreathProd.1 (hG''_wr ⟨g, hgG, rfl⟩)
    refine ⟨τ', fun c => Equiv.permCongr ι₀ ((π_c (τ' c))⁻¹ * ρ' c * π_c c), fun c => hTop0 ⟨_, hπ_conj c (τ' c) ⟨g, hgG, rfl⟩ hf' rfl, rfl⟩, fun z c => ?_⟩
    have h1 := hf' (fun j => π_c j (ι₀.symm (z j))) c; change ι₀ ((π_c (τ' c))⁻¹ ((cand.coordVecEquiv.permCongrHom.toMonoidHom g) (fun j => π_c j (ι₀.symm (z j))) (τ' c))) = _; rw [h1]; simp [Perm.mul_apply]
  · ext h; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, coordCompGroup_eq_prodCompGroup cand hle c]; constructor
    · rintro ⟨_, ⟨_, ⟨g, hgG, rfl⟩, τ, ρ, hf, hτ, rfl⟩, rfl⟩
      refine ⟨permCongrHom ι_glob g, ⟨g, hgG, rfl⟩, τ, fun j => Equiv.permCongr ((π_c j).symm.trans ι₀) (π_c j * (π_c (τ j))⁻¹ * ρ j), fun z j => ?_, hτ, by dsimp only; ext x; simp [hτ, Equiv.permCongr_apply]⟩
      have h1 := hf (fun i => π_c i (ι₀.symm (z i))) j; change ι₀ ((π_c (τ j))⁻¹ ((cand.coordVecEquiv.permCongrHom.toMonoidHom g) (fun i => π_c i (ι₀.symm (z i))) (τ j))) = _; rw [h1]; simp [Equiv.permCongr_apply]
    · rintro ⟨_, ⟨g, hgG, rfl⟩, τ, ρ, hf, hτ, rfl⟩
      refine ⟨Equiv.permCongr ((π_c c).symm.trans ι₀).symm (ρ c), ⟨permCongrHom cand.coordVecEquiv g, ⟨g, hgG, rfl⟩, τ, fun j => π_c (τ j) * Equiv.permCongr ι₀.symm (ρ j) * (π_c j)⁻¹, fun z j => ?_, hτ, by dsimp only; ext x; simp [hτ, Equiv.permCongr_apply]⟩, by ext x; simp [permCongrHom]⟩
      have h1 := hf (fun i => ι₀ ((π_c i)⁻¹ (z i))) j; change Equiv.permCongr cand.coordVecEquiv g z (τ j) = _
      have h2 : ι_glob.symm (fun i => ι₀ ((π_c i)⁻¹ (z i))) = cand.coordVecEquiv.symm z := cand.coordVecEquiv.injective (by ext i; simp [ι_glob])
      have h3 := congrArg (fun x => π_c (τ j) (ι₀.symm x)) h1; change π_c (τ j) (ι₀.symm (ι_glob (g (ι_glob.symm _)) (τ j))) = _ at h3; rw [h2] at h3; simpa [ι_glob, Equiv.permCongr_apply] using h3

private theorem htr_of_sdNormalCore (T : Type) [Group T] {k : ℕ} (hk : 3 ≤ k) {H : Subgroup (Perm (DiagSpace T k))} (hC : sdNormalCore T k ≤ H) (i j : Fin k) : ∃ s α τ, sdPerm s α τ ∈ H ∧ τ i = j := by
  by_cases hij : i = j; · subst hij; refine ⟨1, MulEquiv.refl T, 1, ?_, rfl⟩; convert H.one_mem; ext q; induction q using Quotient.inductionOn with | h x => simp [sdPerm_mk]
  let p : Fin k := if i.1 ≠ 0 ∧ j.1 ≠ 0 then ⟨0, by omega⟩ else if i.1 ≠ 1 ∧ j.1 ≠ 1 then ⟨1, by omega⟩ else ⟨2, by omega⟩
  have hp : p ≠ i ∧ p ≠ j := by dsimp [p]; split_ifs with h0 h1 <;> constructor <;> intro he <;> have hv := congrArg Fin.val he <;> dsimp at hv <;> omega
  exact ⟨1, MulEquiv.refl T, Equiv.swap i j * Equiv.swap j p, hC ⟨1, _, by rw [Perm.mem_alternatingGroup, map_mul, Perm.sign_swap hij, Perm.sign_swap hp.2.symm]; rfl, rfl⟩, by simp [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hij hp.1.symm]⟩

private theorem sd_socle_conj_match {n k₀ : ℕ} {T₀ : Type} [Group T₀] [Finite T₀] [DecidableEq T₀] (hPrimLit : PrimitiveLiterature) (hS₀ : IsSimpleGroup T₀) (hNA₀ : ∃ x y : T₀, x * y ≠ y * x) (hk₀ : 3 ≤ k₀)
    {cand : CartProdCand n} {G : Subgroup (Perm (Fin n))} (hprim : IsPreprimitive G (Fin n)) (hle : G ≤ cand.wrToPerm.range) {c : Fin cand.l} {Hc_emb : Fin cand.m ≃ DiagSpace T₀ k₀}
    (hHc_top0 : (coordCompGroup cand G c).map (permCongrHom Hc_emb).toMonoidHom ≤ sdTop T₀ k₀) (hHc_core0 : sdNormalCore T₀ k₀ ≤ (coordCompGroup cand G c).map (permCongrHom Hc_emb).toMonoidHom)
    (hHc_card : cand.m ^ 4 < Nat.card (coordCompGroup cand G c)) {T_c : Type} [Group T_c] [Finite T_c] [DecidableEq T_c] (hSc : IsSimpleGroup T_c) (hNAc : ∃ x y : T_c, x * y ≠ y * x)
    {k_c : ℕ} (hkc : 5 ≤ k_c) (h2tk_c : 2 * Nat.card T_c < k_c) (ec : Fin cand.m ≃ DiagSpace T_c k_c) (htopc : (coordCompGroup cand G c).map (permCongrHom ec).toMonoidHom ≤ sdTop T_c k_c) :
    (sdSocle T_c k_c).comap (permCongrHom ec).toMonoidHom = (sdSocle T₀ k₀).comap (permCongrHom Hc_emb).toMonoidHom ∧ Nat.card T_c ^ k_c = Nat.card T₀ ^ k₀ := by
  let Hc := coordCompGroup cand G c; let H1 := Hc.map (permCongrHom ec).toMonoidHom; let H2 := Hc.map (permCongrHom Hc_emb).toMonoidHom
  have hCore_c := sd_auto_normal_of_primitive hPrimLit hSc hNAc h2tk_c htopc (isPreprimitive_map_permCongr ec (coord_prim_of_global_prim cand hprim hle c))
    (by rw [Nat.card_congr ec.symm, Nat.card_eq_fintype_card, Fintype.card_fin, Subgroup.card_map_of_injective (permCongrHom ec).injective]; exact hHc_card)
  have hmin0 := isMinimalNormal_sdSocle hS₀ hNA₀ (by omega : 2 ≤ k₀) ((sdSocle_le_sdNormalCore _ _).trans hHc_core0) hHc_top0 (htr_of_sdNormalCore T₀ hk₀ hHc_core0)
  have hminc := isMinimalNormal_sdSocle hSc hNAc (by omega : 2 ≤ k_c) ((sdSocle_le_sdNormalCore _ _).trans hCore_c) htopc (htr_of_sdNormalCore T_c (by omega) hCore_c)
  have hsd : ∀ u, sdPerm u (MulEquiv.refl T₀) 1 = sdSocleEmb T₀ k₀ u := fun u => by ext q; induction q using Quotient.inductionOn with | h _ => rfl
  have hcent0 : ∀ g ∈ sdTop T₀ k₀, (∀ s ∈ sdSocle T₀ k₀, g * s = s * g) → g = 1 := by
    have hnt0 : Nontrivial T₀ := let ⟨x, y, hxy⟩ := hNA₀; ⟨⟨x, y, fun h => hxy (by rw [h])⟩⟩
    rintro g ⟨s, α, τ, rfl⟩ hcomm; have hc : ∀ t : Fin k₀ → T₀, (fun i => s i * α (t (τ⁻¹ i)) * (s i)⁻¹) = t := fun t => sdSocleEmb_injective hS₀ hNA₀ (by omega) <| by rw [← sdSocle_conj_sdPerm, ← hsd t]; exact (congrArg (· * (sdPerm s α τ)⁻¹) (hcomm _ ⟨t, rfl⟩)).trans (by group)
    have hτ : τ = 1 := Equiv.ext fun i => by by_contra hne; obtain ⟨a, ha⟩ := exists_ne (1 : T₀); have hτi : i ≠ τ⁻¹ i := fun e => hne (by simpa using congrArg τ e); have h := congrFun (hc (coordElem (τ⁻¹ i) a)) i; rw [coordElem_apply_self, coordElem_apply_ne hτi] at h; exact ha (α.injective (by rw [map_one]; simpa [mul_assoc] using congrArg (fun x => (s i)⁻¹ * x * s i) h))
    subst hτ; simp only [inv_one, Perm.one_apply] at hc; have hαs : ∀ i a, s i * α a * (s i)⁻¹ = a := fun i a => by simpa [coordElem] using congrFun (hc (coordElem i a)) i
    have hsc : ∀ i j : Fin k₀, s i = s j := fun i j => by
      have hZ : (s j)⁻¹ * s i ∈ Subgroup.center T₀ := Subgroup.mem_center_iff.2 fun a => by
        have hi := hαs i (α.symm a); have hj := hαs j (α.symm a); rw [MulEquiv.apply_symm_apply] at hi hj
        simpa [mul_assoc] using (congrArg (fun x => (s j)⁻¹ * x * s i) (hi.trans hj.symm)).symm
      rw [center_eq_bot_of_nonabelian_simple hS₀ hNA₀, Subgroup.mem_bot] at hZ; exact (eq_of_inv_mul_eq_one hZ).symm
    let i₀ : Fin k₀ := ⟨0, by omega⟩; rw [show α = innAutHom T₀ (s i₀)⁻¹ from MulEquiv.ext fun a => by simpa [innAutHom, mul_assoc] using congrArg (fun x => (s i₀)⁻¹ * x * s i₀) (hαs i₀ a), show innAutHom T₀ (s i₀)⁻¹ = 1 * innAutHom T₀ (s i₀)⁻¹ by rw [one_mul], sdPerm_comp_innAut]
    ext q; induction q using Quotient.inductionOn with | h x => simp only [sdPerm_mk, Perm.one_apply]; congr 1; funext i; change s i * (s i₀)⁻¹ * x i = x i; rw [hsc i i₀, mul_inv_cancel, one_mul]
  let φ_hom : H1 →* H2 := ((permCongrHom (ec.symm.trans Hc_emb)).toMonoidHom.domRestrict _).codRestrict _ fun ⟨_, g, hg, rfl⟩ => ⟨g, hg, Equiv.ext fun z => by simp [permCongrHom]⟩
  let φ_c : H1 ≃* H2 := MulEquiv.ofBijective φ_hom ⟨fun _ _ h => Subtype.ext ((permCongrHom _).injective (congrArg Subtype.val h)), fun ⟨_, g, hg, rfl⟩ => ⟨⟨permCongrHom ec g, ⟨g, hg, rfl⟩⟩, Subtype.ext (Equiv.ext fun z => by simp [φ_hom, permCongrHom])⟩⟩
  let ScSub : Subgroup H1 := (sdSocle T_c k_c).subgroupOf H1; let N : Subgroup H2 := ScSub.map φ_c.toMonoidHom; have hNn : N.Normal := Subgroup.Normal.map (f := φ_c.toMonoidHom) hminc.1 φ_c.surjective
  have hI_ne : (N ⊓ (sdSocle T₀ k₀).subgroupOf H2) ≠ ⊥ := fun hdisj => by
    obtain ⟨n, hnN, hne1⟩ : ∃ n ∈ N, n ≠ 1 := by by_contra hall; push Not at hall; exact hminc.2.1 (eq_bot_iff.2 fun x hx => Subgroup.mem_bot.2 (φ_c.injective (by simpa [map_one] using hall (φ_c x) ⟨x, hx, rfl⟩)))
    refine hne1 (Subtype.ext (hcent0 n.1 (hHc_top0 n.2) fun s hs => ?_))
    have hns : n.1 * s * n.1⁻¹ ∈ sdSocle T₀ k₀ := by obtain ⟨s', α', τ', hn_eq⟩ := hHc_top0 n.2; obtain ⟨t, rfl⟩ := hs; rw [hn_eq, hsd t, sdSocle_conj_sdPerm]; exact ⟨_, rfl⟩
    let sH : H2 := ⟨s, (sdSocle_le_sdNormalCore _ _).trans hHc_core0 hs⟩
    have hm : n * (sH * n⁻¹ * sH⁻¹) ∈ N ⊓ (sdSocle T₀ k₀).subgroupOf H2 := ⟨N.mul_mem hnN (hNn.conj_mem n⁻¹ (N.inv_mem hnN) sH), by change n.1 * (s * n.1⁻¹ * s⁻¹) ∈ sdSocle T₀ k₀; rw [show n.1 * (s * n.1⁻¹ * s⁻¹) = (n.1 * s * n.1⁻¹) * s⁻¹ by group]; exact (sdSocle T₀ k₀).mul_mem hns ((sdSocle T₀ k₀).inv_mem hs)⟩
    rw [hdisj, Subgroup.mem_bot] at hm; have h1 : n.1 * s * n.1⁻¹ * s⁻¹ = 1 := by simpa [sH, mul_assoc] using congrArg Subtype.val hm
    calc n.1 * s = (n.1 * s * n.1⁻¹ * s⁻¹) * s * n.1 := by group
      _ = s * n.1 := by rw [h1, one_mul]
  have hNeq : N = (sdSocle T₀ k₀).subgroupOf H2 := by
    have hIn : (N ⊓ (sdSocle T₀ k₀).subgroupOf H2).Normal := ⟨fun _ ⟨hx1, hx2⟩ g => ⟨hNn.conj_mem _ hx1 g, hmin0.1.conj_mem _ hx2 g⟩⟩
    have hN_min : ∀ K : Subgroup H2, K.Normal → K ≤ N → K = ⊥ ∨ K = N := fun K hKn hK => by
      rcases hminc.2.2 (K.comap φ_c.toMonoidHom) (hKn.comap _) (fun x hx => by obtain ⟨x', hx', heq⟩ := hK hx; rwa [← φ_c.injective heq]) with hb | ht
      · left; ext y; constructor; · intro hy; obtain ⟨x, -, hxy⟩ := hK hy; subst hxy; have hx : x ∈ K.comap φ_c.toMonoidHom := hy; rw [hb, Subgroup.mem_bot] at hx; simp [hx]
        · intro h; rw [Subgroup.mem_bot.1 h]; exact K.one_mem
      · right; refine le_antisymm hK ?_; rintro _ ⟨x, hx, rfl⟩; dsimp only [ScSub] at hx; rw [← ht] at hx; exact hx
    rcases hN_min _ hIn inf_le_left with h | h1; exact absurd h hI_ne; rcases hmin0.2.2 _ hIn inf_le_right with h | h2; exact absurd h hI_ne; exact h1.symm.trans h2
  refine ⟨?_, ?_⟩
  · ext σ; simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]; constructor
    · intro hσ; obtain ⟨σ', hσ', heq⟩ := (sdSocle_le_sdNormalCore _ _).trans hCore_c hσ
      have hm : (⟨permCongrHom Hc_emb σ, (permCongrHom ec).injective heq ▸ (⟨σ', hσ', by ext z; simp [permCongrHom]⟩ : permCongrHom Hc_emb σ' ∈ H2)⟩ : H2) ∈ N :=
        ⟨⟨permCongrHom ec σ, ⟨σ, (permCongrHom ec).injective heq ▸ hσ', rfl⟩⟩, hσ, Subtype.ext (Equiv.ext fun z => by simp [φ_c, φ_hom, permCongrHom])⟩
      rw [hNeq] at hm; exact hm
    · intro hσ; have hσ_N : (⟨permCongrHom Hc_emb σ, (sdSocle_le_sdNormalCore _ _).trans hHc_core0 hσ⟩ : H2) ∈ N := by rw [hNeq]; exact hσ
      obtain ⟨⟨y, g, hg, hy⟩, hyS, hy_eq⟩ := hσ_N; have heq : g = σ := (permCongrHom Hc_emb).injective <| Equiv.ext fun z => by simpa [φ_c, φ_hom, permCongrHom, ← hy] using congrArg (fun p : H2 => p.1 z) hy_eq
      subst heq; exact hy ▸ hyS
  · have h1 := Nat.card_congr (Equiv.ofBijective ((sdSocleEmb T_c k_c).codRestrict (sdSocle T_c k_c) fun x => ⟨x, rfl⟩) ⟨fun _ _ h => sdSocleEmb_injective hSc hNAc (by omega) (congrArg Subtype.val h), fun ⟨_, x, rfl⟩ => ⟨x, rfl⟩⟩)
    have h2 := Nat.card_congr (Equiv.ofBijective ((sdSocleEmb T₀ k₀).codRestrict (sdSocle T₀ k₀) fun x => ⟨x, rfl⟩) ⟨fun _ _ h => sdSocleEmb_injective hS₀ hNA₀ (by omega) (congrArg Subtype.val h), fun ⟨_, x, rfl⟩ => ⟨x, rfl⟩⟩)
    have h3 : Nat.card (sdSocle T_c k_c) = Nat.card ScSub := Nat.card_congr (Equiv.mk (fun x => ⟨⟨x.1, (sdSocle_le_sdNormalCore _ _).trans hCore_c x.2⟩, x.2⟩) (fun x => ⟨x.1.1, x.2⟩) (fun _ => rfl) (fun _ => rfl))
    have h4 : Nat.card N = Nat.card (sdSocle T₀ k₀) := by rw [hNeq]; exact Nat.card_congr (Equiv.mk (fun x => ⟨x.1.1, x.2⟩) (fun x => ⟨⟨x.1, (sdSocle_le_sdNormalCore _ _).trans hHc_core0 x.2⟩, x.2⟩) (fun _ => rfl) (fun _ => rfl))
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin k_c), Fintype.card_fin] at h1; rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin k₀), Fintype.card_fin] at h2
    exact h1.trans (h3.trans ((Nat.card_congr (MulEquiv.subgroupMap φ_c ScSub).toEquiv).trans (h4.trans h2.symm)))

private theorem paIntraBlockOrbP_graphs_len_le {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a (cand : CartProdCand f.natDegree) (c : Fin cand.l) (z₀ : Fin f.natDegree) (d : IntraBlockOrbData f.natDegree cand c z₀), (paIntraBlockOrbP f a cand c z₀).run O = some d → d.orbitalGraphs.length ≤ cbd K (inSize f a) := by
  obtain ⟨Kfib, hKfib⟩ := findFiberResP_cost hO hA; obtain ⟨Kpair, hKpair⟩ := paCoordTupleOrbP_cost hO hA 2 (polyB_add (polyB_pow polyB_id 3) (polyB_const 3))
  refine ⟨Kpair, fun f a cand c z₀ d hd => ?_⟩; set X := inSize f a; unfold paIntraBlockOrbP at hd; rw [Prog.run_bind] at hd
  cases hfib : (findFiberResP f a cand).run O with
  | none => rw [hfib] at hd; cases hd | some fib =>
    rcases fib with ⟨c0, bP, bA⟩; rw [hfib] at hd; dsimp only at hd; rw [Prog.run_bind] at hd
    cases hpt1 : (paCoordTupleOrbP f a cand c0 c 1).run O with
    | none => rw [hpt1] at hd; cases hd | some _ =>
      rw [hpt1] at hd; dsimp only at hd; rw [Prog.run_bind] at hd
      cases hpair : (paCoordTupleOrbP f a cand c0 c 2).run O with
      | none => rw [hpair] at hd; cases hd | some pairOrbs =>
        rw [hpair] at hd; simp only [Prog.run_bind] at hd
        cases hanch : (paAnchoredPointOrbP f a cand c0 c z₀).run O with
        | none => rw [hanch] at hd; cases hd | some _ =>
          rw [hanch] at hd; simp only [Prog.run_pure', Option.some.injEq] at hd; subst hd
          have hbl : bitLen c0 ≤ X ^ 3 + 3 := (bitLen_le_natAbs_add_two c0).trans (Nat.add_le_add_right ((hKfib f a cand).2 c0 bP bA hfib).1 2)
          have h0 := (hKpair f a cand c0 c hbl).2 pairOrbs hpair; dsimp only [X] at h0 ⊢; rw [List.length_map]; exact (List.length_filterMap_le _ _).trans (by omega)

end AuxLemmas
section MainTheorems

/-- **Soundness of `cdRecoverSlicesP`**. -/
theorem cdRecoverSlicesP_sound {O : GOracle} (hO : Level0Spec O) (_hfhs : FHSSpec O) (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f) {cand : CartProdCand f.natDegree} (hle : GalLab f ℓ ≤ cand.wrToPerm.range) {cd : CDAlignData f.natDegree cand} (hrun : (cdRecoverSlicesP f a cand).run O = some cd) :
    let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
    SliceTowerSpec ℓ cd.st ∧ cand.m ^ 4 < Nat.card (coordCompGroup cand (GalLab f ℓ) c₀) ∧ 121 ≤ cd.k ∧ 2 * cd.t < cd.k ∧
    (∀ c : Fin cand.l, ∃ htab hbij, let _ := sdGroupOfTable (cd.slices c).t (by have := (cd.slices c).ht; omega) (cd.slices c).mulT (cd.slices c).invT htab
      IsSimpleGroup (SDCarrier (cd.slices c).t) ∧ (∃ x y : SDCarrier (cd.slices c).t, x * y ≠ y * x) ∧ Nat.card (SDCarrier (cd.slices c).t) = cd.t ∧
      (coordCompGroup cand (GalLab f ℓ) c).map (permCongrHom ((cd.slices c).diagEquiv htab hbij)).toMonoidHom ≤ sdTop (SDCarrier (cd.slices c).t) (cd.slices c).k ∧
      Subgroup.closure ({⟨Fin.cast (cd.ht_eq c).symm (cd.auts c).t₁⟩, ⟨Fin.cast (cd.ht_eq c).symm (cd.auts c).t₂⟩} : Set (SDCarrier (cd.slices c).t)) = ⊤) ∧
    (∃ (htab0 : checkGroupTable (cd.slices c₀).t (by have := (cd.slices c₀).ht; omega) (cd.slices c₀).mulT (cd.slices c₀).invT = true)
       (_hbij0 : checkBij cand.m ((cd.slices c₀).hm ▸ Nat.pow_pos (by have := (cd.slices c₀).ht; omega)) (cd.slices c₀).phiArr (cd.slices c₀).phiInvArr = true),
      let _ := sdGroupOfTable (cd.slices c₀).t (by have := (cd.slices c₀).ht; omega) (cd.slices c₀).mulT (cd.slices c₀).invT htab0
      ∃ ι_glob : Fin f.natDegree ≃ (Fin cand.l → DiagSpace (SDCarrier (cd.slices c₀).t) (cd.slices c₀).k),
        (GalLab f ℓ).map (permCongrHom ι_glob).toMonoidHom ≤ productGroup (sdTop (SDCarrier (cd.slices c₀).t) (cd.slices c₀).k) cand.l ∧
        baseGroup (sdSocle (SDCarrier (cd.slices c₀).t) (cd.slices c₀).k) cand.l ≤ (GalLab f ℓ).map (permCongrHom ι_glob).toMonoidHom ∧
        genGroup (cdSocleGens cand cd) = (baseGroup (sdSocle (SDCarrier (cd.slices c₀).t) (cd.slices c₀).k) cand.l).comap (permCongrHom ι_glob).toMonoidHom ∧ genGroup (cdSocleGens cand cd) ≤ GalLab f ℓ) := by
  classical
  have hdeg : 0 < f.natDegree := by have := (irreducible_map_rat hg.1.isPrimitive hg.2.1).natDegree_pos; rwa [hg.1.natDegree_map (Int.castRingHom ℚ)] at this
  unfold cdRecoverSlicesP at hrun; rw [dite_eq_right (not_not.2 hdeg), Prog.run_bind] at hrun
  cases hst_r : (buildSliceTowerP f a cand).run O with | none => rw [hst_r] at hrun; cases hrun | some st =>
    rw [hst_r] at hrun; simp only [Prog.run_bind] at hrun; set c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
    cases hcut : (sliceLandauCompP f a cand st c₀ (cand.m ^ 4)).run O with | some _ => rw [hcut] at hrun; cases hrun | none =>
      rw [hcut] at hrun; simp only [Prog.run_bind] at hrun
      cases horbS : seqOptList (((List.finRange cand.l).mapM fun c => do match ← paIntraBlockOrbP f a cand c ⟨0, hdeg⟩ with | none => pure none | some d => pure (some d.orbitalGraphs)).run O) with | none => rw [horbS] at hrun; cases hrun | some orbList =>
        rw [horbS] at hrun; dsimp only at hrun; obtain ⟨hlenO, horb_get⟩ := mapM_opt_sound _ horbS; rw [dite_eq_right (not_not.2 hlenO), Prog.run_bind] at hrun
        cases hrecS : seqOptList (((List.finRange cand.l).mapM fun c => sdRelRecoverP cand.m (orbList[c.1]'(by have := c.2; omega))).run O) with | none => rw [hrecS] at hrun; cases hrun | some recList =>
          rw [hrecS] at hrun; dsimp only at hrun; obtain ⟨hlenR, hrec_get⟩ := mapM_opt_sound _ hrecS; rw [dite_eq_right (not_not.2 hlenR)] at hrun
          set recs : Fin cand.l → SDRecovery cand.m := fun c => recList[c.1]'(by have := c.2; omega); split_ifs at hrun with htk; · simp at hrun
          rw [Prog.run_bind] at hrun
          cases hautS : seqOptList (((List.finRange cand.l).mapM fun c => sdAutCast (recs c) (recs c₀).t).run O) with | none => rw [hautS] at hrun; cases hrun | some autList =>
            rw [hautS] at hrun; dsimp only at hrun; obtain ⟨hlenA, haut_get⟩ := mapM_opt_sound _ hautS; rw [dite_eq_right (not_not.2 hlenA), Prog.run_bind, Prog.run_pure'] at hrun; cases Option.some.inj hrun
            have hst_sp := buildSliceTowerP_sound hO hg hle hst_r
            have hord : cand.m ^ 4 < Nat.card (coordCompGroup cand (GalLab f ℓ) c₀) := (sliceLandauCompP_sound hO hst_sp c₀ (Nat.one_le_pow 4 _ (by have := cand.hm; omega))).2 hcut
            have htk' : (List.finRange cand.l).all (fun c => (recs c).t == (recs c₀).t && (recs c).k == (recs c₀).k) = true := Bool.eq_true_of_not_eq_false htk
            have hpa : ∀ c : Fin cand.l, (recs c).t = (recs c₀).t ∧ (recs c).k = (recs c₀).k := fun c => by have h := List.all_eq_true.1 htk' c (List.mem_finRange c); simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h
            have hcast_t : ∀ {a b : ℕ} (h : a = b) (x : SDAutData a), (Fin.cast h.symm (cast (congrArg SDAutData h) x).t₁).1 = x.t₁.1 ∧ (Fin.cast h.symm (cast (congrArg SDAutData h) x).t₂).1 = x.t₂.1 := fun h x => by cases h; exact ⟨rfl, rfl⟩
            have hslice : ∀ c : Fin cand.l, ∃ htab hbij, let _ := sdGroupOfTable (recs c).t (by have := (recs c).ht; omega) (recs c).mulT (recs c).invT htab
                IsSimpleGroup (SDCarrier (recs c).t) ∧ (∃ x y : SDCarrier (recs c).t, x * y ≠ y * x) ∧ Nat.card (SDCarrier (recs c).t) = (recs c₀).t ∧
                (coordCompGroup cand (GalLab f ℓ) c).map (permCongrHom ((recs c).diagEquiv htab hbij)).toMonoidHom ≤ sdTop (SDCarrier (recs c).t) (recs c).k ∧
                Subgroup.closure ({⟨Fin.cast (hpa c).1.symm (autList[c.1]'(by have := c.2; omega)).t₁⟩, ⟨Fin.cast (hpa c).1.symm (autList[c.1]'(by have := c.2; omega)).t₂⟩} : Set (SDCarrier (recs c).t)) = ⊤ := fun c => by
              obtain ⟨htab, hbij, hS, hNA, hcard, htop_c⟩ := cdSliceTop_of_orb hO hg hle hdeg (horb_get c) (hrec_get c); let _inst : Group (SDCarrier (recs c).t) := sdGroupOfTable (recs c).t (by have := (recs c).ht; omega) (recs c).mulT (recs c).invT htab
              have hc_aut := haut_get c; rw [sdAutCast, Prog.run_bind] at hc_aut; cases ha : (sdAutP (recs c)).run O with
              | none => rw [ha, Prog.run_pure'] at hc_aut; cases hc_aut | some ac =>
                rw [ha] at hc_aut; dsimp only at hc_aut; rw [dite_eq_left (hpa c).1, Prog.run_pure', Option.some.injEq] at hc_aut
                obtain ⟨haut_cl, -⟩ := (sdAutP_spec O (recs c) htab).1 ac ha
                have ht1 : (⟨Fin.cast (hpa c).1.symm (autList[c.1]'(by have := c.2; omega)).t₁⟩ : SDCarrier (recs c).t) = ⟨ac.t₁⟩ := SDCarrier.ext (Fin.ext (by rw [← hc_aut]; exact (hcast_t (hpa c).1 ac).1))
                have ht2 : (⟨Fin.cast (hpa c).1.symm (autList[c.1]'(by have := c.2; omega)).t₂⟩ : SDCarrier (recs c).t) = ⟨ac.t₂⟩ := SDCarrier.ext (Fin.ext (by rw [← hc_aut]; exact (hcast_t (hpa c).1 ac).2))
                exact ⟨htab, hbij, hS, hNA, (hpa c).1 ▸ hcard, htop_c, by rw [ht1, ht2]; exact haut_cl⟩
            obtain ⟨htab0, hbij0, hS0, hNA0, hcard0, htop0, _⟩ := hslice c₀
            let _inst0 : Group (SDCarrier (recs c₀).t) := sdGroupOfTable (recs c₀).t (by have := (recs c₀).ht; omega) (recs c₀).mulT (recs c₀).invT htab0
            let ι₀ := (recs c₀).diagEquiv htab0 hbij0; let _instN : Nontrivial (Fin cand.m) := ⟨⟨⟨0, by have := cand.hm; omega⟩, ⟨1, by have := cand.hm; omega⟩, by simp [Fin.ext_iff]⟩⟩
            let _instD : Nontrivial (DiagSpace (SDCarrier (recs c₀).t) (recs c₀).k) := Equiv.nontrivial ι₀.symm
            obtain ⟨π_c, hπ0, hconj_c, hG_top, hcomp_eq⟩ := glob_sd_of_slice0 ((isPrimitiveGal_iff ℓ).1 hprim) hle c₀ ι₀ htop0
            let ι_glob := cand.coordVecEquiv.trans (Equiv.piCongrRight fun c => (π_c c).symm.trans ι₀); have hπ0' : (π_c c₀).symm.trans ι₀ = ι₀ := by rw [hπ0]; ext x; rfl
            have hord_glob : Nat.card (DiagSpace (SDCarrier (recs c₀).t) (recs c₀).k) ^ 4 < Nat.card (prodCompGroup ((GalLab f ℓ).map (permCongrHom ι_glob).toMonoidHom) c₀) := by
              rw [← hcomp_eq c₀, hπ0', Subgroup.card_map_of_injective (permCongrHom ι₀).injective, Nat.card_congr ι₀.symm, Nat.card_eq_fintype_card, Fintype.card_fin]; exact hord
            obtain ⟨hk121, h2tk, hbase_le, hcore_all⟩ := cd_unlinked_socle_of_le_prod_sdTop hPrimLit hS0 hNA0 (by have := (recs c₀).hk; omega) cand.hl (isPreprimitive_map_permCongr ι_glob ((isPrimitiveGal_iff ℓ).1 hprim)) hG_top c₀ hord_glob
            refine ⟨hst_sp, hord, by dsimp; exact hk121, by dsimp; rw [← hcard0]; exact h2tk, hslice, htab0, hbij0, ι_glob, hG_top, hbase_le, ?_⟩
            have hSc_eq : ∀ c : Fin cand.l, genGroup (cdSliceSocleGens (recs c) (Fin.cast _ (autList[c.1]'(by have := c.2; omega)).t₁) (Fin.cast _ (autList[c.1]'(by have := c.2; omega)).t₂)) =
                (sdSocle (SDCarrier (recs c₀).t) (recs c₀).k).comap (permCongrHom ((π_c c).symm.trans ι₀)).toMonoidHom := fun c => by
              obtain ⟨htabc, hbijc, hSc, hNAc, hcardc, htopc, hautc⟩ := hslice c; let _instc : Group (SDCarrier (recs c).t) := sdGroupOfTable (recs c).t (by have := (recs c).ht; omega) (recs c).mulT (recs c).invT htabc
              have hHc_card : cand.m ^ 4 < Nat.card (coordCompGroup cand (GalLab f ℓ) c) := by have := hconj_c c; rwa [← this, Subgroup.card_map_of_injective (permCongrHom (π_c c).symm).injective] at hord
              have hbridge := (sd_socle_conj_match hPrimLit hS0 hNA0 (by have := (recs c₀).hk; omega) ((isPrimitiveGal_iff ℓ).1 hprim) hle (hcomp_eq c ▸ prodCompGroup_le_of_le_productGroup hG_top c)
                (hcomp_eq c ▸ hcore_all c) hHc_card hSc hNAc (recs c).hk (by rw [hcardc, (hpa c).2, ← hcard0]; exact h2tk) ((recs c).diagEquiv htabc hbijc) htopc).1
              have hs1 := congrArg (Subgroup.comap (permCongrHom ((recs c).diagEquiv htabc hbijc)).toMonoidHom) (cdSliceSocleGens_genGroup (recs c) _ _ (by have := (recs c).ht; omega) htabc hbijc hautc)
              rw [Subgroup.comap_map_eq_self_of_injective (permCongrHom _).injective] at hs1; exact hs1.trans hbridge
            have hwr_glob : ∀ (c : Fin cand.l) (g : Perm (Fin cand.m)), permCongrHom ι_glob (cand.wrToPerm (SemidirectProduct.inl (Function.update 1 c g))) =
                baseHom (DiagSpace (SDCarrier (recs c₀).t) (recs c₀).k) cand.l (Function.update 1 c (permCongrHom ((π_c c).symm.trans ι₀) g)) := fun c g => Equiv.ext fun z => funext fun j => by
              change ((π_c j).symm.trans ι₀) (cand.coord (cand.wrToPerm (SemidirectProduct.inl (Function.update 1 c g)) (ι_glob.symm z)) j) = _
              rw [cand.coord_wrToPerm]; change ((π_c j).symm.trans ι₀) (Function.update (1 : Fin cand.l → Perm (Fin cand.m)) c g j (cand.coord (ι_glob.symm z) ((1⁻¹ : Perm (Fin cand.l)) j))) = _
              have hcv : ∀ v j, cand.coord (cand.coordVecEquiv.symm v) j = v j := fun v j => congrFun (cand.coordVecEquiv.apply_symm_apply v) j
              simp only [inv_one, Perm.one_apply, ι_glob, Equiv.symm_trans_apply, hcv]
              by_cases hj : j = c <;> simp [hj, permCongrHom, Equiv.permCongr_apply]
            have hgen_eq : (genGroup ((List.finRange cand.l).flatMap fun c => (cdSliceSocleGens (recs c) (Fin.cast (hpa c).1.symm (autList[c.1]'(by have := c.2; omega)).t₁) (Fin.cast (hpa c).1.symm (autList[c.1]'(by have := c.2; omega)).t₂)).map fun g => cand.wrToPerm (SemidirectProduct.inl (Function.update 1 c g)))).map (permCongrHom ι_glob).toMonoidHom = baseGroup (sdSocle (SDCarrier (recs c₀).t) (recs c₀).k) cand.l := by
              apply le_antisymm
              · rw [genGroup, MonoidHom.map_closure, Subgroup.closure_le]; rintro _ ⟨π, hπ, rfl⟩; simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hπ
                obtain ⟨c, g, hg, rfl⟩ := hπ; change permCongrHom ι_glob (cand.wrToPerm (SemidirectProduct.inl (Function.update 1 c g))) ∈ _; rw [hwr_glob c g]; refine mem_baseGroup.2 ⟨_, fun j => ?_, rfl⟩
                by_cases hj : j = c; · rw [hj, Function.update_self]; exact (SetLike.ext_iff.1 (hSc_eq c) g).1 (Subgroup.subset_closure hg : g ∈ genGroup (cdSliceSocleGens (recs c) _ _))
                · rw [Function.update_of_ne hj]; exact Subgroup.one_mem _
              · rintro _ ⟨σ, hσ, rfl⟩; rw [show baseHom _ cand.l σ = baseHom _ cand.l (fun j => if j.1 < cand.l then σ j else 1) from by congr; ext j; simp]
                have hpref : ∀ k ≤ cand.l, baseHom (DiagSpace (SDCarrier (recs c₀).t) (recs c₀).k) cand.l (fun j => if j.1 < k then σ j else 1) ∈ (genGroup ((List.finRange cand.l).flatMap fun c => (cdSliceSocleGens (recs c) (Fin.cast (hpa c).1.symm (autList[c.1]'(by have := c.2; omega)).t₁) (Fin.cast (hpa c).1.symm (autList[c.1]'(by have := c.2; omega)).t₂)).map fun g => cand.wrToPerm (SemidirectProduct.inl (Function.update 1 c g)))).map (permCongrHom ι_glob).toMonoidHom := fun k => by
                  induction k with | zero => intro _; rw [show (fun j : Fin cand.l => if j.1 < 0 then σ j else 1) = 1 from funext fun j => by simp, map_one]; exact Subgroup.one_mem _ | succ k ih =>
                    intro hk; let c : Fin cand.l := ⟨k, hk⟩
                    let D := DiagSpace (SDCarrier (recs c₀).t) (recs c₀).k; let upd : Perm D → Fin cand.l → Perm D := fun g => Function.update 1 c g
                    have hm_u : ∀ x y : Perm D, upd (x * y) = upd x * upd y := fun x y => funext fun j => (by by_cases hj : j = c <;> simp [upd, hj])
                    have hi_u : ∀ x : Perm D, upd x⁻¹ = (upd x)⁻¹ := fun x => funext fun j => (by by_cases hj : j = c <;> simp [upd, hj])
                    have hupd_gen : ∀ y ∈ genGroup (cdSliceSocleGens (recs c) (Fin.cast (hpa c).1.symm (autList[c.1]'(by have := c.2; omega)).t₁) (Fin.cast (hpa c).1.symm (autList[c.1]'(by have := c.2; omega)).t₂)), baseHom D cand.l (upd (permCongrHom ((π_c c).symm.trans ι₀) y)) ∈ (genGroup ((List.finRange cand.l).flatMap fun c => (cdSliceSocleGens (recs c) (Fin.cast (hpa c).1.symm (autList[c.1]'(by have := c.2; omega)).t₁) (Fin.cast (hpa c).1.symm (autList[c.1]'(by have := c.2; omega)).t₂)).map fun g => cand.wrToPerm (SemidirectProduct.inl (Function.update 1 c g)))).map (permCongrHom ι_glob).toMonoidHom := fun y hy => by
                      induction hy using Subgroup.closure_induction with
                      | mem g hg => exact ⟨_, Subgroup.subset_closure (List.mem_flatMap.2 ⟨c, List.mem_finRange c, List.mem_map.2 ⟨g, hg, rfl⟩⟩), hwr_glob c g⟩
                      | one => simp [upd, map_one]
                      | mul a b _ _ ih1 ih2 => rw [map_mul]; change baseHom D cand.l (upd (_ * _)) ∈ _; rw [hm_u, map_mul]; exact Subgroup.mul_mem _ ih1 ih2
                      | inv a _ ih => rw [map_inv]; change baseHom D cand.l (upd _⁻¹) ∈ _; rw [hi_u, map_inv]; exact Subgroup.inv_mem _ ih
                    have hupd : baseHom D cand.l (upd (σ c)) ∈ (genGroup ((List.finRange cand.l).flatMap fun c => (cdSliceSocleGens (recs c) (Fin.cast (hpa c).1.symm (autList[c.1]'(by have := c.2; omega)).t₁) (Fin.cast (hpa c).1.symm (autList[c.1]'(by have := c.2; omega)).t₂)).map fun g => cand.wrToPerm (SemidirectProduct.inl (Function.update 1 c g)))).map (permCongrHom ι_glob).toMonoidHom := by
                      have hg_gen : permCongrHom ((π_c c).symm.trans ι₀).symm (σ c) ∈ genGroup (cdSliceSocleGens (recs c) (Fin.cast (hpa c).1.symm (autList[c.1]'(by have := c.2; omega)).t₁) (Fin.cast (hpa c).1.symm (autList[c.1]'(by have := c.2; omega)).t₂)) := by rw [hSc_eq c]; simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]; rw [show permCongrHom ((π_c c).symm.trans ι₀) (permCongrHom ((π_c c).symm.trans ι₀).symm (σ c)) = σ c from by ext x; simp [permCongrHom]]; exact hσ c (Set.mem_univ c)
                      have hres := hupd_gen _ hg_gen; rwa [show permCongrHom ((π_c c).symm.trans ι₀) (permCongrHom ((π_c c).symm.trans ι₀).symm (σ c)) = σ c from by ext x; simp [permCongrHom]] at hres
                    rw [show (fun j : Fin cand.l => if j.1 < k + 1 then σ j else 1) = (fun j => if j.1 < k then σ j else 1) * upd (σ c) from funext fun j => by rw [Pi.mul_apply]; dsimp [upd]; by_cases hjk : j = c; { subst hjk; rw [Function.update_self]; simp [c] }; { rw [Function.update_of_ne hjk, Pi.one_apply, mul_one]; have hne : j.1 ≠ k := fun e => hjk (Fin.ext e); split_ifs <;> first | rfl | omega }, map_mul]; exact Subgroup.mul_mem _ (ih (by omega)) hupd
                exact hpref cand.l le_rfl
            have hcom := congrArg (Subgroup.comap (permCongrHom ι_glob).toMonoidHom) hgen_eq; rw [Subgroup.comap_map_eq_self_of_injective (permCongrHom ι_glob).injective] at hcom
            exact ⟨hcom, fun π hπ => let ⟨x, hx, hxe⟩ := hbase_le (hcom ▸ hπ); (permCongrHom ι_glob).injective hxe ▸ hx⟩
/-- **Completeness of `cdRecoverSlicesP`**. -/
theorem cdRecoverSlicesP_complete {O : GOracle} (hO : Level0Spec O) (_hfhs : FHSSpec O) (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f) {cand : CartProdCand f.natDegree} (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    {T : Type} [Group T] [Finite T] [DecidableEq T] (hS : IsSimpleGroup T) (hNA : ∃ x y : T, x * y ≠ y * x) {k : ℕ} (hk : 2 ≤ k) (ι₀ : Fin cand.m ≃ DiagSpace T k)
    (hTop0 : (coordCompGroup cand (GalLab f ℓ) ⟨0, by have := cand.hl; omega⟩).map (permCongrHom ι₀).toMonoidHom ≤ sdTop T k)
    (hord : cand.m ^ 4 < Nat.card (coordCompGroup cand (GalLab f ℓ) ⟨0, by have := cand.hl; omega⟩)) : ∃ cd, (cdRecoverSlicesP f a cand).run O = some cd := by
  classical
  have _ : Fintype T := Fintype.ofFinite T; let _instN : Nontrivial (Fin cand.m) := ⟨⟨⟨0, by have := cand.hm; omega⟩, ⟨1, by have := cand.hm; omega⟩, by simp [Fin.ext_iff]⟩⟩
  let _instD : Nontrivial (DiagSpace T k) := Equiv.nontrivial ι₀.symm; have hdeg : 0 < f.natDegree := by have := (irreducible_map_rat hg.1.isPrimitive hg.2.1).natDegree_pos; rwa [hg.1.natDegree_map (Int.castRingHom ℚ)] at this
  let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩; obtain ⟨st, hst_r⟩ := buildSliceTowerP_complete_of_prim hO hg hprim cand hle
  have hcut : (sliceLandauCompP f a cand st c₀ (cand.m ^ 4)).run O = none := (sliceLandauCompP_complete hO (buildSliceTowerP_sound hO hg hle hst_r) c₀ (Nat.one_le_pow 4 _ (by have := cand.hm; omega))).2 hord
  obtain ⟨orbList, horbS⟩ := mapM_opt_complete (l := cand.l) (fun c => do match ← paIntraBlockOrbP f a cand c ⟨0, hdeg⟩ with | none => pure none | some d => pure (some d.orbitalGraphs))
    fun c => let ⟨d, hd⟩ := paIntraBlockOrbP_complete hO hg cand hle c ⟨0, hdeg⟩; ⟨d.orbitalGraphs, by rw [Prog.run_bind, hd]; rfl⟩
  obtain ⟨hlenO, horb_get⟩ := mapM_opt_sound _ horbS; obtain ⟨π_c, hπ0, hconj_c, hG_top, hcomp_eq⟩ := glob_sd_of_slice0 ((isPrimitiveGal_iff ℓ).1 hprim) hle c₀ ι₀ hTop0
  let ι_glob := cand.coordVecEquiv.trans (Equiv.piCongrRight fun c => (π_c c).symm.trans ι₀); have hπ0' : (π_c c₀).symm.trans ι₀ = ι₀ := by rw [hπ0]; ext x; rfl
  have hord_glob : Nat.card (DiagSpace T k) ^ 4 < Nat.card (prodCompGroup ((GalLab f ℓ).map (permCongrHom ι_glob).toMonoidHom) c₀) := by
    rw [← hcomp_eq c₀, hπ0', Subgroup.card_map_of_injective (permCongrHom ι₀).injective, Nat.card_congr ι₀.symm, Nat.card_eq_fintype_card, Fintype.card_fin]; simpa [c₀] using hord
  obtain ⟨hk121, h2tk, -, hcore_all⟩ := cd_unlinked_socle_of_le_prod_sdTop hPrimLit hS hNA hk cand.hl (isPreprimitive_map_permCongr ι_glob ((isPrimitiveGal_iff ℓ).1 hprim)) hG_top c₀ hord_glob
  obtain ⟨h60, _⟩ := card_out_mul_two_lt_card_T hPrimLit.kohl hS hNA; have hcard_m : Nat.card T ^ (k - 1) = cand.m := by rw [← card_diagSpace T k (by omega), Nat.card_congr ι₀.symm, Nat.card_eq_fintype_card, Fintype.card_fin]
  obtain ⟨recList, hrecS⟩ := mapM_opt_complete (l := cand.l) (fun c => sdRelRecoverP cand.m (orbList[c.1]'(by have := c.2; omega))) fun c => by
    have hc := horb_get c; rw [Prog.run_bind] at hc; cases hd : (paIntraBlockOrbP f a cand c ⟨0, hdeg⟩).run O with
    | none => rw [hd, Prog.run_pure'] at hc; cases hc | some d => rw [hd, Prog.run_pure', Option.some.injEq] at hc; exact sdRelRecoverP_complete O hS hNA h60 (by omega) h2tk hcard_m (hcomp_eq c ▸ hcore_all c) (hcomp_eq c ▸ prodCompGroup_le_of_le_productGroup hG_top c) (hc ▸ sdGraphSpec_of_intraBlockOrbSpec (paIntraBlockOrbP_sound hO hg hle hd))
  obtain ⟨hlenR, hrec_get⟩ := mapM_opt_sound _ hrecS; let recs : Fin cand.l → SDRecovery cand.m := fun c => recList[c.1]'(by have := c.2; omega)
  have htk_c : ∀ c : Fin cand.l, (recs c).t = Nat.card T ∧ (recs c).k = k := fun c => by
    obtain ⟨htabc, hbijc, hSc, hNAc, hcardc, htopc'⟩ := cdSliceTop_of_orb hO hg hle hdeg (horb_get c) (hrec_get c); let _instc : Group (SDCarrier (recs c).t) := sdGroupOfTable (recs c).t (by have := (recs c).ht; omega) (recs c).mulT (recs c).invT htabc
    have hHc_card : cand.m ^ 4 < Nat.card (coordCompGroup cand (GalLab f ℓ) c) := by have := hconj_c c; rwa [← this, Subgroup.card_map_of_injective (permCongrHom (π_c c).symm).injective] at hord
    obtain ⟨-, hpow_eq⟩ := sd_socle_conj_match hPrimLit hS hNA (by omega) ((isPrimitiveGal_iff ℓ).1 hprim) hle (hcomp_eq c ▸ prodCompGroup_le_of_le_productGroup hG_top c) (hcomp_eq c ▸ hcore_all c) hHc_card hSc hNAc (recs c).hk (by rw [hcardc]; exact (recs c).h2tk) ((recs c).diagEquiv htabc hbijc) htopc'
    have htc_val : (recs c).t * cand.m = Nat.card T * cand.m :=
      (by congr 1; exact (recs c).hm.symm : (recs c).t * cand.m = (recs c).t * (recs c).t ^ ((recs c).k - 1)).trans <|
        (by rw [← pow_succ', show (recs c).k - 1 + 1 = (recs c).k by have := (recs c).hk; omega, ← hcardc, hpow_eq, show k = k - 1 + 1 by omega, pow_succ', hcard_m])
    have htc := Nat.eq_of_mul_eq_mul_right (by have := cand.hm; omega) htc_val; have hsub := Nat.pow_right_injective (by have := (recs c).ht; omega) (by rw [(recs c).hm, htc, hcard_m] : (recs c).t ^ ((recs c).k - 1) = (recs c).t ^ (k - 1))
    exact ⟨htc, by have := (recs c).hk; omega⟩
  have htk : ¬(((List.finRange cand.l).all fun c => (recs c).t == (recs c₀).t && (recs c).k == (recs c₀).k) = false) := by
    simp only [Bool.eq_false_iff, ne_eq, not_not, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true, beq_iff_eq]; exact fun c => ⟨(htk_c c).1.trans (htk_c c₀).1.symm, (htk_c c).2.trans (htk_c c₀).2.symm⟩
  obtain ⟨autList, hautS⟩ := mapM_opt_complete (l := cand.l) (fun c => sdAutCast (recs c) (recs c₀).t) fun c => by
    obtain ⟨htab, -, hSc, -, -⟩ := sdRelRecoverP_sound O cand.m _ (hrec_get c); let _inst : Group (SDCarrier (recs c).t) := sdGroupOfTable (recs c).t (by have := (recs c).ht; omega) (recs c).mulT (recs c).invT htab
    obtain ⟨ac, hac⟩ := (sdAutP_spec O (recs c) htab).2 hSc hPrimLit; have htc : (recs c).t = (recs c₀).t := (htk_c c).1.trans (htk_c c₀).1.symm
    exact ⟨cast (congrArg SDAutData htc) ac, by rw [sdAutCast, Prog.run_bind, hac]; dsimp only; rw [dite_eq_left htc]; rfl⟩
  obtain ⟨hlenA, -⟩ := mapM_opt_sound _ hautS
  exact ⟨_, by unfold cdRecoverSlicesP; rw [dite_eq_right (not_not.2 hdeg), Prog.run_bind, hst_r]; dsimp only; rw [Prog.run_bind, hcut]; dsimp only; rw [Prog.run_bind, horbS]; dsimp only; rw [dite_eq_right (not_not.2 hlenO), Prog.run_bind, hrecS]; dsimp only; rw [dite_eq_right (not_not.2 hlenR), dite_eq_right htk, Prog.run_bind, hautS]; dsimp only; rw [dite_eq_right (not_not.2 hlenA), Prog.run_bind, Prog.run_pure']⟩

/-- Uniform `PolyB` cost bound for `cdRecoverSlicesP`. -/
theorem cdRecoverSlicesP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) : ∃ K : ℕ, ∀ f a (cand : CartProdCand f.natDegree), (cdRecoverSlicesP f a cand).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kst, hKst⟩ := buildSliceTowerP_cost hO hA; obtain ⟨Kcut, hKcut⟩ := sliceLandauCompP_cost hO hA (polyB_cbd polyB_id Kst) (polyB_pow polyB_id 4)
  obtain ⟨Korb, hKorb⟩ := paIntraBlockOrbP_cost hO hA; obtain ⟨Kpair, hKpair⟩ := paIntraBlockOrbP_graphs_len_le hO hA
  obtain ⟨Krec, hKrec⟩ := sdRelRecoverP_cost hO; obtain ⟨Kaut, hKaut⟩ := sdAutP_cost hO; obtain ⟨K₀, hK₀⟩ := hO.cost
  let G : ℕ → ℕ := fun X => cbd Kst X + (cbd Kcut X + (X * cbd Korb X + (X * (Krec * (X + cbd Kpair X + 2) ^ Krec) + (X * (Kaut * (X + 2) ^ Kaut) + (X + 1) * (K₀ * 3 ^ K₀)))))
  obtain ⟨K, hK⟩ : PolyB G := by dsimp only [G]; polyB_auto
  refine ⟨K, fun f a cand => ?_⟩; set X := inSize f a; have hdeg : f.natDegree ≤ X := (natDegree_le_polySize f).trans (by simp [X, inSize])
  have hl : cand.l ≤ X := (cartProdCand_mul_le cand).2.1.trans hdeg; have hm : cand.m ≤ X := (cartProdCand_mul_le cand).2.2.trans hdeg
  unfold cdRecoverSlicesP; by_cases hdeg_pos : 0 < f.natDegree; swap; · rw [dite_eq_left hdeg_pos, Prog.cost_pure']; exact Nat.zero_le _
  rw [dite_eq_right (not_not.2 hdeg_pos), Prog.cost_bind]; have hc_st := (hKst f a cand).1
  cases hst_r : (buildSliceTowerP f a cand).run O with
  | none => simp only [Prog.cost_pure', add_zero]; exact hc_st.trans ((Nat.le_add_right _ _).trans (hK X)) | some st =>
    have hst_sz := (hKst f a cand).2 st hst_r; set c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
    have hc_cut := hKcut f a cand st c₀ (cand.m ^ 4) (hst_sz.2.2.2.1 c₀) (Nat.pow_le_pow_left hm 4); rw [Prog.cost_bind]
    cases hcut : (sliceLandauCompP f a cand st c₀ (cand.m ^ 4)).run O with
    | some _ => simp only [Prog.cost_pure', add_zero]; exact (Nat.add_le_add hc_st (hc_cut.trans (Nat.le_add_right _ _))).trans (hK X) | none =>
      rw [Prog.cost_bind]
      have hc_orb : (Prog.cost O ((List.finRange cand.l).mapM fun c => do match ← paIntraBlockOrbP f a cand c ⟨0, hdeg_pos⟩ with | none => pure none | some d => pure (some d.orbitalGraphs))) ≤ X * cbd Korb X :=
        (Prog.cost_mapM_le O _ _ (c := cbd Korb X) fun c _ => by rw [Prog.cost_bind, show Prog.cost O (match (paIntraBlockOrbP f a cand c ⟨0, hdeg_pos⟩).run O with | none => pure none | some d => pure (some d.orbitalGraphs)) = 0 from by cases (paIntraBlockOrbP f a cand c ⟨0, hdeg_pos⟩).run O <;> simp [Prog.cost_pure'], add_zero]; exact hKorb f a cand c ⟨0, hdeg_pos⟩).trans (by rw [List.length_finRange]; exact Nat.mul_le_mul_right _ hl)
      cases horbS : seqOptList (((List.finRange cand.l).mapM fun c => do match ← paIntraBlockOrbP f a cand c ⟨0, hdeg_pos⟩ with | none => pure none | some d => pure (some d.orbitalGraphs)).run O) with
      | none => simp only [Prog.cost_pure', add_zero]; exact (Nat.add_le_add hc_st (Nat.add_le_add hc_cut (hc_orb.trans (Nat.le_add_right _ _)))).trans (hK X) | some orbList =>
        dsimp only; split_ifs with hlenO; · simp only [Prog.cost_pure', add_zero]; exact (Nat.add_le_add hc_st (Nat.add_le_add hc_cut (hc_orb.trans (Nat.le_add_right _ _)))).trans (hK X)
        obtain ⟨_, horb_get⟩ := mapM_opt_sound _ horbS
        have horb_len : ∀ c : Fin cand.l, (orbList[c.1]'(by have := c.2; omega)).length ≤ cbd Kpair X := fun c => by have hc := horb_get c; rw [Prog.run_bind] at hc; cases ho : (paIntraBlockOrbP f a cand c ⟨0, hdeg_pos⟩).run O with | none => rw [ho, Prog.run_pure'] at hc; cases hc | some d => rw [ho, Prog.run_pure', Option.some.injEq] at hc; exact hc ▸ hKpair f a cand c ⟨0, hdeg_pos⟩ d ho
        rw [Prog.cost_bind]
        have hc_rec : (Prog.cost O ((List.finRange cand.l).mapM fun c => sdRelRecoverP cand.m (orbList[c.1]'(by have := c.2; omega)))) ≤ X * (Krec * (X + cbd Kpair X + 2) ^ Krec) :=
          (Prog.cost_mapM_le O _ _ (c := Krec * (X + cbd Kpair X + 2) ^ Krec) fun c _ => (hKrec cand.m _).trans (Nat.mul_le_mul_left Krec (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add hm (horb_len c)) 2) Krec))).trans (by rw [List.length_finRange]; exact Nat.mul_le_mul_right _ hl)
        cases hrecS : seqOptList (((List.finRange cand.l).mapM fun c => sdRelRecoverP cand.m (orbList[c.1]'(by have := c.2; omega))).run O) with | none => simp only [Prog.cost_pure', add_zero]; exact (Nat.add_le_add hc_st (Nat.add_le_add hc_cut (Nat.add_le_add hc_orb (hc_rec.trans (Nat.le_add_right _ _))))).trans (hK X) | some recList =>
          dsimp only; split_ifs with hlenR htk
          · simp only [Prog.cost_pure', add_zero]; exact (Nat.add_le_add hc_st (Nat.add_le_add hc_cut (Nat.add_le_add hc_orb (hc_rec.trans (Nat.le_add_right _ _))))).trans (hK X)
          · simp only [Prog.cost_pure', add_zero]; exact (Nat.add_le_add hc_st (Nat.add_le_add hc_cut (Nat.add_le_add hc_orb (hc_rec.trans (Nat.le_add_right _ _))))).trans (hK X)
          · rw [Prog.cost_bind]; have hrec_t : ∀ c : Fin cand.l, (recList[c.1]'(by have := c.2; omega)).t ≤ X := fun c => Nat.le_trans (Nat.le_self_pow (by have := (recList[c.1]'(by have := c.2; omega)).hk; omega : (recList[c.1]'(by have := c.2; omega)).k - 1 ≠ 0) (recList[c.1]'(by have := c.2; omega)).t) (by rw [(recList[c.1]'(by have := c.2; omega)).hm]; exact hm)
            have hc_aut : Prog.cost O ((List.finRange cand.l).mapM fun (c : Fin cand.l) => sdAutCast (recList[c.1]'(by have := c.2; omega)) (recList[0]'(by have := cand.hl; omega)).t) ≤ X * (Kaut * (X + 2) ^ Kaut) :=
              (Prog.cost_mapM_le O _ _ (c := Kaut * (X + 2) ^ Kaut) fun c _ => by rw [sdAutCast, Prog.cost_bind]; have hc := (hKaut (recList[c.1]'(by have := c.2; omega))).trans (Nat.mul_le_mul_left Kaut (Nat.pow_le_pow_left (Nat.add_le_add_right (hrec_t c) 2) Kaut)); cases hsd : (sdAutP (recList[c.1]'(by have := c.2; omega))).run O with | none => simp only [Prog.cost_pure', add_zero]; exact hc | some ac => split_ifs <;> simp only [Prog.cost_pure', add_zero] <;> exact hc).trans (by rw [List.length_finRange]; exact Nat.mul_le_mul_right _ hl)
            cases hautS : seqOptList (Prog.run O ((List.finRange cand.l).mapM fun (c : Fin cand.l) => sdAutCast (recList[c.1]'(by have := c.2; omega)) (recList[0]'(by have := cand.hl; omega)).t)) with | none => simp only [Prog.cost_pure', add_zero]; exact (Nat.add_le_add hc_st (Nat.add_le_add hc_cut (Nat.add_le_add hc_orb (Nat.add_le_add hc_rec (hc_aut.trans (Nat.le_add_right _ _)))))).trans (hK X) | some _ =>
              dsimp only; split_ifs with hlenA; · simp only [Prog.cost_pure', add_zero]; exact (Nat.add_le_add hc_st (Nat.add_le_add hc_cut (Nat.add_le_add hc_orb (Nat.add_le_add hc_rec (hc_aut.trans (Nat.le_add_right _ _)))))).trans (hK X)
              · rw [Prog.cost_bind, Prog.cost_pure', add_zero]; exact (Nat.add_le_add hc_st (Nat.add_le_add hc_cut (Nat.add_le_add hc_orb (Nat.add_le_add hc_rec (Nat.add_le_add hc_aut ((cost_stepsLinP hK₀ (cand.l + 1)).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hl 1)))))))).trans (hK X)
end MainTheorems
end Proofs
end GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD