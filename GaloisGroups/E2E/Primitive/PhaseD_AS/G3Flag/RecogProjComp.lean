import Mathlib
import GaloisGroups.E2E.Geometry.CompFrame
import GaloisGroups.E2E.Geometry.CompP2
import GaloisGroups.E2E.OuterSubs.PDataLine
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.Geom
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.GeomCount
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogDefs
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogCompAux

/-!
# Family `G3` Projective Frame & Dual Coordinate Completeness (`PhaseD_AS.G3Flag.RecogProjComp`)

Proves completeness of the projective coordinate & duality verifier inside `tryG3GraphP`:
1. `findProjParams_complete`: recovers `(p, e, p ^ e, d - 3)` directly from line size `q + 1`.
2. `exists_pdata_with_gammaL`: wraps `Geometry.exists_tableIso` + `Geometry.coordMap_data` to yield
   `PData Lb F σ ι` together with an explicit `h_base ∈ GammaL` satisfying `ePG = projHom h_base ∘ ι`.
3. `findDualCoords_spec`, `findDualBij_spec`, `findPrimBase_spec`, `verifyProjDualB_complete`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Geometry (LR IsLineIso FrameC gFrame baseList addP mulP zeroP oneP
  cvec projEqV sv PData OnBase labelOf mem_baseList projEqV_iff labelOf_spec sv_ne_zero_iff_mk
  exists_tableIso coordMap_data pdata_of_table isFrame_greedy thirdPts_yfC pmap projPerm pmap_mk
  vmap vmap_ne_zero)
open scoped LinearAlgebra.Projectivization Matrix

noncomputable section RecogProjComp

private theorem onLine_mk_iff_g3 {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {u v w : V} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    OnLine (Projectivization.mk K u hu) (Projectivization.mk K v hv) (Projectivization.mk K w hw) ↔
      ∃ s t : K, s • u + t • v = w := by
  simp only [OnLine, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem,
    Submodule.mem_sup, Submodule.mem_span_singleton]
  exact ⟨fun ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, h⟩ => ⟨s, t, h⟩, fun ⟨s, t, h⟩ => ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, h⟩⟩

/-- `findProjParams` recovers `(p, e, p ^ e, d - 3)` uniquely from `linePG` on `PG(d - 1, q)` (`d ≥ 9`). -/
theorem findProjParams_complete (p : ℕ) [Fact p.Prime] {e d M : ℕ}
    (he : 1 ≤ e) (hd9 : 9 ≤ d)
    (ePG : Fin M ≃ ℙ (GaloisField p e) (Fin d → GaloisField p e))
    (linePG : Fin M → Fin M → Fin M → Bool)
    (hline : ∀ x y z : Fin M, linePG x y z = true ↔ x ≠ y ∧ OnLine (ePG x) (ePG y) (ePG z)) :
    findProjParams M linePG = some (p, e, p ^ e, d - 3) := by
  classical
  let K := GaloisField p e
  let _ : Fintype K := Fintype.ofFinite K
  have hp : p.Prime := Fact.out
  have hq_eq : Fintype.card K = p ^ e := by
    rw [Fintype.card_eq_nat_card]; exact GaloisField.card p e (by omega)
  have hq2 : 2 ≤ p ^ e := hq_eq ▸ Fintype.one_lt_card
  have hM_eq : M = qBinom (p ^ e) d 1 := by
    have h := Nat.card_congr ePG
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, card_PG_eq_qBinom, hq_eq] at h; exact h
  have hM2 : 2 ≤ M := by
    rw [hM_eq]
    exact le_of_lt (calc 2 ≤ p ^ e := hq2
      _ < p ^ e + 1 := by omega
      _ = qBinom (p ^ e) 2 1 := by rw [qBinom_one_eq_sum]; simp [Finset.sum_range_succ]; omega
      _ < qBinom (p ^ e) d 1 := qBinom_one_strictMono hq2 (by omega))
  have h01 : (⟨0, by omega⟩ : Fin M) ≠ ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  have hlineLen : ((List.finRange M).filter fun z => linePG ⟨0, by omega⟩ ⟨1, by omega⟩ z).length = p ^ e + 1 := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
    set W : Submodule K (Fin d → K) := (ePG ⟨0, by omega⟩).submodule ⊔ (ePG ⟨1, by omega⟩).submodule
    have hinf : (ePG ⟨0, by omega⟩).submodule ⊓ (ePG ⟨1, by omega⟩).submodule = ⊥ := by
      rw [Submodule.eq_bot_iff]; rintro v ⟨h1, h2⟩; by_contra hv; apply h01; apply ePG.injective
      change v ∈ (ePG ⟨0, by omega⟩).submodule at h1
      change v ∈ (ePG ⟨1, by omega⟩).submodule at h2
      rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at h1 h2
      obtain ⟨c1, hc1⟩ := h1; obtain ⟨c2, hc2⟩ := h2
      have hc10 : c1 ≠ 0 := fun h => hv (by rw [← hc1, h, zero_smul])
      have hc20 : c2 ≠ 0 := fun h => hv (by rw [← hc2, h, zero_smul])
      rw [← Projectivization.mk_rep (ePG ⟨0, by omega⟩), ← Projectivization.mk_rep (ePG ⟨1, by omega⟩),
        Projectivization.mk_eq_mk_iff]
      exact ⟨Units.mk0 (c1⁻¹ * c2) (mul_ne_zero (inv_ne_zero hc10) hc20), by
        change (c1⁻¹ * c2) • (ePG ⟨1, by omega⟩).rep = (ePG ⟨0, by omega⟩).rep
        rw [mul_smul, hc2, ← hc1, inv_smul_smul₀ hc10]⟩
    have hWdim : Module.finrank K W = 2 := by
      have h0 : Module.finrank K (ePG ⟨0, by omega⟩).submodule = 1 := by
        rw [Projectivization.submodule_eq]; exact finrank_span_singleton (ePG ⟨0, by omega⟩).rep_ne_zero
      have h1 : Module.finrank K (ePG ⟨1, by omega⟩).submodule = 1 := by
        rw [Projectivization.submodule_eq]; exact finrank_span_singleton (ePG ⟨1, by omega⟩).rep_ne_zero
      have h := Submodule.finrank_sup_add_finrank_inf_eq (ePG ⟨0, by omega⟩).submodule (ePG ⟨1, by omega⟩).submodule
      rw [hinf, finrank_bot, add_zero, h0, h1] at h; exact h
    let eW : (Fin 2 → K) ≃ₗ[K] W := LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hWdim])
    have hcard : ((List.finRange M).filter fun z => linePG ⟨0, by omega⟩ ⟨1, by omega⟩ z).toFinset.card =
        Fintype.card { z : Fin M // (ePG z).submodule ≤ W } := by
      rw [Fintype.card_subtype]; congr 1; ext z
      simp [hline, h01, OnLine, W]
    rw [hcard]
    let _ : Fintype (ℙ K (Fin 2 → K)) := Fintype.ofFinite _
    have hPG2 : Fintype.card (ℙ K (Fin 2 → K)) = p ^ e + 1 := by
      rw [← Nat.card_eq_fintype_card, card_PG_eq_qBinom, hq_eq, qBinom_one_eq_sum]
      simp [Finset.sum_range_succ]; omega
    rw [← hPG2]
    exact Fintype.card_congr
      { toFun := fun ⟨z, hz⟩ =>
          Projectivization.mk K (eW.symm ⟨(ePG z).rep, hz (by rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _)⟩)
            (fun h => (ePG z).rep_ne_zero (congrArg Subtype.val (eW.symm.injective (h.trans (map_zero eW.symm).symm))))
        invFun := fun R =>
          ⟨ePG.symm (Projectivization.mk K (eW R.rep).1 (fun h => R.rep_ne_zero (eW.injective (Subtype.ext (h.trans (congrArg Subtype.val (map_zero eW)).symm))))), by
            rw [Equiv.apply_symm_apply, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]; exact (eW R.rep).2⟩
        left_inv := fun ⟨z, hz⟩ => Subtype.ext (ePG.injective (by
          dsimp only; rw [Equiv.apply_symm_apply]
          refine Eq.trans ?_ (Projectivization.mk_rep (ePG z))
          rw [Projectivization.mk_eq_mk_iff]
          have hne : eW.symm ⟨(ePG z).rep, hz (by rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _)⟩ ≠ 0 :=
            fun h => (ePG z).rep_ne_zero (congrArg Subtype.val (eW.symm.injective (h.trans (map_zero eW.symm).symm)))
          have hrep := Projectivization.mk_rep (Projectivization.mk K _ hne)
          rw [Projectivization.mk_eq_mk_iff] at hrep
          obtain ⟨c, hc⟩ := hrep
          exact ⟨c, by simpa [Units.smul_def, SetLike.val_smul] using congrArg (fun v => (eW v).1) hc⟩))
        right_inv := fun R => by
          dsimp only
          refine Eq.trans ?_ (Projectivization.mk_rep R)
          rw [Projectivization.mk_eq_mk_iff]
          have hne : (eW R.rep).1 ≠ 0 := fun h => R.rep_ne_zero (eW.injective (Subtype.ext (h.trans (congrArg Subtype.val (map_zero eW)).symm)))
          have hrep := Projectivization.mk_rep (Projectivization.mk K (eW R.rep).1 hne)
          rw [Projectivization.mk_eq_mk_iff] at hrep
          obtain ⟨c, hc⟩ := hrep
          have hsub : (c : K) • eW R.rep =
              ⟨(Projectivization.mk K (eW R.rep).1 hne).rep, by
                have hmem : (Projectivization.mk K (eW R.rep).1 hne).rep ∈ (Projectivization.mk K (eW R.rep).1 hne).submodule := by
                  rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _
                rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hmem
                obtain ⟨a, ha⟩ := hmem; rw [← ha]; exact W.smul_mem a (eW R.rep).2⟩ :=
            Subtype.ext (by simpa [Units.smul_def, SetLike.val_smul] using hc)
          exact ⟨c, by simpa [Units.smul_def, Equiv.apply_symm_apply] using congrArg eW.symm hsub⟩ }
  unfold findProjParams
  rw [dite_eq_left hM2]
  dsimp only
  rw [hlineLen, show p ^ e + 1 - 1 = p ^ e by omega, ite_eq_left (decide_eq_true hq2)]
  have hminFac : (p ^ e).minFac = p := by
    have h1 : (p ^ e).minFac.Prime := Nat.minFac_prime (by omega)
    have h2 : (p ^ e).minFac ∣ p ^ e := Nat.minFac_dvd (p ^ e)
    exact (Nat.prime_dvd_prime_iff_eq h1 hp).1 (h1.dvd_of_dvd_pow h2)
  rw [hminFac, isPrimeB_iff.2 hp]; simp only [↓reduceIte]
  have hkd_search : ((List.range (M + 1)).findSome? fun kd =>
      if decide (6 ≤ kd ∧ qBinom (p ^ e) (kd + 3) 1 == M) then some (p, e, p ^ e, kd) else none) =
      some (p, e, p ^ e, d - 3) := by
    have hd_le_M : d ≤ M := by
      rw [hM_eq, qBinom_one_eq_sum]
      calc d = ∑ _j ∈ Finset.range d, 1 := by simp
        _ ≤ ∑ j ∈ Finset.range d, (p ^ e) ^ j := Finset.sum_le_sum fun j _ => Nat.one_le_pow j _ (by omega)
    rcases hf : (List.range (M + 1)).findSome?
        (fun kd => if decide (6 ≤ kd ∧ qBinom (p ^ e) (kd + 3) 1 == M) then some (p, e, p ^ e, kd) else none) with
      _ | res
    · exfalso
      have hn := List.findSome?_eq_none_iff.1 hf (d - 3) (List.mem_range.2 (by omega))
      simp [show 6 ≤ d - 3 by omega, show d - 3 + 3 = d by omega, hM_eq] at hn
    · obtain ⟨kd, -, hkd⟩ := List.exists_of_findSome?_eq_some hf
      split_ifs at hkd with hc
      have hkd_eq : kd + 3 = d := (qBinom_one_strictMono hq2).injective (beq_iff_eq.1 (of_decide_eq_true hc).2 |>.trans hM_eq)
      have hkd' : kd = d - 3 := by omega
      rw [← hkd, hkd']
  have he_lt : e < p ^ e + 1 := lt_of_lt_of_le (Nat.lt_pow_self hp.one_lt) (Nat.le_succ _)
  rcases hf : (List.range (p ^ e + 1)).findSome? (fun e' =>
      if decide (1 ≤ e' ∧ p ^ e' == p ^ e) then
        (List.range (M + 1)).findSome? fun kd =>
          if decide (6 ≤ kd ∧ qBinom (p ^ e) (kd + 3) 1 == M) then some (p, e', p ^ e, kd) else none
      else none) with _ | res
  · exfalso
    have hn := List.findSome?_eq_none_iff.1 hf e (List.mem_range.2 he_lt)
    have hd_le_M : d ≤ M := by
      rw [hM_eq, qBinom_one_eq_sum]
      calc d = ∑ _j ∈ Finset.range d, 1 := by simp
        _ ≤ ∑ j ∈ Finset.range d, (p ^ e) ^ j := Finset.sum_le_sum fun j _ => Nat.one_le_pow j _ (by omega)
    simp [he] at hn
    exact hn (d - 3) (by omega) (by omega) (by rw [show d - 3 + 3 = d by omega]; exact hM_eq.symm)
  · obtain ⟨e', -, he'⟩ := List.exists_of_findSome?_eq_some hf
    split_ifs at he' with hc
    have he'_eq : e' = e := Nat.pow_right_injective hp.two_le (beq_iff_eq.1 (of_decide_eq_true hc).2)
    subst he'_eq; rw [hkd_search] at he'; exact he'.symm

/-- From a line isomorphism `ePG : Fin M ≃ ℙ K (Fin (kd + 3) → K)` to `LR Lb`, construct `PData Lb F σ ι`
for `F = gFrame Lb kd` together with an explicit `h_base : GammaL K (Fin (kd + 3) → K)` such that
`∀ P, ePG P = projHom K _ h_base (ι P)`. -/
theorem exists_pdata_with_gammaL {K : Type} [Field K] [Finite K] [Fintype K] {M kd : ℕ} [NeZero M]
    (Lb : Fin M → Fin M → Fin M → Bool)
    (ePG : Fin M ≃ ℙ K (Fin (kd + 3) → K))
    (hLine : IsLineIso (LR Lb) OnLine ePG) :
    let F := gFrame Lb kd
    ∃ (σ : Fin M → K) (ι : Fin M ≃ ℙ K (Fin (kd + 3) → K))
      (h_base : GammaL K (Fin (kd + 3) → K)),
      PData Lb F σ ι ∧
      IsLineIso (LR Lb) OnLine ι ∧
      ∀ P : Fin M, ePG P = projHom K (Fin (kd + 3) → K) h_base (ι P) := by
  classical
  let F := gFrame Lb kd
  have hfr : Geometry.IsFrame (LR Lb) F.e F.u := isFrame_greedy Lb hLine
  have hyf : Geometry.ThirdPts (LR Lb) F.e F.yf := thirdPts_yfC Lb hLine
  obtain ⟨σ, hσ⟩ := exists_tableIso ePG hLine hfr (RingEquiv.refl K)
  obtain ⟨ρ, g, hvec, hbase, hzero, hone, hinj, hclosed⟩ := coordMap_data ePG hLine hfr hyf hσ
  let ι : Fin M ≃ ℙ K (Fin (kd + 3) → K) := (ePG.trans (Geometry.projPerm g).symm).trans (pmap ρ (kd + 3))
  have hD : PData Lb F σ ι := by
    refine ⟨?_, ?_, ?_, ?_, hzero, ?_, hone, ?_, hinj, ?_, ?_⟩
    · intro x i; have := hbase x i; rwa [← Geometry.coordWithC_eq Lb] at this
    · intro a b ha hb; have := hclosed a b ha hb; rwa [← Geometry.vsAddC_eq, ← Geometry.vsMulC_eq] at this
    · intro a b ha hb; have := hσ.add a b ha hb; rwa [← Geometry.vsAddC_eq] at this
    · intro a b ha hb; have := hσ.mul a b ha hb; rwa [← Geometry.vsMulC_eq] at this
    · exact ⟨Geometry.onJ_left _ _, fun h => by
        change F.e (Geometry.i0 kd) = F.e (Geometry.i1 kd) at h
        exact hfr.indep (Geometry.i0 kd)
          (h ▸ Geometry.subset_spanL _ ⟨Geometry.i1 kd, (Geometry.i01 kd).symm, rfl⟩)⟩
    · have h := hfr.unit (Geometry.i1 kd) (Geometry.i01 kd).symm; exact ⟨h.1, h.2.2⟩
    · intro c; obtain ⟨z, hz, hzc⟩ := hσ.bij.surjOn (Set.mem_univ c); exact ⟨z, hz, hzc⟩
    · intro x
      obtain ⟨c, hc, hv, hmk⟩ := hvec x
      have hv' : sv σ (cvec Lb F x) = vmap ρ (kd + 3) c := by
        funext i; have := congrFun hv i; simpa [sv, cvec, Geometry.coordWithC_eq] using this
      have hne : sv σ (cvec Lb F x) ≠ 0 := by rw [hv']; exact vmap_ne_zero ρ _ hc
      refine ⟨hne, ?_⟩
      show pmap ρ (kd + 3) ((ePG.trans (Geometry.projPerm g).symm) x) = _
      rw [← hmk, pmap_mk]
      exact mk_congr _ _ hv'.symm
  have hιLine : IsLineIso (LR Lb) OnLine ι := OuterSubs.pdata_isLineIso hLine hD hfr hyf
  let h_base : GammaL K (Fin (kd + 3) → K) :=
    ⟨linearToPerm K _ g * coordAut (kd + 3) ρ.symm,
      (GammaL K _).mul_mem (GLV_le_GammaL K _ ⟨g, rfl⟩) (coordAut_mem (kd + 3) ρ.symm)⟩
  refine ⟨σ, ι, h_base, hD, hιLine, fun P => ?_⟩
  have h1 : ePG P = Geometry.projPerm g ((pmap ρ (kd + 3)).symm (ι P)) := by simp [ι]
  rw [h1]
  set q := ι P
  rw [← Projectivization.mk_rep q]
  change Geometry.projPerm g ((pmap ρ (kd + 3)).symm (Projectivization.mk K q.rep q.rep_ne_zero)) =
    Projectivization.mk K (h_base.1 q.rep) (GammaL_apply_ne_zero h_base q.rep_ne_zero)
  have hpm : (pmap ρ (kd + 3)).symm (Projectivization.mk K q.rep q.rep_ne_zero) =
      Projectivization.mk K (vmap ρ.symm (kd + 3) q.rep) (vmap_ne_zero ρ.symm _ q.rep_ne_zero) := by
    apply (pmap ρ (kd + 3)).injective
    rw [Equiv.apply_symm_apply, pmap_mk]
    exact mk_congr _ _ (by funext i; simp [vmap])
  rw [hpm, Geometry.projPerm_mk]
  exact mk_congr _ _ (by funext i; rfl)

/-- Completeness of `dotBaseB` under `PData Lb F σ ι`. -/
theorem dotBaseB_spec {K : Type} [Field K] {M kd : ℕ} [NeZero M]
    {Lb : Fin M → Fin M → Fin M → Bool} {F : FrameC M kd} {σ : Fin M → K}
    {ι : Fin M ≃ ℙ K (Fin (kd + 3) → K)} (hD : PData Lb F σ ι)
    {u v : Fin (kd + 3) → Fin M}
    (hu : ∀ i, OnBase (LR Lb) F.e (u i)) (hv : ∀ i, OnBase (LR Lb) F.e (v i)) :
    OnBase (LR Lb) F.e (dotBaseB Lb F u v) ∧
      σ (dotBaseB Lb F u v) = dotBilin K (kd + 3) (sv σ u) (sv σ v) := by
  unfold dotBaseB
  have hfold : ∀ (l : List (Fin (kd + 3))) (acc : Fin M),
      OnBase (LR Lb) F.e acc →
      OnBase (LR Lb) F.e (l.foldl (fun a i => addP Lb F a (mulP Lb F (u i) (v i))) acc) ∧
      σ (l.foldl (fun a i => addP Lb F a (mulP Lb F (u i) (v i))) acc) =
        σ acc + (l.map fun i => σ (u i) * σ (v i)).sum := by
    intro l; induction l with
    | nil => intro acc hacc; simp [hacc]
    | cons i rest ih =>
      intro acc hacc
      have hmulB : OnBase (LR Lb) F.e (mulP Lb F (u i) (v i)) := (hD.closed _ _ (hu i) (hv i)).2
      have haddB : OnBase (LR Lb) F.e (addP Lb F acc (mulP Lb F (u i) (v i))) := (hD.closed _ _ hacc hmulB).1
      obtain ⟨hB, hval⟩ := ih _ haddB
      refine ⟨hB, ?_⟩
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, hval, hD.add _ _ hacc hmulB, hD.mul _ _ (hu i) (hv i)]
      ring
  obtain ⟨hB, hval⟩ := hfold (List.finRange (kd + 3)) (zeroP F) hD.zeroB
  refine ⟨hB, ?_⟩
  rw [hval, hD.zero, zero_add, dotBilin_apply]
  rw [← List.sum_toFinset _ (List.nodup_finRange (kd + 3)), List.toFinset_finRange]; rfl

/-- Completeness of `findDualCoords`, `findDualBij`, `findPrimBase`, and `verifyProjDualB`. -/
theorem verifyProjDualB_complete (p : ℕ) [Fact p.Prime] {e kd M : ℕ} [NeZero M]
    (he : 1 ≤ e) (hkd6 : 6 ≤ kd)
    (Lb : Fin M → Fin M → Fin M → Bool) (incPG : Fin M → Fin M → Bool)
    {σ : Fin M → GaloisField p e}
    {ι ιStar : Fin M ≃ ℙ (GaloisField p e) (Fin (kd + 3) → GaloisField p e)}
    (hD : PData Lb (gFrame Lb kd) σ ι)
    (hLb : ∀ x y z : Fin M, Lb x y z = true ↔ x ≠ y ∧ OnLine (ι x) (ι y) (ι z))
    (hinc : ∀ P Q : Fin M, incPG P Q = true ↔ dotInc (ι P) (ιStar Q)) :
    let K := GaloisField p e
    let F := gFrame Lb kd
    let cvecStar := findDualCoords Lb incPG F
    let dualBij := findDualBij Lb F cvecStar
    let gPrim := findPrimBase Lb F
    (∀ Q, (∀ i, OnBase (LR Lb) F.e (cvecStar Q i)) ∧
      ∃ hc : sv σ (cvecStar Q) ≠ 0, ιStar Q = Projectivization.mk K (sv σ (cvecStar Q)) hc) ∧
    (∀ P, ιStar (dualBij P) = ι P) ∧
    Function.Bijective dualBij ∧
    verifyProjDualB M kd p e (p ^ e) Lb incPG F cvecStar dualBij gPrim = true := by
  classical
  let K := GaloisField p e
  let _ : Fintype K := Fintype.ofFinite K
  let F := gFrame Lb kd
  have hp : p.Prime := Fact.out
  have hq_eq : Fintype.card K = p ^ e := by
    rw [Fintype.card_eq_nat_card]; exact GaloisField.card p e (by omega)
  have hM_eq : M = qBinom (p ^ e) (kd + 3) 1 := by
    have h := Nat.card_congr ι
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, card_PG_eq_qBinom, hq_eq] at h; exact h
  have hstd : ∀ j : Fin (kd + 3),
      ι (stdBasisPt Lb F j) = Projectivization.mk K (Pi.single j (1 : K)) (fun h =>
        one_ne_zero (α := K) (by simpa using congrFun h j)) := fun j => by
    have hwB : ∀ i, OnBase (LR Lb) F.e (if i = j then oneP F else zeroP F) := fun i => by
      split_ifs <;> [exact hD.oneB; exact hD.zeroB]
    have hsv : sv σ (fun i => if i = j then oneP F else zeroP F) = Pi.single j (1 : K) := by
      funext i; dsimp only [sv, F]
      by_cases hij : i = j
      · subst hij; simp [hD.one]
      · simp [hij, hD.zero]
    have hne : sv σ (fun i => if i = j then oneP F else zeroP F) ≠ 0 := by
      rw [hsv]; intro h; exact one_ne_zero (α := K) (by simpa using congrFun h j)
    have hs := labelOf_spec hD hwB hne
    change ι (labelOf Lb F _) = _; rw [hs]; exact mk_congr _ _ hsv
  have hneg : ∀ a : Fin M, OnBase (LR Lb) F.e a →
      OnBase (LR Lb) F.e (negBase Lb F a) ∧ σ (negBase Lb F a) = -σ a := fun a ha => by
    unfold negBase
    rcases hf : (baseList Lb F).find? (fun b => addP Lb F a b == zeroP F) with _ | b
    · exfalso; obtain ⟨b, hbB, hsb⟩ := hD.surj (-σ a)
      have hn := List.find?_eq_none.1 hf b ((mem_baseList Lb F).2 hbB)
      have h0 : addP Lb F a b = zeroP F :=
        hD.inj _ _ (hD.closed _ _ ha hbB).1 hD.zeroB (by rw [hD.add _ _ ha hbB, hsb, add_neg_cancel, hD.zero])
      simp [h0] at hn
    · have hbB := (mem_baseList Lb F).1 (List.mem_of_find?_eq_some hf)
      have hfs : (addP Lb F a b == zeroP F) = true :=
        List.find?_some (p := fun b => addP Lb F a b == zeroP F) hf
      have hab : addP Lb F a b = zeroP F := beq_iff_eq.1 hfs
      have hsum : σ a + σ b = 0 := by rw [← hD.add _ _ ha hbB, hab, hD.zero]
      exact ⟨hbB, eq_neg_of_add_eq_zero_right hsum⟩
  have hinv : ∀ a : Fin M, OnBase (LR Lb) F.e a → σ a ≠ 0 →
      OnBase (LR Lb) F.e (invBase Lb F a) ∧ σ (invBase Lb F a) = (σ a)⁻¹ := fun a ha ha0 => by
    unfold invBase
    rcases hf : (baseList Lb F).find? (fun b => mulP Lb F a b == oneP F) with _ | b
    · exfalso; obtain ⟨b, hbB, hsb⟩ := hD.surj (σ a)⁻¹
      have hn := List.find?_eq_none.1 hf b ((mem_baseList Lb F).2 hbB)
      have h1 : mulP Lb F a b = oneP F :=
        hD.inj _ _ (hD.closed _ _ ha hbB).2 hD.oneB (by rw [hD.mul _ _ ha hbB, hsb, mul_inv_cancel₀ ha0, hD.one])
      simp [h1] at hn
    · have hbB := (mem_baseList Lb F).1 (List.mem_of_find?_eq_some hf)
      have hfs : (mulP Lb F a b == oneP F) = true :=
        List.find?_some (p := fun b => mulP Lb F a b == oneP F) hf
      have hab : mulP Lb F a b = oneP F := beq_iff_eq.1 hfs
      have hprod : σ a * σ b = 1 := by rw [← hD.mul _ _ ha hbB, hab, hD.one]
      exact ⟨hbB, eq_inv_of_mul_eq_one_right hprod⟩
  -- Step 1: `findDualCoords` recovers exact coordinates of `ιStar Q`!
  have hcvecStar_spec : ∀ Q : Fin M,
      (∀ i, OnBase (LR Lb) F.e (findDualCoords Lb incPG F Q i)) ∧
      ∃ hc : sv σ (findDualCoords Lb incPG F Q) ≠ 0,
        ιStar Q = Projectivization.mk K (sv σ (findDualCoords Lb incPG F Q)) hc := by
    intro Q
    let q := (ιStar Q).rep
    have hq_ne : q ≠ 0 := (ιStar Q).rep_ne_zero
    have hinc_ej : ∀ j : Fin (kd + 3), incPG (stdBasisPt Lb F j) Q = true ↔ q j = 0 := fun j => by
      rw [hinc, hstd j, ← Projectivization.mk_rep (ιStar Q), dotInc_mk_iff, dotBilin_apply]
      rw [Finset.sum_eq_single j]
      · simp [q]
      · intro i _ hij; simp [Pi.single_eq_of_ne hij]
      · intro h; exact absurd (Finset.mem_univ _) h
    unfold findDualCoords; dsimp only
    rcases hfr : (List.finRange (kd + 3)).find? (fun r => !incPG (stdBasisPt Lb F r) Q) with _ | r
    · exfalso; apply hq_ne; funext r
      have hn := List.find?_eq_none.1 hfr r (List.mem_finRange r)
      have : incPG (stdBasisPt Lb F r) Q = true := by simpa using hn
      exact (hinc_ej r).1 this
    · have hr_not : incPG (stdBasisPt Lb F r) Q = false := by simpa using List.find?_some hfr
      have hqr : q r ≠ 0 := fun h0 => by have := (hinc_ej r).2 h0; rw [hr_not] at this; cases this
      have hcoord_i : ∀ i : Fin (kd + 3),
          OnBase (LR Lb) F.e
            (if i = r then oneP F
             else match (List.finRange M).find? fun P => Lb (stdBasisPt Lb F r) (stdBasisPt Lb F i) P && incPG P Q with
               | none => zeroP F
               | some P => negBase Lb F (mulP Lb F (cvec Lb F P r) (invBase Lb F (cvec Lb F P i)))) ∧
          σ (if i = r then oneP F
             else match (List.finRange M).find? fun P => Lb (stdBasisPt Lb F r) (stdBasisPt Lb F i) P && incPG P Q with
               | none => zeroP F
               | some P => negBase Lb F (mulP Lb F (cvec Lb F P r) (invBase Lb F (cvec Lb F P i)))) =
            (q r)⁻¹ * q i := by
        intro i
        by_cases hir : i = r
        · subst hir; simp only [↓reduceIte]
          exact ⟨hD.oneB, by dsimp only [F]; rw [hD.one, inv_mul_cancel₀ hqr]⟩
        · simp only [hir, ↓reduceIte]
          have hri_ne : stdBasisPt Lb F r ≠ stdBasisPt Lb F i := fun h => hir (by
            have hmk := hstd r ▸ hstd i ▸ congrArg ι h
            rw [Projectivization.mk_eq_mk_iff] at hmk
            obtain ⟨c, hc⟩ := hmk
            have h1 := congrFun hc r
            simp only [Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hir), smul_zero] at h1
            exact False.elim (one_ne_zero h1.symm))
          -- Construct target point `w = q i • e_r - q r • e_i` on line `⟨e_r, e_i⟩ ∩ Q^⊥`!
          let w : Fin (kd + 3) → K := q i • Pi.single r (1 : K) + (-q r) • Pi.single i (1 : K)
          have hw_ne : w ≠ 0 := fun h0 => hqr (by
            have := congrFun h0 i
            simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
              Pi.single_eq_of_ne hir, mul_zero, zero_add, mul_one, Pi.zero_apply, neg_eq_zero] at this
            exact this)
          let P0 : Fin M := ι.symm (Projectivization.mk K w hw_ne)
          have hP0_ok : (Lb (stdBasisPt Lb F r) (stdBasisPt Lb F i) P0 && incPG P0 Q) = true := by
            rw [Bool.and_eq_true, hLb, hinc]
            refine ⟨⟨hri_ne, ?_⟩, ?_⟩
            · rw [hstd r, hstd i, Equiv.apply_symm_apply, onLine_mk_iff_g3]
              exact ⟨q i, -q r, rfl⟩
            · rw [Equiv.apply_symm_apply, ← Projectivization.mk_rep (ιStar Q), dotInc_mk_iff, dotBilin_apply]
              change ∑ j, w j * q j = 0
              have hterm : ∀ j : Fin (kd + 3), w j * q j =
                  (if j = r then q i * q r else 0) + (if j = i then (-q r) * q i else 0) := fun j => by
                dsimp only [w]
                by_cases h1 : j = r
                · subst h1; simp [Ne.symm hir, Pi.single_eq_same]
                · by_cases h2 : j = i
                  · subst h2; simp [hir, Pi.single_eq_same]
                  · simp [h1, h2]
              simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              ring
          rcases hfp : (List.finRange M).find? (fun P => Lb (stdBasisPt Lb F r) (stdBasisPt Lb F i) P && incPG P Q) with
            _ | P
          · exfalso; have := List.find?_eq_none.1 hfp P0 (List.mem_finRange P0); simp [hP0_ok] at this
          · have hPok := List.find?_some hfp
            rw [Bool.and_eq_true, hLb, hinc] at hPok
            obtain ⟨⟨_, hPon⟩, hPinc⟩ := hPok
            obtain ⟨hcP, hιP⟩ := hD.coord P
            rw [hstd r, hstd i, hιP, onLine_mk_iff_g3] at hPon
            obtain ⟨s, t, hst⟩ := hPon
            have hdotP : s * q r + t * q i = 0 := by
              rw [hιP, ← Projectivization.mk_rep (ιStar Q), dotInc_mk_iff, ← hst, dotBilin_apply] at hPinc
              change ∑ j, ((s • Pi.single r (1 : K) + t • Pi.single i (1 : K) : Fin (kd + 3) → K) j) * q j = 0 at hPinc
              have hterm : ∀ j : Fin (kd + 3),
                  ((s • Pi.single r (1 : K) + t • Pi.single i (1 : K) : Fin (kd + 3) → K) j) * q j =
                  (if j = r then s * q r else 0) + (if j = i then t * q i else 0) := fun j => by
                by_cases h1 : j = r
                · subst h1; simp [Ne.symm hir, Pi.single_eq_same]
                · by_cases h2 : j = i
                  · subst h2; simp [hir, Pi.single_eq_same]
                  · simp [h1, h2]
              simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hPinc
              exact hPinc
            have hPr : σ (cvec Lb F P r) = s := by
              have := congrFun hst r
              simpa [sv, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hir)] using this.symm
            have hPi : σ (cvec Lb F P i) = t := by
              have := congrFun hst i
              simpa [sv, Pi.single_eq_same, Pi.single_eq_of_ne hir] using this.symm
            have ht0 : t ≠ 0 := fun ht => by
              rw [ht, zero_mul, add_zero, mul_eq_zero] at hdotP
              have hs0 : s = 0 := hdotP.resolve_right hqr
              apply hcP; rw [← hst, hs0, ht, zero_smul, zero_smul, add_zero]
            obtain ⟨hinvB, hinvVal⟩ := hinv (cvec Lb F P i) (hD.base P i) (hPi ▸ ht0)
            have hmulB := (hD.closed _ _ (hD.base P r) hinvB).2
            obtain ⟨hnegB, hnegVal⟩ := hneg _ hmulB
            refine ⟨hnegB, ?_⟩
            rw [hnegVal, hD.mul _ _ (hD.base P r) hinvB, hPr, hinvVal, hPi]
            have hst_eq : -(s * t⁻¹) = (q r)⁻¹ * q i := by
              field_simp [hqr, ht0]
              linear_combination -hdotP
            exact hst_eq
      dsimp only
      set fRes : Fin (kd + 3) → Fin M := fun i =>
        if i = r then oneP F
        else match (List.finRange M).find? fun P => Lb (stdBasisPt Lb F r) (stdBasisPt Lb F i) P && incPG P Q with
          | none => zeroP F
          | some P => negBase Lb F (mulP Lb F (cvec Lb F P r) (invBase Lb F (cvec Lb F P i)))
      have hsv : sv σ fRes = (q r)⁻¹ • q := funext fun i => (hcoord_i i).2
      have hne : sv σ fRes ≠ 0 := by rw [hsv]; exact smul_ne_zero (inv_ne_zero hqr) hq_ne
      refine ⟨fun i => (hcoord_i i).1, hne, ?_⟩
      refine Eq.trans (Projectivization.mk_rep (ιStar Q)).symm ?_
      rw [Projectivization.mk_eq_mk_iff]
      exact ⟨Units.mk0 (q r) hqr, by
        rw [Units.smul_def]; change q r • sv σ fRes = q
        rw [hsv, smul_smul, mul_inv_cancel₀ hqr, one_smul]⟩
  -- Step 2: `findDualBij` maps `P` to the unique `Q` with `ιStar Q = ι P`!
  let cvecStar := findDualCoords Lb incPG F
  let dualBij := findDualBij Lb F cvecStar
  have hdualBij_spec : ∀ P : Fin M, ιStar (dualBij P) = ι P := by
    intro P
    let Q0 := ιStar.symm (ι P)
    obtain ⟨hcP, hιP⟩ := hD.coord P
    obtain ⟨hQ0B, hcQ0, hιQ0⟩ := hcvecStar_spec Q0
    have hQ0_ok : projEqV Lb F (cvec Lb F P) (cvecStar Q0) = true := by
      rw [projEqV_iff hD (hD.base P) hQ0B, ← sv_ne_zero_iff_mk _ _ hcP hcQ0, ← hιP, ← hιQ0]
      exact (Equiv.apply_symm_apply _ _).symm
    unfold dualBij findDualBij
    rcases hf : (List.finRange M).find? (fun Q => projEqV Lb F (cvec Lb F P) (cvecStar Q)) with _ | Q
    · exfalso; have := List.find?_eq_none.1 hf Q0 (List.mem_finRange Q0); simp [hQ0_ok] at this
    · have hQok := List.find?_some hf
      obtain ⟨hQB, hcQ, hιQ⟩ := hcvecStar_spec Q
      rw [projEqV_iff hD (hD.base P) hQB, ← sv_ne_zero_iff_mk _ _ hcP hcQ, ← hιP, ← hιQ] at hQok
      exact hQok.symm
  have hdualBij_bij : Function.Bijective dualBij := by
    refine (Fintype.bijective_iff_injective_and_card dualBij).2 ⟨fun P₁ P₂ h => ?_, rfl⟩
    exact ι.injective (by rw [← hdualBij_spec P₁, ← hdualBij_spec P₂, h])
  -- Step 3: `findPrimBase` generates `baseList Lb F \ {zeroP F}`!
  let gPrim := findPrimBase Lb F
  have hgPrim_spec : gPrim ∈ baseList Lb F ∧ gPrim ≠ zeroP F ∧
      ∀ x ∈ baseList Lb F, x = zeroP F ∨
        x ∈ (List.range (p ^ e)).map fun i => OuterSubs.tablePow (mulP Lb F) (oneP F) gPrim i := by
    have hpow_spec : ∀ (g : Fin M), OnBase (LR Lb) F.e g → ∀ i : ℕ,
        OnBase (LR Lb) F.e (OuterSubs.tablePow (mulP Lb F) (oneP F) g i) ∧
        σ (OuterSubs.tablePow (mulP Lb F) (oneP F) g i) = (σ g) ^ i := by
      intro g hg i; induction i with
      | zero => exact ⟨hD.oneB, by rw [OuterSubs.tablePow, hD.one, pow_zero]⟩
      | succ i ih =>
        exact ⟨(hD.closed _ _ ih.1 hg).2, by rw [OuterSubs.tablePow, hD.mul _ _ ih.1 hg, ih.2, pow_succ]⟩
    obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Kˣ)
    obtain ⟨g0, hg0B, hsg0⟩ := hD.surj (u : K)
    have hg0_ne : g0 ≠ zeroP F := fun h => u.ne_zero (by rw [← hsg0, h, hD.zero])
    let B := baseList Lb F
    let nz := B.filter fun x => x != zeroP F
    have hnz_len : nz.length = p ^ e - 1 := by
      have hnz_nd : nz.Nodup := ((List.nodup_finRange M).filter _).filter _
      rw [← List.toFinset_card_of_nodup hnz_nd]
      have h1 : nz.toFinset.card = Fintype.card { x : Fin M // OnBase (LR Lb) F.e x ∧ x ≠ zeroP F } := by
        rw [Fintype.card_subtype]; congr 1; ext x; simp [nz, B, mem_baseList]
      rw [h1]
      have hK_units : Fintype.card Kˣ = p ^ e - 1 := by rw [Fintype.card_units, hq_eq]
      rw [← hK_units]
      exact Fintype.card_congr
        { toFun := fun ⟨x, hxB, hx0⟩ => Units.mk0 (σ x) (fun h => hx0 (hD.inj _ _ hxB hD.zeroB (h.trans hD.zero.symm)))
          invFun := fun a =>
            let s := Classical.choose (hD.surj (a : K))
            ⟨s, (Classical.choose_spec (hD.surj (a : K))).1,
              fun h => a.ne_zero (by rw [← (Classical.choose_spec (hD.surj (a : K))).2]; change σ s = 0; rw [h, hD.zero])⟩
          left_inv := fun ⟨x, hxB, _⟩ => Subtype.ext (hD.inj _ _ (Classical.choose_spec (hD.surj _)).1 hxB
            (Classical.choose_spec (hD.surj _)).2)
          right_inv := fun a => Units.ext (Classical.choose_spec (hD.surj (a : K))).2 }
    have hg0_ok : nz.all (fun x => decide (x ∈ (List.range nz.length).map fun i =>
        OuterSubs.tablePow (mulP Lb F) (oneP F) g0 i)) = true := by
      rw [List.all_eq_true]; intro x hx
      simp only [nz, B, List.mem_filter, bne_iff_ne, ne_eq, mem_baseList] at hx
      have hx0 : σ x ≠ 0 := fun h => hx.2 (hD.inj _ _ hx.1 hD.zeroB (h.trans hD.zero.symm))
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hu (Units.mk0 (σ x) hx0))
      have hord : orderOf u = p ^ e - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, Fintype.card_units, hq_eq]
      have hpos : 0 < p ^ e - 1 := by have := Fintype.one_lt_card (α := K); omega
      let r : ℕ := (k % ((p ^ e - 1 : ℕ) : ℤ)).toNat
      have hr_lt : r < nz.length := by
        rw [hnz_len]
        have hposZ : (0 : ℤ) < ((p ^ e - 1 : ℕ) : ℤ) := by exact_mod_cast hpos
        have h1 := Int.emod_lt_of_pos k hposZ
        have h2 := Int.emod_nonneg k hposZ.ne'
        omega
      have hr_pow : u ^ r = Units.mk0 (σ x) hx0 := by
        rw [← hk]
        have hposZ : (0 : ℤ) < ((p ^ e - 1 : ℕ) : ℤ) := by exact_mod_cast hpos
        have hmod : (r : ℤ) = k % (orderOf u : ℤ) := by
          rw [hord]; exact Int.toNat_of_nonneg (Int.emod_nonneg k hposZ.ne')
        rw [← zpow_natCast, hmod, zpow_mod_orderOf]
      rw [decide_eq_true_eq, List.mem_map]
      refine ⟨r, List.mem_range.2 hr_lt, hD.inj _ _ (hpow_spec g0 hg0B r).1 hx.1 ?_⟩
      rw [(hpow_spec g0 hg0B r).2, hsg0]
      exact congrArg Units.val hr_pow
    unfold gPrim findPrimBase; dsimp only
    rcases hf : nz.find? (fun g => nz.all fun x => decide (x ∈ (List.range nz.length).map fun i =>
        OuterSubs.tablePow (mulP Lb F) (oneP F) g i)) with _ | g
    · exfalso
      have hn := List.find?_eq_none.1 hf g0 (List.mem_filter.2 ⟨(mem_baseList Lb F).2 hg0B, bne_iff_ne.2 hg0_ne⟩)
      exact hn hg0_ok
    · have hg_mem := List.mem_of_find?_eq_some hf
      have hg_all := List.find?_some hf
      simp only [nz, B, List.mem_filter, bne_iff_ne, ne_eq] at hg_mem
      refine ⟨hg_mem.1, hg_mem.2, fun x hx => ?_⟩
      by_cases hx0 : x = zeroP F
      · exact Or.inl hx0
      · right
        have hm := of_decide_eq_true (List.all_eq_true.1 hg_all x (List.mem_filter.2 ⟨hx, bne_iff_ne.2 hx0⟩))
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hm
        rw [List.mem_range, hnz_len] at hi
        exact List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩
  -- Step 4: Verify all 8 conjuncts of `verifyProjDualB`!
  refine ⟨hcvecStar_spec, hdualBij_spec, hdualBij_bij, ?_⟩
  unfold verifyProjDualB
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq,
    List.all_eq_true, List.any_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff]
  have hBlen : (baseList Lb F).length = p ^ e := by
    have hB_nd : (baseList Lb F).Nodup := (List.nodup_finRange M).filter _
    rw [← List.toFinset_card_of_nodup hB_nd]
    have h1 : (baseList Lb F).toFinset.card = Fintype.card { x : Fin M // OnBase (LR Lb) F.e x } := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp [mem_baseList]
    rw [h1, ← hq_eq]
    exact Fintype.card_congr
      { toFun := fun ⟨x, _⟩ => σ x
        invFun := fun c => ⟨Classical.choose (hD.surj c), (Classical.choose_spec (hD.surj c)).1⟩
        left_inv := fun ⟨x, hx⟩ => Subtype.ext (hD.inj _ _ (Classical.choose_spec (hD.surj (σ x))).1 hx
          (Classical.choose_spec (hD.surj (σ x))).2)
        right_inv := fun c => (Classical.choose_spec (hD.surj c)).2 }
  refine ⟨⟨⟨⟨⟨⟨⟨⟨isPrimeB_iff.2 hp, he, trivial, hkd6, hM_eq.symm⟩,
    ⟨⟨⟨⟨hBlen, (List.nodup_finRange M).filter _⟩, (mem_baseList Lb F).2 hD.zeroB⟩, (mem_baseList Lb F).2 hD.oneB⟩,
      fun h => zero_ne_one (α := K) (by rw [← hD.zero, ← hD.one, h])⟩⟩,
    ?fieldOK⟩, ?cvecOK⟩, ?lineOK⟩, ?starOK⟩, ?dualOK⟩, ?primOK⟩
  case fieldOK =>
    intro a ha; have haB := (mem_baseList Lb F).1 ha
    refine ⟨⟨⟨⟨⟨⟨⟨⟨hD.inj _ _ (hD.closed _ _ haB hD.zeroB).1 haB (by rw [hD.add _ _ haB hD.zeroB, hD.zero, add_zero]),
      hD.inj _ _ (hD.closed _ _ hD.zeroB haB).1 haB (by rw [hD.add _ _ hD.zeroB haB, hD.zero, zero_add])⟩,
      hD.inj _ _ (hD.closed _ _ haB hD.oneB).2 haB (by rw [hD.mul _ _ haB hD.oneB, hD.one, mul_one])⟩,
      hD.inj _ _ (hD.closed _ _ hD.oneB haB).2 haB (by rw [hD.mul _ _ hD.oneB haB, hD.one, one_mul])⟩,
      hD.inj _ _ (hD.closed _ _ haB hD.zeroB).2 hD.zeroB (by rw [hD.mul _ _ haB hD.zeroB, hD.zero, mul_zero])⟩,
      hD.inj _ _ (hD.closed _ _ hD.zeroB haB).2 hD.zeroB (by rw [hD.mul _ _ hD.zeroB haB, hD.zero, zero_mul])⟩,
      ⟨negBase Lb F a, (mem_baseList Lb F).2 (hneg a haB).1,
        hD.inj _ _ (hD.closed _ _ haB (hneg a haB).1).1 hD.zeroB
          (by rw [hD.add _ _ haB (hneg a haB).1, (hneg a haB).2, add_neg_cancel, hD.zero])⟩⟩,
      if ha0 : a = zeroP F then Or.inl ha0 else
        have ha_ne : σ a ≠ 0 := fun h => ha0 (hD.inj _ _ haB hD.zeroB (h.trans hD.zero.symm))
        Or.inr ⟨invBase Lb F a, (mem_baseList Lb F).2 (hinv a haB ha_ne).1,
          hD.inj _ _ (hD.closed _ _ haB (hinv a haB ha_ne).1).2 hD.oneB
            (by rw [hD.mul _ _ haB (hinv a haB ha_ne).1, (hinv a haB ha_ne).2, mul_inv_cancel₀ ha_ne, hD.one])⟩⟩,
      fun b hb => by
        have hbB := (mem_baseList Lb F).1 hb
        have habA := (hD.closed _ _ haB hbB).1; have habM := (hD.closed _ _ haB hbB).2
        refine ⟨⟨⟨⟨(mem_baseList Lb F).2 habA, (mem_baseList Lb F).2 habM⟩,
          hD.inj _ _ habA (hD.closed _ _ hbB haB).1 (by rw [hD.add _ _ haB hbB, hD.add _ _ hbB haB, add_comm])⟩,
          hD.inj _ _ habM (hD.closed _ _ hbB haB).2 (by rw [hD.mul _ _ haB hbB, hD.mul _ _ hbB haB, mul_comm])⟩,
          fun c hc => by
            have hcB := (mem_baseList Lb F).1 hc
            have hbcA := (hD.closed _ _ hbB hcB).1; have hbcM := (hD.closed _ _ hbB hcB).2
            have hacM := (hD.closed _ _ haB hcB).2
            exact ⟨⟨hD.inj _ _ (hD.closed _ _ habA hcB).1 (hD.closed _ _ haB hbcA).1
                (by rw [hD.add _ _ habA hcB, hD.add _ _ haB hbB, hD.add _ _ haB hbcA, hD.add _ _ hbB hcB, add_assoc]),
              hD.inj _ _ (hD.closed _ _ habM hcB).2 (hD.closed _ _ haB hbcM).2
                (by rw [hD.mul _ _ habM hcB, hD.mul _ _ haB hbB, hD.mul _ _ haB hbcM, hD.mul _ _ hbB hcB, mul_assoc])⟩,
              hD.inj _ _ (hD.closed _ _ haB hbcA).2 (hD.closed _ _ habM hacM).1
                (by rw [hD.mul _ _ haB hbcA, hD.add _ _ hbB hcB, hD.add _ _ habM hacM,
                  hD.mul _ _ haB hbB, hD.mul _ _ haB hcB, mul_add])⟩⟩⟩
  case cvecOK =>
    refine ⟨fun x => ⟨fun i => (mem_baseList Lb F).2 (hD.base x i), ?_⟩, fun x y => ?_⟩
    · obtain ⟨hc, _⟩ := hD.coord x
      by_contra h; push Not at h; apply hc; funext i; rw [sv, h i trivial, hD.zero]; rfl
    · by_cases hxy : x = y
      · exact Or.inl hxy
      · right; intro hp
        obtain ⟨hcx, hιx⟩ := hD.coord x; obtain ⟨hcy, hιy⟩ := hD.coord y
        rw [projEqV_iff hD (hD.base x) (hD.base y), ← sv_ne_zero_iff_mk _ _ hcx hcy, ← hιx, ← hιy] at hp
        exact hxy (ι.injective hp)
  case lineOK =>
    intro x y z; rw [Bool.eq_iff_iff, hLb, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true,
      Bool.or_eq_true, beq_iff_eq, beq_iff_eq, List.any_eq_true]
    refine and_congr_right fun hxy => ?_
    obtain ⟨hcx, hιx⟩ := hD.coord x; obtain ⟨hcy, hιy⟩ := hD.coord y; obtain ⟨hcz, hιz⟩ := hD.coord z
    rw [hιx, hιy, hιz, onLine_mk_iff_g3]
    constructor
    · rintro ⟨s, t, hst⟩
      by_cases hs : s = 0
      · subst hs; rw [zero_smul, zero_add] at hst
        have ht0 : t ≠ 0 := fun h => hcz (by rw [← hst, h, zero_smul])
        exact Or.inl (Or.inr (ι.injective (by rw [hιz, hιy, sv_ne_zero_iff_mk _ _ hcz hcy]; exact ⟨t⁻¹, inv_ne_zero ht0, by rw [← hst, inv_smul_smul₀ ht0]⟩)))
      · by_cases ht : t = 0
        · subst ht; rw [zero_smul, add_zero] at hst
          exact Or.inl (Or.inl (ι.injective (by rw [hιz, hιx, sv_ne_zero_iff_mk _ _ hcz hcx]; exact ⟨s⁻¹, inv_ne_zero hs, by rw [← hst, inv_smul_smul₀ hs]⟩)))
        · right
          obtain ⟨a, haB, hsa⟩ := hD.surj s; obtain ⟨b, hbB, htb⟩ := hD.surj t
          refine ⟨a, (mem_baseList Lb F).2 haB, ?_⟩
          rw [List.any_eq_true]
          refine ⟨b, (mem_baseList Lb F).2 hbB, (Bool.and_eq_true _ _).mpr ⟨(Bool.or_eq_true _ _).mpr (Or.inl (bne_iff_ne.2 fun h => hs (by rw [← hsa, h, hD.zero]))),
            List.all_eq_true.2 fun i _ => beq_iff_eq.2 (hD.inj _ _ (hD.base z i)
              (hD.closed _ _ (hD.closed _ _ haB (hD.base x i)).2 (hD.closed _ _ hbB (hD.base y i)).2).1
              (by rw [hD.add _ _ (hD.closed _ _ haB (hD.base x i)).2 (hD.closed _ _ hbB (hD.base y i)).2,
                hD.mul _ _ haB (hD.base x i), hD.mul _ _ hbB (hD.base y i), hsa, htb]
                  exact (congrFun hst i).symm))⟩⟩
    · rintro ((rfl | rfl) | ⟨a, ha, hb⟩)
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
      · rw [List.any_eq_true] at hb
        obtain ⟨b, hbB', hcomb⟩ := hb
        rw [Bool.and_eq_true, List.all_eq_true] at hcomb
        have haB := (mem_baseList Lb F).1 ha; have hbB := (mem_baseList Lb F).1 hbB'
        refine ⟨σ a, σ b, funext fun i => ?_⟩
        have hi := beq_iff_eq.1 (hcomb.2 i (List.mem_finRange i))
        have hval := congrArg σ hi
        rw [hD.add _ _ (hD.closed _ _ haB (hD.base x i)).2 (hD.closed _ _ hbB (hD.base y i)).2,
          hD.mul _ _ haB (hD.base x i), hD.mul _ _ hbB (hD.base y i)] at hval
        exact hval.symm
  case starOK =>
    refine ⟨⟨fun Q => ⟨fun i => (mem_baseList Lb F).2 ((hcvecStar_spec Q).1 i), ?_⟩,
      fun Q₁ Q₂ => ?_⟩, fun P Q => ?_⟩
    · obtain ⟨_, hc, _⟩ := hcvecStar_spec Q
      by_contra h; push Not at h; apply hc; funext i; rw [sv, h i trivial, hD.zero]; rfl
    · by_cases h12 : Q₁ = Q₂
      · exact Or.inl h12
      · right; intro hp
        obtain ⟨hB1, hc1, hι1⟩ := hcvecStar_spec Q₁; obtain ⟨hB2, hc2, hι2⟩ := hcvecStar_spec Q₂
        rw [projEqV_iff hD hB1 hB2, ← sv_ne_zero_iff_mk _ _ hc1 hc2, ← hι1, ← hι2] at hp
        exact h12 (ιStar.injective hp)
    · rw [Bool.eq_iff_iff, hinc, beq_iff_eq]
      obtain ⟨hcP, hιP⟩ := hD.coord P; obtain ⟨hBQ, hcQ, hιQ⟩ := hcvecStar_spec Q
      obtain ⟨hdotB, hdotV⟩ := dotBaseB_spec hD (hD.base P) hBQ
      rw [hιP, hιQ, dotInc_mk_iff]
      exact ⟨fun h => hD.inj _ _ hdotB hD.zeroB (hdotV.trans (h.trans hD.zero.symm)),
        fun h => by rw [← hdotV, h, hD.zero]⟩
  case dualOK =>
    intro P
    obtain ⟨hcP, hιP⟩ := hD.coord P
    obtain ⟨hBQ, hcQ, hιQ⟩ := hcvecStar_spec (dualBij P)
    rw [projEqV_iff hD (hD.base P) hBQ, ← sv_ne_zero_iff_mk _ _ hcP hcQ, ← hιP, ← hιQ]
    exact (hdualBij_spec P).symm
  case primOK =>
    exact ⟨⟨hgPrim_spec.1, hgPrim_spec.2.1⟩, fun x hx => hgPrim_spec.2.2 x hx⟩

end RecogProjComp

end GaloisGroups.E2E.Primitive
