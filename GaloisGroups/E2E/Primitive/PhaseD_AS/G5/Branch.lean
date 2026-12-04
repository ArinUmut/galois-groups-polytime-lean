import Mathlib
import GaloisGroups.E2E.CameronGalois.Irreducible
import GaloisGroups.E2E.CameronGalois.StructSound
import GaloisGroups.E2E.CameronGalois.StructComplete
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Defs
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Geom
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Action
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Coord
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.ArtinSchreier
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.SpAction
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.OrbitGeom
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Setup
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.BranchCost

/-!
# Family `G5` Branch Soundness, Completeness, and Contract
(`GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Branch`)

Proves:
* `tupleOrbFastP_block_closed`: every block returned by `tupleOrbFastP` is a full `GalLab`-orbit.
* `inc_perm_equivariant`, `liftPermViaInc?_spec`: unique lifting along injective incidence maps.
* `genGroup_gensM_eq`: exact generation of `H_M` (`PSp ≤ tr G.ι H_M ≤ PGammaSp`) by symplectic
  transvections and cross-ratio-active Frobenius automorphisms.
* `tryG5SpaceP_sound`, `f2Q_G5BranchP_sound`: soundness without assuming `IsF2Q_G5`.
* `f2Q_G5BranchP_complete`: completeness for `IsF2Q_G5 (GalLab f ℓ)`.
* `f2Q_G5BranchP_isASBranchQRHFreeAlg`: exported QRH-free `AS` branch contract.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Core
open GaloisGroups.E2E.Geometry (tr mem_tr)
open scoped LinearAlgebra.Projectivization Pointwise

/-! ## 1. Exact block-orbit closure for `tupleOrbFastP` and graph-component criterion -/

/-- Every block returned by `tupleOrbFastP f a t` is closed under `GalLab f ℓ` and equals the full
`GalLab f ℓ`-orbit of any of its elements. -/
theorem tupleOrbFastP_block_closed {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) (t : ℕ) :
    ∀ B ∈ (tupleOrbFastP f a t).run O, ∀ x ∈ B, ∀ y : Fin t ↪ Fin f.natDegree,
      y ∈ B ↔ ∃ π ∈ GalLab f ℓ, x.trans π.toEmbedding = y := by
  have ⟨hm, _, _, _⟩ := hg
  set Ωl := tupleList t f.natDegree
  set N := Ωl.length
  set cands := (List.range (t * N ^ 2 + 1)).map (· + 1)
  let body : ℕ → GProg (Option (ℕ × List (ℚ × ℚ) × List (ℚ × ℚ))) := fun c => do
    let mv ← injCheckFastP f a t c
    pure (mv.map fun cv => (c, cv.1, cv.2))
  obtain ⟨c₀, hc₀1, hc₀2, hc₀⟩ := exists_tuple_injective ℓ t
  have hmem_c0 : c₀ ∈ cands := by
    simp only [cands, List.mem_map, List.mem_range, N, Ωl, length_tupleList]
    exact ⟨c₀ - 1, by omega, by omega⟩
  have hsome_c0 : (body c₀).run O ≠ none := by
    simp only [body, Prog.run_bind, Prog.run_pure']
    have h1 := (injCheckFastP_spec hO hg t c₀ hc₀1).2 hc₀
    cases h : (injCheckFastP f a t c₀).run O <;> simp_all
  cases hnone : (body c₀).run O with
  | none => exact absurd hnone hsome_c0
  | some out₀ =>
    obtain ⟨out, hout⟩ := firstSomeM_isSome (g := body) hmem_c0 hnone
    obtain ⟨c, hc_mem, hc_run⟩ := firstSomeM_eq_some hout
    have hc1 : 1 ≤ c := by
      simp only [cands, List.mem_map, List.mem_range] at hc_mem
      obtain ⟨k, _, rfl⟩ := hc_mem; omega
    simp only [body, Prog.run_bind, Prog.run_pure'] at hc_run
    rcases Option.map_eq_some_iff.1 hc_run with ⟨cv, hcv, rfl⟩
    have hcv_some : ((injCheckFastP f a t c).run O).isSome = true := by simp [hcv]
    have hinj := (injCheckFastP_spec hO hg t c hc1).1 hcv_some
    have hcApprox_eq : cv.1 =
        (labApproxP f a (tPFast f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c)).run O := by
      simp only [injCheckFastP, Prog.run_bind, Prog.run_pure', length_tupleList] at hcv
      split_ifs at hcv
      obtain ⟨rfl⟩ := Option.some.inj hcv; rfl
    have hvals_eq : cv.2 = Ωl.map fun x => (tupleSLP c x).evalApprox
        (tPFast f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c)
        fun i => ((labApproxP f a (tPFast f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c)).run O).getD i (0, 0) := by
      simp only [injCheckFastP, Prog.run_bind, Prog.run_pure', length_tupleList] at hcv
      split_ifs at hcv
      obtain ⟨rfl⟩ := Option.some.inj hcv; simp [Ωl]
    have hrun_top : (tupleOrbFastP f a t).run O =
        (orbitsWithValsFastP f a t c cv.1 cv.2).run O := by
      simp only [tupleOrbFastP, Prog.run_bind]
      change (match (firstSomeM body cands).run O with
        | none => pure []
        | some (c, cApprox, vals) => orbitsWithValsFastP f a t c cApprox vals).run O = _
      rw [hout]
    rw [hrun_top, hcApprox_eq, hvals_eq]
    set N' := Fintype.card (Fin t ↪ Fin f.natDegree)
    set K := tKFast f t N' c
    set P := tPFast f t N' c
    set Psym := tSymPrec f t N' c
    set E := Ωl.map (tupleSLP c)
    set cApprox := (labApproxP f a P).run O
    set cSym := (if Psym ≤ P then pure cApprox else labApproxP f a Psym).run O
    have hcSym_eq : cSym = (labApproxP f a (max P Psym)).run O := by
      dsimp only [cSym]; split_ifs with hle
      · rw [max_eq_left hle]; rfl
      · rw [max_eq_right (by omega)]
    have hElen : E.length = N' := by simp only [E, Ωl, List.length_map, length_tupleList, N']
    have hV : ∀ Q ∈ E, ‖slpVal ℓ Q‖ ≤ 2 ^ tV f t c := by
      intro Q hQ; obtain ⟨x, -, rfl⟩ := List.mem_map.1 hQ
      rw [slpVal_tupleSLP]; exact norm_tupleVal_le hm ℓ c hc1 x
    have herr : ∀ Q ∈ E,
        ‖toC (Q.evalApprox Psym fun i => cSym.getD i (0, 0)) - slpVal ℓ Q‖ ≤
          ((2 : ℝ) ^ (Nat.size E.length + (tV f t c + 2) * E.length + 2))⁻¹ := by
      intro Q hQ; obtain ⟨x, -, rfl⟩ := List.mem_map.1 hQ
      rw [hcSym_eq, hElen, slpVal_tupleSLP]
      exact tupleVal_err_fast hO hg c x Psym (max P Psym)
        (Nat.size N' + (tV f t c + 2) * N' + 2) (le_max_right _ _)
        (by simp only [Psym, tSymPrec]; omega)
    set R := (symPolySLPFastOfApproxP cSym Psym E).run O
    have hR := symPolySLPFastOfApproxP_spec hO hg cSym Psym (tV f t c) E
      (tuple_stable_slp ℓ t c) hV herr
    rw [prod_tupleList_slp] at hR
    set v : (Fin t ↪ Fin f.natDegree) → ℂ := fun x => exprVal ℓ (tupleExpr c x)
    change R.map (Int.castRingHom ℂ) = ∏ x, (X - C (v x)) at hR
    have hRm : R.Monic := by
      refine monic_of_injective (Int.castRingHom ℂ).injective_int ?_
      rw [hR]; exact monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
    obtain ⟨hF1, hF2⟩ := hO.lll R hRm
    set F := ansFactorQ O R
    set valsSep := Ωl.map fun x => (tupleSLP c x).evalApprox P fun i => cApprox.getD i (0, 0)
    set blk : ℤ[X] → List (Fin t ↪ Fin f.natDegree) := fun h =>
      (blockFastP K (K + 2) Ωl valsSep h).run O
    have hrun : (orbitsWithValsFastP f a t c cApprox valsSep).run O = F.map blk := by
      unfold orbitsWithValsFastP
      dsimp only
      rw [show (tupleList t f.natDegree).length = N' from length_tupleList t f.natDegree]
      by_cases hle : Psym ≤ P
      · have hc : cSym = cApprox := by simp only [cSym, hle, ↓reduceIte, Prog.run_pure']
        simp only [show tSymPrec f t N' c ≤ tPFast f t N' c from hle, ↓reduceIte,
          Prog.run_bind, Prog.run_pure', run_factorQP, Prog.run_mapM]
        change (ansFactorQ O ((symPolySLPFastOfApproxP cApprox Psym E).run O)).map blk = F.map blk
        rw [← hc]
      · have hc : cSym = (labApproxP f a Psym).run O := by simp only [cSym, hle, ↓reduceIte]
        simp only [show ¬ tSymPrec f t N' c ≤ tPFast f t N' c from hle, ↓reduceIte,
          Prog.run_bind, run_factorQP, Prog.run_mapM]
        change (ansFactorQ O ((symPolySLPFastOfApproxP ((labApproxP f a Psym).run O) Psym E).run O)).map blk = F.map blk
        rw [← hc]
    have haevalR : ∀ z : ℂ, aeval z R = ∏ x, (z - v x) := fun z => by
      rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq, hR, eval_prod]; simp
    have hroots : ∀ h ∈ F, ∀ z : ℂ, aeval z h = 0 → ∃ x, z = v x := by
      intro h hh z hz
      obtain ⟨q, hq⟩ : h ∣ R := hF2 ▸ List.dvd_prod hh
      have h0 : aeval z R = 0 := by rw [hq, map_mul, hz, zero_mul]
      rw [haevalR] at h0
      obtain ⟨x, -, hx⟩ := Finset.prod_eq_zero_iff.1 h0
      exact ⟨x, sub_eq_zero.1 hx⟩
    have hmemB : ∀ h ∈ F, ∀ y, y ∈ blk h ↔ aeval (v y) h = 0 := by
      intro h hh y
      have hmbf := mem_blockFast_iff hO hg hc1 hinj (hF1 h hh).1 (hF1 h hh).2 (hroots h hh) y
      dsimp only at hmbf
      simp only [blk, valsSep]
      rw [mem_run_blockFastP hO]
      exact ⟨fun ⟨_, hr⟩ => hmbf.1 hr, fun hy => ⟨mem_tupleList y, hmbf.2 hy⟩⟩
    rw [hrun]
    intro B hB x hx y
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hB
    have hx0 : aeval (v x) h = 0 := (hmemB h hh x).1 hx
    rw [hmemB h hh y]
    exact ⟨fun hy0 => orbit_of_factor ℓ tupleAct (tupleExpr c) (tupleExpr_equivariant ℓ t c)
        hinj (hF1 h hh).1 (hF1 h hh).2 hx0 hy0,
      fun horb => factor_of_orbit ℓ tupleAct (tupleExpr c) (tupleExpr_equivariant ℓ t c)
        hinj horb hx0⟩

private theorem graphComponents_len_eq_one_iff (Γ : GraphData) :
    (graphComponents Γ).length = 1 ↔ Γ.toGraph.Connected := by
  constructor
  · intro hlen
    obtain ⟨B, hB⟩ := List.length_eq_one_iff.1 hlen
    have hBmem : B ∈ graphComponents Γ := by rw [hB]; exact List.mem_cons_self
    obtain ⟨u₀, _⟩ := List.exists_mem_of_ne_nil B (graphComponents_nonempty Γ B hBmem)
    have : Nonempty (Fin Γ.N) := ⟨u₀⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨B₁, hB₁, hu⟩ := graphComponents_cover Γ u
    obtain ⟨B₂, hB₂, hv⟩ := graphComponents_cover Γ v
    rw [hB, List.mem_singleton] at hB₁ hB₂
    rw [hB₁] at hu; rw [hB₂] at hv
    exact (graphComponents_same_iff Γ u v).1 ⟨B, hBmem, hu, hv⟩
  · intro hconn
    obtain ⟨u₀⟩ := hconn.nonempty
    let z : Fin Γ.N := ⟨0, Fin.pos u₀⟩
    have hz : z ∈ compReps Γ := (mem_compReps_iff Γ z).2 fun j _ => Nat.zero_le j.1
    have huniq : ∀ i ∈ compReps Γ, i = z := fun i hi =>
      Fin.ext (Nat.le_zero.1 ((mem_compReps_iff Γ i).1 hi z (hconn.preconnected i z)))
    have hnodup : (compReps Γ).Nodup := (List.nodup_finRange Γ.N).filter _
    have hreps : compReps Γ = [z] := by
      cases hcr : compReps Γ with
      | nil => rw [hcr] at hz; cases hz
      | cons a l =>
        have ha : a = z := huniq a (hcr ▸ List.mem_cons_self)
        subst ha
        cases hl : l with
        | nil => rfl
        | cons b l' =>
          have hb : b = z := huniq b (hcr ▸ List.mem_cons_of_mem _ (hl ▸ List.mem_cons_self))
          rw [hcr, hl, hb] at hnodup
          exact absurd List.mem_cons_self (List.nodup_cons.1 hnodup).1
    rw [graphComponents_eq, hreps]; rfl

/-! ## 2. Incidence lifting (`liftPermViaInc?`) and `subsetFamilyHom` injectivity -/

theorem inc_perm_equivariant {n M : ℕ} {G : Subgroup (Perm (Fin n))}
    {B_dom : Fin M → List (Fin n)} (hB : IsSubsetFamily G B_dom)
    {π : Perm (Fin n)} (hπ : π ∈ G) (r : Fin n) :
    let inc : Fin n → List (Fin M) := fun x => (List.finRange M).filter fun y => decide (x ∈ B_dom y)
    canonFinList (inc (π r)) = canonFinList ((inc r).map (permOnSubsetFamily B_dom π)) := by
  intro inc
  rw [canonFinList_eq_iff]
  ext y
  simp only [inc, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq, List.mem_map]
  set σ := permOnSubsetFamily B_dom π
  have hmem : ∀ z : Fin M, π r ∈ B_dom (σ z) ↔ r ∈ B_dom z := fun z => by
    have hset := permOnSubsetFamily_apply hB hπ z
    have h := congrArg (π r ∈ ·) hset
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, List.mem_toFinset] at h
    rw [← h]
    exact ⟨fun ⟨a, ha, har⟩ => (π.injective har) ▸ ha, fun hr => ⟨r, hr, rfl⟩⟩
  constructor
  · intro hr
    refine ⟨σ⁻¹ y, ?_, σ.apply_symm_apply y⟩
    have := hmem (σ⁻¹ y)
    change π r ∈ B_dom (σ (σ.symm y)) ↔ r ∈ B_dom (σ⁻¹ y) at this
    rw [σ.apply_symm_apply] at this
    exact this.1 hr
  · rintro ⟨z, hz, rfl⟩
    exact (hmem z).2 hz

theorem liftPermViaInc?_spec {n M : ℕ} {G : Subgroup (Perm (Fin n))}
    {B_dom : Fin M → List (Fin n)} (hB : IsSubsetFamily G B_dom)
    (hinc_nd : ((List.finRange n).map fun r =>
      canonFinList ((List.finRange M).filter fun y => decide (r ∈ B_dom y))).Nodup) :
    let inc : Fin n → List (Fin M) := fun x => (List.finRange M).filter fun y => decide (x ∈ B_dom y)
    (∀ π₁ ∈ G, ∀ π₂ ∈ G, permOnSubsetFamily B_dom π₁ = permOnSubsetFamily B_dom π₂ → π₁ = π₂) ∧
    (∀ π ∈ G, liftPermViaInc? inc (permOnSubsetFamily B_dom π) = some π) := by
  intro inc
  have hinc_inj : Function.Injective (fun r : Fin n => canonFinList (inc r)) := fun a b h =>
    (List.nodup_map_iff_inj_on (List.nodup_finRange n)).1 hinc_nd a (List.mem_finRange a)
      b (List.mem_finRange b) h
  refine ⟨fun π₁ hπ₁ π₂ hπ₂ heq => Equiv.ext fun r => hinc_inj ?_, fun π hπ => ?_⟩
  · dsimp only; rw [inc_perm_equivariant hB hπ₁ r, inc_perm_equivariant hB hπ₂ r, heq]
  · let σ := permOnSubsetFamily B_dom π
    let push : Fin n → Option (Fin n) := fun r =>
      (List.finRange n).find? fun r' => canonFinList (inc r') == canonFinList ((inc r).map σ)
    have hpush : ∀ r : Fin n, push r = some (π r) := fun r => by
      dsimp only [push]
      rcases hf : (List.finRange n).find? fun r' =>
          canonFinList (inc r') == canonFinList ((inc r).map σ) with _ | r'
      · exfalso
        have hnone := List.find?_eq_none.1 hf (π r) (List.mem_finRange (π r))
        exact hnone (beq_iff_eq.2 (inc_perm_equivariant hB hπ r))
      · have hsome := beq_iff_eq.1 (List.find?_some
          (p := fun r' => canonFinList (inc r') == canonFinList ((inc r).map σ)) hf)
        congr 1
        exact hinc_inj (hsome.trans (inc_perm_equivariant hB hπ r).symm)
    have hno_none : ((List.finRange n).map push).any Option.isNone = false := by
      rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
      rintro ⟨x, hx, hnone⟩
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 hx
      rw [hpush r] at hnone; cases hnone
    have hf_eq : (fun r => (push r).getD r) = (π : Fin n → Fin n) := funext fun r => by
      rw [hpush r]; rfl
    have hnd_f : ((List.finRange n).map (fun r => (push r).getD r)).Nodup := by
      rw [hf_eq]
      exact (List.nodup_map_iff_inj_on (List.nodup_finRange n)).2 fun a _ b _ h => π.injective h
    unfold liftPermViaInc?
    change (if ((List.finRange n).map push).any Option.isNone then none
      else if ((List.finRange n).map (fun r => (push r).getD r)).Nodup then
        some (Geometry.permOfFun (fun r => (push r).getD r))
      else none) = some π
    simp only [hno_none, Bool.false_eq_true, ↓reduceIte, hnd_f]
    congr 1
    apply Equiv.ext; intro r
    rw [show Geometry.permOfFun (fun x => (push x).getD x) = Geometry.permOfFun (π : Fin n → Fin n) by rw [hf_eq]]
    exact Geometry.permOfFun_apply (f := (π : Fin n → Fin n)) π.injective r

/-! ## 3. Cross-ratio `activeAuts` characterization and exact generation of `H_M` -/

/-- Exact generation of `H_M` (`PSp ≤ tr G.ι H_M ≤ PGammaSp`) by symplectic transvections and
the active field automorphisms recovered from the collinear cross-ratio 4-tuple orbit `O₄`. -/
theorem genGroup_gensM_eq {n M : ℕ} {perp : Fin M → Fin M → Bool}
    {line : Fin M → Fin M → Fin M → Bool} {S : SympSpaceData M}
    (G : VerifiedSympGeom n M perp line S) {H_M : Subgroup (Perm (Fin M))}
    (hPSp : PSp (GaloisField 2 G.f_S) (Fin (2 * S.m) → GaloisField 2 G.f_S)
        (stdSympEven (GaloisField 2 G.f_S) S.m) ≤ tr G.ι H_M)
    (hPGSp : tr G.ι H_M ≤ PGammaSp (GaloisField 2 G.f_S) (Fin (2 * S.m) → GaloisField 2 G.f_S)
        (stdSympEven (GaloisField 2 G.f_S) S.m)) :
    let (g0, auts) := findFieldAuts S
    let wOf : Fin S.q → Fin M := fun c =>
      findPointOfVec S fun k => if k.1 = 0 then S.oneQ else if k.1 = 1 then c else S.zeroQ
    let w1 := wOf S.oneQ
    let wg0 := wOf g0
    (∃ ω₀ : Fin 4 ↪ Fin M, ω₀ 0 = S.p0 ∧ ω₀ 1 = S.q0 ∧ ω₀ 2 = w1 ∧ ω₀ 3 = wg0) ∧
    ∀ O₄ : List (Fin 4 ↪ Fin M),
      (∃ ω ∈ O₄, ω 0 = S.p0 ∧ ω 1 = S.q0 ∧ ω 2 = w1 ∧ ω 3 = wg0) →
      (∀ ω₁ ∈ O₄, ∀ ω₂ : Fin 4 ↪ Fin M, ω₂ ∈ O₄ ↔ ∃ h ∈ H_M, ω₁.trans h.toEmbedding = ω₂) →
      let activeAuts := auts.filter fun σ =>
        O₄.any fun ω => ω 0 == S.p0 && ω 1 == S.q0 && ω 2 == w1 && ω 3 == wOf (σ g0)
      let transvM := (List.finRange M).flatMap fun y =>
        ((List.finRange S.q).filter fun c => c != S.zeroQ).map fun c => sympTransvOnM S y c
      let frobM := activeAuts.map fun σ => frobOnM S σ
      genGroup (transvM ++ frobM) = H_M := by
  classical
  let _ := G.instField
  let _ := G.instCharP
  let K₀ := GaloisField 2 G.f_S
  let V₀ := Fin (2 * S.m) → K₀
  let B₀ := stdSympEven K₀ S.m
  let _ : Nontrivial V₀ := nontrivialVecEven (by have := G.hm_S; omega)
  obtain ⟨hg0_0, hg0_1, hauts_ok, hauts_uniq, hauts_surj⟩ := findFieldAuts_spec G
  set g0 := (findFieldAuts S).1
  set auts := (findFieldAuts S).2
  have hm5 : 5 ≤ S.m := G.hm_S
  let wOf : Fin S.q → Fin M := fun c =>
    findPointOfVec S fun k => if k.1 = 0 then S.oneQ else if k.1 = 1 then c else S.zeroQ
  let wVec : Fin S.q → V₀ := fun c k =>
    if k.1 = 0 then (1 : K₀) else if k.1 = 1 then (G.eF ⟨c⟩ : K₀) else 0
  have hwVec_nz : ∀ c : Fin S.q, wVec c ≠ 0 := fun c h0 =>
    (one_ne_zero : (1 : K₀) ≠ 0) (congrFun h0 ⟨0, by omega⟩)
  have hwOf_spec : ∀ c : Fin S.q, G.ι (wOf c) = Projectivization.mk K₀ (wVec c) (hwVec_nz c) := by
    intro c
    have hnz : ∃ k : Fin (2 * S.m), (if k.1 = 0 then S.oneQ else if k.1 = 1 then c else S.zeroQ) ≠ S.zeroQ :=
      ⟨⟨0, by omega⟩, by simp [G.h01.symm]⟩
    have h1 := G.hfind _ hnz
    rw [h1]
    exact (Projectivization.mk_eq_mk_iff K₀ _ _ _ _).2 ⟨1, by
      rw [one_smul]; ext k; dsimp [wVec]; split_ifs <;> [exact G.honeQ.symm; rfl; exact G.hzeroQ.symm]⟩
  have hp0_ne_q0 : S.p0 ≠ S.q0 := fun h => by
    have hmk := (congrArg G.ι h).symm.trans G.hp0 |>.symm.trans G.hq0
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K₀ _ _ _ _).1 hmk
    have h0 := congrFun hc ⟨0, by omega⟩; simp at h0
  have hp0_ne_w : ∀ c : Fin S.q, c ≠ S.zeroQ → S.p0 ≠ wOf c := fun c hc0 h => by
    have hmk := (G.hp0.symm.trans (congrArg G.ι h)).trans (hwOf_spec c)
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff K₀ _ _ _ _).1 hmk
    have h1 := congrFun hu ⟨1, by omega⟩
    simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, wVec, show (1 : ℕ) ≠ 0 by omega,
      ↓reduceIte] at h1
    exact (mul_eq_zero.1 h1).elim u.ne_zero
      (fun h0 => hc0 (congrArg FinF.val (G.eF.injective (h0.trans G.hzeroQ.symm))))
  have hq0_ne_w : ∀ c : Fin S.q, S.q0 ≠ wOf c := fun c h => by
    have hmk := (G.hq0.symm.trans (congrArg G.ι h)).trans (hwOf_spec c)
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff K₀ _ _ _ _).1 hmk
    have h0 := congrFun hu ⟨0, by omega⟩
    simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, wVec, ↓reduceIte, mul_one,
      show (0 : ℕ) ≠ 1 by omega] at h0
    exact u.ne_zero h0
  have hw_inj : ∀ c₁ c₂ : Fin S.q, wOf c₁ = wOf c₂ → c₁ = c₂ := fun c₁ c₂ h => by
    have hmk := ((hwOf_spec c₁).symm.trans (congrArg G.ι h)).trans (hwOf_spec c₂)
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff K₀ _ _ _ _).1 hmk
    have h0 := congrFun hu ⟨0, by omega⟩
    have h1 := congrFun hu ⟨1, by omega⟩
    change (u : K₀) * wVec c₂ ⟨0, by omega⟩ = wVec c₁ ⟨0, by omega⟩ at h0
    change (u : K₀) * wVec c₂ ⟨1, by omega⟩ = wVec c₁ ⟨1, by omega⟩ at h1
    simp only [wVec, ↓reduceIte, mul_one, show (1 : ℕ) ≠ 0 by omega] at h0 h1
    rw [h0, one_mul] at h1
    exact congrArg FinF.val (G.eF.injective h1.symm)
  let ω₀ : Fin 4 ↪ Fin M :=
    ⟨![S.p0, S.q0, wOf S.oneQ, wOf g0], fun i j h => by
      fin_cases i <;> fin_cases j <;> try rfl
      · exact absurd h hp0_ne_q0
      · exact absurd h (hp0_ne_w S.oneQ G.h01.symm)
      · exact absurd h (hp0_ne_w g0 hg0_0)
      · exact absurd h.symm hp0_ne_q0
      · exact absurd h (hq0_ne_w S.oneQ)
      · exact absurd h (hq0_ne_w g0)
      · exact absurd h.symm (hp0_ne_w S.oneQ G.h01.symm)
      · exact absurd h.symm (hq0_ne_w S.oneQ)
      · exact absurd (hw_inj _ _ h).symm hg0_1
      · exact absurd h.symm (hp0_ne_w g0 hg0_0)
      · exact absurd h.symm (hq0_ne_w g0)
      · exact absurd (hw_inj _ _ h) hg0_1⟩
  refine ⟨⟨ω₀, rfl, rfl, rfl, rfl⟩, fun O₄ hO₄_has hO₄_orb => ?_⟩
  have hω₀_mem : ω₀ ∈ O₄ := by
    obtain ⟨ω₁, hω₁, h0, h1, h2, h3⟩ := hO₄_has
    have hω_eq : ω₁ = ω₀ := by
      apply Function.Embedding.ext; intro i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    rwa [← hω_eq]
  -- Helper: split any `π ∈ PGammaSp` into `(projHom frob τ') * (projHom s)` with `s ∈ Sp`.
  have hsplit_pgsp : ∀ π ∈ PGammaSp K₀ V₀ B₀,
      ∃ (τ' : K₀ ≃+* K₀) (s : Perm V₀) (hs : s ∈ Sp K₀ V₀ B₀),
        π = projHom K₀ V₀ ⟨frobPermG5 (2 * S.m) τ', GammaSp_le_GammaL B₀ (frobPermG5_mem_gammaSp S.m τ')⟩ *
            projHom K₀ V₀ ⟨s, GLV_le_GammaL K₀ V₀ (Sp_le_GLV K₀ V₀ B₀ hs)⟩ := by
    rintro π ⟨g, hgSp, hπg⟩
    have hπ_proj : π = projHom K₀ V₀ ⟨g, GammaSp_le_GammaL B₀ hgSp⟩ := by
      apply Equiv.ext; intro P
      rw [← Projectivization.mk_rep P]
      obtain ⟨hv', hP⟩ := hπg P.rep P.rep_ne_zero
      rw [hP]
      exact (projPerm_mk ⟨g, GammaSp_le_GammaL B₀ hgSp⟩ P.rep P.rep_ne_zero hv').symm
    obtain ⟨τ', s, hs, hfac⟩ := char2_gammaSp_eq_frob_mul_sp_of (by omega : 1 ≤ S.m) hgSp
    exact ⟨τ', s, hs, hπ_proj.trans hfac⟩
  have hsp_proj_mem : ∀ (s : Perm V₀) (hs : s ∈ Sp K₀ V₀ B₀),
      projHom K₀ V₀ ⟨s, GLV_le_GammaL K₀ V₀ (Sp_le_GLV K₀ V₀ B₀ hs)⟩ ∈ PSp K₀ V₀ B₀ := by
    intro s hs
    let gs : GammaL K₀ V₀ := ⟨s, GLV_le_GammaL K₀ V₀ (Sp_le_GLV K₀ V₀ B₀ hs)⟩
    exact ⟨s, hs, fun v hv => ⟨GammaL_apply_ne_zero gs hv, projPerm_mk gs v hv (GammaL_apply_ne_zero gs hv)⟩⟩
  -- Key equivalence: `σ ∈ activeAuts ↔ frobOnM S σ ∈ H_M`.
  have hact_iff : ∀ σ ∈ auts,
      (O₄.any fun ω => ω 0 == S.p0 && ω 1 == S.q0 && ω 2 == wOf S.oneQ && ω 3 == wOf (σ g0)) = true ↔
        frobOnM S σ ∈ H_M := by
    intro σ hσ
    obtain ⟨τ, hτ, hfrob_proj⟩ := frobOnM_spec G σ (hauts_ok σ hσ)
    let gFrob : GammaL K₀ V₀ := ⟨frobPermG5 (2 * S.m) τ, GammaSp_le_GammaL B₀ (frobPermG5_mem_gammaSp S.m τ)⟩
    have hfrob_pt : ∀ x : Fin M, G.ι (frobOnM S σ x) = projHom K₀ V₀ gFrob (G.ι x) := fun x => by
      have := Equiv.congr_fun hfrob_proj (G.ι x)
      simpa [Equiv.permCongr_apply, gFrob] using this
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨ω, hω, ⟨⟨h0, h1⟩, h2⟩, h3⟩
      obtain ⟨h, hhH, hh_eq⟩ := (hO₄_orb ω₀ hω₀_mem ω).1 hω
      let π : Perm (ℙ K₀ V₀) := Equiv.permCongr G.ι h
      have hπ_tr : π ∈ tr G.ι H_M := ⟨h, hhH, rfl⟩
      obtain ⟨τ', s, hs_sp, hπ_eq⟩ := hsplit_pgsp π (hPGSp hπ_tr)
      have hs_sp' : s ∈ Sp K₀ V₀ B₀ := hs_sp
      obtain ⟨Ls, _, hLs_eq⟩ := hs_sp
      have hLs : ∀ v, Ls v = s v := fun v => congrFun (congrArg DFunLike.coe hLs_eq) v
      let Φ : V₀ → V₀ := fun v j => τ' (Ls v j)
      have hπ_mk : ∀ (v : V₀) (hv : v ≠ 0),
          ∃ hΦ : Φ v ≠ 0, π (Projectivization.mk K₀ v hv) = Projectivization.mk K₀ (Φ v) hΦ := by
        intro v hv
        have hLsv : Ls v ≠ 0 := Ls.map_ne_zero_iff.2 hv
        have hΦnz : Φ v ≠ 0 := fun h0' => hLsv (funext fun j =>
          τ'.injective (by change τ' (Ls v j) = τ' 0; rw [map_zero]; exact congrFun h0' j))
        refine ⟨hΦnz, ?_⟩
        let gs : GammaL K₀ V₀ := ⟨s, GLV_le_GammaL K₀ V₀ (Sp_le_GLV K₀ V₀ B₀ hs_sp')⟩
        let gτ' : GammaL K₀ V₀ := ⟨frobPermG5 (2 * S.m) τ', GammaSp_le_GammaL B₀ (frobPermG5_mem_gammaSp S.m τ')⟩
        rw [hπ_eq, Perm.mul_apply]
        have hs_mk : projHom K₀ V₀ gs (Projectivization.mk K₀ v hv) =
            Projectivization.mk K₀ (Ls v) hLsv := by
          rw [show projHom K₀ V₀ gs = projPerm gs from rfl,
            projPerm_mk gs v hv (GammaL_apply_ne_zero gs hv)]
          exact (Projectivization.mk_eq_mk_iff K₀ _ _ _ _).2 ⟨1, by rw [one_smul, hLs v]⟩
        rw [hs_mk, show projHom K₀ V₀ gτ' = projPerm gτ' from rfl,
          projPerm_mk gτ' (Ls v) hLsv (GammaL_apply_ne_zero gτ' hLsv)]
        rfl
      have hπ_pt : ∀ x : Fin M, π (G.ι x) = G.ι (h x) := fun x => by simp [π, Equiv.permCongr_apply]
      have hh0 : h S.p0 = S.p0 := by
        have := congrArg (fun f : Fin 4 ↪ Fin M => f 0) hh_eq; change h S.p0 = ω 0 at this; rwa [h0] at this
      have hh1 : h S.q0 = S.q0 := by
        have := congrArg (fun f : Fin 4 ↪ Fin M => f 1) hh_eq; change h S.q0 = ω 1 at this; rwa [h1] at this
      have hh2 : h (wOf S.oneQ) = wOf S.oneQ := by
        have := congrArg (fun f : Fin 4 ↪ Fin M => f 2) hh_eq; change h (wOf S.oneQ) = ω 2 at this; rwa [h2] at this
      have hh3 : h (wOf g0) = wOf (σ g0) := by
        have := congrArg (fun f : Fin 4 ↪ Fin M => f 3) hh_eq; change h (wOf g0) = ω 3 at this; rwa [h3] at this
      let e0 : V₀ := fun k => if k.1 = 0 then 1 else 0
      let e1 : V₀ := fun k => if k.1 = 1 then 1 else 0
      have he0 : e0 ≠ 0 := fun h0' => (one_ne_zero : (1 : K₀) ≠ 0) (congrFun h0' ⟨0, by omega⟩)
      have he1 : e1 ≠ 0 := fun h0' => (one_ne_zero : (1 : K₀) ≠ 0) (congrFun h0' ⟨1, by omega⟩)
      obtain ⟨hΦ0, hπ0⟩ := hπ_mk e0 he0
      obtain ⟨hΦ1, hπ1⟩ := hπ_mk e1 he1
      obtain ⟨c0, hc0⟩ := (Projectivization.mk_eq_mk_iff K₀ _ _ hΦ0 he0).1
        (by rw [← hπ0, ← G.hp0, hπ_pt, hh0, G.hp0])
      obtain ⟨c1, hc1⟩ := (Projectivization.mk_eq_mk_iff K₀ _ _ hΦ1 he1).1
        (by rw [← hπ1, ← G.hq0, hπ_pt, hh1, G.hq0])
      have hΦ_add : ∀ u v : V₀, Φ (u + v) = Φ u + Φ v := fun u v => by
        ext j; change τ' ((Ls (u + v)) j) = τ' (Ls u j) + τ' (Ls v j)
        rw [map_add]; exact map_add τ' (Ls u j) (Ls v j)
      have hΦ_smul : ∀ (a : K₀) (v : V₀), Φ (a • v) = τ' a • Φ v := fun a v => by
        ext j; change τ' ((Ls (a • v)) j) = τ' a * τ' (Ls v j)
        rw [map_smul]; exact map_mul τ' a (Ls v j)
      have hw1_eq : wVec S.oneQ = e0 + e1 := by
        ext k; change wVec S.oneQ k = e0 k + e1 k; dsimp [wVec, e0, e1]; by_cases h0' : k.1 = 0
        · simp [h0']
        · by_cases h1' : k.1 = 1 <;> simp [h0', h1', G.honeQ]
      obtain ⟨hΦw1, hπw1⟩ := hπ_mk (wVec S.oneQ) (hwVec_nz S.oneQ)
      obtain ⟨c2, hc2⟩ := (Projectivization.mk_eq_mk_iff K₀ _ _ hΦw1 (hwVec_nz S.oneQ)).1
        (by rw [← hπw1, ← hwOf_spec S.oneQ, hπ_pt, hh2, hwOf_spec S.oneQ])
      have hc01 : (c0 : K₀) = (c1 : K₀) := by
        have hcomb : Φ (wVec S.oneQ) = (c0 : K₀) • e0 + (c1 : K₀) • e1 := by
          rw [hw1_eq, hΦ_add, ← hc0, ← hc1, Units.smul_def, Units.smul_def]
        have h0' := congrFun (hc2.trans hcomb) ⟨0, by omega⟩
        have h1' := congrFun (hc2.trans hcomb) ⟨1, by omega⟩
        change (c2 : K₀) * wVec S.oneQ ⟨0, by omega⟩ = (c0 : K₀) * e0 ⟨0, by omega⟩ + (c1 : K₀) * e1 ⟨0, by omega⟩ at h0'
        change (c2 : K₀) * wVec S.oneQ ⟨1, by omega⟩ = (c0 : K₀) * e0 ⟨1, by omega⟩ + (c1 : K₀) * e1 ⟨1, by omega⟩ at h1'
        simp [wVec, e0, e1, G.honeQ] at h0' h1'
        exact h0'.symm.trans h1'
      have hwg0_eq : wVec g0 = e0 + (G.eF ⟨g0⟩ : K₀) • e1 := by
        ext k; change wVec g0 k = e0 k + (G.eF ⟨g0⟩ : K₀) * e1 k; dsimp [wVec, e0, e1]; by_cases h0' : k.1 = 0
        · simp [h0']
        · by_cases h1' : k.1 = 1 <;> simp [h0', h1']
      obtain ⟨hΦg0, hπg0⟩ := hπ_mk (wVec g0) (hwVec_nz g0)
      obtain ⟨c3, hc3⟩ := (Projectivization.mk_eq_mk_iff K₀ _ _ hΦg0 (hwVec_nz (σ g0))).1
        (by rw [← hπg0, ← hwOf_spec g0, hπ_pt, hh3, hwOf_spec (σ g0)])
      have hτ_eq_g0 : τ' (G.eF ⟨g0⟩) = τ (G.eF ⟨g0⟩) := by
        have hcomb : Φ (wVec g0) = (c0 : K₀) • e0 + (τ' (G.eF ⟨g0⟩) * (c1 : K₀)) • e1 := by
          rw [hwg0_eq, hΦ_add, hΦ_smul, ← hc0, ← hc1, Units.smul_def, Units.smul_def, smul_smul]
        have h0' := congrFun (hc3.trans hcomb) ⟨0, by omega⟩
        have h1' := congrFun (hc3.trans hcomb) ⟨1, by omega⟩
        change (c3 : K₀) * wVec (σ g0) ⟨0, by omega⟩ =
          (c0 : K₀) * e0 ⟨0, by omega⟩ + (τ' (G.eF ⟨g0⟩) * (c1 : K₀)) * e1 ⟨0, by omega⟩ at h0'
        change (c3 : K₀) * wVec (σ g0) ⟨1, by omega⟩ =
          (c0 : K₀) * e0 ⟨1, by omega⟩ + (τ' (G.eF ⟨g0⟩) * (c1 : K₀)) * e1 ⟨1, by omega⟩ at h1'
        simp [wVec, e0, e1, hτ g0] at h0' h1'
        rw [← hc01, h0'] at h1'
        exact (mul_left_cancel₀ c0.ne_zero (h1'.trans (mul_comm _ _))).symm
      have hτ_eq : τ' = τ := hauts_uniq τ' τ hτ_eq_g0
      have hfrob_in_tr : projHom K₀ V₀ gFrob ∈ tr G.ι H_M := by
        have heq : projHom K₀ V₀ gFrob = π *
            (projHom K₀ V₀ ⟨s, GLV_le_GammaL K₀ V₀ (Sp_le_GLV K₀ V₀ B₀ hs_sp')⟩)⁻¹ := by
          rw [hπ_eq, hτ_eq, mul_inv_cancel_right]
        rw [heq]
        exact (tr G.ι H_M).mul_mem hπ_tr ((tr G.ι H_M).inv_mem (hPSp (hsp_proj_mem s hs_sp')))
      obtain ⟨h', hh'H, hh'_eq⟩ := hfrob_in_tr
      have hfrob_eq_h' : frobOnM S σ = h' := by
        apply Equiv.ext; intro x; apply G.ι.injective
        rw [hfrob_pt x]
        have := Equiv.congr_fun hh'_eq (G.ι x)
        simpa [Equiv.permCongr_apply] using this.symm
      rwa [hfrob_eq_h']
    · intro hfrobH
      let ω : Fin 4 ↪ Fin M := ω₀.trans (frobOnM S σ).toEmbedding
      have hω_mem : ω ∈ O₄ := (hO₄_orb ω₀ hω₀_mem ω).2 ⟨frobOnM S σ, hfrobH, rfl⟩
      have he0' : (fun k : Fin (2 * S.m) => if k.1 = 0 then (1 : K₀) else 0) ≠ 0 := fun h0' => by
        have := congrFun h0' ⟨0, by omega⟩; simp at this
      have he1' : (fun k : Fin (2 * S.m) => if k.1 = 1 then (1 : K₀) else 0) ≠ 0 := fun h0' => by
        have := congrFun h0' ⟨1, by omega⟩; simp at this
      have hfp : frobOnM S σ S.p0 = S.p0 := G.ι.injective (by
        rw [hfrob_pt, G.hp0, show projHom K₀ V₀ gFrob = projPerm gFrob from rfl,
          projPerm_mk gFrob _ he0' (GammaL_apply_ne_zero gFrob he0')]
        exact (Projectivization.mk_eq_mk_iff K₀ _ _ _ _).2 ⟨1, by
          rw [one_smul]; ext k; change (if k.1 = 0 then (1 : K₀) else 0) = τ (if k.1 = 0 then 1 else 0)
          split_ifs <;> simp⟩)
      have hfq : frobOnM S σ S.q0 = S.q0 := G.ι.injective (by
        rw [hfrob_pt, G.hq0, show projHom K₀ V₀ gFrob = projPerm gFrob from rfl,
          projPerm_mk gFrob _ he1' (GammaL_apply_ne_zero gFrob he1')]
        exact (Projectivization.mk_eq_mk_iff K₀ _ _ _ _).2 ⟨1, by
          rw [one_smul]; ext k; change (if k.1 = 1 then (1 : K₀) else 0) = τ (if k.1 = 1 then 1 else 0)
          split_ifs <;> simp⟩)
      have hfw : ∀ c : Fin S.q, frobOnM S σ (wOf c) = wOf (σ c) := fun c => G.ι.injective (by
        rw [hfrob_pt, hwOf_spec c, hwOf_spec (σ c), show projHom K₀ V₀ gFrob = projPerm gFrob from rfl,
          projPerm_mk gFrob _ (hwVec_nz c) (GammaL_apply_ne_zero gFrob (hwVec_nz c))]
        exact (Projectivization.mk_eq_mk_iff K₀ _ _ _ _).2 ⟨1, by
          rw [one_smul]; ext k; change wVec (σ c) k = τ (wVec c k); dsimp [wVec]; split_ifs <;> simp [hτ c]⟩)
      have hσ1 : σ S.oneQ = S.oneQ := congrArg FinF.val
        (G.eF.injective (show G.eF ⟨σ S.oneQ⟩ = G.eF ⟨S.oneQ⟩ by
          rw [hτ S.oneQ, G.honeQ, map_one]))
      refine ⟨ω, hω_mem, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact hfp
      · exact hfq
      · change frobOnM S σ (wOf S.oneQ) = wOf S.oneQ
        rw [hfw S.oneQ, hσ1]
      · exact hfw g0
  let activeAuts := auts.filter fun σ =>
    O₄.any fun ω => ω 0 == S.p0 && ω 1 == S.q0 && ω 2 == wOf S.oneQ && ω 3 == wOf (σ g0)
  let transvM := (List.finRange M).flatMap fun y =>
    ((List.finRange S.q).filter fun c => c != S.zeroQ).map fun c => sympTransvOnM S y c
  let frobM := activeAuts.map fun σ => frobOnM S σ
  have htransv_map : (genGroup transvM).map (Equiv.permCongrHom G.ι).toMonoidHom = PSp K₀ V₀ B₀ :=
    sympTransvOnM_gen_PSp G
  have htransv_le_H : genGroup transvM ≤ H_M := by
    intro g hg
    have hmem : Equiv.permCongrHom G.ι g ∈ tr G.ι H_M := hPSp (htransv_map ▸ ⟨g, hg, rfl⟩)
    obtain ⟨h, hhH, hh_eq⟩ := hmem
    have : g = h := (Equiv.permCongr G.ι).injective hh_eq.symm
    rwa [this]
  apply le_antisymm
  · rw [genGroup, Subgroup.closure_le]
    rintro g hg
    simp only [Set.mem_ofPred_eq, List.mem_append] at hg
    rcases hg with hg | hg
    · exact htransv_le_H (Subgroup.subset_closure hg)
    · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hg
      obtain ⟨hσ_in, hσ_act⟩ := List.mem_filter.1 hσ
      exact (hact_iff σ hσ_in).1 hσ_act
  · intro h hhH
    let π : Perm (ℙ K₀ V₀) := Equiv.permCongr G.ι h
    have hπ_tr : π ∈ tr G.ι H_M := ⟨h, hhH, rfl⟩
    obtain ⟨τ, s, hs_sp, hπ_eq⟩ := hsplit_pgsp π (hPGSp hπ_tr)
    obtain ⟨σ, hσ_in, hσ_τ⟩ := hauts_surj τ
    obtain ⟨τ₁, hτ₁, hfrob_proj⟩ := frobOnM_spec G σ (hauts_ok σ hσ_in)
    have hτ_eq : τ₁ = τ := hauts_uniq τ₁ τ (by rw [← hτ₁ g0, hσ_τ g0])
    subst hτ_eq
    let gFrob : GammaL K₀ V₀ := ⟨frobPermG5 (2 * S.m) τ₁, GammaSp_le_GammaL B₀ (frobPermG5_mem_gammaSp S.m τ₁)⟩
    have hfrob_tr : projHom K₀ V₀ gFrob ∈ tr G.ι H_M := by
      have heq : projHom K₀ V₀ gFrob = π *
          (projHom K₀ V₀ ⟨s, GLV_le_GammaL K₀ V₀ (Sp_le_GLV K₀ V₀ B₀ hs_sp)⟩)⁻¹ := by
        rw [hπ_eq, mul_inv_cancel_right]
      rw [heq]; exact (tr G.ι H_M).mul_mem hπ_tr ((tr G.ι H_M).inv_mem (hPSp (hsp_proj_mem s hs_sp)))
    have hfrob_in_H : frobOnM S σ ∈ H_M := by
      obtain ⟨h', hh'H, hh'_eq⟩ := hfrob_tr
      have : frobOnM S σ = h' := (Equiv.permCongr G.ι).injective (hfrob_proj.trans hh'_eq.symm)
      rwa [this]
    have hσ_act : σ ∈ activeAuts := List.mem_filter.2 ⟨hσ_in, (hact_iff σ hσ_in).2 hfrob_in_H⟩
    have hfrob_mem : frobOnM S σ ∈ genGroup (transvM ++ frobM) :=
      Subgroup.subset_closure (List.mem_append_right _ (List.mem_map.2 ⟨σ, hσ_act, rfl⟩))
    have hs_mem_tr : projHom K₀ V₀ ⟨s, GLV_le_GammaL K₀ V₀ (Sp_le_GLV K₀ V₀ B₀ hs_sp)⟩ ∈
        (genGroup transvM).map (Equiv.permCongrHom G.ι).toMonoidHom := by
      rw [htransv_map]; exact hsp_proj_mem s hs_sp
    obtain ⟨hsM, hhsM_gen, hhsM_eq⟩ := hs_mem_tr
    have hhsM_mem : hsM ∈ genGroup (transvM ++ frobM) :=
      (Subgroup.closure_mono fun x hx => List.mem_append_left _ hx) hhsM_gen
    have hh_prod : h = frobOnM S σ * hsM := by
      apply (Equiv.permCongr G.ι).injective
      change Equiv.permCongrHom G.ι h = Equiv.permCongrHom G.ι (frobOnM S σ * hsM)
      change Equiv.permCongrHom G.ι hsM = _ at hhsM_eq
      rw [map_mul, hfrob_proj, hhsM_eq, ← hπ_eq]; rfl
    rw [hh_prod]
    exact (genGroup _).mul_mem hfrob_mem hhsM_mem

/-! ## 4. Soundness (`tryG5SpaceP_sound` and `f2Q_G5BranchP_sound`) -/

/-- Shared sandwich lemma: given `VerifiedSympGeom`, `H_M` preprimitive, `|H_M| > M^8`, and
`H_M`-invariance of `perp` and `line`, we obtain `PSp ≤ tr G.ι H_M ≤ PGammaSp`. -/
private theorem tr_HM_sandwich {n M : ℕ} {perp : Fin M → Fin M → Bool}
    {line : Fin M → Fin M → Fin M → Bool} {S : SympSpaceData M}
    (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    (G : VerifiedSympGeom n M perp line S) {H_M : Subgroup (Perm (Fin M))}
    (hperp_inv : ∀ h ∈ H_M, ∀ u v, perp (h u) (h v) = perp u v)
    (hline_inv : ∀ h ∈ H_M, ∀ x y z, line (h x) (h y) (h z) = line x y z)
    (hHM_prim : IsPreprimitive H_M (Fin M))
    (hHM_big : M ^ 8 < Nat.card H_M) :
    let K₀ := GaloisField 2 G.f_S
    let V₀ := Fin (2 * S.m) → K₀
    let B₀ := stdSympEven K₀ S.m
    PSp K₀ V₀ B₀ ≤ tr G.ι H_M ∧ tr G.ι H_M ≤ PGammaSp K₀ V₀ B₀ := by
  classical
  let K₀ := GaloisField 2 G.f_S
  let _ : Fintype K₀ := Fintype.ofFinite K₀
  let V₀ := Fin (2 * S.m) → K₀
  let B₀ := stdSympEven K₀ S.m
  have hm5 : 5 ≤ S.m := G.hm_S
  have htr_PGSp : tr G.ι H_M ≤ PGammaSp K₀ V₀ B₀ := by
    intro τ hτ
    obtain ⟨h, hhH, rfl⟩ := hτ
    have hcol : ∀ p q r : ℙ K₀ V₀, OnLine p q r ↔
        OnLine (Equiv.permCongr G.ι h p) (Equiv.permCongr G.ι h q) (Equiv.permCongr G.ι h r) := by
      intro p q r
      simp only [Equiv.permCongr_apply]
      conv_lhs => rw [← G.ι.apply_symm_apply p, ← G.ι.apply_symm_apply q, ← G.ι.apply_symm_apply r]
      rw [← G.hline, ← G.hline, hline_inv h hhH]
    have hpg : Equiv.permCongr G.ι h ∈ PGammaL K₀ V₀ :=
      hLit.ftpgProjective K₀ (2 * S.m) (by omega) _ hcol
    obtain ⟨gV, hgVL, hτg⟩ := hpg
    have hv_ne : ∃ e₀ f₀ : V₀, B₀ e₀ f₀ = 1 :=
      ⟨Pi.single ⟨0, by omega⟩ 1, Pi.single ⟨1, by omega⟩ 1, by
        simp only [B₀, stdSympEven, LinearMap.mk₂_apply]
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin S.m)]
        · simp
        · intro i _ hi
          have h0 : (⟨2 * i.1, by omega⟩ : Fin (2 * S.m)) ≠ ⟨0, by omega⟩ := fun h =>
            hi (Fin.ext (by simp only [Fin.mk.injEq] at h; change i.1 = 0; omega))
          have h1 : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * S.m)) ≠ ⟨0, by omega⟩ := fun h => by
            simp only [Fin.mk.injEq] at h; omega
          simp [Pi.single_apply, h0, h1]
        · intro h; exact absurd (Finset.mem_univ _) h⟩
    have hgV_perp : ∀ x y : V₀, B₀ x y = 0 ↔ B₀ (gV x) (gV y) = 0 := by
      intro x y
      by_cases hx : x = 0
      · subst hx; have hg0 : gV 0 = 0 := GammaL_map_zero K₀ V₀ hgVL; simp [hg0]
      · by_cases hy : y = 0
        · subst hy; have hg0 : gV 0 = 0 := GammaL_map_zero K₀ V₀ hgVL; simp [hg0]
        · obtain ⟨hgx, hpx⟩ := hτg x hx
          obtain ⟨hgy, hpy⟩ := hτg y hy
          let ix := G.ι.symm (Projectivization.mk K₀ x hx)
          let iy := G.ι.symm (Projectivization.mk K₀ y hy)
          have hix : G.ι ix = Projectivization.mk K₀ x hx := G.ι.apply_symm_apply _
          have hiy : G.ι iy = Projectivization.mk K₀ y hy := G.ι.apply_symm_apply _
          have hhix : G.ι (h ix) = Projectivization.mk K₀ (gV x) hgx := by
            have := hpx; simpa [Equiv.permCongr_apply, ix] using this
          have hhiy : G.ι (h iy) = Projectivization.mk K₀ (gV y) hgy := by
            have := hpy; simpa [Equiv.permCongr_apply, iy] using this
          have hsc : ∀ (u : V₀) (hu : u ≠ 0) (p : ℙ K₀ V₀), p = Projectivization.mk K₀ u hu →
              ∃ c : K₀ˣ, (c : K₀) • u = p.rep := fun u hu p hp => by
            have h1 : Projectivization.mk K₀ p.rep p.rep_ne_zero = Projectivization.mk K₀ u hu :=
              (Projectivization.mk_rep p).trans hp
            exact (Projectivization.mk_eq_mk_iff K₀ p.rep u p.rep_ne_zero hu).1 h1
          obtain ⟨cx, hcx⟩ := hsc x hx (G.ι ix) hix
          obtain ⟨cy, hcy⟩ := hsc y hy (G.ι iy) hiy
          obtain ⟨cx', hcx'⟩ := hsc (gV x) hgx (G.ι (h ix)) hhix
          obtain ⟨cy', hcy'⟩ := hsc (gV y) hgy (G.ι (h iy)) hhiy
          have h1 : B₀ x y = 0 ↔ B₀ (G.ι ix).rep (G.ι iy).rep = 0 := by
            rw [← hcx, ← hcy, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
            simp [cx.ne_zero, cy.ne_zero]
          have h2 : B₀ (gV x) (gV y) = 0 ↔ B₀ (G.ι (h ix)).rep (G.ι (h iy)).rep = 0 := by
            rw [← hcx', ← hcy', LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
            simp [cx'.ne_zero, cy'.ne_zero]
          rw [h1, h2, ← G.hperp ix iy, ← G.hperp (h ix) (h iy), hperp_inv h hhH]
    exact ⟨gV, mem_gammaSp_of_preserves_perp (stdSympEven_isAlt K₀ S.m)
      (stdSympEven_nondeg K₀ S.m) hv_ne hgVL hgV_perp, hτg⟩
  have htr_prim : IsPreprimitive (tr G.ι H_M) (ℙ K₀ V₀) := by
    have : MulAction.IsPretransitive (tr G.ι H_M) (ℙ K₀ V₀) :=
      ⟨fun p q => by
        obtain ⟨⟨h, hh⟩, heq⟩ := MulAction.exists_smul_eq H_M (G.ι.symm p) (G.ι.symm q)
        exact ⟨⟨Equiv.permCongr G.ι h, ⟨h, hh, rfl⟩⟩, by
          change G.ι (h (G.ι.symm p)) = q
          rw [show h (G.ι.symm p) = G.ι.symm q from heq, G.ι.apply_symm_apply]⟩⟩
    refine ⟨fun {Bset} hBset => ?_⟩
    have hpre : MulAction.IsBlock H_M (G.ι ⁻¹' Bset) := by
      rintro ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ hne
      have h1 : (⟨Equiv.permCongr G.ι h₁, ⟨h₁, hh₁, rfl⟩⟩ : tr G.ι H_M) • Bset ≠
          (⟨Equiv.permCongr G.ι h₂, ⟨h₂, hh₂, rfl⟩⟩ : tr G.ι H_M) • Bset := fun heq => hne (by
        ext x
        have hx := Set.ext_iff.1 heq (G.ι x)
        simp only [Set.mem_smul_set, Subgroup.smul_def, Equiv.Perm.smul_def, Equiv.permCongr_apply] at hx ⊢
        constructor
        · rintro ⟨y, hy, rfl⟩
          obtain ⟨p, hp, hpeq⟩ := hx.1 ⟨G.ι y, hy, by simp⟩
          exact ⟨G.ι.symm p, by simpa using hp, G.ι.injective (by simpa using hpeq)⟩
        · rintro ⟨y, hy, rfl⟩
          obtain ⟨p, hp, hpeq⟩ := hx.2 ⟨G.ι y, hy, by simp⟩
          exact ⟨G.ι.symm p, by simpa using hp, G.ι.injective (by simpa using hpeq)⟩)
      have hdisj := hBset h1
      rw [Set.disjoint_left] at hdisj ⊢
      rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, h2⟩
      have h2' : h₂ y₂ = h₁ y₁ := h2
      exact @hdisj (G.ι (h₁ y₁))
        ⟨G.ι y₁, hy₁, by change G.ι (h₁ (G.ι.symm (G.ι y₁))) = G.ι (h₁ y₁); simp⟩
        ⟨G.ι y₂, hy₂, by change G.ι (h₂ (G.ι.symm (G.ι y₂))) = G.ι (h₁ y₁); simp [h2']⟩
    rcases hHM_prim.isTrivialBlock_of_isBlock hpre with hsub | htop
    · left; intro p hp q hq
      exact G.ι.symm.injective (hsub (show G.ι.symm p ∈ G.ι ⁻¹' Bset by simpa using hp)
        (show G.ι.symm q ∈ G.ι ⁻¹' Bset by simpa using hq))
    · right; ext p; simp only [Set.mem_univ, iff_true]
      have := Set.ext_iff.1 htop (G.ι.symm p); simpa using this
  have htr_big : Nat.card (ℙ K₀ V₀) ^ 8 < Nat.card (tr G.ι H_M) := by
    have h1 : Nat.card (ℙ K₀ V₀) = M := by
      rw [Nat.card_congr G.ι.symm, Nat.card_eq_fintype_card, Fintype.card_fin]
    have h2 : Nat.card (tr G.ι H_M) = Nat.card H_M :=
      (Nat.card_congr (Equiv.ofBijective
        (fun h : H_M => (⟨Equiv.permCongr G.ι h.1, ⟨h.1, h.2, rfl⟩⟩ : tr G.ι H_M))
        ⟨fun a b h => Subtype.ext ((Equiv.permCongr G.ι).injective (congrArg Subtype.val h)),
         fun ⟨_, h, hh, rfl⟩ => ⟨⟨h, hh⟩, rfl⟩⟩)).symm
    rw [h1, h2]; exact hHM_big
  exact ⟨psp_le_of_primitive_pgammaSp hPrimLit G.hf_S G.hm_S B₀ (stdSympEven_isAlt K₀ S.m)
    (stdSympEven_nondeg K₀ S.m) (tr G.ι H_M) htr_PGSp htr_prim htr_big, htr_PGSp⟩

/-- Soundness of `tryG5SpaceP`: whenever `tryG5SpaceP` returns `some gens` for a `GalLab`-invariant
verified symplectic polar space with `n^8 < |GalLab f ℓ|`, `genGroup gens = GalLab f ℓ`. -/
theorem tryG5SpaceP_sound {O : GOracle} (hO : Level0Spec O)
    (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hbig : f.natDegree ^ 8 < Nat.card (GalLab f ℓ))
    {M : ℕ} {B_dom : Fin M → List (Fin f.natDegree)}
    {perp : Fin M → Fin M → Bool} {line : Fin M → Fin M → Fin M → Bool}
    {S : SympSpaceData M}
    (hB : IsSubsetFamily (GalLab f ℓ) B_dom)
    (hperp_inv : ∀ π ∈ GalLab f ℓ, ∀ u v, perp (permOnSubsetFamily B_dom π u) (permOnSubsetFamily B_dom π v) = perp u v)
    (hline_inv : ∀ π ∈ GalLab f ℓ, ∀ x y z, line (permOnSubsetFamily B_dom π x) (permOnSubsetFamily B_dom π y)
      (permOnSubsetFamily B_dom π z) = line x y z)
    (hv : verifySympSpaceB f.natDegree M perp line S = true)
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (tryG5SpaceP f a M B_dom S).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  classical
  let inc : Fin f.natDegree → List (Fin M) := fun r =>
    (List.finRange M).filter fun y => decide (r ∈ B_dom y)
  unfold tryG5SpaceP at hrun
  by_cases hinc_nd : ((List.finRange f.natDegree).map fun r => canonFinList (inc r)).Nodup
  swap
  · simp only [inc, decide_eq_false hinc_nd, Bool.not_false, ↓reduceIte, Prog.run_pure'] at hrun
    cases hrun
  simp only [inc, decide_eq_true hinc_nd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
  rw [Prog.run_bind] at hrun
  rcases hres : (subsetFamilyResolventP f a M B_dom).run O with _ | ⟨h_pts, b_pts⟩
  · rw [hres] at hrun; simp at hrun
  rw [hres] at hrun; dsimp only at hrun
  obtain ⟨c, hv_slp, hH, hHm, hHs, hHdeg, hLab, hGal_H⟩ :=
    subsetFamilyResolventP_galois_hom hO hg M B_dom hB hres
  simp only [Prog.run_bind, run_factorQP] at hrun
  by_cases hfac : (ansFactorQ O h_pts).length = 1
  swap
  · simp only [bne_iff_ne, ne_eq, hfac, not_false_eq_true, ↓reduceIte, Prog.run_pure'] at hrun
    cases hrun
  simp only [bne_iff_ne, ne_eq, hfac, not_true_eq_false, ↓reduceIte, hHdeg, ↓reduceDIte, Prog.run_bind] at hrun
  let ℓ_H : Labelling h_pts := labelOfProd hv_slp hH
  have hirr_H : Irreducible h_pts := irreducible_of_factorQ hO.lll hHm hfac
  have hgood_H : GoodInput h_pts b_pts ℓ_H := ⟨hHm, hirr_H, hLab⟩
  let H_M : Subgroup (Perm (Fin M)) := (subsetFamilyHom ℓ hB).range
  let eH : Fin h_pts.natDegree ≃ Fin M := finCongr hHdeg
  let castOrb : ∀ {t : ℕ}, List (Fin t ↪ Fin h_pts.natDegree) → List (Fin t ↪ Fin M) :=
    fun B => B.map fun ω =>
      ⟨fun i => ⟨(ω i).1, hHdeg ▸ (ω i).2⟩, fun _i _j h =>
        ω.injective (Fin.ext (congrArg (Fin.val : Fin M → ℕ) h))⟩
  let orbs2_pts := (((tupleOrbFastP h_pts b_pts 2).run O).filter fun B => !B.isEmpty).map castOrb
  let g0 := (findFieldAuts S).1
  let auts := (findFieldAuts S).2
  let wOf : Fin S.q → Fin M := fun c =>
    findPointOfVec S fun k => if k.1 = 0 then S.oneQ else if k.1 = 1 then c else S.zeroQ
  let gcP : List (Fin 2 ↪ Fin M) → GProg (List (List (Fin M))) := fun O₂ =>
    graphComponentsP (pairOrbGraph M O₂)
  let gc : List (Fin 2 ↪ Fin M) → List (List (Fin M)) := fun O₂ =>
    graphComponents (pairOrbGraph M O₂)
  change Prog.run O (if orbs2_pts.isEmpty then (pure none : GProg (Option (List (Perm (Fin f.natDegree)))))
    else do
      let compsList ← orbs2_pts.mapM gcP
      if !compsList.all (fun cs => cs.length == 1) then pure none
      else do
        let orbs4_raw ← tupleOrbFastP h_pts b_pts 4
        let orbs4_pts' : List (List (Fin 4 ↪ Fin M)) := orbs4_raw.map castOrb
        match orbs4_pts'.find? (fun O₄ : List (Fin 4 ↪ Fin M) =>
            O₄.any fun ω => ω 0 == S.p0 && ω 1 == S.q0 && ω 2 == wOf S.oneQ && ω 3 == wOf g0) with
        | none => pure none
        | some O₄ =>
          let activeAuts := auts.filter fun σ =>
            O₄.any fun ω => ω 0 == S.p0 && ω 1 == S.q0 && ω 2 == wOf S.oneQ && ω 3 == wOf (σ g0)
          let transvM := (List.finRange M).flatMap fun y =>
            ((List.finRange S.q).filter fun c => c != S.zeroQ).map fun c => sympTransvOnM S y c
          let frobM := activeAuts.map fun σ => frobOnM S σ
          let gensM := transvM ++ frobM
          stepsP (gensM.length * (f.natDegree ^ 2 * M + 1) + M ^ 4 + 1)
          let lifted := gensM.map (liftPermViaInc? inc)
          if lifted.any Option.isNone then pure none
          else pure (some (lifted.filterMap id))) = some gens at hrun
  by_cases ho2_empty : orbs2_pts.isEmpty = true
  · rw [ho2_empty] at hrun; simp only [↓reduceIte, Prog.run_pure'] at hrun; cases hrun
  rw [Bool.eq_false_iff.2 ho2_empty] at hrun
  simp only [Bool.false_eq_true, ↓reduceIte, Prog.run_bind, Prog.run_mapM] at hrun
  have hmap_gc : (orbs2_pts.map fun O₂ => (gcP O₂).run O) = orbs2_pts.map gc :=
    List.map_congr_left fun O₂ _ => run_graphComponentsP O (pairOrbGraph M O₂)
  rw [hmap_gc] at hrun
  by_cases hall_conn : ((orbs2_pts.map gc).all fun cs => cs.length == 1) = true
  swap
  · simp only [Bool.eq_false_iff.2 hall_conn, Bool.not_false, ↓reduceIte, Prog.run_pure'] at hrun
    cases hrun
  simp only [hall_conn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.run_bind] at hrun
  -- Every block `castOrb B` from `tupleOrbFastP h_pts b_pts t` is a full `H_M`-orbit.
  have hcast_closed : ∀ {t : ℕ} (B : List (Fin t ↪ Fin h_pts.natDegree)),
      B ∈ (tupleOrbFastP h_pts b_pts t).run O →
      ∀ ω₁ ∈ castOrb B, ∀ ω₂ : Fin t ↪ Fin M,
        ω₂ ∈ castOrb B ↔ ∃ h ∈ H_M, ω₁.trans h.toEmbedding = ω₂ := by
    intro t B hB_in ω₁ hω₁ ω₂
    obtain ⟨ω₁', hω₁'B, hω₁'_eq⟩ := List.mem_map.1 hω₁
    have h1' : ω₁' = ω₁.trans eH.symm.toEmbedding := by
      ext i; exact congrArg (fun f : Fin t ↪ Fin M => (f i).1) hω₁'_eq
    rw [h1'] at hω₁'B
    have hcl := tupleOrbFastP_block_closed hO hgood_H t B hB_in (ω₁.trans eH.symm.toEmbedding) hω₁'B
      (ω₂.trans eH.symm.toEmbedding)
    constructor
    · intro hω₂
      obtain ⟨ω₂', hω₂'B, hω₂'_eq⟩ := List.mem_map.1 hω₂
      have h2' : ω₂' = ω₂.trans eH.symm.toEmbedding := by
        ext i; exact congrArg (fun f : Fin t ↪ Fin M => (f i).1) hω₂'_eq
      rw [h2'] at hω₂'B
      obtain ⟨σ, hσ, hσeq⟩ := hcl.1 hω₂'B
      obtain ⟨π, hπ, rfl⟩ := (hGal_H σ).1 hσ
      refine ⟨permOnSubsetFamily B_dom π, ⟨⟨π, hπ⟩, rfl⟩, ?_⟩
      ext i
      have hi := congrArg (fun f : Fin t ↪ Fin h_pts.natDegree => f i) hσeq
      exact congrArg Fin.val (by simpa [eH, Equiv.permCongr_apply] using congrArg eH hi)
    · rintro ⟨h, ⟨⟨π, hπ⟩, rfl⟩, rfl⟩
      let σ : Perm (Fin h_pts.natDegree) := Equiv.permCongr eH.symm (permOnSubsetFamily B_dom π)
      have hσ : σ ∈ GalLab h_pts ℓ_H := (hGal_H σ).2 ⟨π, hπ, rfl⟩
      have hσ_eq : (ω₁.trans eH.symm.toEmbedding).trans σ.toEmbedding =
          (ω₁.trans (permOnSubsetFamily B_dom π).toEmbedding).trans eH.symm.toEmbedding := by
        ext i; simp [σ, Equiv.permCongr_apply]
      exact List.mem_map.2 ⟨_, hcl.2 ⟨σ, hσ, hσ_eq⟩, by ext i; rfl⟩
  -- `H_M` is transitive and preprimitive.
  have hHM_trans : MulAction.IsPretransitive H_M (Fin M) := by
    have hH_trans := galPermGroup_isPretransitive (fQ h_pts) ℂ
      (irreducible_map_rat hHm.isPrimitive hirr_H) ℓ_H
    refine ⟨fun x y => ?_⟩
    obtain ⟨⟨σ, hσ⟩, hσxy⟩ := hH_trans.exists_smul_eq (eH.symm x) (eH.symm y)
    obtain ⟨π, hπ, rfl⟩ := (hGal_H σ).1 hσ
    refine ⟨⟨permOnSubsetFamily B_dom π, ⟨⟨π, hπ⟩, rfl⟩⟩, ?_⟩
    change permOnSubsetFamily B_dom π x = y
    exact eH.symm.injective (by simpa [eH, Equiv.permCongr_apply] using hσxy)
  obtain ⟨G⟩ := verifySympSpaceB_geom hv
  have hM2 : 2 ≤ M := by
    have hpq : S.p0 ≠ S.q0 := fun h => by
      have h1 : G.ι S.p0 = G.ι S.q0 := congrArg G.ι h
      rw [G.hp0, G.hq0, Projectivization.mk_eq_mk_iff] at h1
      obtain ⟨c, hc⟩ := h1
      have h0 := congrFun hc ⟨0, by have := G.hm_S; omega⟩
      simp at h0
    have hlt : 1 < Fintype.card (Fin M) := Fintype.one_lt_card_iff.2 ⟨S.p0, S.q0, hpq⟩
    simpa [Fintype.card_fin] using Nat.succ_le_of_lt hlt
  have hHM_prim : IsPreprimitive H_M (Fin M) := by
    refine isPreprimitive_of_connected_pairOrbs hM2 H_M hHM_trans ?_
    intro x y hxy w
    let ω : Fin 2 ↪ Fin M := ⟨![x, y], fun i j h => by
      fin_cases i <;> fin_cases j <;> try rfl
      · exact absurd h hxy
      · exact absurd h.symm hxy⟩
    obtain ⟨B, hB_in, hωB⟩ := (tupleOrbFastP_spec hO hgood_H 2).1 (ω.trans eH.symm.toEmbedding)
    have hB_ne : (!B.isEmpty) = true := by cases B with | nil => cases hωB | cons _ _ => rfl
    have hO₂_mem : castOrb B ∈ orbs2_pts := List.mem_map.2 ⟨B, List.mem_filter.2 ⟨hB_in, hB_ne⟩, rfl⟩
    have hlen1 : (graphComponents (pairOrbGraph M (castOrb B))).length = 1 := by
      simp only [List.all_eq_true, List.mem_map, beq_iff_eq] at hall_conn
      exact hall_conn _ ⟨castOrb B, hO₂_mem, rfl⟩
    have hconn : (pairOrbGraph M (castOrb B)).toGraph.Connected :=
      (graphComponents_len_eq_one_iff _).1 hlen1
    have hω_in : ω ∈ castOrb B := List.mem_map.2 ⟨_, hωB, by ext i; rfl⟩
    have hwalk : ∀ {a b : Fin M}, (pairOrbGraph M (castOrb B)).toGraph.Walk a b →
        Relation.ReflTransGen (fun u v => ∃ π ∈ H_M, (π x = u ∧ π y = v) ∨ (π x = v ∧ π y = u)) a b := by
      intro a b p
      induction p with
      | nil => exact Relation.ReflTransGen.refl
      | @cons u v z hadj _ ih =>
        refine Relation.ReflTransGen.head ?_ ih
        have hadj' : (pairOrbGraph M (castOrb B)).adj u v = true := by
          rcases hadj with ⟨-, h | h⟩
          · exact h
          · simp only [pairOrbGraph, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
              Bool.or_eq_true, beq_iff_eq] at h ⊢
            exact ⟨Ne.symm h.1, let ⟨ω', hω', hcases⟩ := h.2; ⟨ω', hω', hcases.symm⟩⟩
        simp only [pairOrbGraph, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
          Bool.or_eq_true, beq_iff_eq] at hadj'
        obtain ⟨-, ω', hω'B, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ := hadj'
        · obtain ⟨g, hgH, hg_eq⟩ := (hcast_closed B hB_in ω hω_in ω').1 hω'B
          exact ⟨g, hgH, Or.inl ⟨(congrArg (fun f : Fin 2 ↪ Fin M => f 0) hg_eq).trans h0,
            (congrArg (fun f : Fin 2 ↪ Fin M => f 1) hg_eq).trans h1⟩⟩
        · obtain ⟨g, hgH, hg_eq⟩ := (hcast_closed B hB_in ω hω_in ω').1 hω'B
          exact ⟨g, hgH, Or.inr ⟨(congrArg (fun f : Fin 2 ↪ Fin M => f 0) hg_eq).trans h0,
            (congrArg (fun f : Fin 2 ↪ Fin M => f 1) hg_eq).trans h1⟩⟩
    obtain ⟨walk⟩ := hconn x w
    exact hwalk walk
  obtain ⟨hhom_inj, hlift_ok⟩ := liftPermViaInc?_spec hB hinc_nd
  have hcard_HM : Nat.card H_M = Nat.card (GalLab f ℓ) :=
    (Nat.card_congr (Equiv.ofBijective
      (fun g : GalLab f ℓ => (⟨permOnSubsetFamily B_dom g.1, ⟨g, rfl⟩⟩ : H_M))
      ⟨fun g₁ g₂ h => Subtype.ext (hhom_inj g₁.1 g₁.2 g₂.1 g₂.2 (congrArg Subtype.val h)),
       fun ⟨_, g, rfl⟩ => ⟨g, rfl⟩⟩)).symm
  have hHM_big : M ^ 8 < Nat.card H_M := by
    rw [hcard_HM]; exact lt_of_le_of_lt (Nat.pow_le_pow_left G.hMn 8) hbig
  obtain ⟨htr_PSp, htr_PGSp⟩ := tr_HM_sandwich hLit hPrimLit G
    (fun h hh u v => by obtain ⟨⟨π, hπ⟩, rfl⟩ := hh; exact hperp_inv π hπ u v)
    (fun h hh x y z => by obtain ⟨⟨π, hπ⟩, rfl⟩ := hh; exact hline_inv π hπ x y z)
    hHM_prim hHM_big
  -- Unpack `O₄` and apply `genGroup_gensM_eq`.
  let orbs4_pts := ((tupleOrbFastP h_pts b_pts 4).run O).map castOrb
  rcases h4 : (((tupleOrbFastP h_pts b_pts 4).run O).map castOrb).find? (fun O₄ : List (Fin 4 ↪ Fin M) =>
      O₄.any fun ω => ω 0 == S.p0 && ω 1 == S.q0 && ω 2 == wOf S.oneQ && ω 3 == wOf g0) with _ | O₄
  · rw [h4] at hrun; simp only [Prog.run_pure'] at hrun; cases hrun
  rw [h4] at hrun
  have hO₄_mem : O₄ ∈ orbs4_pts := List.mem_of_find?_eq_some h4
  obtain ⟨B₄, hB₄_in, rfl⟩ := List.mem_map.1 hO₄_mem
  have hO₄_has : ∃ ω ∈ castOrb B₄, ω 0 = S.p0 ∧ ω 1 = S.q0 ∧ ω 2 = wOf S.oneQ ∧ ω 3 = wOf g0 := by
    have hpred := List.find?_some (p := fun O₄ : List (Fin 4 ↪ Fin M) =>
      O₄.any fun ω => ω 0 == S.p0 && ω 1 == S.q0 && ω 2 == wOf S.oneQ && ω 3 == wOf g0) h4
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hpred
    obtain ⟨ω, hω, ⟨⟨h0, h1⟩, h2⟩, h3⟩ := hpred
    exact ⟨ω, hω, h0, h1, h2, h3⟩
  have hgenM_eq : genGroup (
      ((List.finRange M).flatMap fun y =>
        ((List.finRange S.q).filter fun c => c != S.zeroQ).map fun c => sympTransvOnM S y c) ++
      ((auts.filter fun σ => (castOrb B₄).any fun ω =>
          ω 0 == S.p0 && ω 1 == S.q0 && ω 2 == wOf S.oneQ && ω 3 == wOf (σ g0)).map fun σ =>
        frobOnM S σ)) = H_M :=
    (genGroup_gensM_eq G htr_PSp htr_PGSp).2 (castOrb B₄) hO₄_has (hcast_closed B₄ hB₄_in)
  set gensM := ((List.finRange M).flatMap fun y =>
      ((List.finRange S.q).filter fun c => c != S.zeroQ).map fun c => sympTransvOnM S y c) ++
    ((auts.filter fun σ => (castOrb B₄).any fun ω =>
        ω 0 == S.p0 && ω 1 == S.q0 && ω 2 == wOf S.oneQ && ω 3 == wOf (σ g0)).map fun σ =>
      frobOnM S σ)
  simp only [Prog.run_bind] at hrun
  have hrun' : Prog.run O (if (gensM.map (liftPermViaInc? inc)).any Option.isNone then (pure none : GProg _)
      else pure (some ((gensM.map (liftPermViaInc? inc)).filterMap id))) = some gens := hrun
  by_cases hnone : (gensM.map (liftPermViaInc? inc)).any Option.isNone = true
  · rw [hnone] at hrun'; simp only [↓reduceIte, Prog.run_pure'] at hrun'; cases hrun'
  rw [Bool.eq_false_iff.2 hnone] at hrun'
  simp only [Bool.false_eq_true, ↓reduceIte, Prog.run_pure', Option.some.injEq] at hrun'
  subst hrun'
  -- Every `g ∈ gensM` lies in `H_M`, so `liftPermViaInc? inc g = some π` for the unique `π ∈ GalLab f ℓ`.
  have hgens_in_G : ∀ π ∈ (gensM.map (liftPermViaInc? inc)).filterMap id, π ∈ GalLab f ℓ := by
    intro π hπ
    rw [List.mem_filterMap] at hπ
    obtain ⟨opt, hopt_mem, hopt_eq⟩ := hπ
    obtain ⟨g, hg_mem, rfl⟩ := List.mem_map.1 hopt_mem
    have hgH : g ∈ H_M := hgenM_eq ▸ Subgroup.subset_closure hg_mem
    obtain ⟨⟨π₀, hπ₀⟩, rfl⟩ := hgH
    change liftPermViaInc? inc (permOnSubsetFamily B_dom π₀) = some π at hopt_eq
    rw [hlift_ok π₀ hπ₀, Option.some.injEq] at hopt_eq
    exact hopt_eq ▸ hπ₀
  have hgen_le : genGroup ((gensM.map (liftPermViaInc? inc)).filterMap id) ≤ GalLab f ℓ := by
    rw [genGroup, Subgroup.closure_le]; exact hgens_in_G
  apply le_antisymm hgen_le
  intro π hπ
  have hσ_mem : permOnSubsetFamily B_dom π ∈ genGroup gensM := by
    rw [hgenM_eq]; exact ⟨⟨π, hπ⟩, rfl⟩
  have hex_lift : ∀ σ ∈ genGroup gensM,
      ∃ π' ∈ genGroup ((gensM.map (liftPermViaInc? inc)).filterMap id),
        permOnSubsetFamily B_dom π' = σ := by
    intro σ hσ
    induction hσ using Subgroup.closure_induction with
    | mem g hg =>
      have hgH : g ∈ H_M := hgenM_eq ▸ Subgroup.subset_closure hg
      obtain ⟨⟨π₀, hπ₀⟩, rfl⟩ := hgH
      refine ⟨π₀, Subgroup.subset_closure (List.mem_filterMap.2
        ⟨some π₀, List.mem_map.2 ⟨permOnSubsetFamily B_dom π₀, hg, hlift_ok π₀ hπ₀⟩, rfl⟩), rfl⟩
    | one =>
      refine ⟨1, Subgroup.one_mem _, ?_⟩
      exact (subsetFamilyHom ℓ hB).map_one
    | mul g₁ g₂ _ _ ih₁ ih₂ =>
      obtain ⟨π₁, hπ₁_gen, rfl⟩ := ih₁
      obtain ⟨π₂, hπ₂_gen, rfl⟩ := ih₂
      refine ⟨π₁ * π₂, Subgroup.mul_mem _ hπ₁_gen hπ₂_gen, ?_⟩
      exact (subsetFamilyHom ℓ hB).map_mul ⟨π₁, hgen_le hπ₁_gen⟩ ⟨π₂, hgen_le hπ₂_gen⟩
    | inv g _ ih =>
      obtain ⟨π₁, hπ₁_gen, rfl⟩ := ih
      refine ⟨π₁⁻¹, Subgroup.inv_mem _ hπ₁_gen, ?_⟩
      exact (subsetFamilyHom ℓ hB).map_inv ⟨π₁, hgen_le hπ₁_gen⟩
  obtain ⟨π', hπ'_gen, hπ'_eq⟩ := hex_lift _ hσ_mem
  have heq : π = π' := hhom_inj π hπ π' (hgen_le hπ'_gen) hπ'_eq.symm
  rwa [heq]

/-- Soundness of `f2Q_G5BranchP` without assuming `IsF2Q_G5`. -/
theorem f2Q_G5BranchP_sound {O : GOracle} (hO : Level0Spec O)
    (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (f2Q_G5BranchP f a).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  have hdeg_pos : 1 ≤ f.natDegree :=
    Nat.pos_of_ne_zero fun h0 => hg.2.1.not_isUnit (by
      have hf1 : f = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
        have hc : f.coeff 0 = 1 := by rw [← h0]; exact hg.1
        rw [hc, map_one]
      rw [hf1]; exact isUnit_one)
  have hb1 : 1 ≤ f.natDegree ^ 8 := Nat.one_le_pow 8 _ hdeg_pos
  have hlandau := Core.landauLab_spec hO (GoodInput.sepInput hg) hb1
  unfold f2Q_G5BranchP at hrun
  rw [Prog.run_bind] at hrun
  cases ho8 : (Core.landauLabP f a (f.natDegree ^ 8)).run O with
  | some els =>
    rw [ho8] at hrun; simp only [Prog.run_pure', Option.some.injEq] at hrun; subst hrun
    have hle : Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 8 := by
      by_contra hnot
      have hnone := hlandau.2 (by omega)
      rw [hnone] at ho8; cases ho8
    obtain ⟨els', hels', -, hmem⟩ := hlandau.1 hle
    rw [ho8, Option.some.injEq] at hels'; subst hels'
    apply le_antisymm
    · rw [genGroup, Subgroup.closure_le]; intro π hπ; exact (hmem π).1 hπ
    · intro π hπ; exact Subgroup.subset_closure ((hmem π).2 hπ)
  | none =>
    rw [ho8] at hrun
    have hbig : f.natDegree ^ 8 < Nat.card (GalLab f ℓ) := by
      by_contra hnot
      obtain ⟨els', hels', -, -⟩ := hlandau.1 (by omega)
      rw [hels'] at ho8; cases ho8
    rw [Prog.run_bind, Prog.run_bind] at hrun
    obtain ⟨⟨O₂', O₄'⟩, hp_mem, hpair_run⟩ := firstSomeM_eq_some hrun
    simp only [List.mem_flatMap, List.mem_filter, List.mem_map] at hp_mem
    obtain ⟨O₂, ⟨hO₂_in, hO₂_ne⟩, O₄, ⟨hO₄_in, hO₄_ne⟩, hp_eq⟩ := hp_mem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp_eq
    have hO₂_inv : ∀ π ∈ GalLab f ℓ, ∀ ω ∈ O₂, ω.trans π.toEmbedding ∈ O₂ := fun π hπ ω hω =>
      (tupleOrbFastP_block_closed hO hg 2 O₂ hO₂_in ω hω _).2 ⟨π, hπ, rfl⟩
    have hO₄_inv : ∀ π ∈ GalLab f ℓ, ∀ ω ∈ O₄, ω.trans π.toEmbedding ∈ O₄ := fun π hπ ω hω =>
      (tupleOrbFastP_block_closed hO hg 4 O₄ hO₄_in ω hω _).2 ⟨π, hπ, rfl⟩
    let E₀ := (O₂.map fun ω => (ω 0, ω 1)).eraseDups
    have hE₀_nd : E₀.Nodup := nodup_eraseDups_g5 _
    have hE₀_inv : ∀ π ∈ GalLab f ℓ, ∀ p ∈ E₀, (π p.1, π p.2) ∈ E₀ := by
      intro π hπ p hp
      rw [List.mem_eraseDups, List.mem_map] at hp ⊢
      obtain ⟨ω, hω, rfl⟩ := hp
      exact ⟨ω.trans π.toEmbedding, hO₂_inv π hπ ω hω, rfl⟩
    unfold tryG5PairP at hpair_run
    dsimp only at hpair_run
    split_ifs at hpair_run with hchk
    · simp at hpair_run
    · rw [Prog.run_bind, run_graphComponentsP] at hpair_run
      cases hdom : buildDomClasses E₀ (graphComponents (edgeParaGraph E₀ O₄)) with
      | none => rw [hdom] at hpair_run; simp at hpair_run
      | some dom =>
        rw [hdom] at hpair_run
        rcases dom with ⟨M, B_dom, rep⟩
        dsimp only at hpair_run
        split_ifs at hpair_run with hM_ok
        · simp at hpair_run
        · rw [Prog.run_bind] at hpair_run
          cases hS : buildSympSpaceData? (buildPerpRel B_dom rep) (buildLineRel (buildPerpRel B_dom rep)) with
          | none => rw [hS] at hpair_run; simp at hpair_run
          | some S =>
            rw [hS] at hpair_run
            dsimp only at hpair_run
            by_cases hv : verifySympSpaceB f.natDegree M (buildPerpRel B_dom rep)
                (buildLineRel (buildPerpRel B_dom rep)) S = true
            · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpair_run
              obtain ⟨hB, hperp_inv, hline_inv⟩ :=
                domClasses_invariant (GalLab f ℓ) hE₀_nd hE₀_inv hO₄_inv hdom
              exact tryG5SpaceP_sound hO hLit hPrimLit hg hbig hB hperp_inv hline_inv hv hpair_run
            · simp only [Bool.eq_false_iff.2 hv, Bool.not_false, ↓reduceIte, Prog.run_pure'] at hpair_run
              cases hpair_run

/-! ## 5. Completeness (`f2Q_G5BranchP_complete`) and QRH-free `AS` contract -/

/-- Completeness of `f2Q_G5BranchP` on `IsF2Q_G5 (GalLab f ℓ)`. -/
theorem f2Q_G5BranchP_complete {O : GOracle} (hO : Level0Spec O)
    (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hG5 : IsF2Q_G5 (GalLab f ℓ)) :
    ∃ gens, (f2Q_G5BranchP f a).run O = some gens := by
  classical
  have hdeg_pos : 1 ≤ f.natDegree :=
    Nat.pos_of_ne_zero fun h0 => hg.2.1.not_isUnit (by
      have hf1 : f = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
        have hc : f.coeff 0 = 1 := by rw [← h0]; exact hg.1
        rw [hc, map_one]
      rw [hf1]; exact isUnit_one)
  have hb1 : 1 ≤ f.natDegree ^ 8 := Nat.one_le_pow 8 _ hdeg_pos
  have hlandau := Core.landauLab_spec hO (GoodInput.sepInput hg) hb1
  unfold f2Q_G5BranchP
  rw [Prog.run_bind]
  by_cases hle : Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 8
  · obtain ⟨els, hels, -, -⟩ := hlandau.1 hle
    rw [hels]; exact ⟨els, rfl⟩
  · have hbig : f.natDegree ^ 8 < Nat.card (GalLab f ℓ) := by omega
    rw [hlandau.2 hbig, Prog.run_bind, Prog.run_bind]
    obtain ⟨f_deg, m, ε, e, hf2, hm3, hε, hSp_le, hG_le⟩ := hG5
    obtain ⟨hm5, ω₂, ω₄, hsetup⟩ :=
      g5_orbit_setup hLit hPrimLit hf2 hm3 hε hbig e hSp_le hG_le
    obtain ⟨O₂, hO₂_in, hω₂_in⟩ := (tupleOrbFastP_spec hO hg 2).1 ω₂
    obtain ⟨O₄, hO₄_in, hω₄_in⟩ := (tupleOrbFastP_spec hO hg 4).1 ω₄
    have hO₂_iff : ∀ ω, ω ∈ O₂ ↔ ∃ g ∈ GalLab f ℓ, ω₂.trans g.toEmbedding = ω :=
      tupleOrbFastP_block_closed hO hg 2 O₂ hO₂_in ω₂ hω₂_in
    have hO₄_iff : ∀ ω, ω ∈ O₄ ↔ ∃ g ∈ GalLab f ℓ, ω₄.trans g.toEmbedding = ω :=
      tupleOrbFastP_block_closed hO hg 4 O₄ hO₄_in ω₄ hω₄_in
    have hO₂_ne : (!O₂.isEmpty) = true := by cases O₂ with | nil => cases hω₂_in | cons _ _ => rfl
    have hO₄_ne : (!O₄.isEmpty) = true := by cases O₄ with | nil => cases hω₄_in | cons _ _ => rfl
    have hpair_mem : (O₂, O₄) ∈
        (((tupleOrbFastP f a 2).run O).filter fun O₂ => !O₂.isEmpty).flatMap fun O₂ =>
          (((tupleOrbFastP f a 4).run O).filter fun O₄ => !O₄.isEmpty).map fun O₄ => (O₂, O₄) :=
      List.mem_flatMap.2 ⟨O₂, List.mem_filter.2 ⟨hO₂_in, hO₂_ne⟩,
        List.mem_map.2 ⟨O₄, List.mem_filter.2 ⟨hO₄_in, hO₄_ne⟩, rfl⟩⟩
    obtain ⟨hself, hbary, M, B_dom, rep, hdom, hM4, hMn, hinc_nd, φ, hB_mem, hperp, hline, hPSp_φ⟩ :=
      hsetup O₂ O₄ hO₂_iff hO₄_iff
    let E₀ := (O₂.map fun ω => (ω 0, ω 1)).eraseDups
    have hE₀_inv : ∀ π ∈ GalLab f ℓ, ∀ p ∈ E₀, (π p.1, π p.2) ∈ E₀ := by
      intro π hπ p hp
      rw [List.mem_eraseDups, List.mem_map] at hp ⊢
      obtain ⟨ω, hω, rfl⟩ := hp
      exact ⟨ω.trans π.toEmbedding, (tupleOrbFastP_block_closed hO hg 2 O₂ hO₂_in ω hω _).2 ⟨π, hπ, rfl⟩, rfl⟩
    have hO₄_inv : ∀ π ∈ GalLab f ℓ, ∀ ω ∈ O₄, ω.trans π.toEmbedding ∈ O₄ := fun π hπ ω hω =>
      (tupleOrbFastP_block_closed hO hg 4 O₄ hO₄_in ω hω _).2 ⟨π, hπ, rfl⟩
    obtain ⟨hB, hperp_inv, hline_inv⟩ :=
      domClasses_invariant (GalLab f ℓ) (nodup_eraseDups_g5 _) hE₀_inv hO₄_inv hdom
    let perp := buildPerpRel B_dom rep
    let line := buildLineRel perp
    obtain ⟨S, hS_eq, hv⟩ := buildSympSpaceData?_complete hf2 hm5 hMn φ hperp hline
    -- Show `(tryG5SpaceP f a M B_dom S).run O = some gens`.
    have htry_space : ∃ gens, (tryG5SpaceP f a M B_dom S).run O = some gens := by
      let inc : Fin f.natDegree → List (Fin M) := fun r =>
        (List.finRange M).filter fun y => decide (r ∈ B_dom y)
      obtain ⟨h_pts, b_pts, hres⟩ := subsetFamilyResolventP_complete hO hg M B_dom hB
      obtain ⟨c, hv_slp, hH, hHm, hHs, hHdeg, hLab, hGal_H⟩ :=
        subsetFamilyResolventP_galois_hom hO hg M B_dom hB hres
      let ℓ_H : Labelling h_pts := labelOfProd hv_slp hH
      let H_M : Subgroup (Perm (Fin M)) := (subsetFamilyHom ℓ hB).range
      let eH : Fin h_pts.natDegree ≃ Fin M := finCongr hHdeg
      have hPSp_tr : PSp (GaloisField 2 f_deg) (Fin (2 * m) → GaloisField 2 f_deg)
          (stdSympEven (GaloisField 2 f_deg) m) ≤ tr φ H_M := fun s hs => by
        obtain ⟨π, hπ, hπ_eq⟩ := hPSp_φ s hs
        refine ⟨permOnSubsetFamily B_dom π, ⟨⟨π, hπ⟩, rfl⟩, ?_⟩
        ext p
        change φ (permOnSubsetFamily B_dom π (φ.symm p)) = s p
        rw [hπ_eq, φ.apply_symm_apply]
      -- `H_M` is transitive via `PSp ≤ tr φ H_M` and `WittSymplectic`.
      have hHM_trans : MulAction.IsPretransitive H_M (Fin M) := by
        let K := GaloisField 2 f_deg
        let _ : Fintype K := Fintype.ofFinite K
        let V := Fin (2 * m) → K
        let B := stdSympEven K m
        refine ⟨fun x y => ?_⟩
        let ux : V := (φ x).rep
        let uy : V := (φ y).rep
        have hux : ux ≠ 0 := Projectivization.rep_ne_zero (φ x)
        have huy : uy ≠ 0 := Projectivization.rep_ne_zero (φ y)
        let U : Submodule K V := Submodule.span K {ux}
        let W : Submodule K V := Submodule.span K {uy}
        let ψ : U ≃ₗ[K] W :=
          ((LinearEquiv.toSpanNonzeroSingleton K V ux hux).symm).trans
            (LinearEquiv.toSpanNonzeroSingleton K V uy huy)
        have hψ_B : ∀ a b : U, B (ψ a) (ψ b) = B a b := fun a b => by
          obtain ⟨ca, hca⟩ := Submodule.mem_span_singleton.1 a.2
          obtain ⟨cb, hcb⟩ := Submodule.mem_span_singleton.1 b.2
          obtain ⟨da, hda⟩ := Submodule.mem_span_singleton.1 (ψ a).2
          obtain ⟨db, hdb⟩ := Submodule.mem_span_singleton.1 (ψ b).2
          rw [← hca, ← hcb, ← hda, ← hdb, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right,
            LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right,
            stdSympEven_isAlt K m ux, stdSympEven_isAlt K m uy]; ring
        obtain ⟨gL, hgB, hgU⟩ := hLit.wittSymplectic K (2 * m) B (stdSympEven_isAlt K m)
          (stdSympEven_nondeg K m) U W ψ hψ_B
        have hgux : gL ux = uy := by
          have h1 := hgU ⟨ux, Submodule.mem_span_singleton_self ux⟩
          have hψ1 : (ψ ⟨ux, Submodule.mem_span_singleton_self ux⟩ : V) = uy := by
            have h0 : (LinearEquiv.toSpanNonzeroSingleton K V ux hux) (1 : K) =
                ⟨ux, Submodule.mem_span_singleton_self ux⟩ := Subtype.ext (by simp)
            change (LinearEquiv.toSpanNonzeroSingleton K V uy huy
              ((LinearEquiv.toSpanNonzeroSingleton K V ux hux).symm ⟨ux, _⟩) : V) = uy
            rw [← h0, LinearEquiv.symm_apply_apply]; simp
          rw [hψ1] at h1; exact h1
        have hg_sp : gL.toEquiv ∈ Sp K V B := ⟨gL, hgB, rfl⟩
        let _ : Nontrivial V := nontrivialVecEven (by omega)
        let gG : GammaL K V := ⟨gL.toEquiv, GLV_le_GammaL K V (Sp_le_GLV K V B hg_sp)⟩
        have hg_psp : projHom K V gG ∈ PSp K V B :=
          ⟨gL.toEquiv, hg_sp, fun v hv => ⟨GammaL_apply_ne_zero gG hv, projPerm_mk gG v hv (GammaL_apply_ne_zero gG hv)⟩⟩
        obtain ⟨h, hhH, hh_eq⟩ := hPSp_tr hg_psp
        refine ⟨⟨h, hhH⟩, ?_⟩
        change h x = y
        apply φ.injective
        have h1 : φ (h x) = projHom K V gG (φ x) := by
          have := Equiv.congr_fun hh_eq (φ x); simpa [Equiv.permCongr_apply] using this
        rw [h1, ← Projectivization.mk_rep (φ x), ← Projectivization.mk_rep (φ y),
          show projHom K V gG = projPerm gG from rfl,
          projPerm_mk gG ux hux (GammaL_apply_ne_zero gG hux)]
        exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨1, by rw [one_smul]; exact hgux.symm⟩
      -- Transitivity of `GalLab h_pts ℓ_H` yields irreducibility of `h_pts`, hence `(ansFactorQ O h_pts).length = 1`.
      have hH_trans : MulAction.IsPretransitive (GalLab h_pts ℓ_H) (Fin h_pts.natDegree) := by
        refine ⟨fun i j => ?_⟩
        obtain ⟨⟨h, ⟨⟨π, hπ⟩, rfl⟩⟩, heq⟩ := MulAction.exists_smul_eq H_M (eH i) (eH j)
        let σ : Perm (Fin h_pts.natDegree) := Equiv.permCongr eH.symm (permOnSubsetFamily B_dom π)
        refine ⟨⟨σ, (hGal_H σ).2 ⟨π, hπ, rfl⟩⟩, ?_⟩
        change eH.symm (permOnSubsetFamily B_dom π (eH i)) = j
        rw [show permOnSubsetFamily B_dom π (eH i) = eH j from heq, Equiv.symm_apply_apply]
      have hirr_H : Irreducible h_pts :=
        irreducible_of_transitive hv_slp hH (by omega) fun i j => by
          obtain ⟨⟨σ, hσ⟩, hij⟩ := MulAction.exists_smul_eq (GalLab h_pts ℓ_H) i j
          exact ⟨σ, hσ, hij⟩
      have hfac1 : (ansFactorQ O h_pts).length = 1 := factorQ_length_eq_one hO.lll hHm hirr_H
      have hgood_H : GoodInput h_pts b_pts ℓ_H := ⟨hHm, hirr_H, hLab⟩
      let castOrb : ∀ {t : ℕ}, List (Fin t ↪ Fin h_pts.natDegree) → List (Fin t ↪ Fin M) :=
        fun B => B.map fun ω =>
          ⟨fun i => ⟨(ω i).1, hHdeg ▸ (ω i).2⟩, fun _i _j h =>
            ω.injective (Fin.ext (congrArg (Fin.val : Fin M → ℕ) h))⟩
      have hcast_closed : ∀ {t : ℕ} (B : List (Fin t ↪ Fin h_pts.natDegree)),
          B ∈ (tupleOrbFastP h_pts b_pts t).run O →
          ∀ ω₁ ∈ castOrb B, ∀ ω₂ : Fin t ↪ Fin M,
            ω₂ ∈ castOrb B ↔ ∃ h ∈ H_M, ω₁.trans h.toEmbedding = ω₂ := by
        intro t B hB_in ω₁ hω₁ ω₂
        obtain ⟨ω₁', hω₁'B, hω₁'_eq⟩ := List.mem_map.1 hω₁
        have h1' : ω₁' = ω₁.trans eH.symm.toEmbedding := by
          ext i; exact congrArg (fun f : Fin t ↪ Fin M => (f i).1) hω₁'_eq
        rw [h1'] at hω₁'B
        have hcl := tupleOrbFastP_block_closed hO hgood_H t B hB_in (ω₁.trans eH.symm.toEmbedding) hω₁'B
          (ω₂.trans eH.symm.toEmbedding)
        constructor
        · intro hω₂
          obtain ⟨ω₂', hω₂'B, hω₂'_eq⟩ := List.mem_map.1 hω₂
          have h2' : ω₂' = ω₂.trans eH.symm.toEmbedding := by
            ext i; exact congrArg (fun f : Fin t ↪ Fin M => (f i).1) hω₂'_eq
          rw [h2'] at hω₂'B
          obtain ⟨σ, hσ, hσeq⟩ := hcl.1 hω₂'B
          obtain ⟨π, hπ, rfl⟩ := (hGal_H σ).1 hσ
          refine ⟨permOnSubsetFamily B_dom π, ⟨⟨π, hπ⟩, rfl⟩, ?_⟩
          ext i; have hi := congrArg (fun f : Fin t ↪ Fin h_pts.natDegree => f i) hσeq
          exact congrArg Fin.val (by simpa [eH, Equiv.permCongr_apply] using congrArg eH hi)
        · rintro ⟨h, ⟨⟨π, hπ⟩, rfl⟩, rfl⟩
          let σ : Perm (Fin h_pts.natDegree) := Equiv.permCongr eH.symm (permOnSubsetFamily B_dom π)
          have hσ : σ ∈ GalLab h_pts ℓ_H := (hGal_H σ).2 ⟨π, hπ, rfl⟩
          have hσ_eq : (ω₁.trans eH.symm.toEmbedding).trans σ.toEmbedding =
              (ω₁.trans (permOnSubsetFamily B_dom π).toEmbedding).trans eH.symm.toEmbedding := by
            ext i; simp [σ, Equiv.permCongr_apply]
          exact List.mem_map.2 ⟨_, hcl.2 ⟨σ, hσ, hσ_eq⟩, by ext i; rfl⟩
      let orbs2_pts := (((tupleOrbFastP h_pts b_pts 2).run O).filter fun B => !B.isEmpty).map castOrb
      have ho2_nonempty : orbs2_pts.isEmpty = false := by
        let ω2_0 : Fin 2 ↪ Fin M := ⟨fun i => ⟨i.1, by omega⟩,
          fun i j h => Fin.ext (congrArg (Fin.val : Fin M → ℕ) h)⟩
        obtain ⟨B, hB_in, hωB⟩ := (tupleOrbFastP_spec hO hgood_H 2).1 (ω2_0.trans eH.symm.toEmbedding)
        have hB_ne : (!B.isEmpty) = true := by cases B with | nil => cases hωB | cons _ _ => rfl
        have hmem : castOrb B ∈ orbs2_pts := List.mem_map.2 ⟨B, List.mem_filter.2 ⟨hB_in, hB_ne⟩, rfl⟩
        cases h : orbs2_pts with
        | nil => rw [h] at hmem; cases hmem
        | cons _ _ => rfl
      let gcP : List (Fin 2 ↪ Fin M) → GProg (List (List (Fin M))) := fun O₂' =>
        graphComponentsP (pairOrbGraph M O₂')
      let gc : List (Fin 2 ↪ Fin M) → List (List (Fin M)) := fun O₂' =>
        graphComponents (pairOrbGraph M O₂')
      have hall_conn : ((orbs2_pts.map gc).all fun cs => cs.length == 1) = true := by
        simp only [List.all_eq_true, List.mem_map, beq_iff_eq]
        rintro _ ⟨O₂', hO₂'_mem, rfl⟩
        obtain ⟨B, hB_flt, rfl⟩ := List.mem_map.1 hO₂'_mem
        obtain ⟨hB_in, hB_ne⟩ := List.mem_filter.1 hB_flt
        have hne : castOrb B ≠ [] := by cases B with | nil => simp at hB_ne | cons _ _ => simp [castOrb]
        have hcl' : ∀ ω : Fin 2 ↪ Fin M, ω ∈ castOrb B ↔ ∃ ω₀ ∈ castOrb B, ∃ h ∈ H_M, ω₀.trans h.toEmbedding = ω := by
          intro ω
          constructor
          · intro hω; exact ⟨ω, hω, 1, H_M.one_mem, by ext i; rfl⟩
          · rintro ⟨ω₀, hω₀, h, hhH, rfl⟩; exact (hcast_closed B hB_in ω₀ hω₀ _).2 ⟨h, hhH, rfl⟩
        exact (graphComponents_len_eq_one_iff _).2
          (psp_pairOrb_connected (by omega : 3 ≤ m) hLit.wittSymplectic φ hPSp_tr hne hcl')
      -- Preprimitivity of `H_M` from `hall_conn`, hence `PSp ≤ tr G.ι H_M ≤ PGammaSp` and `genGroup gensM = H_M`.
      obtain ⟨G⟩ := verifySympSpaceB_geom hv
      have hHM_prim : IsPreprimitive H_M (Fin M) := by
        refine isPreprimitive_of_connected_pairOrbs (by omega) H_M hHM_trans ?_
        intro x y hxy w
        let ω : Fin 2 ↪ Fin M := ⟨![x, y], fun i j h => by
          fin_cases i <;> fin_cases j <;> try rfl
          · exact absurd h hxy
          · exact absurd h.symm hxy⟩
        obtain ⟨B, hB_in, hωB⟩ := (tupleOrbFastP_spec hO hgood_H 2).1 (ω.trans eH.symm.toEmbedding)
        have hB_ne : (!B.isEmpty) = true := by cases B with | nil => cases hωB | cons _ _ => rfl
        have hlen1 : (graphComponents (pairOrbGraph M (castOrb B))).length = 1 := by
          simp only [List.all_eq_true, List.mem_map, beq_iff_eq] at hall_conn
          exact hall_conn _ ⟨castOrb B, List.mem_map.2 ⟨B, List.mem_filter.2 ⟨hB_in, hB_ne⟩, rfl⟩, rfl⟩
        have hconn := (graphComponents_len_eq_one_iff _).1 hlen1
        have hω_in : ω ∈ castOrb B := List.mem_map.2 ⟨_, hωB, by ext i; rfl⟩
        have hwalk : ∀ {a b : Fin M}, (pairOrbGraph M (castOrb B)).toGraph.Walk a b →
            Relation.ReflTransGen (fun u v => ∃ π ∈ H_M, (π x = u ∧ π y = v) ∨ (π x = v ∧ π y = u)) a b := by
          intro a b p
          induction p with
          | nil => exact Relation.ReflTransGen.refl
          | @cons u v z hadj _ ih =>
            refine Relation.ReflTransGen.head ?_ ih
            have hadj' : (pairOrbGraph M (castOrb B)).adj u v = true := by
              rcases hadj with ⟨-, h | h⟩
              · exact h
              · simp only [pairOrbGraph, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
                  Bool.or_eq_true, beq_iff_eq] at h ⊢
                exact ⟨Ne.symm h.1, let ⟨ω', hω', hcases⟩ := h.2; ⟨ω', hω', hcases.symm⟩⟩
            simp only [pairOrbGraph, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
              Bool.or_eq_true, beq_iff_eq] at hadj'
            obtain ⟨-, ω', hω'B, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ := hadj'
            · obtain ⟨g, hgH, hg_eq⟩ := (hcast_closed B hB_in ω hω_in ω').1 hω'B
              exact ⟨g, hgH, Or.inl ⟨(congrArg (fun f : Fin 2 ↪ Fin M => f 0) hg_eq).trans h0,
                (congrArg (fun f : Fin 2 ↪ Fin M => f 1) hg_eq).trans h1⟩⟩
            · obtain ⟨g, hgH, hg_eq⟩ := (hcast_closed B hB_in ω hω_in ω').1 hω'B
              exact ⟨g, hgH, Or.inr ⟨(congrArg (fun f : Fin 2 ↪ Fin M => f 0) hg_eq).trans h0,
                (congrArg (fun f : Fin 2 ↪ Fin M => f 1) hg_eq).trans h1⟩⟩
        obtain ⟨walk⟩ := hconn x w
        exact hwalk walk
      obtain ⟨hhom_inj, hlift_ok⟩ := liftPermViaInc?_spec hB hinc_nd
      have hcard_HM : Nat.card H_M = Nat.card (GalLab f ℓ) :=
        (Nat.card_congr (Equiv.ofBijective
          (fun g : GalLab f ℓ => (⟨permOnSubsetFamily B_dom g.1, ⟨g, rfl⟩⟩ : H_M))
          ⟨fun g₁ g₂ h => Subtype.ext (hhom_inj g₁.1 g₁.2 g₂.1 g₂.2 (congrArg Subtype.val h)),
           fun ⟨_, g, rfl⟩ => ⟨g, rfl⟩⟩)).symm
      obtain ⟨htr_PSp, htr_PGSp⟩ := tr_HM_sandwich hLit hPrimLit G
        (fun h hh u v => by obtain ⟨⟨π, hπ⟩, rfl⟩ := hh; exact hperp_inv π hπ u v)
        (fun h hh x y z => by obtain ⟨⟨π, hπ⟩, rfl⟩ := hh; exact hline_inv π hπ x y z)
        hHM_prim (by rw [hcard_HM]; exact lt_of_le_of_lt (Nat.pow_le_pow_left G.hMn 8) hbig)
      obtain ⟨⟨ω₀, hω₀0, hω₀1, hω₀2, hω₀3⟩, hgen_spec⟩ := genGroup_gensM_eq G htr_PSp htr_PGSp
      let g0 := (findFieldAuts S).1
      let auts := (findFieldAuts S).2
      let wOf : Fin S.q → Fin M := fun c =>
        findPointOfVec S fun k => if k.1 = 0 then S.oneQ else if k.1 = 1 then c else S.zeroQ
      let orbs4_pts := ((tupleOrbFastP h_pts b_pts 4).run O).map castOrb
      have h4_isSome : ∃ O₄_p, orbs4_pts.find? (fun O₄' =>
          O₄'.any fun ω => ω 0 == S.p0 && ω 1 == S.q0 && ω 2 == wOf S.oneQ && ω 3 == wOf g0) = some O₄_p := by
        obtain ⟨B₄, hB₄_in, hω₀B⟩ := (tupleOrbFastP_spec hO hgood_H 4).1 (ω₀.trans eH.symm.toEmbedding)
        have hmem4 : castOrb B₄ ∈ orbs4_pts := List.mem_map.2 ⟨B₄, hB₄_in, rfl⟩
        have hpred4 : ((castOrb B₄).any fun ω =>
            ω 0 == S.p0 && ω 1 == S.q0 && ω 2 == wOf S.oneQ && ω 3 == wOf g0) = true := by
          rw [List.any_eq_true]
          refine ⟨ω₀, List.mem_map.2 ⟨_, hω₀B, by ext i; rfl⟩, ?_⟩
          simp only [hω₀0, hω₀1, hω₀2, hω₀3, Bool.and_eq_true, beq_iff_eq]
          exact ⟨⟨⟨trivial, trivial⟩, rfl⟩, rfl⟩
        cases hf4 : orbs4_pts.find? (fun O₄' =>
            O₄'.any fun ω => ω 0 == S.p0 && ω 1 == S.q0 && ω 2 == wOf S.oneQ && ω 3 == wOf g0) with
        | none =>
          exfalso
          have := List.find?_eq_none.1 hf4 (castOrb B₄) hmem4
          simp [hpred4] at this
        | some O₄_p => exact ⟨O₄_p, rfl⟩
      obtain ⟨O₄_p, h4_eq⟩ := h4_isSome
      have hO₄p_mem : O₄_p ∈ orbs4_pts := List.mem_of_find?_eq_some h4_eq
      obtain ⟨B₄, hB₄_in, rfl⟩ := List.mem_map.1 hO₄p_mem
      have hO₄p_has : ∃ ω ∈ castOrb B₄, ω 0 = S.p0 ∧ ω 1 = S.q0 ∧ ω 2 = wOf S.oneQ ∧ ω 3 = wOf g0 := by
        have hpred := List.find?_some (p := fun O₄' : List (Fin 4 ↪ Fin M) =>
          O₄'.any fun ω => ω 0 == S.p0 && ω 1 == S.q0 && ω 2 == wOf S.oneQ && ω 3 == wOf g0) h4_eq
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hpred
        obtain ⟨ω, hω, ⟨⟨h0, h1⟩, h2⟩, h3⟩ := hpred
        exact ⟨ω, hω, h0, h1, h2, h3⟩
      have hgenM_eq := hgen_spec (castOrb B₄) hO₄p_has (hcast_closed B₄ hB₄_in)
      set gensM := ((List.finRange M).flatMap fun y =>
          ((List.finRange S.q).filter fun c => c != S.zeroQ).map fun c => sympTransvOnM S y c) ++
        ((auts.filter fun σ => (castOrb B₄).any fun ω =>
            ω 0 == S.p0 && ω 1 == S.q0 && ω 2 == wOf S.oneQ && ω 3 == wOf (σ g0)).map fun σ =>
          frobOnM S σ)
      have hno_none : (gensM.map (liftPermViaInc? inc)).any Option.isNone = false := by
        rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
        rintro ⟨opt, hopt, hnone⟩
        obtain ⟨g, hg_mem, rfl⟩ := List.mem_map.1 hopt
        have hgH : g ∈ H_M := hgenM_eq ▸ Subgroup.subset_closure hg_mem
        obtain ⟨⟨π₀, hπ₀⟩, rfl⟩ := hgH
        change (liftPermViaInc? inc (permOnSubsetFamily B_dom π₀)).isNone = true at hnone
        rw [show liftPermViaInc? inc (permOnSubsetFamily B_dom π₀) = some π₀ from hlift_ok π₀ hπ₀] at hnone
        cases hnone
      refine ⟨(gensM.map (liftPermViaInc? inc)).filterMap id, ?_⟩
      unfold tryG5SpaceP
      simp only [inc, decide_eq_true hinc_nd, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Prog.run_bind, hres, run_factorQP, bne_iff_ne, ne_eq, hfac1, not_true_eq_false, hHdeg, ↓reduceDIte]
      change Prog.run O (if orbs2_pts.isEmpty then (pure none : GProg (Option (List (Perm (Fin f.natDegree)))))
        else do
          let compsList ← orbs2_pts.mapM gcP
          if !compsList.all (fun cs => cs.length == 1) then pure none
          else do
            let orbs4_raw ← tupleOrbFastP h_pts b_pts 4
            let orbs4_pts' : List (List (Fin 4 ↪ Fin M)) := orbs4_raw.map castOrb
            match orbs4_pts'.find? (fun O₄' : List (Fin 4 ↪ Fin M) =>
                O₄'.any fun ω => ω 0 == S.p0 && ω 1 == S.q0 && ω 2 == wOf S.oneQ && ω 3 == wOf g0) with
            | none => pure none
            | some O₄' =>
              let activeAuts := auts.filter fun σ =>
                O₄'.any fun ω => ω 0 == S.p0 && ω 1 == S.q0 && ω 2 == wOf S.oneQ && ω 3 == wOf (σ g0)
              let transvM := (List.finRange M).flatMap fun y =>
                ((List.finRange S.q).filter fun c => c != S.zeroQ).map fun c => sympTransvOnM S y c
              let frobM := activeAuts.map fun σ => frobOnM S σ
              let gensM' := transvM ++ frobM
              stepsP (gensM'.length * (f.natDegree ^ 2 * M + 1) + M ^ 4 + 1)
              let lifted := gensM'.map (liftPermViaInc? inc)
              if lifted.any Option.isNone then pure none
              else pure (some (lifted.filterMap id))) = _
      rw [ho2_nonempty]
      simp only [Bool.false_eq_true, ↓reduceIte, Prog.run_bind, Prog.run_mapM]
      rw [show (orbs2_pts.map fun O₂' => (gcP O₂').run O) = orbs2_pts.map gc from
        List.map_congr_left fun _ _ => run_graphComponentsP O _]
      rw [hall_conn]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.run_bind]
      rw [show (((tupleOrbFastP h_pts b_pts 4).run O).map castOrb).find? (fun O₄' : List (Fin 4 ↪ Fin M) =>
          O₄'.any fun ω => ω 0 == S.p0 && ω 1 == S.q0 && ω 2 == wOf S.oneQ && ω 3 == wOf g0) =
          some (castOrb B₄) from h4_eq]
      simp only [Prog.run_bind]
      change Prog.run O (if (gensM.map (liftPermViaInc? inc)).any Option.isNone then (pure none : GProg _)
        else pure (some ((gensM.map (liftPermViaInc? inc)).filterMap id))) = _
      rw [hno_none]
      simp only [Bool.false_eq_true, ↓reduceIte, Prog.run_pure']; rfl
    obtain ⟨gens, hgens⟩ := htry_space
    have htry_pair : (tryG5PairP f a O₂ O₄).run O = some gens := by
      unfold tryG5PairP
      dsimp only
      have hself' : isSelfPairedOrb2 E₀ = true := hself
      have hbary' : isBaryParaOrb4 E₀ O₄ = true := hbary
      dsimp only [E₀] at hself' hbary'
      rw [hself', hbary']
      simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Prog.run_bind,
        run_graphComponentsP]
      have hdom' : buildDomClasses E₀ (graphComponents (edgeParaGraph E₀ O₄)) =
          some ⟨M, B_dom, rep⟩ := hdom
      dsimp only [E₀] at hdom'
      rw [hdom']
      simp only [decide_eq_true hM4, decide_eq_true hMn, Bool.and_self, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, Prog.run_bind]
      rw [hS_eq]
      simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact hgens
    exact firstSomeM_isSome hpair_mem htry_pair

/-- **Top-level `Spec.lean` QRH-free `AS` branch contract for `f2Q_G5BranchP`**. -/
theorem f2Q_G5BranchP_isASBranchQRHFreeAlg :
    IsASBranchQRHFreeAlg (fun _ ℓ => IsF2Q_G5 (GalLab _ ℓ)) f2Q_G5BranchP := by
  intro O hO
  refine ⟨fun _ hLit hPrimLit f a ℓ hg _ =>
    ⟨fun gens hrun => f2Q_G5BranchP_sound hO hLit hPrimLit hg hrun,
     fun _ hG5 => f2Q_G5BranchP_complete hO hLit hPrimLit hg hG5⟩,
    fun hA => f2Q_G5BranchP_cost hO hA⟩

/-! ## 6. Axiom hygiene audit -/

#print axioms GaloisGroups.E2E.Primitive.f2Q_G5BranchP_sound
#print axioms GaloisGroups.E2E.Primitive.f2Q_G5BranchP_cost
#print axioms GaloisGroups.E2E.Primitive.f2Q_G5BranchP_complete
#print axioms GaloisGroups.E2E.Primitive.f2Q_G5BranchP_isASBranchQRHFreeAlg

end GaloisGroups.E2E.Primitive
