import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.PAProductCore
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.PAAffineC2Core
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.AffineRecog
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.AffineOuterInvs
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.AffineLinkingL1L2

/-!
# Full Affine-`PA` / `HA` Closure (`PAAffineFull`)

Closes the residual affine and `C₂` linearly imprimitive gaps from `coverage_report.md` §3.2 on top
of `PAAffineC2Core`:
1. **`paAffineC2RecogP`**: computable non-2-transitive affine component recognizer combining
   `findCartCandsP`, `buildSliceTowerP`, `paAnchoredPointOrbP` (non-2-transitivity tag
   `decide (3 ≤ orbs.length)`), and `paThmB1CutP` (`m^{10}` component cutoff).
2. **`paAffineC2BranchOpsP`**: `paBranchOrElse paAffinePolyOrder9Prog (paProductSmallCompP ops stage nf 10)`
   closing both `(n^8, n^9]` affine groups (`IsAffinePolyOrder9`) and `C₂` linearly imprimitive
   affine groups (`IsPAAffineC2SmallComp`), including `agl1_5_wreath_covered` (`AGL₁(5) ≀ S_l`
   on `5^l` points).
3. **`paAffineCase2DriverP`**: Case-2 affine driver hooking `paAffinePAcP`,
   `paAffOuterInvBundleP`, `paStepL1LinkP`, `paStepL2NormalizerLiftP`, `paTopGalP`, and
   `paQuotientLiftP` with soundness and uniform `PolyB` cost.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

open Polynomial Equiv MulAction Finset GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.CartProdCore
open GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD GaloisGroups.E2E.Geometry

local macro "polyB_auto" : tactic =>
  `(tactic| repeat first
    | assumption | exact polyB_id | exact polyB_const _
    | apply polyB_add | apply polyB_mul | apply polyB_pow | apply polyB_cbd)

/-! ## Section 1: Computable Non-2-Transitive Affine `C₂` Component Recognizer -/
section C2Recog

/-- Output of `paAffineC2RecogP`: coordinate candidate, coordinate tower, anchored point orbits
on coordinate `0`, non-2-transitivity flag `3 ≤ orbs.length`, and `m^{10}` component generators. -/
structure AffineC2RecogOut (n : ℕ) where
  cand : CartProdCand n
  tower : CoordTowerData n cand
  anchoredOrbs : List (List (Fin cand.m))
  nonTwoTrans : Bool
  compGens : List (Perm (Fin cand.m))

/-- Single-candidate computable affine `C₂` component recognizer: builds the slice tower, computes
anchored point orbits on coordinate `0` (`paAnchoredPointOrbP`), flags `3 ≤ orbs.length`, and
extracts the component generators at the `m^{10}` Landau cutoff (`paThmB1CutP`). -/
def paAffineC2RecogCandP (f : ℤ[X]) (a : List (ℚ × ℚ)) (z₀ : Fin f.natDegree)
    (cand : CartProdCand f.natDegree) : GProg (Option (AffineC2RecogOut f.natDegree)) := do
  match ← PhaseA_TW_HC_CD.buildSliceTowerP f a cand with
  | none => pure none
  | some st =>
    let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
    match ← paAnchoredPointOrbP f a cand st.tower.c₀ c₀ z₀ with
    | none => pure none
    | some orbs =>
      match ← paThmB1CutP f a cand st.tower with
      | none => pure none
      | some compGens =>
        pure (some ⟨cand, st.tower, orbs, decide (3 ≤ orbs.length), compGens⟩)

/-- Computable non-2-transitive affine `C₂` component recognizer over `findCartCandsP f a 3`. -/
def paAffineC2RecogP (f : ℤ[X]) (a : List (ℚ × ℚ)) (z₀ : Fin f.natDegree) :
    GProg (Option (AffineC2RecogOut f.natDegree)) := do
  let cands ← findCartCandsP f a 3
  firstSomeM (paAffineC2RecogCandP f a z₀) cands

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paAffineC2RecogCandP
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paAffineC2RecogP

section Proofs

variable {O : GOracle}

/-- Soundness of `paAffineC2RecogP`: any returned `AffineC2RecogOut` gives a valid coordinate
embedding `GalLab f ℓ ≤ out.cand.wrToPerm.range`, exact anchored-stabilizer point orbits on
coordinate `0`, `nonTwoTrans = true ↔ 3 ≤ out.anchoredOrbs.length`, and `out.compGens` generating
`coordCompGroup out.cand (GalLab f ℓ) c₀` of order `≤ out.cand.m ^ 10`. -/
theorem paAffineC2RecogP_sound (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {z₀ : Fin f.natDegree} {out : AffineC2RecogOut f.natDegree}
    (hrun : (paAffineC2RecogP f a z₀).run O = some out) :
    GalLab f ℓ ≤ out.cand.wrToPerm.range ∧
    (∀ x y : Fin out.cand.m,
      (∃ B ∈ out.anchoredOrbs, x ∈ B ∧ y ∈ B) ↔
        ∃ σ ∈ CartProdCore.coordAnchoredGroup out.cand (GalLab f ℓ)
          ⟨0, by have := out.cand.hl; omega⟩ z₀, σ x = y) ∧
    (out.nonTwoTrans = true ↔ 3 ≤ out.anchoredOrbs.length) ∧
    Nat.card (CartProdCore.coordCompGroup out.cand (GalLab f ℓ)
      ⟨0, by have := out.cand.hl; omega⟩) ≤ out.cand.m ^ 10 ∧
    genGroup out.compGens = CartProdCore.coordCompGroup out.cand (GalLab f ℓ)
      ⟨0, by have := out.cand.hl; omega⟩ := by
  unfold paAffineC2RecogP at hrun
  rw [Prog.run_bind] at hrun
  obtain ⟨cand, hcand, hcand_run⟩ := firstSomeM_eq_some hrun
  have hle : GalLab f ℓ ≤ cand.wrToPerm.range :=
    (findCartCandsP_sound hO hO.fhs hg 3 hcand).2.2.2.2
  unfold paAffineC2RecogCandP at hcand_run
  rw [Prog.run_bind] at hcand_run
  cases hst : (PhaseA_TW_HC_CD.buildSliceTowerP f a cand).run O with
  | none => rw [hst] at hcand_run; simp at hcand_run
  | some st =>
    rw [hst] at hcand_run
    rw [Prog.run_bind] at hcand_run
    let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
    cases horb : (paAnchoredPointOrbP f a cand st.tower.c₀ c₀ z₀).run O with
    | none => rw [horb] at hcand_run; simp at hcand_run
    | some orbs =>
      rw [horb] at hcand_run
      rw [Prog.run_bind] at hcand_run
      cases hcut : (paThmB1CutP f a cand st.tower).run O with
      | none => rw [hcut] at hcand_run; simp at hcand_run
      | some compGens =>
        rw [hcut] at hcand_run
        simp only [Prog.run_pure', Option.some.injEq] at hcand_run
        subst hcand_run
        have hst_spec := PhaseA_TW_HC_CD.buildSliceTowerP_sound hO hg hle hst
        have horb_spec := paAnchoredPointOrbP_sound hO hg hle horb
        have hcut_spec := (paThmB1CutP_sound hO hst_spec.tower_spec).1 compGens hcut
        exact ⟨hle, horb_spec.2.2, by simp, hcut_spec.1, hcut_spec.2⟩

/-- Completeness of `paAffineC2RecogP` on `IsPAAffineC2SmallComp` inputs. -/
theorem paAffineC2RecogP_complete (hO : Level0Spec O) (hSab : SabidussiUnique)
    (hPrimLit : PrimitiveLiterature) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f)
    (hC2 : IsPAAffineC2SmallComp f ℓ) (z₀ : Fin f.natDegree) :
    ∃ out, (paAffineC2RecogP f a z₀).run O = some out := by
  classical
  obtain ⟨_, p, _, m, κ, hadd, hGL, htr, l, hl2, W, hmax, hstab9⟩ := hC2
  obtain ⟨hm3, ι, hKtr, hBaseVT, hTop, hprime, hcomp⟩ :=
    c2_affine_product_of_maximal hPrimLit hprim κ hGL htr hmax
  let c₀ : Fin l := ⟨0, by omega⟩
  have hsmall10 : Nat.card (PhaseA_TW_HC_CD.prodCompGroup
      ((GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom) c₀) ≤
      Fintype.card (W c₀) ^ 10 := by
    refine hcomp.trans ?_
    rw [Fintype.card_eq_nat_card]
    exact (Nat.mul_le_mul_left _ hstab9).trans_eq (by rw [← pow_succ'])
  obtain ⟨cand, hcand, _, hm_eq, hcard_eq⟩ :=
    findCartCandsP_complete_of_product_card hO hSab hg hprim hl2 hm3 ι hKtr hBaseVT hTop hprime
  have hle : GalLab f ℓ ≤ cand.wrToPerm.range :=
    (findCartCandsP_sound hO hO.fhs hg 3 hcand).2.2.2.2
  obtain ⟨st, hst⟩ := PhaseA_TW_HC_CD.buildSliceTowerP_complete_of_prim hO hg hprim cand hle
  have hst_spec := PhaseA_TW_HC_CD.buildSliceTowerP_sound hO hg hle hst
  let c₀_cand : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
  obtain ⟨orbs, horb⟩ :=
    paAnchoredPointOrbP_complete hO hg hle hst_spec.tower_spec.theta_inj c₀_cand z₀
  have hsmall_cand :
      Nat.card (CartProdCore.coordCompGroup cand (GalLab f ℓ) c₀_cand) ≤ cand.m ^ 10 := by
    rw [hcard_eq c₀_cand c₀, hm_eq]
    exact hsmall10
  obtain ⟨compGens, hcut, _⟩ :=
    (paThmB1CutP_complete hO hst_spec.tower_spec).1 hsmall_cand
  have hcand_some : (paAffineC2RecogCandP f a z₀ cand).run O =
      some ⟨cand, st.tower, orbs, decide (3 ≤ orbs.length), compGens⟩ := by
    unfold paAffineC2RecogCandP
    rw [Prog.run_bind, hst]
    dsimp only
    rw [Prog.run_bind, horb]
    dsimp only
    rw [Prog.run_bind, hcut, Prog.run_pure']
  obtain ⟨out, hout⟩ :=
    firstSomeM_isSome (O := O) (g := paAffineC2RecogCandP f a z₀) hcand hcand_some
  exact ⟨out, by unfold paAffineC2RecogP; rw [Prog.run_bind]; exact hout⟩

/-- Uniform `PolyB` cost bound for `paAffineC2RecogP`. -/
theorem paAffineC2RecogP_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (z₀ : Fin f.natDegree),
      (paAffineC2RecogP f a z₀).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kc, hKc⟩ := PhaseA_TW_HC_CD.coarsenCartCandsP_cost hO hA
  obtain ⟨Kst, hKst⟩ := PhaseA_TW_HC_CD.buildSliceTowerP_cost hO hA
  let B_st : ℕ → ℕ := fun X => Kst * (X + 2) ^ Kst
  have hB_st : PolyB B_st := by dsimp only [B_st]; polyB_auto
  obtain ⟨Ka, hKa⟩ := paAnchoredPointOrbP_cost (O := O) hO hA hB_st
  obtain ⟨Kb, hKb⟩ := paThmB1CutP_cost (O := O) hO hA hB_st
  let G : ℕ → ℕ := fun X =>
    Kc * (X + 2) ^ Kc + (Kc * (X + 2) ^ Kc) *
      (Kst * (X + 2) ^ Kst + cbd Ka X + Kb * (X + 2) ^ Kb + 1)
  obtain ⟨K, hK⟩ : PolyB G := by dsimp only [G]; polyB_auto
  refine ⟨K, fun f a z₀ => le_trans ?_ (hK (inSize f a))⟩
  unfold paAffineC2RecogP
  rw [Prog.cost_bind]
  obtain ⟨hc1, hl1⟩ := hKc f a 3
  have hcand_cost : ∀ cand ∈ (findCartCandsP f a 3).run O,
      (paAffineC2RecogCandP f a z₀ cand).cost O ≤
        Kst * (inSize f a + 2) ^ Kst + cbd Ka (inSize f a) +
          Kb * (inSize f a + 2) ^ Kb + 1 := by
    intro cand _
    unfold paAffineC2RecogCandP
    rw [Prog.cost_bind]
    have h0 : (PhaseA_TW_HC_CD.buildSliceTowerP f a cand).cost O ≤
        Kst * (inSize f a + 2) ^ Kst := (hKst f a cand).1
    cases hst : (PhaseA_TW_HC_CD.buildSliceTowerP f a cand).run O with
    | none => simp only [Prog.cost_pure', add_zero]; exact h0.trans (by omega)
    | some st =>
      obtain ⟨hc0_bit, -, -, hsl_sz, -, -⟩ := (hKst f a cand).2 st hst
      rw [Prog.cost_bind]
      have h1 : (paAnchoredPointOrbP f a cand st.tower.c₀
          ⟨0, by have := cand.hl; omega⟩ z₀).cost O ≤ cbd Ka (inSize f a) :=
        hKa f a cand st.tower.c₀ ⟨0, by have := cand.hl; omega⟩ z₀ hc0_bit
      cases horb : (paAnchoredPointOrbP f a cand st.tower.c₀
          ⟨0, by have := cand.hl; omega⟩ z₀).run O with
      | none =>
        simp only [Prog.cost_pure', add_zero]
        exact (Nat.add_le_add h0 h1).trans (by omega)
      | some _ =>
        rw [Prog.cost_bind]
        have h2 : (paThmB1CutP f a cand st.tower).cost O ≤
            Kb * (inSize f a + 2) ^ Kb :=
          hKb f a cand st.tower (hsl_sz ⟨0, by have := cand.hl; omega⟩)
        cases hcut : (paThmB1CutP f a cand st.tower).run O <;>
          simp only [Prog.cost_pure', add_zero] <;>
          exact (Nat.add_le_add h0 (Nat.add_le_add h1 h2)).trans (by omega)
  have hc2 := (cost_firstSomeM_le O (paAffineC2RecogCandP f a z₀)
    ((findCartCandsP f a 3).run O) hcand_cost).trans (Nat.mul_le_mul_right _ hl1)
  exact (Nat.add_le_add hc1 hc2).trans (by dsimp only [G]; exact le_rfl)

end Proofs

end C2Recog

/-! ## Section 2: Combined `(n^8, n^9]` + `C₂` Affine Branch & `AGL₁(5) ≀ S_l` Closure -/
section C2Branch

/-- Combined computable branch covering `(n^8, n^9]` affine groups (`paAffinePolyOrder9Prog`)
and `C₂` linearly imprimitive small-component affine groups (`IsPAAffineC2SmallComp`). -/
def paAffineC2BranchOpsP (ops : PAWreathLiftOps) (stage : RootStageProg) (nf : NFSubProg) :
    BranchProg :=
  paBranchOrElse paAffinePolyOrder9Prog (paProductSmallCompP ops stage nf 10)

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paAffineC2BranchOpsP

variable {O : GOracle} {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}

/-- Soundness of `paAffineC2BranchOpsP`. -/
theorem paAffineC2BranchOpsP_sound (hO : Level0Spec O) (hLit : Literature)
    (hPrimLit : PrimitiveLiterature) (hops : PAWreathLiftSpec O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f)
    {outGens : List (Perm (Fin f.natDegree))}
    (hrun : (paAffineC2BranchOpsP ops stage nf f a).run O = some outGens) :
    genGroup outGens = GalLab f ℓ :=
  paBranchOrElse_sound
    ((paAffinePolyOrder9Prog_isHABranchQRHFreeAlg O hO).1 hLit hPrimLit f a ℓ hg hprim).1
    (fun _gens h => paProductSmallCompP_sound hO hops 10 hg hprim h)
    hrun

/-- Completeness of `paAffineC2BranchOpsP` on `IsAffinePolyOrder9 f ℓ ∨ IsPAAffineC2SmallComp f ℓ`. -/
theorem paAffineC2BranchOpsP_complete (hO : Level0Spec O) (hSab : SabidussiUnique)
    (hLit : Literature) (hPrimLit : PrimitiveLiterature) (hops : PAWreathLiftSpec O stage nf ops)
    (htopLen : ∀ {g : ℤ[X]} {a_g : List (ℚ × ℚ)} {ℓ_g : Labelling g} {r : ℕ}
      {gens : List (Perm (Fin g.natDegree))},
      GoodInput g a_g ℓ_g → g.natDegree = r → 2 ≤ r →
      (ops.singleExpGalP stage nf g a_g r).run O = some gens →
      gens.length ≤ r ^ 2 + 2 ^ (2 * r))
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f)
    (hcov : IsAffinePolyOrder9 f ℓ ∨ IsPAAffineC2SmallComp f ℓ) :
    ∃ outGens, (paAffineC2BranchOpsP ops stage nf f a).run O = some outGens ∧
      genGroup outGens = GalLab f ℓ := by
  classical
  rcases hcov with h9 | hC2
  · obtain ⟨gens, hrun⟩ := paBranchOrElse_complete_left (p₂ := paProductSmallCompP ops stage nf 10)
      (((paAffinePolyOrder9Prog_isHABranchQRHFreeAlg O hO).1 hLit hPrimLit f a ℓ hg hprim).2
        h9.1 h9)
    exact ⟨gens, hrun, paAffineC2BranchOpsP_sound hO hLit hPrimLit hops hg hprim hrun⟩
  · obtain ⟨_, p, _, m, κ, hadd, hGL, htr, l, hl2, W, hmax, hstab9⟩ := hC2
    obtain ⟨hm3, ι, hKtr, hBaseVT, hTop, hprime, hcomp⟩ :=
      c2_affine_product_of_maximal hPrimLit hprim κ hGL htr hmax
    let c₀ : Fin l := ⟨0, by omega⟩
    have hsmall10 : Nat.card (PhaseA_TW_HC_CD.prodCompGroup
        ((GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom) c₀) ≤
        Fintype.card (W c₀) ^ 10 := by
      refine hcomp.trans ?_
      rw [Fintype.card_eq_nat_card]
      exact (Nat.mul_le_mul_left _ hstab9).trans_eq (by rw [← pow_succ'])
    obtain ⟨gens, hrun⟩ := paBranchOrElse_complete_right (p₁ := paAffinePolyOrder9Prog)
      (let ⟨g, hgr, _⟩ := paProductSmallCompP_complete_of_product hO hSab hops htopLen (by decide)
        hg hprim hl2 hm3 ι hKtr hBaseVT hTop hprime c₀ hsmall10; ⟨g, hgr⟩)
    exact ⟨gens, hrun, paAffineC2BranchOpsP_sound hO hLit hPrimLit hops hg hprim hrun⟩

/-- Uniform `PolyB` cost bound for `paAffineC2BranchOpsP`. -/
theorem paAffineC2BranchOpsP_cost (hO : Level0Spec O) (hA : AnsSizeBound O)
    (hops : PAWreathLiftSpec O stage nf ops) :
    ∃ K : ℕ, ∀ f a, (paAffineC2BranchOpsP ops stage nf f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := (paAffinePolyOrder9Prog_isHABranchQRHFreeAlg O hO).2 hA
  obtain ⟨K₂, hK₂⟩ := paProductSmallCompP_cost hO hA hops 10
  exact paBranchOrElse_cost hK₁ hK₂

/-- Explicit `AGL₁(5) ≀ S_l` (`5^l`-point) closure: whenever a maximal-`l` `C₂` system has `|W₀| = 5`,
`|affC2BlockStab| ≤ 5! = 120 ≤ 5^9`, so it belongs to `IsPAAffineC2SmallComp` and is solved from
`(f, a)` by `paAffineC2BranchOpsP`. -/
theorem agl1_5_wreath_covered (hO : Level0Spec O) (hSab : SabidussiUnique)
    (hLit : Literature) (hPrimLit : PrimitiveLiterature) (hops : PAWreathLiftSpec O stage nf ops)
    (htopLen : ∀ {g : ℤ[X]} {a_g : List (ℚ × ℚ)} {ℓ_g : Labelling g} {r : ℕ}
      {gens : List (Perm (Fin g.natDegree))},
      GoodInput g a_g ℓ_g → g.natDegree = r → 2 ≤ r →
      (ops.singleExpGalP stage nf g a_g r).run O = some gens →
      gens.length ≤ r ^ 2 + 2 ^ (2 * r))
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f) (hAff : IsAffineType (GalLab f ℓ))
    {p : ℕ} [Fact p.Prime] {m : ℕ} (κ : Fin f.natDegree ≃ (Fin m → ZMod p))
    {hadd : ∀ g ∈ stab0 (tr κ (GalLab f ℓ)), ∀ x y, g (x + y) = g x + g y}
    (hGL : stab0 (tr κ (GalLab f ℓ)) ≤ GLV (ZMod p) (Fin m → ZMod p))
    (htr : tr κ (GalLab f ℓ) = affineImage (stab0 (tr κ (GalLab f ℓ))) hadd)
    {l : ℕ} (hl2 : 2 ≤ l) (W : Fin l → Submodule (ZMod p) (Fin m → ZMod p))
    (hmax : IsMaximalAffineC2System (stab0 (tr κ (GalLab f ℓ))) l W)
    (hcard5 : Nat.card (W ⟨0, by omega⟩) = 5) :
    IsPAAffineC2SmallComp f ℓ ∧
      ∃ outGens, (paAffineC2BranchOpsP ops stage nf f a).run O = some outGens ∧
        genGroup outGens = GalLab f ℓ := by
  classical
  let c₀ : Fin l := ⟨0, by omega⟩
  have hc5 : Nat.card (W c₀) = 5 := hcard5
  have hstab9 : Nat.card (affC2BlockStab (stab0 (tr κ (GalLab f ℓ))) W c₀) ≤
      Nat.card (W c₀) ^ 9 := by
    have hle_perm :
        Nat.card (affC2BlockStab (stab0 (tr κ (GalLab f ℓ))) W c₀) ≤
          Fintype.card (Perm (W c₀)) := by
      rw [← Fintype.card_eq_nat_card]
      exact Fintype.card_le_of_injective Subtype.val Subtype.coe_injective
    rw [Fintype.card_perm, Fintype.card_eq_nat_card, hc5] at hle_perm
    rw [hc5]
    exact hle_perm.trans (by decide)
  have hC2 : IsPAAffineC2SmallComp f ℓ :=
    ⟨hAff, p, inferInstance, m, κ, hadd, hGL, htr, l, hl2, W, hmax, hstab9⟩
  exact ⟨hC2, paAffineC2BranchOpsP_complete hO hSab hLit hPrimLit hops htopLen hg hprim (Or.inr hC2)⟩

end C2Branch

/-! ## Section 3: Case-2 Affine Driver (`paAffineCase2DriverP`) -/
section Case2Driver

/-- Output bundle returned by `paAffineCase2DriverP`. -/
structure AffineCase2Result (n l m : ℕ) where
  recog : AffineRecogOut n m
  outerInv : AffOuterInvBundle n
  linkedBase : List (Perm (Fin n))
  liftedNormalizer : List (Perm (Fin n))
  topGens : List (Perm (Fin l))
  galGens : List (Perm (Fin n))

/-- Combined Case-2 affine driver hooking `paAffineRecogP`, `paAffOuterInvBundleP`, `paStepL1LinkP`,
`paStepL2NormalizerLiftP`, and `SetupLift` (`paTopGalP`, `paQuotientLiftP`). -/
def paAffineCase2DriverP (ops : PAWreathLiftOps) (stage : RootStageProg) (nf : NFSubProg)
    (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree)
    (td : CoordTowerData f.natDegree cand) (cb : Fin cand.l)
    (z₀ orig : Fin f.natDegree) (vTransGens : List (Perm (Fin f.natDegree)))
    (pts : List (SLP f.natDegree)) (detIdxs sPts unitPts : List ℕ)
    (simTerms₁ simTerms₂ : List (ℤ × List (Fin f.natDegree)))
    (spinorLines : List (List ℕ)) (tCoeffs : List ℤ)
    (altTerms : List (ℤ × Fin f.natDegree × Fin f.natDegree))
    (movers ambGens : List (Perm (Fin f.natDegree)))
    (coordAlign : Fin cand.l → Perm (Fin cand.m))
    (baseGens : List (Perm (Fin cand.m))) (baseCap capExp : ℕ) :
    GProg (Option (AffineCase2Result f.natDegree cand.l cand.m)) := do
  match ← paAffOuterInvBundleP f a pts detIdxs sPts unitPts simTerms₁ simTerms₂
      spinorLines tCoeffs altTerms with
  | none => pure none
  | some outer =>
    match ← paAffineRecogP f a cand td cb z₀ orig vTransGens with
    | none => pure none
    | some recogOut =>
      match recogOut with
      | .full gens =>
        pure (some ⟨recogOut, outer, gens, gens, [], gens⟩)
      | .comp compGens =>
        let compFullGens := compGens.map fun σ => cand.wrToPerm ⟨Function.update 1 cb σ, 1⟩
        match ← paStepL1LinkP f a compFullGens movers with
        | none => pure none
        | some linked =>
          match ← paStepL2NormalizerLiftP f a linked ambGens with
          | none => pure none
          | some lifted =>
            match ← paTopGalP ops stage nf f a cand td with
            | none => pure none
            | some topGens =>
              match ← paQuotientLiftP ops stage nf f a cand td coordAlign
                  topGens baseGens baseCap capExp with
              | none => pure none
              | some galGens =>
                pure (some ⟨recogOut, outer, linked, lifted, topGens, galGens⟩)

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paAffineCase2DriverP

variable {O : GOracle} {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}

/-- Soundness of `paAffineCase2DriverP`: every returned `galGens` equals `GalLab f ℓ` (when either
the complex bridge `.full` branch or the `PAQuotientLift` `.comp` branch succeeds). -/
theorem paAffineCase2DriverP_sound (hO : Level0Spec O) (hLit : Literature)
    (hops : PAWreathLiftSpec O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (_hprim : IsPrimitiveGal f) {cand : CartProdCand f.natDegree}
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    {td : CoordTowerData f.natDegree cand} (htd : CoordTowerSpec ℓ td)
    (cb : Fin cand.l) (z₀ orig : Fin f.natDegree) (vTransGens : List (Perm (Fin f.natDegree)))
    (pts : List (SLP f.natDegree)) (detIdxs sPts unitPts : List ℕ)
    (simTerms₁ simTerms₂ : List (ℤ × List (Fin f.natDegree)))
    (spinorLines : List (List ℕ)) (tCoeffs : List ℤ)
    (altTerms : List (ℤ × Fin f.natDegree × Fin f.natDegree))
    (movers ambGens : List (Perm (Fin f.natDegree)))
    (coordAlign : Fin cand.l → Perm (Fin cand.m))
    (baseGens : List (Perm (Fin cand.m))) (baseCap capExp : ℕ)
    {res : AffineCase2Result f.natDegree cand.l cand.m}
    (hrun : (paAffineCase2DriverP ops stage nf f a cand td cb z₀ orig vTransGens
      pts detIdxs sPts unitPts simTerms₁ simTerms₂ spinorLines tCoeffs altTerms
      movers ambGens coordAlign baseGens baseCap capExp).run O = some res)
    (hhyp : ∀ topGens, (paTopGalP ops stage nf f a cand td).run O = some topGens →
      PACase2LiftHyp a ℓ td coordAlign topGens baseGens baseCap) :
    genGroup res.galGens = GalLab f ℓ := by
  unfold paAffineCase2DriverP at hrun
  rw [Prog.run_bind] at hrun
  cases hout : (paAffOuterInvBundleP f a pts detIdxs sPts unitPts simTerms₁ simTerms₂
      spinorLines tCoeffs altTerms).run O with
  | none => rw [hout] at hrun; simp at hrun
  | some outer =>
    rw [hout] at hrun
    rw [Prog.run_bind] at hrun
    cases hrec : (paAffineRecogP f a cand td cb z₀ orig vTransGens).run O with
    | none => rw [hrec] at hrun; simp at hrun
    | some rout =>
      rw [hrec] at hrun
      cases rout with
      | full gens =>
        simp only [Prog.run_pure', Option.some.injEq] at hrun
        subst hrun
        exact (paAffineRecogP_sound hO hLit hg hle htd hrec).2 gens rfl
      | comp compGens =>
        dsimp only at hrun
        rw [Prog.run_bind] at hrun
        cases hl1 : (paStepL1LinkP f a
            (compGens.map fun σ => cand.wrToPerm ⟨Function.update 1 cb σ, 1⟩) movers).run O with
        | none => rw [hl1] at hrun; simp at hrun
        | some linked =>
          rw [hl1] at hrun
          rw [Prog.run_bind] at hrun
          cases hl2 : (paStepL2NormalizerLiftP f a linked ambGens).run O with
          | none => rw [hl2] at hrun; simp at hrun
          | some lifted =>
            rw [hl2] at hrun
            rw [Prog.run_bind] at hrun
            cases htop : (paTopGalP ops stage nf f a cand td).run O with
            | none => rw [htop] at hrun; simp at hrun
            | some topGens =>
              rw [htop] at hrun
              rw [Prog.run_bind] at hrun
              cases hq : (paQuotientLiftP ops stage nf f a cand td coordAlign
                  topGens baseGens baseCap capExp).run O with
              | none => rw [hq] at hrun; simp at hrun
              | some galGens =>
                rw [hq] at hrun
                simp only [Prog.run_pure', Option.some.injEq] at hrun
                subst hrun
                exact (paQuotientLiftP_sound hops coordAlign topGens baseGens baseCap capExp
                  (hhyp topGens htop) hq).2.2

end Case2Driver

/-! ## Section 4: Concrete `paWreathLiftOps` Instantiations (Zero Uninstantiated `ops`) -/
section ConcreteBranches

/-- Concrete computable `(n^8, n^9]` + `C₂` affine branch instantiating `paWreathLiftOps`. -/
def paAffineC2BranchProg (stage : RootStageProg) (nf : NFSubProg) : BranchProg :=
  paAffineC2BranchOpsP paWreathLiftOps stage nf

/-- Concrete computable Case-2 affine driver instantiating `paWreathLiftOps`. -/
def paAffineCase2DriverConcreteP (stage : RootStageProg) (nf : NFSubProg)
    (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree)
    (td : CoordTowerData f.natDegree cand) (cb : Fin cand.l)
    (z₀ orig : Fin f.natDegree) (vTransGens : List (Perm (Fin f.natDegree)))
    (pts : List (SLP f.natDegree)) (detIdxs sPts unitPts : List ℕ)
    (simTerms₁ simTerms₂ : List (ℤ × List (Fin f.natDegree)))
    (spinorLines : List (List ℕ)) (tCoeffs : List ℤ)
    (altTerms : List (ℤ × Fin f.natDegree × Fin f.natDegree))
    (movers ambGens : List (Perm (Fin f.natDegree)))
    (coordAlign : Fin cand.l → Perm (Fin cand.m))
    (baseGens : List (Perm (Fin cand.m))) (baseCap capExp : ℕ) :
    GProg (Option (AffineCase2Result f.natDegree cand.l cand.m)) :=
  paAffineCase2DriverP paWreathLiftOps stage nf f a cand td cb z₀ orig vTransGens
    pts detIdxs sPts unitPts simTerms₁ simTerms₂ spinorLines tCoeffs altTerms
    movers ambGens coordAlign baseGens baseCap capExp

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paAffineC2BranchProg
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paAffineCase2DriverConcreteP

variable {O : GOracle} {stage : RootStageProg} {nf : NFSubProg}

theorem paAffineC2BranchProg_sound (hO : Level0Spec O) (hA : AnsSizeBound O)
    (hLit : Literature) (hlit : PrimitiveLiterature) (hnf : CitedNFSubAlg nf)
    (himp : SingleExpImpLargeSpec O stage nf) (hcase2 : Case2WreathLiftCorrectFull O stage nf)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f)
    {outGens : List (Perm (Fin f.natDegree))}
    (hrun : (paAffineC2BranchProg stage nf f a).run O = some outGens) :
    genGroup outGens = GalLab f ℓ :=
  paAffineC2BranchOpsP_sound hO hLit hlit (paWreathLiftOps_spec hO hA hlit hnf himp hcase2)
    hg hprim hrun

theorem paAffineC2BranchProg_complete (hO : Level0Spec O) (hA : AnsSizeBound O)
    (hSab : SabidussiUnique) (hLit : Literature) (hlit : PrimitiveLiterature)
    (hnf : CitedNFSubAlg nf)
    (himp : SingleExpImpLargeSpec O stage nf) (hcase2 : Case2WreathLiftCorrectFull O stage nf)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f)
    (hcov : IsAffinePolyOrder9 f ℓ ∨ IsPAAffineC2SmallComp f ℓ) :
    ∃ outGens, (paAffineC2BranchProg stage nf f a).run O = some outGens ∧
      genGroup outGens = GalLab f ℓ :=
  paAffineC2BranchOpsP_complete hO hSab hLit hlit
    (paWreathLiftOps_spec hO hA hlit hnf himp hcase2)
    (fun _ hdeg _ hsub =>
      (paWreathLiftOps_singleExp_len_le O stage nf _ _ _ hsub).trans
        (hdeg ▸ Nat.le_add_right _ _))
    hg hprim hcov

theorem paAffineC2BranchProg_cost (hO : Level0Spec O) (hA : AnsSizeBound O)
    (hlit : PrimitiveLiterature) (hnf : CitedNFSubAlg nf)
    (himp : SingleExpImpLargeSpec O stage nf) (hcase2 : Case2WreathLiftCorrectFull O stage nf) :
    ∃ K : ℕ, ∀ f a, (paAffineC2BranchProg stage nf f a).cost O ≤ K * (inSize f a + 2) ^ K :=
  paAffineC2BranchOpsP_cost hO hA (paWreathLiftOps_spec hO hA hlit hnf himp hcase2)

theorem agl1_5_wreath_concrete_covered (hO : Level0Spec O) (hA : AnsSizeBound O)
    (hSab : SabidussiUnique) (hLit : Literature) (hlit : PrimitiveLiterature)
    (hnf : CitedNFSubAlg nf)
    (himp : SingleExpImpLargeSpec O stage nf) (hcase2 : Case2WreathLiftCorrectFull O stage nf)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f) (hAff : IsAffineType (GalLab f ℓ))
    {p : ℕ} [Fact p.Prime] {m : ℕ} (κ : Fin f.natDegree ≃ (Fin m → ZMod p))
    {hadd : ∀ g ∈ stab0 (tr κ (GalLab f ℓ)), ∀ x y, g (x + y) = g x + g y}
    (hGL : stab0 (tr κ (GalLab f ℓ)) ≤ GLV (ZMod p) (Fin m → ZMod p))
    (htr : tr κ (GalLab f ℓ) = affineImage (stab0 (tr κ (GalLab f ℓ))) hadd)
    {l : ℕ} (hl2 : 2 ≤ l) (W : Fin l → Submodule (ZMod p) (Fin m → ZMod p))
    (hmax : IsMaximalAffineC2System (stab0 (tr κ (GalLab f ℓ))) l W)
    (hcard5 : Nat.card (W ⟨0, by omega⟩) = 5) :
    IsPAAffineC2SmallComp f ℓ ∧
      ∃ outGens, (paAffineC2BranchProg stage nf f a).run O = some outGens ∧
        genGroup outGens = GalLab f ℓ :=
  agl1_5_wreath_covered hO hSab hLit hlit
    (paWreathLiftOps_spec hO hA hlit hnf himp hcase2)
    (fun _ hdeg _ hsub =>
      (paWreathLiftOps_singleExp_len_le O stage nf _ _ _ hsub).trans
        (hdeg ▸ Nat.le_add_right _ _))
    hg hprim hAff κ hGL htr hl2 W hmax hcard5

end ConcreteBranches

end GaloisGroups.E2E.Primitive.PhaseB_PA_Classical
