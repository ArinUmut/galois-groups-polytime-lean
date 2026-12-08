import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.PAProductCore
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.POmega2fSetup
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.PSpPOmega

/-!
# `PA PΩ^ε_{2m₀}(2^f)` Branch (`POmega2fBranch`)

Closes the `PA`-type even-characteristic orthogonal branch:
1. `IsPAPOmega2fGlobalBounded` and `paPOmega2fBoundedProg` (`|G| ≤ n^{10}`), with `IsPABranchAlg`.
2. `IsPAPOmega2fSmallComp` (`|H_c| ≤ |S_pts|^{10}`) and `IsPAPOmega2fGeometric m₀` with
   `pa_pomega2f_smallComp_of_m0_le_four`: **all** `m₀ ≤ 4` cases (in particular `PΩ^+_8(2^f)`
   with triality `k ≤ 6`) have `|H_c| ≤ |S_pts|^{10}` via `m0_ge_five_of_card_orth_gt_pow10`,
   hence are solved from `(f, a)` by `paPOmega2fSmallCompOpsP`.
3. `paPOmega2fKSNCase2DriverP`: computable Case-2 driver (`5 ≤ m₀`) hooking
   `OuterShared.Orth2fKSN.Bridge` (`paPOmega2fKSNBuildP`, `paPOmega2fKSNDicksonSLPP`),
   `SetupCore.paLinkingIrredTestP`, and `SetupLift` (`paTopGalP`, `paQuotientLiftP`), with
   proved soundness, completeness, and uniform `PolyB` cost.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

open Polynomial Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CartProdCore
open GaloisGroups.E2E.Primitive.OuterShared
open GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open scoped Classical
open scoped LinearAlgebra.Projectivization

local macro "polyB_auto" : tactic =>
  `(tactic| repeat first
    | assumption | exact polyB_id | exact polyB_const _
    | apply polyB_add | apply polyB_mul | apply polyB_pow | apply polyB_cbd)

/-! ## Section 1: Orthogonal PA Regimes and `m₀ ≤ 4` Small-Component Collapse -/
section RegimePartition

/-- Global bounded `PA PΩ^ε_{2m₀}(2^f)` regime (`|G| ≤ n^{10}`). -/
abbrev IsPAPOmega2fGlobalBounded (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  IsPAClassicalPSpPOmegaBounded f ℓ

/-- Small-component `PA PΩ^ε_{2m₀}(2^f)` regime: either global order `≤ n^{10}` or a primitive
product-action decomposition with prime component orbital graphs and component order
`≤ |Δ|^{10}`. -/
def IsPAPOmega2fSmallComp (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  IsPAType (GalLab f ℓ) ∧
  (Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 10 ∨
    ∃ (r : ℕ) (_ : 2 ≤ r) (Δ : Type) (_ : Fintype Δ) (_ : DecidableEq Δ)
      (_ : 3 ≤ Fintype.card Δ) (ι : Fin f.natDegree ≃ (Fin r → Δ))
      (K H : Subgroup (Perm Δ)),
      IsPretransitive K Δ ∧
      baseGroup K r ≤ (GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom ∧
      (GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom ≤ productGroup H r ∧
      (∀ (c₀ : Fin r) (x₀ y₀ : Δ) (hne : x₀ ≠ y₀),
        IsPrimeGraph (PhaseA_TW_HC_CD.symOrbGraph
          (PhaseA_TW_HC_CD.prodCompGroup
            ((GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom) c₀) x₀ y₀ hne)) ∧
      Nat.card (PhaseA_TW_HC_CD.prodCompGroup
        ((GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom) ⟨0, by omega⟩) ≤
        Fintype.card Δ ^ 10)

/-- Geometric `PA PΩ^ε_{2m₀}(2^f)` product-action witness at rank `m₀` (in characteristic `2`)
with projective component group `H_P ≤ PΓO_{2m₀}(2^e, Q)` bounding the coordinate-component
order `|prodCompGroup G' c₀| ≤ |H_P|`. -/
def IsPAPOmega2fGeometric (f : ℤ[X]) (ℓ : Labelling f) (m₀ : ℕ) : Prop :=
  IsPAType (GalLab f ℓ) ∧
  ∃ (r e : ℕ) (_ : 2 ≤ r) (_ : 1 ≤ e) (_ : 2 ≤ m₀)
    (Q : QuadraticForm (GaloisField 2 e) (Fin (2 * m₀) → GaloisField 2 e)),
    (QuadraticMap.polarBilin Q).Nondegenerate ∧
    ∃ (ι : Fin f.natDegree ≃
        (Fin r → {P : ℙ (GaloisField 2 e) (Fin (2 * m₀) → GaloisField 2 e) // Q P.rep = 0}))
      (K H_S : Subgroup (Perm
        {P : ℙ (GaloisField 2 e) (Fin (2 * m₀) → GaloisField 2 e) // Q P.rep = 0}))
      (H_P : Subgroup (Perm (ℙ (GaloisField 2 e) (Fin (2 * m₀) → GaloisField 2 e)))),
      IsPretransitive K
        {P : ℙ (GaloisField 2 e) (Fin (2 * m₀) → GaloisField 2 e) // Q P.rep = 0} ∧
      baseGroup K r ≤ (GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom ∧
      (GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom ≤ productGroup H_S r ∧
      (∀ (c₀ : Fin r)
        (x₀ y₀ : {P : ℙ (GaloisField 2 e) (Fin (2 * m₀) → GaloisField 2 e) // Q P.rep = 0})
        (hne : x₀ ≠ y₀),
        IsPrimeGraph (PhaseA_TW_HC_CD.symOrbGraph
          (PhaseA_TW_HC_CD.prodCompGroup
            ((GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom) c₀) x₀ y₀ hne)) ∧
      H_P ≤ PGammaO (GaloisField 2 e) (Fin (2 * m₀) → GaloisField 2 e) Q ∧
      Nat.card (PhaseA_TW_HC_CD.prodCompGroup
        ((GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom) ⟨0, by omega⟩) ≤
        Nat.card H_P

/-- Singular-point count lower bound for even orthogonal spaces (`2 ≤ m₀`, `1 ≤ e`): `|S_pts| ≥ 3`. -/
theorem pa_pomega2f_card_S_ge_three {e m₀ : ℕ} (he : 1 ≤ e) (hm : 2 ≤ m₀)
    (Q : QuadraticForm (GaloisField 2 e) (Fin (2 * m₀) → GaloisField 2 e))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    [Fintype {P : ℙ (GaloisField 2 e) (Fin (2 * m₀) → GaloisField 2 e) // Q P.rep = 0}] :
    3 ≤ Fintype.card
      {P : ℙ (GaloisField 2 e) (Fin (2 * m₀) → GaloisField 2 e) // Q P.rep = 0} := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hS := card_S_orth_ge (p := 2) he (by omega : 3 ≤ 2 * m₀) Q hQ
  have h2e : 2 ≤ 2 ^ e := Nat.le_self_pow (by omega) 2
  have h4 : 4 ≤ (2 ^ e) ^ (2 * m₀ - 2) := calc
    4 = 2 ^ 2 := by norm_num
    _ ≤ (2 ^ e) ^ 2 := Nat.pow_le_pow_left h2e 2
    _ ≤ (2 ^ e) ^ (2 * m₀ - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.card_eq_fintype_card] at hS
  omega

/-- **All `m₀ ≤ 4` even-characteristic orthogonal `PA` groups lie in `IsPAPOmega2fSmallComp`**
(covering `PΩ^+_8(2^f)` triality as well as `m₀ = 2, 3`). -/
theorem pa_pomega2f_smallComp_of_m0_le_four {f : ℤ[X]} {ℓ : Labelling f} {m₀ : ℕ}
    (hm4 : m₀ ≤ 4) (hgeom : IsPAPOmega2fGeometric f ℓ m₀) :
    IsPAPOmega2fSmallComp f ℓ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hPA, r, e, hr, he, hm2, Q, hQ, ι, K, H_S, H_P, hKtr, hbase, hTop, hprime, hH_O, hcard⟩ :=
    hgeom
  let S_pts := {P : ℙ (GaloisField 2 e) (Fin (2 * m₀) → GaloisField 2 e) // Q P.rep = 0}
  let _ : Fintype S_pts := Fintype.ofFinite S_pts
  have hm3 : 3 ≤ Fintype.card S_pts := pa_pomega2f_card_S_ge_three he hm2 Q hQ
  have hnot_gt : ¬ (Nat.card S_pts ^ 10 < Nat.card H_P) := by
    intro hgt
    have hm5 := m0_ge_five_of_card_orth_gt_pow10 (p := 2) he hm2 Q hQ H_P hH_O (k := 1)
      (by omega) (by simpa using hgt)
    omega
  have hle_S : Nat.card (PhaseA_TW_HC_CD.prodCompGroup
      ((GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom) ⟨0, by omega⟩) ≤
      Fintype.card S_pts ^ 10 := by
    have hHP_le : Nat.card H_P ≤ Fintype.card S_pts ^ 10 := by
      rw [← Nat.card_eq_fintype_card]
      exact not_lt.1 hnot_gt
    exact hcard.trans hHP_le
  exact ⟨hPA, Or.inr ⟨r, hr, S_pts, inferInstance, inferInstance, hm3, ι, K, H_S,
    hKtr, hbase, hTop, hprime, hle_S⟩⟩

/-- Large-component `PA PΩ^ε_{2m₀}(2^f)` regime (`5 ≤ m₀` and `|S_pts|^{10} < |H_P|`). -/
def IsPAPOmega2fLarge (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  ∃ m₀ ≥ 5, IsPAPOmega2fGeometric f ℓ m₀ ∧ ¬ IsPAPOmega2fSmallComp f ℓ

end RegimePartition

/-! ## Section 2: `paBranchOrElse` and Bounded / Small-Component `PΩ^ε_{2m₀}(2^f)` Branches -/
section SmallComponentBranch

/-- Global bounded `PA PΩ^ε_{2m₀}(2^f)` program (`|G| ≤ n^{10}`). -/
def paPOmega2fBoundedProg : BranchProg := paClassicalPSpPOmegaProg

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPOmega2fBoundedProg

/-- `IsPABranchAlg` contract for `paPOmega2fBoundedProg` on `IsPAPOmega2fGlobalBounded`. -/
theorem paPOmega2fBoundedProg_isPABranchAlg :
    IsPABranchAlg IsPAPOmega2fGlobalBounded paPOmega2fBoundedProg :=
  paClassicalPSpPOmegaProg_isPABranchAlg

/-- Combined small-component `PA PΩ^ε_{2m₀}(2^f)` program parameterized by `PAWreathLiftOps`:
runs Landau at `n^{10}` and falls back to `paProductSmallCompP ops stage nf 10`. -/
def paPOmega2fSmallCompOpsP (ops : PAWreathLiftOps) (stage : RootStageProg) (nf : NFSubProg) :
    BranchProg :=
  paBranchOrElse paPOmega2fBoundedProg (paProductSmallCompP ops stage nf 10)

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPOmega2fSmallCompOpsP

section SmallCompSpecs

variable {O : GOracle} {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}

theorem paPOmega2fSmallCompOpsP_sound (hO : Level0Spec O)
    (hops : PAWreathLiftSpec O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f)
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (paPOmega2fSmallCompOpsP ops stage nf f a).run O = some gens) :
    genGroup gens = GalLab f ℓ :=
  paBranchOrElse_sound (paClassicalPSpPOmegaProg_sound hO hg)
    (fun _g hgRun => paProductSmallCompP_sound hO hops 10 hg hprim hgRun) hrun

theorem paPOmega2fSmallCompOpsP_complete (hO : Level0Spec O) (hSab : SabidussiUnique)
    (hops : PAWreathLiftSpec O stage nf ops)
    (htopLen : ∀ {g : ℤ[X]} {a_g : List (ℚ × ℚ)} {ℓ_g : Labelling g} {r : ℕ}
      {gens : List (Perm (Fin g.natDegree))},
      GoodInput g a_g ℓ_g → g.natDegree = r → 2 ≤ r →
      (ops.singleExpGalP stage nf g a_g r).run O = some gens →
      gens.length ≤ r ^ 2 + 2 ^ (2 * r))
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f)
    (hsmall : IsPAPOmega2fSmallComp f ℓ) :
    ∃ gens, (paPOmega2fSmallCompOpsP ops stage nf f a).run O = some gens ∧
      genGroup gens = GalLab f ℓ := by
  obtain ⟨_, hcard | ⟨r, hr, Δ, _, _, hm3, ι, K, H, hKtr, hbase, hTop, hprime, hcomp⟩⟩ := hsmall
  · obtain ⟨gens, hrun⟩ :=
      paBranchOrElse_complete_left (p₂ := paProductSmallCompP ops stage nf 10)
        (let ⟨g, hgr, _⟩ := paClassicalPSpPOmegaProg_complete hO hg hcard; ⟨g, hgr⟩)
    exact ⟨gens, hrun, paPOmega2fSmallCompOpsP_sound hO hops hg hprim hrun⟩
  · obtain ⟨g, hgRun, _⟩ :=
      paProductSmallCompP_complete_of_product hO hSab hops htopLen (by omega : 3 ≤ 10)
        hg hprim hr hm3 ι hKtr hbase hTop hprime ⟨0, by omega⟩ hcomp
    obtain ⟨gens, hrun⟩ :=
      paBranchOrElse_complete_right (p₁ := paPOmega2fBoundedProg) ⟨g, hgRun⟩
    exact ⟨gens, hrun, paPOmega2fSmallCompOpsP_sound hO hops hg hprim hrun⟩

/-- Completeness for **every** `m₀ ≤ 4` even-characteristic orthogonal `PA` group (including
`PΩ^+_8(2^f)` triality). -/
theorem paPOmega2fSmallCompOpsP_complete_m0_le_four (hO : Level0Spec O) (hSab : SabidussiUnique)
    (hops : PAWreathLiftSpec O stage nf ops)
    (htopLen : ∀ {g : ℤ[X]} {a_g : List (ℚ × ℚ)} {ℓ_g : Labelling g} {r : ℕ}
      {gens : List (Perm (Fin g.natDegree))},
      GoodInput g a_g ℓ_g → g.natDegree = r → 2 ≤ r →
      (ops.singleExpGalP stage nf g a_g r).run O = some gens →
      gens.length ≤ r ^ 2 + 2 ^ (2 * r))
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f)
    {m₀ : ℕ} (hm4 : m₀ ≤ 4) (hgeom : IsPAPOmega2fGeometric f ℓ m₀) :
    ∃ gens, (paPOmega2fSmallCompOpsP ops stage nf f a).run O = some gens ∧
      genGroup gens = GalLab f ℓ :=
  paPOmega2fSmallCompOpsP_complete hO hSab hops htopLen hg hprim
    (pa_pomega2f_smallComp_of_m0_le_four hm4 hgeom)

theorem paPOmega2fSmallCompOpsP_cost (hO : Level0Spec O) (hA : AnsSizeBound O)
    (hops : PAWreathLiftSpec O stage nf ops) :
    ∃ K : ℕ, ∀ f a, (paPOmega2fSmallCompOpsP ops stage nf f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := paClassicalPSpPOmegaProg_cost hO hA
  obtain ⟨K₂, hK₂⟩ := paProductSmallCompP_cost hO hA hops 10
  exact paBranchOrElse_cost hK₁ hK₂

end SmallCompSpecs

end SmallComponentBranch

/-! ## Section 3: Case-2 `Orth2fKSN` + `SetupCore` + `SetupLift` Driver (`5 ≤ m₀`) -/
section Case2KSNDriver

/-- Bundle returned by `paPOmega2fKSNCase2DriverP`. -/
structure POmega2fCase2Result (n l : ℕ) where
  ksnData : Orth2fKSNData
  ksnCoeffs : List ℤ
  ksnPolys : List (SLP n)
  linkParts : List (List (Fin l))
  galGens : List (Perm (Fin n))

/-- Case-2 `PA PΩ^ε_{2m₀}(2^f)` (`5 ≤ m₀`) driver combining `OuterShared.Orth2fKSN.Bridge`
(via `paPOmega2fKSNBuildP` and `paPOmega2fKSNDicksonSLPP`), `buildSliceTowerP`,
`paLinkingIrredTestP`, `paTopGalP`, and `paQuotientLiftP`. -/
def paPOmega2fKSNCase2DriverP (ops : PAWreathLiftOps) (stage : RootStageProg) (nf : NFSubProg)
    (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree)
    (inp : Orth2fInput) (pts : List (SLP f.natDegree)) (yApprox : List (ℚ × ℚ)) (M_bits : ℕ)
    (coordAlign : Fin cand.l → Perm (Fin cand.m))
    (baseGens : List (Perm (Fin cand.m))) (baseCap capExp : ℕ) :
    GProg (Option (POmega2fCase2Result f.natDegree cand.l)) := do
  match ← paPOmega2fKSNBuildP inp with
  | none => pure none
  | some ksnData =>
    let ksnRes ← paPOmega2fKSNDicksonSLPP ksnData pts yApprox M_bits
    match ← PhaseA_TW_HC_CD.buildSliceTowerP f a cand with
    | none => pure none
    | some st =>
      let parts ← paLinkingIrredTestP f a cand st.tower
      match ← paTopGalP ops stage nf f a cand st.tower with
      | none => pure none
      | some topGens =>
        match ← paQuotientLiftP ops stage nf f a cand st.tower coordAlign
            topGens baseGens baseCap capExp with
        | none => pure none
        | some outGens =>
          pure (some ⟨ksnData, ksnRes.1, ksnRes.2, parts, outGens⟩)

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPOmega2fKSNCase2DriverP

private lemma paAlignedWrHom_coord' {n : ℕ} (cand : CartProdCand n)
    (coordAlign : Fin cand.l → Perm (Fin cand.m)) (w : Wr cand.m cand.l) (u : Fin n)
    (i : Fin cand.l) :
    cand.coordVecEquiv (paAlignedWrHom cand coordAlign w u) i =
      (coordAlign i).symm ((w.left i) (coordAlign (w.right⁻¹ i)
        (cand.coordVecEquiv u (w.right⁻¹ i)))) := by
  change cand.coordVecEquiv (Equiv.permCongr
    (cand.coordVecEquiv.trans (Equiv.piCongrRight coordAlign)).symm
    (vecHom cand.m cand.l w) u) i = _
  rw [Equiv.permCongr_apply, Equiv.symm_symm]
  simp [Equiv.trans_apply, Equiv.piCongrRight_apply, vecHom_apply, vecAct]

private lemma comap_paAlignedWrHom_map_right {n : ℕ} (cand : CartProdCand n)
    (G : Subgroup (Perm (Fin n))) (coordAlign : Fin cand.l → Perm (Fin cand.m)) :
    (G.comap (paAlignedWrHom cand coordAlign)).map SemidirectProduct.rightHom =
      (G.comap cand.wrToPerm).map SemidirectProduct.rightHom := by
  have h1 : ∀ w : Wr cand.m cand.l,
      ∃ w' : Wr cand.m cand.l,
        paAlignedWrHom cand coordAlign w = cand.wrToPerm w' ∧ w'.right = w.right := fun w => by
    refine ⟨⟨fun c => (coordAlign c).symm * w.left c * coordAlign (w.right⁻¹ c), w.right⟩, ?_, rfl⟩
    rw [← paAlignedWrHom_one_eq_wrToPerm cand]
    refine Equiv.ext fun u => cand.coordVecEquiv.injective (funext fun i => ?_)
    rw [paAlignedWrHom_coord', paAlignedWrHom_coord']
    simp [Perm.mul_apply]; rfl
  have h2 : ∀ w' : Wr cand.m cand.l,
      ∃ w : Wr cand.m cand.l,
        cand.wrToPerm w' = paAlignedWrHom cand coordAlign w ∧ w.right = w'.right := fun w' => by
    refine ⟨⟨fun c => coordAlign c * w'.left c * (coordAlign (w'.right⁻¹ c))⁻¹, w'.right⟩, ?_, rfl⟩
    rw [← paAlignedWrHom_one_eq_wrToPerm cand]
    refine Equiv.ext fun u => cand.coordVecEquiv.injective (funext fun i => ?_)
    rw [paAlignedWrHom_coord', paAlignedWrHom_coord']
    simp only [Pi.one_apply, Perm.mul_apply]
    have hi : ∀ (π : Perm (Fin cand.m)) y, π⁻¹ (π y) = y := fun π y =>
      show (π⁻¹ * π) y = (1 : Perm (Fin cand.m)) y by rw [inv_mul_cancel]
    change _ = (coordAlign i)⁻¹ (coordAlign i (w'.left i
      ((coordAlign (w'.right⁻¹ i))⁻¹ (coordAlign (w'.right⁻¹ i) _))))
    rw [hi, hi]; rfl
  ext τ
  simp only [Subgroup.mem_map, Subgroup.mem_comap]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨w', heq, hr⟩ := h1 w
    exact ⟨w', heq ▸ hw, hr⟩
  · rintro ⟨w', hw', rfl⟩
    obtain ⟨w, heq, hr⟩ := h2 w'
    exact ⟨w, heq ▸ hw', hr⟩

private lemma ksnCase2_liftHyp_of_base {O : GOracle} {stage : RootStageProg} {nf : NFSubProg}
    {ops : PAWreathLiftOps} (hops : PAWreathLiftSpec O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {cand : CartProdCand f.natDegree}
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range) {td : CoordTowerData f.natDegree cand}
    (htd : CoordTowerSpec ℓ td)
    (coordAlign : Fin cand.l → Perm (Fin cand.m))
    (topGens : List (Perm (Fin cand.l))) (baseGens : List (Perm (Fin cand.m))) (baseCap : ℕ)
    (htop : (paTopGalP ops stage nf f a cand td).run O = some topGens)
    (hbaseWr : paWrBase (l := cand.l) (genGroup baseGens) ≤
      (GalLab f ℓ).comap (paAlignedWrHom cand coordAlign))
    (hbaseComp : ∀ c : Fin cand.l,
      genGroup baseGens ≤ paAlignedCompGroup cand (GalLab f ℓ) coordAlign c ∧
      ((genGroup baseGens).subgroupOf
        (paAlignedCompGroup cand (GalLab f ℓ) coordAlign c)).Normal ∧
      Nat.card (paAlignedCompGroup cand (GalLab f ℓ) coordAlign c) ≤
        baseCap * Nat.card (genGroup baseGens)) :
    PACase2LiftHyp a ℓ td coordAlign topGens baseGens baseCap := by
  have htop_eq := (paTopGalP_sound hops htd hg.1 ((isPrimitiveGal_iff ℓ).1 hprim) hle htop).2
  rw [← comap_paAlignedWrHom_map_right cand (GalLab f ℓ) coordAlign] at htop_eq
  exact ⟨hg, hprim, hle, htd, htop_eq, hbaseWr, hbaseComp⟩

section DriverSpecs

variable {O : GOracle} {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}

/-- Soundness of `paPOmega2fKSNCase2DriverP`: certifies `5 ≤ inp.m₀`, `ksnData = orth2fKSNDataOf inp`,
all validated `Orth2fKSNData` block dimensions, exact Dickson-SLP evaluation matching
`paPOmega2fKSNDicksonSLPP`, linking irreducibility partition (`paLinkingIrredTestP`), and
`genGroup res.galGens = GalLab f ℓ`. -/
theorem paPOmega2fKSNCase2DriverP_sound (hO : Level0Spec O)
    (hops : PAWreathLiftSpec O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {cand : CartProdCand f.natDegree}
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    (inp : Orth2fInput) (pts : List (SLP f.natDegree)) (yApprox : List (ℚ × ℚ)) (M_bits : ℕ)
    (coordAlign : Fin cand.l → Perm (Fin cand.m))
    (baseGens : List (Perm (Fin cand.m))) (baseCap capExp : ℕ)
    (hbaseWr : paWrBase (l := cand.l) (genGroup baseGens) ≤
      (GalLab f ℓ).comap (paAlignedWrHom cand coordAlign))
    (hbaseComp : ∀ c : Fin cand.l,
      genGroup baseGens ≤ paAlignedCompGroup cand (GalLab f ℓ) coordAlign c ∧
      ((genGroup baseGens).subgroupOf
        (paAlignedCompGroup cand (GalLab f ℓ) coordAlign c)).Normal ∧
      Nat.card (paAlignedCompGroup cand (GalLab f ℓ) coordAlign c) ≤
        baseCap * Nat.card (genGroup baseGens))
    {res : POmega2fCase2Result f.natDegree cand.l}
    (hrun : (paPOmega2fKSNCase2DriverP ops stage nf f a cand inp pts yApprox M_bits
      coordAlign baseGens baseCap capExp).run O = some res) :
    5 ≤ inp.m₀ ∧
    res.ksnData = orth2fKSNDataOf inp ∧
    3 ≤ inp.m₀ ∧ 2 ≤ inp.q ∧ 2 ∣ inp.q ∧ (inp.ε = 1 ∨ inp.ε = -1) ∧ 1 ≤ inp.ψ.length ∧
    inp.B₁.length = (orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat ∧
    inp.Wθ.length = (orthD0 inp.m₀ inp.q inp.ε).toNat ∧
    inp.VS.length = (orthDS inp.m₀ inp.q inp.ε).toNat ∧
    (res.ksnCoeffs, res.ksnPolys) =
      (paPOmega2fKSNDicksonSLPP res.ksnData pts yApprox M_bits).run O ∧
    (∃ st : PhaseA_TW_HC_CD.SliceTowerData f.natDegree cand,
      (PhaseA_TW_HC_CD.buildSliceTowerP f a cand).run O = some st ∧
      PhaseA_TW_HC_CD.SliceTowerSpec ℓ st ∧
      res.linkParts = (paLinkingIrredTestP f a cand st.tower).run O) ∧
    genGroup res.galGens = GalLab f ℓ := by
  unfold paPOmega2fKSNCase2DriverP at hrun
  rw [Prog.run_bind] at hrun
  cases hk : (paPOmega2fKSNBuildP inp).run O with
  | none => rw [hk] at hrun; simp at hrun
  | some ksnData =>
    rw [hk] at hrun
    simp only [Prog.run_bind] at hrun
    cases hst : (PhaseA_TW_HC_CD.buildSliceTowerP f a cand).run O with
    | none => rw [hst] at hrun; simp at hrun
    | some st =>
      rw [hst] at hrun
      simp only [Prog.run_bind] at hrun
      cases htop : (paTopGalP ops stage nf f a cand st.tower).run O with
      | none => rw [htop] at hrun; simp at hrun
      | some topGens =>
        rw [htop] at hrun
        simp only [Prog.run_bind] at hrun
        cases hlift : (paQuotientLiftP ops stage nf f a cand st.tower coordAlign
            topGens baseGens baseCap capExp).run O with
        | none => rw [hlift] at hrun; cases hrun
        | some outGens =>
          rw [hlift] at hrun
          simp only [Prog.run_pure', Option.some.injEq] at hrun
          subst hrun
          have hk_s := paPOmega2fKSNBuildP_sound hk
          have hst_s := PhaseA_TW_HC_CD.buildSliceTowerP_sound hO hg hle hst
          have hhyp := ksnCase2_liftHyp_of_base hops hg hprim hle hst_s.tower_spec
            coordAlign topGens baseGens baseCap htop hbaseWr hbaseComp
          have hl_s := paQuotientLiftP_sound hops coordAlign topGens baseGens baseCap capExp hhyp hlift
          exact ⟨hk_s.1, hk_s.2.1, hk_s.2.2.1, hk_s.2.2.2.1, hk_s.2.2.2.2.1, hk_s.2.2.2.2.2.1,
            hk_s.2.2.2.2.2.2.1, hk_s.2.2.2.2.2.2.2.1, hk_s.2.2.2.2.2.2.2.2.1,
            hk_s.2.2.2.2.2.2.2.2.2, Prod.ext rfl rfl, ⟨st, rfl, hst_s, rfl⟩, hl_s.2.2⟩

/-- Completeness of `paPOmega2fKSNCase2DriverP` for `5 ≤ inp.m₀` and valid Bose–Mesner + Case-2
lifting hypotheses. -/
theorem paPOmega2fKSNCase2DriverP_complete (hO : Level0Spec O)
    (hops : PAWreathLiftSpec O stage nf ops)
    (htopLen : ∀ {g : ℤ[X]} {a_g : List (ℚ × ℚ)} {ℓ_g : Labelling g} {r : ℕ}
      {gens : List (Perm (Fin g.natDegree))},
      GoodInput g a_g ℓ_g → g.natDegree = r → 2 ≤ r →
      (ops.singleExpGalP stage nf g a_g r).run O = some gens →
      gens.length ≤ r ^ 2 + 2 ^ (2 * r))
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {cand : CartProdCand f.natDegree}
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    (inp : Orth2fInput) (hm : 5 ≤ inp.m₀) (hq : 2 ≤ inp.q) (hqeven : 2 ∣ inp.q)
    (hε : inp.ε = 1 ∨ inp.ε = -1) (hψ : 1 ≤ inp.ψ.length)
    (hB₁ : inp.B₁.length = (orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat)
    (hWθ : inp.Wθ.length = (orthD0 inp.m₀ inp.q inp.ε).toNat)
    (hVS : inp.VS.length = (orthDS inp.m₀ inp.q inp.ε).toNat)
    (pts : List (SLP f.natDegree)) (yApprox : List (ℚ × ℚ)) (M_bits : ℕ)
    (coordAlign : Fin cand.l → Perm (Fin cand.m))
    (baseGens : List (Perm (Fin cand.m))) (baseCap capExp : ℕ) (hcap3 : 3 ≤ capExp)
    (hcap_le : baseCap ≤ f.natDegree ^ capExp)
    (hlen_base : baseGens.length ≤ f.natDegree ^ capExp)
    (hbaseWr : paWrBase (l := cand.l) (genGroup baseGens) ≤
      (GalLab f ℓ).comap (paAlignedWrHom cand coordAlign))
    (hbaseComp : ∀ c : Fin cand.l,
      genGroup baseGens ≤ paAlignedCompGroup cand (GalLab f ℓ) coordAlign c ∧
      ((genGroup baseGens).subgroupOf
        (paAlignedCompGroup cand (GalLab f ℓ) coordAlign c)).Normal ∧
      Nat.card (paAlignedCompGroup cand (GalLab f ℓ) coordAlign c) ≤
        baseCap * Nat.card (genGroup baseGens)) :
    ∃ res : POmega2fCase2Result f.natDegree cand.l,
      (paPOmega2fKSNCase2DriverP ops stage nf f a cand inp pts yApprox M_bits
        coordAlign baseGens baseCap capExp).run O = some res ∧
      res.ksnData = orth2fKSNDataOf inp ∧
      genGroup res.galGens = GalLab f ℓ := by
  obtain ⟨ksnData, hk, hdata⟩ :=
    paPOmega2fKSNBuildP_complete (O := O) inp hm hq hqeven hε hψ hB₁ hWθ hVS
  obtain ⟨st, hst⟩ := PhaseA_TW_HC_CD.buildSliceTowerP_complete_of_prim hO hg hprim cand hle
  have hst_s := PhaseA_TW_HC_CD.buildSliceTowerP_sound hO hg hle hst
  have h2l_le : 2 ^ cand.l ≤ f.natDegree := pa_two_pow_l_le_deg cand
  obtain ⟨topGens, htop, _⟩ :=
    paTopGalP_complete hops hg hprim hle hst_s.tower_spec h2l_le
  have htop_len : topGens.length ≤ f.natDegree ^ capExp := by
    have hhtop := htop
    unfold paTopGalP at hhtop
    simp only [h2l_le, ↓reduceIte, hst_s.tower_spec.topPoly_deg, ↓reduceDIte, Prog.run_bind] at hhtop
    cases hsub : (ops.singleExpGalP stage nf st.tower.topPoly st.tower.topApprox cand.l).run O with
    | none => rw [hsub] at hhtop; cases hhtop
    | some gens =>
      rw [hsub] at hhtop
      simp only [Prog.run_pure', Option.some.injEq] at hhtop
      have hgU : GoodInput st.tower.topPoly st.tower.topApprox
          (labelOfProd hst_s.tower_spec.eta_inj hst_s.tower_spec.topPoly_prod) :=
        ⟨hst_s.tower_spec.topPoly_monic,
          irreducible_topPoly_of_prim hg.1 ((isPrimitiveGal_iff ℓ).1 hprim) hle hst_s.tower_spec,
          hst_s.tower_spec.topLabelled⟩
      have hlen_raw := htopLen hgU hst_s.tower_spec.topPoly_deg cand.hl hsub
      rw [← hhtop, List.length_map]
      have hn4 : 4 ≤ f.natDegree := calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ cand.l := Nat.pow_le_pow_right (by omega) cand.hl
        _ ≤ f.natDegree := h2l_le
      have hpow2 : 2 ^ (2 * cand.l) ≤ f.natDegree ^ 2 := by
        rw [mul_comm 2 cand.l, pow_mul]; exact Nat.pow_le_pow_left h2l_le 2
      have hsq : cand.l ^ 2 ≤ f.natDegree ^ 2 :=
        Nat.pow_le_pow_left (Nat.lt_two_pow_self.le.trans h2l_le) 2
      calc gens.length ≤ cand.l ^ 2 + 2 ^ (2 * cand.l) := hlen_raw
        _ ≤ f.natDegree ^ 2 + f.natDegree ^ 2 := Nat.add_le_add hsq hpow2
        _ ≤ 4 * f.natDegree ^ 2 := by omega
        _ ≤ f.natDegree * f.natDegree ^ 2 := Nat.mul_le_mul_right _ hn4
        _ = f.natDegree ^ 3 := by ring
        _ ≤ f.natDegree ^ capExp := Nat.pow_le_pow_right (by omega) hcap3
  have hhyp := ksnCase2_liftHyp_of_base hops hg hprim hle hst_s.tower_spec
    coordAlign topGens baseGens baseCap htop hbaseWr hbaseComp
  obtain ⟨outGens, hlift, hgen⟩ :=
    paQuotientLiftP_complete hops coordAlign topGens baseGens baseCap capExp hhyp
      ⟨h2l_le, hcap_le, htop_len, hlen_base⟩
  let ksnRes := (paPOmega2fKSNDicksonSLPP ksnData pts yApprox M_bits).run O
  let parts := (paLinkingIrredTestP f a cand st.tower).run O
  refine ⟨⟨ksnData, ksnRes.1, ksnRes.2, parts, outGens⟩, ?_, hdata, hgen⟩
  unfold paPOmega2fKSNCase2DriverP
  simp only [Prog.run_bind, hk, hst, htop, hlift, Prog.run_pure']
  rfl

/-- Uniform `PolyB` cost bound for `paPOmega2fKSNCase2DriverP`. -/
theorem paPOmega2fKSNCase2DriverP_cost (hO : Level0Spec O) (hA : AnsSizeBound O)
    (hops : PAWreathLiftSpec O stage nf ops)
    {B_m₀ B_S B_r B_mat B_N1 B_M B_pts B_z B_y : ℕ → ℕ}
    (hm₀ : PolyB B_m₀) (hS : PolyB B_S) (hr : PolyB B_r) (hmat : PolyB B_mat)
    (hN1 : PolyB B_N1) (hM : PolyB B_M) (hpts : PolyB B_pts) (hz : PolyB B_z) (hy : PolyB B_y)
    (capExp : ℕ) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree)
      (inp : Orth2fInput) (pts : List (SLP f.natDegree)) (yApprox : List (ℚ × ℚ)) (M_bits : ℕ)
      (coordAlign : Fin cand.l → Perm (Fin cand.m))
      (baseGens : List (Perm (Fin cand.m))) (baseCap : ℕ),
      let X := inSize f a
      inp.m₀ ≤ B_m₀ X → (orthSCard inp.m₀ inp.q inp.ε).toNat ≤ B_S X →
      inp.ψ.length ≤ B_r X → inp.B₁.length ≤ B_S X → inp.Wθ.length ≤ B_S X →
      inp.VS.length ≤ B_S X → (enumN1Vecs inp.ops inp.qMat).length ≤ B_N1 X →
      ringEntryConstBits (mProjKSNRingEntries inp.ψ.length
        (orthSCard inp.m₀ inp.q inp.ε).toNat (enumN1Vecs inp.ops inp.qMat).length
        (buildTransvAct inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)
          (fun s => inp.sReps.getD s.1 (fun _ => inp.ops.zero)))
        inp.B₁ inp.Wθ inp.VS) ≤ B_mat X →
      M_bits ≤ B_M X → (inp.ψ.map bitLen).foldr max 2 ≤ B_mat X →
      (pts.map SLP.size).sum ≤ B_pts X →
      (inp.z₀.map bitLen).foldr max 1 ≤ B_z X →
      (yApprox.map approxSize).foldr max 1 ≤ B_y X →
      (paPOmega2fKSNCase2DriverP ops stage nf f a cand inp pts yApprox M_bits
        coordAlign baseGens baseCap capExp).cost O ≤ K * (X + 2) ^ K := by
  obtain ⟨Kb, hKb⟩ := paPOmega2fKSNBuildP_cost hO hm₀ hS hr hmat hN1
  obtain ⟨Kd, hKd⟩ := paPOmega2fKSNDicksonSLPP_cost hO hS hS hS hN1 hM hr hmat hpts hz hy
  obtain ⟨Kst, hKst⟩ := PhaseA_TW_HC_CD.buildSliceTowerP_cost hO hA
  let B_st : ℕ → ℕ := fun X => Kst * (X + 2) ^ Kst
  have hB_st : PolyB B_st := by dsimp only [B_st]; polyB_auto
  let B_td : ℕ → ℕ := fun X => X * B_st X + X * X * B_st X + X * B_st X
  have hB_td : PolyB B_td := by dsimp only [B_td, B_st]; polyB_auto
  obtain ⟨Klink, hKlink⟩ := paLinkingIrredTestP_cost hO hA hB_st
  obtain ⟨Kt, hKt⟩ := paTopGalP_cost hops hB_st
  obtain ⟨Kq, hKq⟩ := paQuotientLiftP_cost hops hB_td capExp
  let G : ℕ → ℕ := fun X =>
    Kb * (X + 2) ^ Kb + Kd * (X + 2) ^ Kd + Kst * (X + 2) ^ Kst +
    Klink * (X + 2) ^ Klink + Kt * (X + 2) ^ Kt + Kq * (X + 2) ^ Kq + 1
  obtain ⟨K, hK⟩ : PolyB G := by dsimp only [G]; polyB_auto
  refine ⟨K, fun f a cand inp pts yApprox M_bits coordAlign baseGens baseCap
      hmX hSX hrX hB1X hWthX hVSX hN1X hcbX hMX hψmX hptsX hzX hyX => le_trans ?_ (hK (inSize f a))⟩
  set X := inSize f a
  have hdeg : f.natDegree ≤ X := (natDegree_le_polySize f).trans (by simp [X, inSize])
  have hl_le : cand.l ≤ X := (cartProdCand_mul_le cand).2.1.trans hdeg
  have hm_le : cand.m ≤ X := (cartProdCand_mul_le cand).2.2.trans hdeg
  unfold paPOmega2fKSNCase2DriverP
  rw [Prog.cost_bind]
  have hc0 : (paPOmega2fKSNBuildP inp).cost O ≤ Kb * (X + 2) ^ Kb :=
    hKb X inp hmX hSX hrX hB1X hWthX hVSX hN1X hcbX
  cases hk : (paPOmega2fKSNBuildP inp).run O with
  | none =>
    simp only [Prog.cost_pure', add_zero]
    exact hc0.trans (by dsimp only [G]; omega)
  | some ksnData =>
    have hk_s := paPOmega2fKSNBuildP_sound hk
    have hd_eq : ksnData = orth2fKSNDataOf inp := hk_s.2.1
    have hd0_le : ksnData.d₀ ≤ B_S X := by
      rw [hd_eq]; change (orthD0 inp.m₀ inp.q inp.ε).toNat ≤ B_S X
      rw [← hk_s.2.2.2.2.2.2.2.2.1]; exact hWthX
    have hdS_le : ksnData.dS ≤ B_S X := by
      rw [hd_eq]; change (orthDS inp.m₀ inp.q inp.ε).toNat ≤ B_S X
      rw [← hk_s.2.2.2.2.2.2.2.2.2]; exact hVSX
    have hS_le : ksnData.S ≤ B_S X := by
      rw [hd_eq]; exact hSX
    have hN1_le : ksnData.N₁ ≤ B_N1 X := by
      rw [hd_eq]; exact hN1X
    have hr_le : ksnData.ψ.length ≤ B_r X := by
      rw [hd_eq]; exact hrX
    have hψm_le : (ksnData.ψ.map bitLen).foldr max 2 ≤ B_mat X := by
      rw [hd_eq]; exact hψmX
    have hcb_le : ringEntryConstBits (mProjKSNRingEntries ksnData.ψ.length ksnData.S ksnData.N₁
        ksnData.transvAct ksnData.B₁ ksnData.Wθ ksnData.VS) ≤ B_mat X := by
      rw [hd_eq]; exact hcbX
    have hz_le : (ksnData.z₀.map bitLen).foldr max 1 ≤ B_z X := by
      rw [hd_eq]; exact hzX
    have hψ1 : 1 ≤ ksnData.ψ.length := by rw [hd_eq]; exact hk_s.2.2.2.2.2.2.1
    have hB1_d : ksnData.B₁.length = ksnData.d₀ + ksnData.dS := by
      rw [hd_eq]; exact hk_s.2.2.2.2.2.2.2.1
    have hWth_d : ksnData.Wθ.length = ksnData.d₀ := by
      rw [hd_eq]; exact hk_s.2.2.2.2.2.2.2.2.1
    have hVS_d : ksnData.VS.length = ksnData.dS := by
      rw [hd_eq]; exact hk_s.2.2.2.2.2.2.2.2.2
    simp only [Prog.cost_bind]
    have hc1 : (paPOmega2fKSNDicksonSLPP ksnData pts yApprox M_bits).cost O ≤
        Kd * (X + 2) ^ Kd :=
      hKd X f.natDegree ksnData pts yApprox M_bits hψ1 hB1_d hWth_d hVS_d
        hd0_le hdS_le hS_le hN1_le hMX hr_le hψm_le hcb_le hptsX hz_le hyX
    have hc2 : (PhaseA_TW_HC_CD.buildSliceTowerP f a cand).cost O ≤ Kst * (X + 2) ^ Kst :=
      (hKst f a cand).1
    cases hst : (PhaseA_TW_HC_CD.buildSliceTowerP f a cand).run O with
    | none =>
      simp only [Prog.cost_pure', add_zero]
      exact (Nat.add_le_add hc0 (Nat.add_le_add hc1 hc2)).trans (by dsimp only [G]; omega)
    | some st =>
      simp only [Prog.cost_bind]
      obtain ⟨hc0_b, -, htop_sz, hsl_sz, hmtop, hmfib⟩ := (hKst f a cand).2 st hst
      obtain ⟨hslp1, hslp2⟩ := paBuildSliceTowerP_slp_eq hst
      have hc3 : (paLinkingIrredTestP f a cand st.tower).cost O ≤ Klink * (X + 2) ^ Klink :=
        hKlink f a cand st.tower hc0_b
      have hc4 : (paTopGalP ops stage nf f a cand st.tower).cost O ≤ Kt * (X + 2) ^ Kt :=
        hKt f a cand st.tower htop_sz
      cases htop : (paTopGalP ops stage nf f a cand st.tower).run O with
      | none =>
        simp only [Prog.cost_pure', add_zero]
        exact (Nat.add_le_add hc0 (Nat.add_le_add hc1 (Nat.add_le_add hc2
          (Nat.add_le_add hc3 hc4)))).trans (by dsimp only [G]; omega)
      | some topGens =>
        have hsum_top : (∑ c : Fin cand.l, (coordTopSLP cand st.tower.c₀ st.tower.c₁ c).size) ≤
            X * B_st X := by
          calc ∑ c : Fin cand.l, (coordTopSLP cand st.tower.c₀ st.tower.c₁ c).size
              ≤ ∑ _c : Fin cand.l, B_st X := Finset.sum_le_sum fun c _ => by
                  have hle_m : (coordTopSLP cand st.tower.c₀ st.tower.c₁ c).size ≤
                      slpMeasure (st.baseSLPs c) := by
                    rw [hslp1]; exact Nat.le_add_right _ _
                  exact hle_m.trans (hmtop c)
            _ = cand.l * B_st X := by simp [Finset.card_univ]
            _ ≤ X * B_st X := Nat.mul_le_mul_right _ hl_le
        have hsum_fib : (∑ c : Fin cand.l, ∑ j : Fin cand.m,
            (coordFiberSLP cand st.tower.c₀ c ((coordAlign c).symm j)).size) ≤
            X * X * B_st X := by
          have h1 : ∀ c : Fin cand.l, (∑ j : Fin cand.m,
              (coordFiberSLP cand st.tower.c₀ c ((coordAlign c).symm j)).size) ≤
              cand.m * B_st X := fun c => by
            calc ∑ j : Fin cand.m, (coordFiberSLP cand st.tower.c₀ c ((coordAlign c).symm j)).size
                ≤ ∑ _j : Fin cand.m, B_st X := Finset.sum_le_sum fun j _ => by
                    have hle_m : (coordFiberSLP cand st.tower.c₀ c ((coordAlign c).symm j)).size ≤
                        slpMeasure (st.fiberSLPs c ((coordAlign c).symm j)) := by
                      rw [hslp2]; exact Nat.le_add_right _ _
                    exact hle_m.trans (hmfib c _)
              _ = cand.m * B_st X := by simp [Finset.card_univ]
          calc (∑ c : Fin cand.l, ∑ j : Fin cand.m,
                (coordFiberSLP cand st.tower.c₀ c ((coordAlign c).symm j)).size)
              ≤ ∑ _c : Fin cand.l, cand.m * B_st X := Finset.sum_le_sum fun c _ => h1 c
            _ = cand.l * (cand.m * B_st X) := by simp [Finset.card_univ]
            _ ≤ X * X * B_st X := by
                rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hl_le hm_le)
        have hsum_nf : (∑ c : Fin cand.l, (st.tower.baseNF c).size) ≤ X * B_st X := by
          calc ∑ c : Fin cand.l, (st.tower.baseNF c).size
              ≤ ∑ _c : Fin cand.l, B_st X := Finset.sum_le_sum fun c _ => by
                  have h := hsl_sz c; exact le_trans (by omega) h
            _ = cand.l * B_st X := by simp [Finset.card_univ]
            _ ≤ X * B_st X := Nat.mul_le_mul_right _ hl_le
        have htd_sz : (∑ c : Fin cand.l, (coordTopSLP cand st.tower.c₀ st.tower.c₁ c).size) +
            (∑ c : Fin cand.l, ∑ j : Fin cand.m,
              (coordFiberSLP cand st.tower.c₀ c ((coordAlign c).symm j)).size) +
            (∑ c : Fin cand.l, (st.tower.baseNF c).size) ≤ B_td X := by
          dsimp only [B_td]; exact Nat.add_le_add (Nat.add_le_add hsum_top hsum_fib) hsum_nf
        have hc5 : (paQuotientLiftP ops stage nf f a cand st.tower coordAlign topGens
            baseGens baseCap capExp).cost O ≤ Kq * (X + 2) ^ Kq :=
          hKq f a cand st.tower coordAlign topGens baseGens baseCap htd_sz
        simp only [Prog.cost_bind]
        cases hlift : (paQuotientLiftP ops stage nf f a cand st.tower coordAlign topGens
            baseGens baseCap capExp).run O with
        | none =>
          simp only [Prog.cost_pure', add_zero]
          refine (Nat.add_le_add hc0 (Nat.add_le_add hc1 (Nat.add_le_add hc2
            (Nat.add_le_add hc3 (Nat.add_le_add hc4 hc5))))).trans ?_
          dsimp only [G]; omega
        | some outGens =>
          simp only [Prog.cost_pure', add_zero]
          refine (Nat.add_le_add hc0 (Nat.add_le_add hc1 (Nat.add_le_add hc2
            (Nat.add_le_add hc3 (Nat.add_le_add hc4 hc5))))).trans ?_
          dsimp only [G]; omega

end DriverSpecs

end Case2KSNDriver

/-! ## Section 4: Concrete `paWreathLiftOps` Instantiations (Zero Uninstantiated `ops`) -/
section ConcreteBranches

/-- Concrete computable `PA PΩ^ε_{2m₀}(2^f)` small-component branch (`paPOmega2fSmallCompProg`)
instantiating `paWreathLiftOps` from `SetupLift`. Closes `|G| ≤ n^{10}` and all `m₀ ≤ 4`
(including `PΩ^+_8(2^f)` triality) from `(f, a)`. -/
def paPOmega2fSmallCompProg (stage : RootStageProg) (nf : NFSubProg) : BranchProg :=
  paPOmega2fSmallCompOpsP paWreathLiftOps stage nf

/-- Concrete computable Case-2 `PA PΩ^ε_{2m₀}(2^f)` (`5 ≤ m₀`) driver instantiating
`paWreathLiftOps` from `SetupLift`. -/
def paPOmega2fKSNCase2DriverConcreteP (stage : RootStageProg) (nf : NFSubProg)
    (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree)
    (inp : Orth2fInput) (pts : List (SLP f.natDegree)) (yApprox : List (ℚ × ℚ)) (M_bits : ℕ)
    (coordAlign : Fin cand.l → Perm (Fin cand.m))
    (baseGens : List (Perm (Fin cand.m))) (baseCap capExp : ℕ) :
    GProg (Option (POmega2fCase2Result f.natDegree cand.l)) :=
  paPOmega2fKSNCase2DriverP paWreathLiftOps stage nf f a cand inp pts yApprox M_bits
    coordAlign baseGens baseCap capExp

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPOmega2fSmallCompProg
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPOmega2fKSNCase2DriverConcreteP

variable {O : GOracle} {stage : RootStageProg} {nf : NFSubProg}

theorem paPOmega2fSmallCompProg_sound (hO : Level0Spec O) (hA : AnsSizeBound O)
    (hlit : PrimitiveLiterature) (hnf : CitedNFSubAlg nf)
    (himp : SingleExpImpLargeSpec O stage nf) (hcase2 : Case2WreathLiftCorrectFull O stage nf)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f)
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (paPOmega2fSmallCompProg stage nf f a).run O = some gens) :
    genGroup gens = GalLab f ℓ :=
  paPOmega2fSmallCompOpsP_sound hO (paWreathLiftOps_spec hO hA hlit hnf himp hcase2)
    hg hprim hrun

theorem paPOmega2fSmallCompProg_complete (hO : Level0Spec O) (hA : AnsSizeBound O)
    (hSab : SabidussiUnique) (hlit : PrimitiveLiterature) (hnf : CitedNFSubAlg nf)
    (himp : SingleExpImpLargeSpec O stage nf) (hcase2 : Case2WreathLiftCorrectFull O stage nf)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f)
    (hsmall : IsPAPOmega2fSmallComp f ℓ) :
    ∃ gens, (paPOmega2fSmallCompProg stage nf f a).run O = some gens ∧
      genGroup gens = GalLab f ℓ :=
  paPOmega2fSmallCompOpsP_complete hO hSab
    (paWreathLiftOps_spec hO hA hlit hnf himp hcase2)
    (fun _ hdeg _ hsub =>
      (paWreathLiftOps_singleExp_len_le O stage nf _ _ _ hsub).trans
        (hdeg ▸ Nat.le_add_right _ _))
    hg hprim hsmall

theorem paPOmega2fSmallCompProg_complete_m0_le_four (hO : Level0Spec O) (hA : AnsSizeBound O)
    (hSab : SabidussiUnique) (hlit : PrimitiveLiterature) (hnf : CitedNFSubAlg nf)
    (himp : SingleExpImpLargeSpec O stage nf) (hcase2 : Case2WreathLiftCorrectFull O stage nf)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f)
    {m₀ : ℕ} (hm4 : m₀ ≤ 4) (hgeom : IsPAPOmega2fGeometric f ℓ m₀) :
    ∃ gens, (paPOmega2fSmallCompProg stage nf f a).run O = some gens ∧
      genGroup gens = GalLab f ℓ :=
  paPOmega2fSmallCompProg_complete hO hA hSab hlit hnf himp hcase2 hg hprim
    (pa_pomega2f_smallComp_of_m0_le_four hm4 hgeom)

theorem paPOmega2fSmallCompProg_cost (hO : Level0Spec O) (hA : AnsSizeBound O)
    (hlit : PrimitiveLiterature) (hnf : CitedNFSubAlg nf)
    (himp : SingleExpImpLargeSpec O stage nf) (hcase2 : Case2WreathLiftCorrectFull O stage nf) :
    ∃ K : ℕ, ∀ f a, (paPOmega2fSmallCompProg stage nf f a).cost O ≤ K * (inSize f a + 2) ^ K :=
  paPOmega2fSmallCompOpsP_cost hO hA (paWreathLiftOps_spec hO hA hlit hnf himp hcase2)

end ConcreteBranches

end GaloisGroups.E2E.Primitive.PhaseB_PA_Classical
