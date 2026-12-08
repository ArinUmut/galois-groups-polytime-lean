import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.PAProductCore
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.PSpPOmega
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.POmegaOddInv
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.PSLPSUFlagInv
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.PSLPSUQRHCompanion
import GaloisGroups.E2E.Primitive.FrontEnd

/-!
# Residual Large-Order (`|G| > n^{10}`) PA Classical Branch (`PALargeOrderBranch.lean`)

Covers the residual `PA` regime beyond `F1` (`PAF1Branch`) and Cameron's `2`-transitive/Johnson
subfamily (`CameronBranch` / `CameronPolyLift`):

1. **Bounded-component `PA` product regime (`IsResidualPASmallComp`)**: any primitive `PA` group
   whose component group satisfies `|H_c| ≤ |Δ|^{10}` (including all non-standard almost simple
   primitive components such as `M₁₁ ≀ S_r` on `12^r` points where `|H_c| ≤ |Δ|^7` by
   Burness–Liebeck–Shalev, all `HasBaseSizeLE H_c 10` subspace/k-set components, and all `d ≤ 8`
   classical `PSL_d(q)` / `PSU_d(q₀)` components via `PSLPSUBounded`).
2. **Large-component (`9 ≤ d`) classical Case-2 + outer-invariant drivers**: hooks
   `POmegaOddInv`, `PSpPOmega.paPSpOuterInvP`, `PSLPSUFlagInv`, `SetupCore.paLinkingIrredTestP`,
   `PSLPSUQRHCompanion.paPSLPSUL2NormalProg`, and `paPSLPSUWreathP0AdicProg` cleanly given
   caller-supplied component geometry/`PACase2LiftHyp` witnesses, while stating explicitly
   (`IsResidualPALargeOpenBoundary`) that standalone `(f, a)` geometry reconstruction on
   `9 ≤ d` components and unbounded `m*/(kl)` complex-label `PSL`/`PSU` PA remain outside the
   standalone `(f, a) → GProg` envelope.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

open Polynomial Equiv MulAction GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.CartProdCore
open GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD
open scoped LinearAlgebra.Projectivization

/-! ## Section 1: Residual PA Small-Component Predicate & Geometric/AS Specializations -/
section ResidualPAPredicate

/-- Residual `PA` small-component regime covered by `paResidualPASmallOpsP`:
either `|G| ≤ n^{10}` directly, or `G` embeds into a primitive product action `Fin l → Δ`
(`2 ≤ l`, `3 ≤ |Δ|`) with prime component orbital graphs and component order `≤ |Δ|^{10}`. -/
def IsResidualPASmallComp (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  IsPAType (GalLab f ℓ) ∧
    (Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 10 ∨
      ∃ (l : ℕ) (_hl : 2 ≤ l) (Δ : Type) (_ : Fintype Δ) (_ : DecidableEq Δ)
        (_hm : 3 ≤ Fintype.card Δ) (ι : Fin f.natDegree ≃ (Fin l → Δ))
        (K H : Subgroup (Perm Δ)) (_hKtr : IsPretransitive K Δ)
        (_hbase : baseGroup K l ≤ (GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom)
        (_hTop : (GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom ≤ productGroup H l)
        (_hprime : ∀ (c₀ : Fin l) (x₀ y₀ : Δ) (hne : x₀ ≠ y₀),
          IsPrimeGraph (PhaseA_TW_HC_CD.symOrbGraph
            (PhaseA_TW_HC_CD.prodCompGroup
              ((GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom) c₀) x₀ y₀ hne))
        (c₀ : Fin l),
        Nat.card (PhaseA_TW_HC_CD.prodCompGroup
          ((GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom) c₀) ≤ Fintype.card Δ ^ 10)

/-- Exact open boundary beyond `IsResidualPASmallComp`: `|G| > n^{10}` and every component of
a `PA` product decomposition has `|Δ|^{10} < |H_c|` (forced `9 ≤ d` for `PSL`/`PSU`/`PSp`/`PΩ`,
or `5 ≤ m₀` for `PΩ^±_{2m₀}(2^f)`), where standalone `(f, a)` geometry reconstruction and
unbounded `m*/(kl)` complex-label `PSL`/`PSU` PA are not constructed from `(f, a)` alone. -/
def IsResidualPALargeOpenBoundary (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  IsPAType (GalLab f ℓ) ∧ f.natDegree ^ 10 < Nat.card (GalLab f ℓ) ∧ ¬ IsResidualPASmallComp f ℓ

/-- Any `PA` product action whose component `H_c` is a non-standard almost simple primitive group
(such as `M₁₁ ≀ S_r` on `12^r` points) satisfies `|H_c| ≤ |Δ|^7 ≤ |Δ|^{10}`, hence belongs to
`IsResidualPASmallComp`. -/
theorem pa_residual_nonstandardAS_smallComp (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {ℓ : Labelling f} (hPA : IsPAType (GalLab f ℓ))
    {l : ℕ} (hl : 2 ≤ l) {Δ : Type} [Fintype Δ] [DecidableEq Δ]
    (hm : 3 ≤ Fintype.card Δ) (ι : Fin f.natDegree ≃ (Fin l → Δ))
    {K H : Subgroup (Perm Δ)} (hKtr : IsPretransitive K Δ)
    (hbase : baseGroup K l ≤ (GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom)
    (hTop : (GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom ≤ productGroup H l)
    (hprime : ∀ (c₀ : Fin l) (x₀ y₀ : Δ) (hne : x₀ ≠ y₀),
      IsPrimeGraph (PhaseA_TW_HC_CD.symOrbGraph
        (PhaseA_TW_HC_CD.prodCompGroup
          ((GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom) c₀) x₀ y₀ hne))
    (c₀ : Fin l)
    (hHc_prim : IsPreprimitive
      (PhaseA_TW_HC_CD.prodCompGroup
        ((GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom) c₀) Δ)
    (hHc_AS : IsAlmostSimple
      (PhaseA_TW_HC_CD.prodCompGroup
        ((GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom) c₀))
    (hnotStd : ¬ IsStandardAS
      (PhaseA_TW_HC_CD.prodCompGroup
        ((GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom) c₀)) :
    IsResidualPASmallComp f ℓ := by
  have h7 : Nat.card (PhaseA_TW_HC_CD.prodCompGroup
      ((GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom) c₀) ≤ Fintype.card Δ ^ 7 :=
    card_le_pow_seven_of_nonstandardAS hPrimLit hHc_prim hHc_AS hnotStd
  have h10 : Nat.card (PhaseA_TW_HC_CD.prodCompGroup
      ((GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom) c₀) ≤ Fintype.card Δ ^ 10 :=
    h7.trans (Nat.pow_le_pow_right (by omega) (by decide))
  exact ⟨hPA, Or.inr ⟨l, hl, Δ, inferInstance, inferInstance, hm, ι, K, H,
    hKtr, hbase, hTop, hprime, c₀, h10⟩⟩

/-- Any `PA` product action whose component `H_c` has base size at most `10` (e.g. `HasBaseSizeLE`
classical subspace/k-set components outside the standard `m*/(kl)` obstruction) satisfies
`|H_c| ≤ |Δ|^{10}`, hence belongs to `IsResidualPASmallComp`. -/
theorem pa_residual_baseCap_smallComp
    {f : ℤ[X]} {ℓ : Labelling f} (hPA : IsPAType (GalLab f ℓ))
    {l : ℕ} (hl : 2 ≤ l) {Δ : Type} [Fintype Δ] [DecidableEq Δ]
    (hm : 3 ≤ Fintype.card Δ) (ι : Fin f.natDegree ≃ (Fin l → Δ))
    {K H : Subgroup (Perm Δ)} (hKtr : IsPretransitive K Δ)
    (hbase : baseGroup K l ≤ (GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom)
    (hTop : (GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom ≤ productGroup H l)
    (hprime : ∀ (c₀ : Fin l) (x₀ y₀ : Δ) (hne : x₀ ≠ y₀),
      IsPrimeGraph (PhaseA_TW_HC_CD.symOrbGraph
        (PhaseA_TW_HC_CD.prodCompGroup
          ((GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom) c₀) x₀ y₀ hne))
    (c₀ : Fin l)
    (hbase10 : HasBaseSizeLE
      (PhaseA_TW_HC_CD.prodCompGroup
        ((GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom) c₀) 10) :
    IsResidualPASmallComp f ℓ :=
  ⟨hPA, Or.inr ⟨l, hl, Δ, inferInstance, inferInstance, hm, ι, K, H,
    hKtr, hbase, hTop, hprime, c₀, card_le_pow_of_hasBaseSizeLE hbase10⟩⟩

/-- `PSL_d(q)` (`2 ≤ d ≤ 8`) component closure in `IsResidualPASmallComp` via
`PSLPSUBounded.card_le_pow_ten_of_card_le_PGammaL`. -/
theorem pa_residual_psl_le_eight_smallComp
    {f : ℤ[X]} {ℓ : Labelling f} (hPA : IsPAType (GalLab f ℓ))
    {l : ℕ} (hl : 2 ≤ l) {p e d : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hd : 2 ≤ d) (hd8 : d ≤ 8)
    (ι : Fin f.natDegree ≃ (Fin l → ℙ (GaloisField p e) (Fin d → GaloisField p e)))
    {K H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e)))}
    (hKtr : IsPretransitive K (ℙ (GaloisField p e) (Fin d → GaloisField p e)))
    (hbase : baseGroup K l ≤ (GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom)
    (hTop : (GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom ≤ productGroup H l)
    (hprime : ∀ (c₀ : Fin l) (x₀ y₀ : ℙ (GaloisField p e) (Fin d → GaloisField p e))
      (hne : x₀ ≠ y₀),
      IsPrimeGraph (PhaseA_TW_HC_CD.symOrbGraph
        (PhaseA_TW_HC_CD.prodCompGroup
          ((GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom) c₀) x₀ y₀ hne))
    (c₀ : Fin l)
    (hH_pg : PhaseA_TW_HC_CD.prodCompGroup
      ((GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom) c₀ ≤
      PGammaL (GaloisField p e) (Fin d → GaloisField p e)) :
    IsResidualPASmallComp f ℓ := by
  classical
  let Δ := ℙ (GaloisField p e) (Fin d → GaloisField p e)
  let _ : Fintype Δ := Fintype.ofFinite Δ
  have h10 : Nat.card (PhaseA_TW_HC_CD.prodCompGroup
      ((GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom) c₀) ≤ Fintype.card Δ ^ 10 := by
    rw [Fintype.card_eq_nat_card]
    exact card_le_pow_ten_of_card_le_PGammaL he hd hd8 _ hH_pg
  have hm : 3 ≤ Fintype.card Δ := by
    let K_f := GaloisField p e
    let i₀ : Fin d := ⟨0, by omega⟩
    let i₁ : Fin d := ⟨1, by omega⟩
    have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁]
    let v0 : Fin d → K_f := fun i => if i = i₀ then 1 else 0
    let v1 : Fin d → K_f := fun i => if i = i₁ then 1 else 0
    let v2 : Fin d → K_f := fun i => if i = i₀ ∨ i = i₁ then 1 else 0
    have hv0 : v0 ≠ 0 := fun h => (one_ne_zero : (1 : K_f) ≠ 0) (by simpa [v0] using congrFun h i₀)
    have hv1 : v1 ≠ 0 := fun h => (one_ne_zero : (1 : K_f) ≠ 0) (by simpa [v1] using congrFun h i₁)
    have hv2 : v2 ≠ 0 := fun h => (one_ne_zero : (1 : K_f) ≠ 0) (by simpa [v2] using congrFun h i₀)
    let p0 : Δ := Projectivization.mk K_f v0 hv0
    let p1 : Δ := Projectivization.mk K_f v1 hv1
    let p2 : Δ := Projectivization.mk K_f v2 hv2
    have h01 : p0 ≠ p1 := fun h => by
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K_f v0 v1 hv0 hv1).1 h
      have hi1 := congrFun hc i₁
      simp [v0, v1, hi01.symm, Units.smul_def] at hi1
    have h02 : p0 ≠ p2 := fun h => by
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K_f v0 v2 hv0 hv2).1 h
      have hi1 := congrFun hc i₁
      simp [v0, v2, hi01.symm, Units.smul_def] at hi1
    have h12 : p1 ≠ p2 := fun h => by
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K_f v1 v2 hv1 hv2).1 h
      have hi0 := congrFun hc i₀
      simp [v1, v2, hi01, Units.smul_def] at hi0
    let g3 : Fin 3 → Δ := ![p0, p1, p2]
    have hg3 : Function.Injective g3 := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;>
        simp [g3, h01, h02, h12, h01.symm, h02.symm, h12.symm] at hxy ⊢
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective g3 hg3
  exact ⟨hPA, Or.inr ⟨l, hl, Δ, inferInstance, inferInstance, hm, ι, K, H,
    hKtr, hbase, hTop, hprime, c₀, h10⟩⟩

/-- `PSU_d(q₀²)` (`3 ≤ d ≤ 8`) component closure in `IsResidualPASmallComp` via
`PSLPSUBounded.card_le_pow_ten_of_card_le_PGammaU` (`|S_pts| ≥ (p^f)^(2d-3) ≥ 8 ≥ 3`). -/
theorem pa_residual_psu_le_eight_smallComp
    {f : ℤ[X]} {ℓ : Labelling f} (hPA : IsPAType (GalLab f ℓ))
    {l : ℕ} (hl : 2 ≤ l) {p f₀ d : ℕ} [Fact p.Prime] (hf : 1 ≤ f₀) (hd : 3 ≤ d) (hd8 : d ≤ 8)
    (σ : GaloisField p (2 * f₀) ≃+* GaloisField p (2 * f₀))
    (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl _)
    (B : (Fin d → GaloisField p (2 * f₀)) → (Fin d → GaloisField p (2 * f₀)) → GaloisField p (2 * f₀))
    (hB : IsHermitianForm σ B)
    (ι : Fin f.natDegree ≃
      (Fin l → {P : ℙ (GaloisField p (2 * f₀)) (Fin d → GaloisField p (2 * f₀)) // B P.rep P.rep = 0}))
    {K H : Subgroup (Perm
      {P : ℙ (GaloisField p (2 * f₀)) (Fin d → GaloisField p (2 * f₀)) // B P.rep P.rep = 0})}
    (hKtr : IsPretransitive K
      {P : ℙ (GaloisField p (2 * f₀)) (Fin d → GaloisField p (2 * f₀)) // B P.rep P.rep = 0})
    (hbase : baseGroup K l ≤ (GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom)
    (hTop : (GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom ≤ productGroup H l)
    (hprime : ∀ (c₀ : Fin l)
      (x₀ y₀ : {P : ℙ (GaloisField p (2 * f₀)) (Fin d → GaloisField p (2 * f₀)) // B P.rep P.rep = 0})
      (hne : x₀ ≠ y₀),
      IsPrimeGraph (PhaseA_TW_HC_CD.symOrbGraph
        (PhaseA_TW_HC_CD.prodCompGroup
          ((GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom) c₀) x₀ y₀ hne))
    (c₀ : Fin l)
    (Hamb : Subgroup (Perm (ℙ (GaloisField p (2 * f₀)) (Fin d → GaloisField p (2 * f₀)))))
    (hH_pgu : Hamb ≤ PGammaU (GaloisField p (2 * f₀)) (Fin d → GaloisField p (2 * f₀)) B)
    (hcard_le : Nat.card (PhaseA_TW_HC_CD.prodCompGroup
      ((GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom) c₀) ≤ Nat.card Hamb) :
    IsResidualPASmallComp f ℓ := by
  classical
  let S := {P : ℙ (GaloisField p (2 * f₀)) (Fin d → GaloisField p (2 * f₀)) // B P.rep P.rep = 0}
  let _ : Fintype S := Fintype.ofFinite S
  have h10 : Nat.card (PhaseA_TW_HC_CD.prodCompGroup
      ((GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom) c₀) ≤ Fintype.card S ^ 10 := by
    rw [Fintype.card_eq_nat_card]
    exact hcard_le.trans
      (card_le_pow_ten_of_card_le_PGammaU hf (by omega) hd8 σ hσ hne B hB Hamb hH_pgu)
  have hm : 3 ≤ Fintype.card S := by
    have hge := card_S_unitary_ge (p := p) (f := f₀) (d := d) hf (by omega) σ hσ hne B hB
    have hp2 : 2 ≤ p := (Fact.out (p := Nat.Prime p)).two_le
    have hp1 : 2 ≤ p ^ 1 := by simpa using hp2
    have hpf : 2 ≤ p ^ f₀ := hp1.trans (Nat.pow_le_pow_right (by omega) hf)
    have h8 : 8 ≤ (p ^ f₀) ^ (2 * d - 3) :=
      le_trans (by decide : 8 ≤ 2 ^ 3)
        (Nat.pow_le_pow_right (by omega) (by omega) |>.trans'
          (Nat.pow_le_pow_left hpf _))
    rw [Fintype.card_eq_nat_card]
    exact (by omega : 3 ≤ 8).trans (h8.trans hge)
  exact ⟨hPA, Or.inr ⟨l, hl, S, inferInstance, inferInstance, hm, ι, K, H,
    hKtr, hbase, hTop, hprime, c₀, h10⟩⟩

end ResidualPAPredicate

/-! ## Section 2: Executable Residual Small-Component Branch (`paResidualPASmallOpsP`) -/
section ResidualSmallOps

/-- Computable residual `PA` small-component solver: first attempts Landau's `n^{10}` cutoff
(`paPSLPSUBoundedProg`), then falls back to `paProductSmallCompP ops stage nf 10`
(handling non-standard AS components such as `M₁₁ ≀ S_r` on `12^r` points, base-10 subspace/k-set
components, and `d ≤ 8` classical PA components). -/
def paResidualPASmallOpsP (ops : PAWreathLiftOps) (stage : RootStageProg) (nf : NFSubProg) :
    BranchProg :=
  paBranchOrElse paPSLPSUBoundedProg (paProductSmallCompP ops stage nf 10)

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paResidualPASmallOpsP

variable {O : GOracle} {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}

/-- Soundness of `paResidualPASmallOpsP`: any returned generating list generates `GalLab f ℓ`. -/
theorem paResidualPASmallOpsP_sound (hO : Level0Spec O)
    (hops : PAWreathLiftSpec O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {outGens : List (Perm (Fin f.natDegree))}
    (hrun : (paResidualPASmallOpsP ops stage nf f a).run O = some outGens) :
    genGroup outGens = GalLab f ℓ :=
  paBranchOrElse_sound
    (paPSLPSUBoundedProg_sound hO hg)
    (fun _gens h => paProductSmallCompP_sound hO hops 10 hg hprim h)
    hrun

/-- Completeness of `paResidualPASmallOpsP` on all `IsResidualPASmallComp` inputs. -/
theorem paResidualPASmallOpsP_complete (hO : Level0Spec O) (hSab : SabidussiUnique)
    (hops : PAWreathLiftSpec O stage nf ops)
    (htopLen : ∀ {g : ℤ[X]} {a_g : List (ℚ × ℚ)} {ℓ_g : Labelling g} {r : ℕ}
      {gens : List (Perm (Fin g.natDegree))},
      GoodInput g a_g ℓ_g → g.natDegree = r → 2 ≤ r →
      (ops.singleExpGalP stage nf g a_g r).run O = some gens →
      gens.length ≤ r ^ 2 + 2 ^ (2 * r))
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f)
    (hres : IsResidualPASmallComp f ℓ) :
    ∃ outGens, (paResidualPASmallOpsP ops stage nf f a).run O = some outGens ∧
      genGroup outGens = GalLab f ℓ := by
  rcases hres.2 with hcard |
      ⟨l, hl, Δ, _, _, hm, ι, K, H, hKtr, hbase, hTop, hprime, c₀, hsmall⟩
  · obtain ⟨gens, hrun⟩ := paBranchOrElse_complete_left (p₂ := paProductSmallCompP ops stage nf 10)
      (let ⟨g, hgr, _⟩ := paPSLPSUBoundedProg_complete hO hg hcard; ⟨g, hgr⟩)
    exact ⟨gens, hrun, paResidualPASmallOpsP_sound hO hops hg hprim hrun⟩
  · obtain ⟨gens, hrun⟩ := paBranchOrElse_complete_right (p₁ := paPSLPSUBoundedProg)
      (let ⟨g, hgr, _⟩ := paProductSmallCompP_complete_of_product hO hSab hops htopLen (by decide)
        hg hprim hl hm ι hKtr hbase hTop hprime c₀ hsmall; ⟨g, hgr⟩)
    exact ⟨gens, hrun, paResidualPASmallOpsP_sound hO hops hg hprim hrun⟩

/-- Uniform polynomial cost of `paResidualPASmallOpsP`. -/
theorem paResidualPASmallOpsP_cost (hO : Level0Spec O) (hA : AnsSizeBound O)
    (hops : PAWreathLiftSpec O stage nf ops) :
    ∃ K : ℕ, ∀ f a, (paResidualPASmallOpsP ops stage nf f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := paPSLPSUBoundedProg_cost hO hA
  obtain ⟨K₂, hK₂⟩ := paProductSmallCompP_cost hO hA hops 10
  exact paBranchOrElse_cost hK₁ hK₂

end ResidualSmallOps

/-! ## Section 3: Explicit `9 ≤ d` Classical Outer-Invariant & Case-2 Dispatch -/
section ClassicalCase2Dispatch

/-- Outer-invariant query for a large-dimension (`9 ≤ d`) classical `PA` component. -/
inductive PAClassicalOuterQuery (n : ℕ) where
  | psp (q : ℕ) (pts : List (SLP n)) (qBlocks nonBlocks : List (Fin 4 → ℕ))
      (frobConjCol4 : List (List (Fin 4 → ℕ))) (tPlus tMinus : List (Fin 3 → ℕ))
  | pomegaOdd (pts : List (SLP n)) (sPts : List ℕ)
  | pomegaEvenOddQ (pts : List (SLP n)) (sPts npPts nmPts : List ℕ)
      (ellLines : List (List ℕ)) (tCoeffs : List ℤ)
  | pslpsuM2 (yBase zBase : List (SLP n)) (cosets : List (Perm (Fin n))) (Bu Bt : ℕ)
  | flagK (adjU adjV : List ℕ) (threshold : ℕ)

/-- Output bundle returned by `paPAClassicalOuterCase2DriverP`. -/
structure PAClassicalCase2Result (n l : ℕ) where
  outerInv : Option (SLP n)
  flagRes : Option (ℕ × Bool)
  linkParts : List (List (Fin l))
  topGens : List (Perm (Fin l))
  galGens : List (Perm (Fin n))

/-- Dispatch the classical outer-invariant engine matching `q : PAClassicalOuterQuery f.natDegree`. -/
def paPAClassicalOuterInvP (f : ℤ[X]) (a : List (ℚ × ℚ))
    (q : PAClassicalOuterQuery f.natDegree) : GProg (Option (SLP f.natDegree) × Option (ℕ × Bool)) :=
  match q with
  | .psp q0 pts qb nb frob tp tm => do
      let inv ← paPSpOuterInvP f a q0 pts qb nb frob tp tm
      pure (inv, none)
  | .pomegaOdd pts sPts => do
      let inv ← paPOmegaOddDimSignInvP f a pts sPts
      pure (some inv, none)
  | .pomegaEvenOddQ pts sPts np nm ell tc => do
      match ← paPOmegaEvenDimSpinorInvP f a pts sPts np nm ell tc with
      | none => pure (none, none)
      | some bnd => pure (some bnd.vdmS, none)
  | .pslpsuM2 yb zb cosets Bu Bt => do
      let inv ← paPSLPSUM2VandermondeInvP f a yb zb cosets Bu Bt
      pure (inv, none)
  | .flagK adjU adjV thr => do
      let res ← paFlagKReduceP adjU adjV thr
      pure (none, some res)

/-- Combined `9 ≤ d` classical `PA` Case-2 driver: runs the selected outer-invariant engine,
`buildSliceTowerP`, `paLinkingIrredTestP`, `paPSLPSUL2NormalProg`, and `paPSLPSUWreathP0AdicProg`. -/
def paPAClassicalOuterCase2DriverP (ops : PAWreathLiftOps) (stage : RootStageProg) (nf : NFSubProg)
    (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree)
    (q : PAClassicalOuterQuery f.natDegree)
    (coordAlign : Fin cand.l → Perm (Fin cand.m))
    (baseGens : List (Perm (Fin cand.m))) (baseCap : ℕ) :
    GProg (Option (PAClassicalCase2Result f.natDegree cand.l)) := do
  let outerOut ← paPAClassicalOuterInvP f a q
  match ← PhaseA_TW_HC_CD.buildSliceTowerP f a cand with
  | none => pure none
  | some st =>
    let parts ← paLinkingIrredTestP f a cand st.tower
    match ← paPSLPSUL2NormalProg ops stage nf f a cand st.tower with
    | none => pure none
    | some topGens =>
      match ← paPSLPSUWreathP0AdicProg ops stage nf f a cand st.tower coordAlign
          topGens baseGens baseCap with
      | none => pure none
      | some galGens =>
        pure (some ⟨outerOut.1, outerOut.2, parts, topGens, galGens⟩)

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPAClassicalOuterInvP
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPAClassicalOuterCase2DriverP

variable {O : GOracle} {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}

/-- Soundness of `paPAClassicalOuterCase2DriverP` given `PACase2LiftHyp a ℓ st.tower ...`:
the output `galGens` generate `GalLab f ℓ` and `topGens` generate the `L₂` top quotient. -/
theorem paPAClassicalOuterCase2DriverP_sound (hO : Level0Spec O)
    (hops : PAWreathLiftSpec O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f)
    {cand : CartProdCand f.natDegree} (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    {q : PAClassicalOuterQuery f.natDegree}
    {coordAlign : Fin cand.l → Perm (Fin cand.m)}
    {baseGens : List (Perm (Fin cand.m))} {baseCap : ℕ}
    {res : PAClassicalCase2Result f.natDegree cand.l}
    (hrun : (paPAClassicalOuterCase2DriverP ops stage nf f a cand q
      coordAlign baseGens baseCap).run O = some res)
    (hhyp : ∀ st, (PhaseA_TW_HC_CD.buildSliceTowerP f a cand).run O = some st →
      PACase2LiftHyp a ℓ st.tower coordAlign res.topGens baseGens baseCap) :
    genGroup res.galGens = GalLab f ℓ ∧
      genGroup res.topGens = ((GalLab f ℓ).comap cand.wrToPerm).map SemidirectProduct.rightHom := by
  unfold paPAClassicalOuterCase2DriverP at hrun
  rw [Prog.run_bind] at hrun
  rw [Prog.run_bind] at hrun
  cases hst : (PhaseA_TW_HC_CD.buildSliceTowerP f a cand).run O with
  | none => rw [hst] at hrun; simp at hrun
  | some st =>
    rw [hst] at hrun
    have hst_spec := PhaseA_TW_HC_CD.buildSliceTowerP_sound hO hg hle hst
    rw [Prog.run_bind] at hrun
    rw [Prog.run_bind] at hrun
    cases htop : (paPSLPSUL2NormalProg ops stage nf f a cand st.tower).run O with
    | none => rw [htop] at hrun; simp at hrun
    | some topGens =>
      rw [htop] at hrun
      rw [Prog.run_bind] at hrun
      cases hgal : (paPSLPSUWreathP0AdicProg ops stage nf f a cand st.tower coordAlign
          topGens baseGens baseCap).run O with
      | none => rw [hgal] at hrun; simp at hrun
      | some galGens =>
        rw [hgal] at hrun
        simp only [Prog.run_pure', Option.some.injEq] at hrun
        subst hrun
        refine ⟨(paPSLPSUWreathP0AdicProg_sound hops coordAlign topGens baseGens baseCap
          (hhyp st hst) hgal).2.2,
          (paPSLPSUL2NormalProg_sound hops hg hprim hle hst_spec.tower_spec htop).2⟩

end ClassicalCase2Dispatch

/-! ## Section 4: Concrete `paWreathLiftOps` Instantiations (Zero Uninstantiated `ops`) -/
section ConcreteBranches

/-- Concrete computable residual `PA` small-component solver instantiating `paWreathLiftOps`. -/
def paResidualPASmallProg (stage : RootStageProg) (nf : NFSubProg) : BranchProg :=
  paResidualPASmallOpsP paWreathLiftOps stage nf

/-- Concrete computable `9 ≤ d` classical `PA` Case-2 driver instantiating `paWreathLiftOps`. -/
def paPAClassicalOuterCase2DriverConcreteP (stage : RootStageProg) (nf : NFSubProg)
    (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree)
    (q : PAClassicalOuterQuery f.natDegree)
    (coordAlign : Fin cand.l → Perm (Fin cand.m))
    (baseGens : List (Perm (Fin cand.m))) (baseCap : ℕ) :
    GProg (Option (PAClassicalCase2Result f.natDegree cand.l)) :=
  paPAClassicalOuterCase2DriverP paWreathLiftOps stage nf f a cand q coordAlign baseGens baseCap

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paResidualPASmallProg
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPAClassicalOuterCase2DriverConcreteP

variable {O : GOracle} {stage : RootStageProg} {nf : NFSubProg}

theorem paResidualPASmallProg_sound (hO : Level0Spec O) (hA : AnsSizeBound O)
    (hlit : PrimitiveLiterature) (hnf : CitedNFSubAlg nf)
    (himp : SingleExpImpLargeSpec O stage nf) (hcase2 : Case2WreathLiftCorrectFull O stage nf)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f)
    {outGens : List (Perm (Fin f.natDegree))}
    (hrun : (paResidualPASmallProg stage nf f a).run O = some outGens) :
    genGroup outGens = GalLab f ℓ :=
  paResidualPASmallOpsP_sound hO (paWreathLiftOps_spec hO hA hlit hnf himp hcase2)
    hg hprim hrun

theorem paResidualPASmallProg_complete (hO : Level0Spec O) (hA : AnsSizeBound O)
    (hSab : SabidussiUnique) (hlit : PrimitiveLiterature) (hnf : CitedNFSubAlg nf)
    (himp : SingleExpImpLargeSpec O stage nf) (hcase2 : Case2WreathLiftCorrectFull O stage nf)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f)
    (hres : IsResidualPASmallComp f ℓ) :
    ∃ outGens, (paResidualPASmallProg stage nf f a).run O = some outGens ∧
      genGroup outGens = GalLab f ℓ :=
  paResidualPASmallOpsP_complete hO hSab
    (paWreathLiftOps_spec hO hA hlit hnf himp hcase2)
    (fun _ hdeg _ hsub =>
      (paWreathLiftOps_singleExp_len_le O stage nf _ _ _ hsub).trans
        (hdeg ▸ Nat.le_add_right _ _))
    hg hprim hres

theorem paResidualPASmallProg_cost (hO : Level0Spec O) (hA : AnsSizeBound O)
    (hlit : PrimitiveLiterature) (hnf : CitedNFSubAlg nf)
    (himp : SingleExpImpLargeSpec O stage nf) (hcase2 : Case2WreathLiftCorrectFull O stage nf) :
    ∃ K : ℕ, ∀ f a, (paResidualPASmallProg stage nf f a).cost O ≤ K * (inSize f a + 2) ^ K :=
  paResidualPASmallOpsP_cost hO hA (paWreathLiftOps_spec hO hA hlit hnf himp hcase2)

end ConcreteBranches

end GaloisGroups.E2E.Primitive.PhaseB_PA_Classical
