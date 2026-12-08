import GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.TWHC
import GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.F1Algebra
import GaloisGroups.E2E.Primitive.FrontEnd

/-!
# Polynomial-Order and Non-Standard PA Branch (`PolyOrder`)

Handles primitive Galois groups admitting either:
1. Global polynomial order `|GalLab f ℓ| ≤ n^8` (via `Core.landauLabP f a (n ^ 8)`), or
2. A Cartesian product decomposition `GalLab f ℓ ≤ wreathProd Δ r` (`r ≥ 2`, `|Δ| ≥ 2`) with
   transitive base subgroup `K^r ≤ G'`, coordinatewise top transitivity, prime component
   orbital graphs, and component order `|prodCompGroup G' c₀| ≤ |Δ|^8` (via
   `polySliceLiftP ops stage nf 8 2`).

In particular, `isPAPolyOrder_of_nonStd_pa_prime` shows via `BurnessLiebeckShalev2009`
(`|H| ≤ |Δ|^7 ≤ |Δ|^8`) that every primitive `PA` group with a non-standard almost simple
component `H` and prime component orbital graphs lies in `IsPAPolyOrder`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1

open Equiv Polynomial GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive.CartProdCore
open GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD
open GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

section Predicates

/-- Algebraic predicate for primitive Galois groups solvable by global `n^8` Landau enumeration
or by the `expC = 8` Cartesian product wreath-lift pipeline (`|H_c| ≤ m^8`). -/
def IsPAPolyOrder (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 8 ∨
    ∃ (Δ : Type) (_ : Fintype Δ) (_ : DecidableEq Δ) (r : ℕ) (K : Subgroup (Perm Δ))
      (ι : Fin f.natDegree ≃ (Fin r → Δ)),
      2 ≤ r ∧ 2 ≤ Fintype.card Δ ∧ MulAction.IsPretransitive K Δ ∧
      let G' := (GalLab f ℓ).map (permCongrHom ι).toMonoidHom
      baseGroup K r ≤ G' ∧ G' ≤ wreathProd Δ r ∧
      (∀ i j : Fin r, ∃ g ∈ G', ∃ τ : Perm (Fin r), ∃ σ : Fin r → Perm Δ,
        (∀ z k, g z (τ k) = σ k (z k)) ∧ τ i = j) ∧
      (∀ (c : Fin r) (x₀ y₀ : Δ) (hne : x₀ ≠ y₀),
        IsPrimeGraph (symOrbGraph (prodCompGroup G' c) x₀ y₀ hne)) ∧
      ∃ c₀ : Fin r, Nat.card (prodCompGroup G' c₀) ≤ Fintype.card Δ ^ 8

theorem isPAPolyOrder_of_card_le_pow_eight {f : ℤ[X]} {ℓ : Labelling f}
    (hle : Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 8) : IsPAPolyOrder f ℓ :=
  Or.inl hle

private theorem isPretransitive_normal_of_nontrivial {Δ : Type*} {H S : Subgroup (Perm Δ)}
    (hprim : MulAction.IsPreprimitive H Δ) (hSH : S ≤ H) (hSn : (S.subgroupOf H).Normal)
    (hSnonab : ∃ x y : S, x * y ≠ y * x) : MulAction.IsPretransitive S Δ := by
  have hnt : S.subgroupOf H ≠ ⊥ := by
    intro hbot
    obtain ⟨x, y, hxy⟩ := hSnonab
    have hx : (⟨x.1, hSH x.2⟩ : H) ∈ S.subgroupOf H := x.2
    have hy : (⟨y.1, hSH y.2⟩ : H) ∈ S.subgroupOf H := y.2
    rw [hbot, Subgroup.mem_bot] at hx hy
    apply hxy
    ext i
    have hx' : x.1 = 1 := congrArg Subtype.val hx
    have hy' : y.1 = 1 := congrArg Subtype.val hy
    simp [hx', hy']
  have : MulAction.IsPreprimitive H Δ := hprim
  have htr := MulAction.IsQuasiPreprimitive.isPretransitive_of_normal (G := H) (X := Δ)
    (N := S.subgroupOf H) fun hfix =>
    hnt (eq_bot_iff.2 fun a ha => Subgroup.mem_bot.2 <| Subtype.ext <| Equiv.ext fun x =>
      MulAction.mem_fixedPoints.mp (hfix ▸ Set.mem_univ x) ⟨a, ha⟩)
  exact ⟨fun a b => let ⟨⟨g, hg⟩, hgab⟩ := htr.exists_smul_eq a b; ⟨⟨g.1, hg⟩, hgab⟩⟩

private theorem productGroup_le_wreathProd_po {Δ : Type*} {r : ℕ} (H : Subgroup (Perm Δ)) :
    productGroup H r ≤ wreathProd Δ r := by
  rintro g ⟨τ, σ, -, hg⟩
  exact ⟨τ, σ, fun _ => trivial, hg⟩

/-- Every `PA` configuration with a non-standard almost-simple component `H` (`¬ IsStandardAS H`)
and prime component orbital graphs satisfies `IsPAPolyOrder` by [BLS09] (`|H| ≤ |Δ|^7 ≤ |Δ|^8`). -/
theorem isPAPolyOrder_of_nonStd_pa_prime (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {ℓ : Labelling f} {Δ : Type} [Fintype Δ] [DecidableEq Δ]
    {r : ℕ} {H S : Subgroup (Perm Δ)}
    (hr : 2 ≤ r) (hHprim : MulAction.IsPreprimitive H Δ) (hHAS : IsAlmostSimple H)
    (hnotStd : ¬ IsStandardAS H) (hSH : S ≤ H) (hSn : (S.subgroupOf H).Normal)
    (hSnonab : ∃ x y : S, x * y ≠ y * x) (ι : Fin f.natDegree ≃ (Fin r → Δ))
    (hBase : baseGroup S r ≤ (GalLab f ℓ).map (permCongrHom ι).toMonoidHom)
    (hTop : (GalLab f ℓ).map (permCongrHom ι).toMonoidHom ≤ productGroup H r)
    (hTrans : ∀ i j : Fin r, ∃ g ∈ (GalLab f ℓ).map (permCongrHom ι).toMonoidHom,
      ∃ τ : Perm (Fin r), ∃ σ : Fin r → Perm Δ, (∀ z k, g z (τ k) = σ k (z k)) ∧ τ i = j)
    (hPrime : ∀ (c : Fin r) (x₀ y₀ : Δ) (hne : x₀ ≠ y₀),
      IsPrimeGraph (symOrbGraph (prodCompGroup ((GalLab f ℓ).map (permCongrHom ι).toMonoidHom) c)
        x₀ y₀ hne)) :
    IsPAPolyOrder f ℓ := by
  refine Or.inr ⟨Δ, inferInstance, inferInstance, r, S, ι, hr, ?_,
    isPretransitive_normal_of_nontrivial hHprim hSH hSn hSnonab, hBase,
    hTop.trans (productGroup_le_wreathProd_po H), hTrans, hPrime, ⟨0, by omega⟩, ?_⟩
  · have htr := isPretransitive_normal_of_nontrivial hHprim hSH hSn hSnonab
    obtain ⟨x, y, hxy⟩ := hSnonab
    have hx1 : x.1 ≠ 1 := fun h => hxy (by ext i; simp [h])
    have hex : ∃ δ : Δ, x.1 δ ≠ δ := by
      by_contra h
      push Not at h
      exact hx1 (Equiv.ext h)
    obtain ⟨δ, hδ⟩ := hex
    have hnt : Nontrivial Δ := ⟨⟨x.1 δ, δ, hδ⟩⟩
    exact Fintype.one_lt_card
  · have hnt : Nontrivial Δ := by
      obtain ⟨x, y, hxy⟩ := hSnonab
      have hx1 : x.1 ≠ 1 := fun h => hxy (by ext i; simp [h])
      by_contra hnot
      rw [not_nontrivial_iff_subsingleton] at hnot
      exact hx1 (Equiv.ext fun _ => Subsingleton.elim _ _)
    let c₀ : Fin r := ⟨0, by omega⟩
    have hcomp_le : prodCompGroup ((GalLab f ℓ).map (permCongrHom ι).toMonoidHom) c₀ ≤ H :=
      prodCompGroup_le_of_le_productGroup hTop c₀
    have hcard_H : Nat.card H ≤ Fintype.card Δ ^ 7 :=
      card_le_pow_of_hasBaseSizeLE (hPrimLit.burnessBase Δ H hHprim hHAS hnotStd)
    have hcard_c0 : Nat.card (prodCompGroup ((GalLab f ℓ).map (permCongrHom ι).toMonoidHom) c₀) ≤
        Nat.card H :=
      Subgroup.card_le_of_le hcomp_le
    have hm1 : 1 ≤ Fintype.card Δ := Fintype.card_pos
    have hpow : Fintype.card Δ ^ 7 ≤ Fintype.card Δ ^ 8 :=
      Nat.pow_le_pow_right hm1 (by omega)
    exact hcard_c0.trans (hcard_H.trans hpow)

end Predicates

section Program

/-- Parametric polynomial-order `PA` branch: tries `landauLabP` up to `n^8`, then falls back
to `polySliceLiftP ops stage nf 8 2` for bounded-component (`|H₀| ≤ m^8`) product actions. -/
def paPolyOrderProgWith (ops : PAWreathLiftOps) (stage : RootStageProg) (nf : NFSubProg) :
    BranchProg := fun f a => do
  match ← Core.landauLabP f a (f.natDegree ^ 8) with
  | some gens => pure (some gens)
  | none => polySliceLiftP ops stage nf 8 2 f a

/-- Concrete polynomial-order `PA` branch instantiated with `paWreathLiftOps` (`WreathLift`). -/
def paPolyOrderProg (stage : RootStageProg) (nf : NFSubProg) : BranchProg :=
  paPolyOrderProgWith paWreathLiftOps stage nf

#assert_computable paPolyOrderProgWith
#assert_computable paPolyOrderProg

private theorem landauLabP_sound_of_prim {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {gens : List (Perm (Fin f.natDegree))}
    (hrun : (Core.landauLabP f a (f.natDegree ^ 8)).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  have _ := hprim
  have hdeg : 0 < f.natDegree := by
    have := (irreducible_map_rat hg.1.isPrimitive hg.2.1).natDegree_pos
    rwa [hg.1.natDegree_map (Int.castRingHom ℚ)] at this
  have hspec := (landauLabP_isLandauLabAlg O hO).1 f a ℓ (f.natDegree ^ 8) hg
    (Nat.one_le_pow 8 _ hdeg)
  by_cases hle : Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 8
  · obtain ⟨gens', hrun', hgen'⟩ := hspec.1 hle
    rw [hrun] at hrun'
    cases hrun'
    exact hgen'
  · have hnone := hspec.2 (Nat.lt_of_not_le hle)
    rw [hrun] at hnone
    cases hnone

theorem paPolyOrderProgWith_sound_cor {O : GOracle} (hO : Level0Spec O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftCorrectSpec O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {gens : List (Perm (Fin f.natDegree))}
    (hrun : (paPolyOrderProgWith ops stage nf f a).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  unfold paPolyOrderProgWith at hrun
  rw [Prog.run_bind] at hrun
  cases hland : (Core.landauLabP f a (f.natDegree ^ 8)).run O with
  | some gensL =>
    rw [hland] at hrun
    simp only [Prog.run_pure'] at hrun
    cases hrun
    exact landauLabP_sound_of_prim hO hg hprim hland
  | none =>
    rw [hland] at hrun
    exact polySliceLiftP_sound_cor hO hO.fhs hops hg hprim 8 2 hrun

theorem paPolyOrderProgWith_sound {O : GOracle} (hO : Level0Spec O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftSpec O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {gens : List (Perm (Fin f.natDegree))}
    (hrun : (paPolyOrderProgWith ops stage nf f a).run O = some gens) :
    genGroup gens = GalLab f ℓ :=
  paPolyOrderProgWith_sound_cor hO (paWreathLiftSpec_toCorrect hops) hg hprim hrun

theorem paPolyOrderProgWith_complete_cor {O : GOracle} (hO : Level0Spec O) (hLit : Literature)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftCorrectSpec O stage nf ops) (hlen : PATopGalLenBound O stage nf ops 2)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) (hpo : IsPAPolyOrder f ℓ) :
    ∃ gens, (paPolyOrderProgWith ops stage nf f a).run O = some gens ∧
      genGroup gens = GalLab f ℓ := by
  have hdeg : 0 < f.natDegree := by
    have := (irreducible_map_rat hg.1.isPrimitive hg.2.1).natDegree_pos
    rwa [hg.1.natDegree_map (Int.castRingHom ℚ)] at this
  rcases hpo with hcard | ⟨Δ, hFinΔ, hDecΔ, r, K, ι, hr, hm, hK, hbase, hle, htop, hprime, c₁, hc1⟩
  · obtain ⟨gens, hrun, hgen⟩ :=
      ((landauLabP_isLandauLabAlg O hO).1 f a ℓ (f.natDegree ^ 8) hg
        (Nat.one_le_pow 8 _ hdeg)).1 hcard
    exact ⟨gens, by unfold paPolyOrderProgWith; simp only [Prog.run_bind, hrun, Prog.run_pure'], hgen⟩
  · cases hland : (Core.landauLabP f a (f.natDegree ^ 8)).run O with
    | some gens =>
      exact ⟨gens,
        by unfold paPolyOrderProgWith; simp only [Prog.run_bind, hland, Prog.run_pure'],
        landauLabP_sound_of_prim hO hg hprim hland⟩
    | none =>
      have hm_card : max 2 2 ≤ Fintype.card Δ := by omega
      obtain ⟨cand, hcand_mem, _, hm_eq, τ, ψ, hcoord⟩ :=
        findCartCandsP_complete_of_product_iso hO hO.fhs hLit.sabidussi hg hr hm_card ι hK
          hbase hle htop hprime
      have hcand_sound := coarsenCartCandsP_sound hO hO.fhs hg 2 hcand_mem
      let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
      have hcard_c0 : Nat.card (CartProdCore.coordCompGroup cand (GalLab f ℓ) c₀) ≤ cand.m ^ 8 := by
        have h1 := card_coordCompGroup_eq_of_prim cand ((isPrimitiveGal_iff ℓ).1 hprim)
          hcand_sound.2.2.2.2 (τ.symm c₁) c₀
        have h2 := @coordCompGroup_card_le_of_product_iso f.natDegree r (GalLab f ℓ) cand Δ _
          ι τ ψ hcoord (τ.symm c₁)
        rw [τ.apply_symm_apply] at h2
        rw [h1]
        exact (h2.trans hc1).trans_eq (by rw [hm_eq])
      obtain ⟨gens, hrun_sl, hgen_sl⟩ := polySliceLiftP_complete_cor hO hO.fhs hops hlen hg hprim 8 2
        ⟨cand, hcand_mem, cand.hm, hcard_c0⟩
      exact ⟨gens, by unfold paPolyOrderProgWith; simp only [Prog.run_bind, hland, hrun_sl], hgen_sl⟩

theorem paPolyOrderProgWith_complete {O : GOracle} (hO : Level0Spec O) (hLit : Literature)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftSpec O stage nf ops) (hlen : PATopGalLenBound O stage nf ops 2)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) (hpo : IsPAPolyOrder f ℓ) :
    ∃ gens, (paPolyOrderProgWith ops stage nf f a).run O = some gens ∧
      genGroup gens = GalLab f ℓ :=
  paPolyOrderProgWith_complete_cor hO hLit (paWreathLiftSpec_toCorrect hops) hlen hg hprim hpo

theorem paPolyOrderProgWith_cost_of {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftCostSpec O stage nf ops) :
    ∃ K : ℕ, ∀ f a, (paPolyOrderProgWith ops stage nf f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kl, hKl⟩ := (landauLabP_isLandauLabAlg O hO).2 hA
  obtain ⟨Ks, hKs⟩ := polySliceLiftP_cost_of_cost hO hA hops 8 2
  let BL : ℕ → ℕ := fun X => Kl * ((X + 2) ^ 8 + X + 2) ^ Kl
  let BS : ℕ → ℕ := fun X => Ks * (X + 2) ^ Ks
  have hBL : PolyB BL := polyB_mul (polyB_const Kl)
    (polyB_pow (polyB_add (polyB_add (polyB_pow (polyB_add polyB_id (polyB_const 2)) 8) polyB_id)
      (polyB_const 2)) Kl)
  have hBS : PolyB BS := polyB_mul (polyB_const Ks)
    (polyB_pow (polyB_add polyB_id (polyB_const 2)) Ks)
  obtain ⟨K, hK⟩ := polyB_add hBL hBS
  refine ⟨K, fun f a => ?_⟩
  set X := inSize f a
  have hdeg : f.natDegree ≤ X := (natDegree_le_polySize f).trans (by simp [X, inSize])
  have hc1 : (Core.landauLabP f a (f.natDegree ^ 8)).cost O ≤ BL X := by
    refine (hKl f a (f.natDegree ^ 8)).trans (Nat.mul_le_mul_left Kl (Nat.pow_le_pow_left ?_ Kl))
    have h8 : f.natDegree ^ 8 ≤ (X + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
    omega
  have hc2 : (polySliceLiftP ops stage nf 8 2 f a).cost O ≤ BS X := hKs f a
  unfold paPolyOrderProgWith
  rw [Prog.cost_bind]
  cases (Core.landauLabP f a (f.natDegree ^ 8)).run O with
  | some _ =>
    rw [Prog.cost_pure', add_zero]
    exact hc1.trans ((Nat.le_add_right (BL X) (BS X)).trans (hK X))
  | none =>
    exact (Nat.add_le_add hc1 hc2).trans (hK X)

theorem paPolyOrderProgWith_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftSpec O stage nf ops) :
    ∃ K : ℕ, ∀ f a, (paPolyOrderProgWith ops stage nf f a).cost O ≤ K * (inSize f a + 2) ^ K :=
  paPolyOrderProgWith_cost_of hO hA (paWreathLiftSpec_toCost hops)

theorem paPolyOrderProgWith_isPABranchAlg_of (ops : PAWreathLiftOps)
    (stage : RootStageProg) (nf : NFSubProg)
    (hcor : ∀ O, Level0Spec O → PrimitiveLiterature → PAWreathLiftCorrectSpec O stage nf ops)
    (hcost : ∀ O, Level0Spec O → AnsSizeBound O → PAWreathLiftCostSpec O stage nf ops)
    (hlen : ∀ O, Level0Spec O → PATopGalLenBound O stage nf ops 2) :
    IsPABranchAlg IsPAPolyOrder (paPolyOrderProgWith ops stage nf) := by
  intro O hO
  refine ⟨fun _hAut hLit hPrimLit f a ℓ hg hprim =>
    ⟨fun gens hrun => paPolyOrderProgWith_sound_cor hO (hcor O hO hPrimLit) hg hprim hrun,
     fun _hPA hpo => let ⟨gens, hrun, _⟩ :=
       paPolyOrderProgWith_complete_cor hO hLit (hcor O hO hPrimLit) (hlen O hO) hg hprim hpo
       ⟨gens, hrun⟩⟩,
    fun hA => paPolyOrderProgWith_cost_of hO hA (hcost O hO hA)⟩

theorem paPolyOrderProgWith_isPABranchAlg (ops : PAWreathLiftOps)
    (stage : RootStageProg) (nf : NFSubProg)
    (hops : ∀ O, Level0Spec O → PAWreathLiftSpec O stage nf ops)
    (hlen : ∀ O, Level0Spec O → PATopGalLenBound O stage nf ops 2) :
    IsPABranchAlg IsPAPolyOrder (paPolyOrderProgWith ops stage nf) :=
  paPolyOrderProgWith_isPABranchAlg_of ops stage nf
    (fun O hO _ => paWreathLiftSpec_toCorrect (hops O hO)) (fun O hO _ => paWreathLiftSpec_toCost (hops O hO)) hlen

theorem paPolyOrderProg_sound {O : GOracle} (hO : Level0Spec O) (hPrimLit : PrimitiveLiterature)
    {stage : RootStageProg} {nf : NFSubProg}
    (himp : SingleExpImpLargeSpec O stage nf) (hcase2 : Case2WreathLiftCorrectFull O stage nf)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {gens : List (Perm (Fin f.natDegree))}
    (hrun : (paPolyOrderProg stage nf f a).run O = some gens) :
    genGroup gens = GalLab f ℓ :=
  paPolyOrderProgWith_sound_cor hO (paWreathLiftOps_correctSpec hO hPrimLit himp hcase2) hg hprim hrun

theorem paPolyOrderProg_complete {O : GOracle} (hO : Level0Spec O)
    (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {stage : RootStageProg} {nf : NFSubProg}
    (himp : SingleExpImpLargeSpec O stage nf) (hcase2 : Case2WreathLiftCorrectFull O stage nf)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) (hpo : IsPAPolyOrder f ℓ) :
    ∃ gens, (paPolyOrderProg stage nf f a).run O = some gens ∧
      genGroup gens = GalLab f ℓ :=
  paPolyOrderProgWith_complete_cor hO hLit
    (paWreathLiftOps_correctSpec hO hPrimLit himp hcase2)
    (paWreathLiftOps_paTopGalP_len_le O stage nf) hg hprim hpo

theorem paPolyOrderProg_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {stage : RootStageProg} {nf : NFSubProg} (hnf : CitedNFSubAlg nf) :
    ∃ K : ℕ, ∀ f a, (paPolyOrderProg stage nf f a).cost O ≤ K * (inSize f a + 2) ^ K :=
  paPolyOrderProgWith_cost_of hO hA (paWreathLiftOps_costSpec hO hA hnf)

/-- Concrete `IsPABranchAlg IsPAPolyOrder` contract for `paPolyOrderProg stage nf`
(open upstream obligations for correctness: `SingleExpImpLargeSpec`, `Case2WreathLiftCorrectFull`). -/
theorem paPolyOrderProg_isPABranchAlg (stage : RootStageProg) (nf : NFSubProg)
    (hnf : CitedNFSubAlg nf)
    (himp : ∀ O, Level0Spec O → SingleExpImpLargeSpec O stage nf)
    (hcase2 : ∀ O, Level0Spec O → Case2WreathLiftCorrectFull O stage nf) :
    IsPABranchAlg IsPAPolyOrder (paPolyOrderProg stage nf) :=
  paPolyOrderProgWith_isPABranchAlg_of paWreathLiftOps stage nf
    (fun O hO hPrimLit => paWreathLiftOps_correctSpec hO hPrimLit (himp O hO) (hcase2 O hO))
    (fun O hO hA => paWreathLiftOps_costSpec hO hA hnf)
    (fun O _ => paWreathLiftOps_paTopGalP_len_le O stage nf)

end Program

end GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1
