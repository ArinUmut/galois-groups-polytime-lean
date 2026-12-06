import Mathlib
import GaloisGroups.E2E.Primitive.Spec
import GaloisGroups.E2E.Primitive.FrontEnd
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.PhaseD_AS.CoreHelpers
import GaloisGroups.E2E.Primitive.OuterShared.ChebCert
import GaloisGroups.E2E.OuterSubs.ChebSizeMain
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.Recog
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.OuterTower
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.OuterQRHFree
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.ChebCoord

/-!
# Family `G3` Barrel & Certified Normal-Quotient Chebotarev Branch (`PhaseD_AS.G3Flag`)

Top-level barrel for Family `G3` (`PSL_d(q) ≤ G ≤ PΓL_d(q).⟨γ⟩`, `G ≰ PΓL_d(q)`, `d ≥ 3`,
acting on `(k, d - k)` flags or antiflags), re-exporting:
* `PhaseD_AS.G3Flag.Recog`: `G3Model`, `IsG3FlagGroup`, `IsG3FlagQRHFree`, `IsG3Flag`,
  `IsG3FlagComplexPoly`, computable `g3RecogP`, `G3Model.Valid`, `g3RecogP_sound`,
  `g3RecogP_complete`, `g3RecogP_cost`;
* `PhaseD_AS.G3Flag.OuterQRHFree`: computable `g3OuterQRHFreeP`, `g3BranchQRHFreeP`, and
  `g3BranchQRHFreeP_isASBranchQRHFreeAlg : IsASBranchQRHFreeAlg IsG3FlagQRHFree g3BranchQRHFreeP`;
* `PhaseD_AS.G3Flag.ChebCoord`: computable `findTuple2FactorsP` and `0`-query `g3CoordP`;

and implementing the certified normal-quotient Chebotarev outer wrapper:
* computable `g3OuterChebP`, `g3BranchChebLoopP`, `g3BranchP : ℕ → BranchProg` using
  `OuterShared.cyclicNormalChebCertP` (`Z = C_g ⊴ C_g : (C_f × C_2)`);
* `g3BranchP_isASBranchAlg : IsASBranchAlg IsG3Flag g3BranchP`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E
open GaloisGroups.E2E.Core
open GaloisGroups.E2E.Geometry (tr mem_tr permCongr_mem_tr)
open GaloisGroups.E2E.NumberTheoryProg (conjSub mem_conjSub)

/-! ## 1. Computable Chebotarev Outer & Branch Programs (outside `noncomputable section`) -/

/-- Certified normal-quotient Chebotarev outer solver for a verified `G3Model`:
extracts the separating `2`-tuple resolvent & `E₁` factors via `findTuple2FactorsP`, then runs
`OuterShared.cyclicNormalChebCertP` with the `0`-oracle-query coordinatizer `g3CoordP`.

Uncharged local steps: generator-length guard arithmetic and cutoff evaluation. -/
def g3OuterChebP (c : ℕ) (f : ℤ[X]) (a : List (ℚ × ℚ)) (model : G3Model f.natDegree) :
    GProg (Option (List (Perm (Fin f.natDegree)))) := do
  let n := f.natDegree
  if model.tGens.length ≤ n ^ 3 && model.zGens.length ≤ 2 * n ^ 3 &&
      model.aGens.length ≤ 2 * n ^ 3 + 2 then
    match ← findTuple2FactorsP f a model.e1Graph with
    | none => pure none
    | some (c2, R2c, edgeFs) =>
      let B := OuterShared.chebCertBound c f a
      let κMax := 2 * n ^ 2
      OuterShared.cyclicNormalChebCertP f B κMax (1 : Perm (Fin n))
        model.tGens model.zGens model.aGens (g3CoordP f model c2 R2c edgeFs)
  else
    pure none

/-- Scan orbital graphs `gs`, invoking `tryG3GraphP` followed by `g3OuterChebP c` on each.
Uncharged local steps: list traversal and `Option` branching. -/
def g3BranchChebLoopP (c : ℕ) (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    List GraphData → GProg (Option (List (Perm (Fin f.natDegree))))
  | [] => pure none
  | Γ :: rest => do
    match ← tryG3GraphP f a Γ with
    | none => g3BranchChebLoopP c f a rest
    | some model =>
      match ← g3OuterChebP c f a model with
      | some gens => pure (some gens)
      | none => g3BranchChebLoopP c f a rest

/-- Full computable Family `G3` branch (`ℕ → BranchProg`):
first attempts the QRH-free solver `g3BranchQRHFreeP` (handling `|G| ≤ n^8`, `3 ≤ d ≤ 8`, and
`gcd(d, q - 1) ≤ 2`), then runs the certified normal-quotient Chebotarev loop `g3BranchChebLoopP c`.

Uncharged local steps: branching on `g3BranchQRHFreeP` output and loop dispatch. -/
def g3BranchP (c : ℕ) : BranchProg := fun f a => do
  match ← g3BranchQRHFreeP f a with
  | some gens => pure (some gens)
  | none =>
    let graphs ← symOrbitalGraphsP f a
    g3BranchChebLoopP c f a graphs

/-! ## 2. Index & Discriminant Bounds for `OuterShared.exists_chebCert_cutoff` -/

noncomputable section G3ChebProofs

private theorem goodInput_natDegree_pos' {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) : 0 < f.natDegree :=
  hg.1.natDegree_pos.2 (fun h1 => hg.2.1.not_isUnit (h1 ▸ isUnit_one))

private theorem goodInput_discr_ne_zero {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) : f.discr ≠ 0 := by
  have hirrQ : Irreducible (f.map (Int.castRingHom ℚ)) := by
    have := (hg.1.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 hg.2.1
    rwa [algebraMap_int_eq] at this
  have hne := NumberTheory.discr_map_ne_zero_of_separable hg.1 (Int.castRingHom ℚ)
    hirrQ.separable (goodInput_natDegree_pos' hg)
  intro h0; apply hne; rw [h0, map_zero]
/-- Relative index bound `[A : T] ≤ 2 * n^2` for any valid `G3Model`. -/
private theorem g3_relIndex_le {f : ℤ[X]} {ℓ : Labelling f} {model : G3Model f.natDegree}
    [Fact model.p.Prime] {σ ι ιStar} (V : G3Model.ValidCore ℓ model σ ι ιStar) :
    (genGroup model.tGens).relIndex (genGroup model.aGens) ≤ 2 * f.natDegree ^ 2 := by
  classical
  have hp2 : 2 ≤ model.p := (Fact.out : model.p.Prime).two_le
  have he_q : model.e ≤ model.q := by
    rw [← V.hq]
    calc model.e ≤ 2 ^ model.e := (Nat.lt_two_pow_self (n := model.e)).le
      _ ≤ model.p ^ model.e := Nat.pow_le_pow_left hp2 model.e
  have hq_M : model.q ≤ model.M := by
    let _ : Fintype (GaloisField model.p model.e) := Fintype.ofFinite _
    have hcard := Nat.card_congr ι
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, card_PG_eq_qBinom,
      Fintype.card_eq_nat_card, GaloisField.card model.p model.e (by have := V.he; omega), V.hq, qBinom_one_eq_sum] at hcard
    rw [hcard]
    have h1 : 1 ∈ Finset.range (model.kd + 3) := Finset.mem_range.2 (by have := V.hd9; omega)
    simpa using Finset.single_le_sum (f := fun j => model.q ^ j) (fun _ _ => Nat.zero_le _) h1
  have h3M := V.h3M
  have he_n : model.e ≤ f.natDegree := by omega
  have hq_n : model.q ≤ f.natDegree := by omega
  -- Surject `Bool × Fin model.e × Fin model.q → (genGroup model.aGens) ⧸ (genGroup model.tGens).subgroupOf _`!
  let TA := (genGroup model.tGens).subgroupOf (genGroup model.aGens)
  letI : TA.Normal := ⟨fun t ht a => g3_T_normal_A V a.1 a.2 t.1 ht⟩
  let mkQ := QuotientGroup.mk' TA
  let γA : genGroup model.aGens := ⟨model.γPerm, V.hγ_mem⟩
  let fA : genGroup model.aGens := ⟨model.frobGen, V.hAp_le_A V.hfrob_mem⟩
  let dA : genGroup model.aGens := ⟨model.diagGen, V.hAp_le_A (V.hZ_le_Ap V.hdiag_mem)⟩
  let surjFn : Bool × Fin model.e × Fin model.q → (genGroup model.aGens) ⧸ TA := fun ⟨b, j, r⟩ =>
    mkQ ((if b then γA else 1) * fA ^ j.1 * dA ^ r.1)
  have hsurj : Function.Surjective surjFn := by
    intro qx
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective TA qx
    have hfact : ∃ (b : Bool) (j : ℕ) (z : Perm (Fin f.natDegree)),
        j < model.e ∧ z ∈ genGroup model.zGens ∧ a.1 = (if b then model.γPerm else 1) * model.frobGen ^ j * z := by
      rcases g3_mem_A_cases V a.2 with hAp | ⟨g, hg, hga⟩
      · obtain ⟨j, z, hj, hz, hfz⟩ := g3_Aplus_factor_frob_Z V hAp
        exact ⟨false, j, z, hj, hz, by simp [hfz]⟩
      · obtain ⟨j, z, hj, hz, hfz⟩ := g3_Aplus_factor_frob_Z V hg
        exact ⟨true, j, z, hj, hz, by simp [hga, hfz, mul_assoc]⟩
    obtain ⟨b, j, z, hj, hz, ha_eq⟩ := hfact
    obtain ⟨h, hhGL, hzP, hzQ⟩ := V.hZ_GL z hz
    obtain ⟨r0, t, ht, hrtP, hrtQ⟩ := g3_PGL_surj V h hhGL
    -- Reduce `r0` modulo `orderOf u < model.q`!
    obtain ⟨u, hu, -⟩ := V.hPrim
    have hord_lt : orderOf u < model.q := by
      let _ : Fintype (GaloisField model.p model.e) := Fintype.ofFinite _
      have hcardK : Fintype.card (GaloisField model.p model.e) = model.q := by
        rw [Fintype.card_eq_nat_card, GaloisField.card model.p model.e (by have := V.he; omega), V.hq]
      have hdvd : orderOf u ∣ Fintype.card (GaloisField model.p model.e)ˣ := orderOf_dvd_card
      have hpos : 0 < Fintype.card (GaloisField model.p model.e)ˣ := Fintype.card_pos
      have hle := Nat.le_of_dvd hpos hdvd
      rw [Fintype.card_units, hcardK] at hle
      have hq2 : 2 ≤ model.q := by have := Fintype.one_lt_card (α := GaloisField model.p model.e); omega
      omega
    -- Wait: `m.diagGen ^ (orderOf u) = 1`!
    let r : ℕ := r0 % orderOf u
    have hr_lt : r < model.q := lt_trans (Nat.mod_lt r0 (orderOf_pos u)) hord_lt
    have hdiag_ord : model.diagGen ^ orderOf u = 1 := by
      letI : NeZero (model.kd + 3) := ⟨by have := V.hd9; omega⟩
      let hD : GammaL (GaloisField model.p model.e) (Fin (model.kd + 3) → GaloisField model.p model.e) :=
        ⟨Geometry.dgPerm (Geometry.i0 model.kd) u, Geometry.dgPerm_mem_Gamma (Geometry.i0 model.kd) u⟩
      have hhD_pow : hD ^ orderOf u = 1 := by
        apply Subtype.ext; apply Equiv.ext; intro v; ext idx
        have hDapply : ∀ (w : Fin (model.kd + 3) → GaloisField model.p model.e),
            (Geometry.dgPerm (Geometry.i0 model.kd) u) w idx =
              if idx = Geometry.i0 model.kd then ((u : (GaloisField model.p model.e)ˣ) : GaloisField model.p model.e) * w idx
              else w idx := fun w => Geometry.dgLin_apply _ _ w idx
        have hstep : ∀ k : ℕ, ((Geometry.dgPerm (Geometry.i0 model.kd) u ^ k : Perm _) v) idx =
            if idx = Geometry.i0 model.kd then ((u ^ k : (GaloisField model.p model.e)ˣ) : GaloisField model.p model.e) * v idx else v idx := by
          intro k; induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ', Perm.mul_apply, hDapply, ih]
            by_cases hidx : idx = Geometry.i0 model.kd
            · simp [hidx, pow_succ', mul_assoc]
            · simp [hidx]
        have hpowD : ((hD ^ orderOf u : GammaL _ _) : Perm (Fin (model.kd + 3) → GaloisField model.p model.e)) =
            (Geometry.dgPerm (Geometry.i0 model.kd) u) ^ orderOf u := by rw [Subgroup.coe_pow]
        rw [hpowD, hstep, pow_orderOf_eq_one]; simp
      have hdpow : ∀ k : ℕ,
          (∀ P, permOnSubsetFamily model.B_all (model.diagGen ^ k) (inl2M model.M P) =
            inl2M model.M (ι.symm (projHom _ _ (hD ^ k) (ι P)))) ∧
          (∀ Q, permOnSubsetFamily model.B_all (model.diagGen ^ k) (inr2M model.M Q) =
            inr2M model.M (ιStar.symm (projHom _ _ (dualGammaL (hD ^ k)) (ιStar Q)))) := by
        intro k; induction k with
        | zero =>
          refine ⟨fun P => ?_, fun Q => ?_⟩
          · have h1 : permOnSubsetFamily model.B_all 1 = 1 := by
              ext idx; refine congrArg Fin.val (V.hA_sub.1 ?_)
              have := permOnSubsetFamily_apply V.hA_sub (genGroup model.aGens).one_mem idx
              exact this.symm.trans (by ext x; simp; exact Iff.rfl)
            simp [h1]
          · have h1 : permOnSubsetFamily model.B_all 1 = 1 := by
              ext idx; refine congrArg Fin.val (V.hA_sub.1 ?_)
              have := permOnSubsetFamily_apply V.hA_sub (genGroup model.aGens).one_mem idx
              exact this.symm.trans (by ext x; simp; exact Iff.rfl)
            have hd1 : dualGammaL (1 : GammaL (GaloisField model.p model.e) (Fin (model.kd + 3) → GaloisField model.p model.e)) = 1 := by
              apply Subtype.ext; apply Equiv.ext; intro v
              apply sub_eq_zero.1; apply (dotBilin_nondegenerate _ _).2; intro w
              rw [map_sub, sub_eq_zero]; simpa using dotBilin_dualGammaL (1 : GammaL _ _) w v
            simp [h1, hd1]
        | succ k ih =>
          have hdA' := V.hAp_le_A (V.hZ_le_Ap V.hdiag_mem)
          have hmul : permOnSubsetFamily model.B_all (model.diagGen ^ k * model.diagGen) =
              permOnSubsetFamily model.B_all (model.diagGen ^ k) * permOnSubsetFamily model.B_all model.diagGen := by
            ext idx; refine congrArg Fin.val (V.hA_sub.1 ?_)
            have h1 := permOnSubsetFamily_apply V.hA_sub ((genGroup model.aGens).mul_mem ((genGroup model.aGens).pow_mem hdA' k) hdA') idx
            have h2 := permOnSubsetFamily_apply V.hA_sub hdA' idx
            have h3 := permOnSubsetFamily_apply V.hA_sub ((genGroup model.aGens).pow_mem hdA' k) (permOnSubsetFamily model.B_all model.diagGen idx)
            have hc : (model.B_all idx).toFinset.map (model.diagGen ^ k * model.diagGen).toEmbedding =
                ((model.B_all idx).toFinset.map model.diagGen.toEmbedding).map (model.diagGen ^ k).toEmbedding := by rw [Finset.map_map]; rfl
            beta_reduce
            rw [← h1, hc, h2, h3]; rfl
          rw [pow_succ, hmul, pow_succ]
          refine ⟨fun P => by
            rw [Perm.mul_apply, (V.hdiag_act u hu).1, ih.1, map_mul, Perm.mul_apply, Equiv.apply_symm_apply], fun Q => by
            rw [Perm.mul_apply, (V.hdiag_act u hu).2, ih.2, dualGammaL_mul', map_mul, Perm.mul_apply, Equiv.apply_symm_apply]⟩
      refine V.hAct_inj _ ((genGroup model.aGens).pow_mem dA.2 _) 1 (genGroup model.aGens).one_mem ?_
      have h1 : permOnSubsetFamily model.B_all 1 = 1 := by
        ext idx; refine congrArg Fin.val (V.hA_sub.1 ?_)
        have := permOnSubsetFamily_apply V.hA_sub (genGroup model.aGens).one_mem idx; exact this.symm.trans (by ext x; simp; exact Iff.rfl)
      have hd1 : dualGammaL (1 : GammaL (GaloisField model.p model.e) (Fin (model.kd + 3) → GaloisField model.p model.e)) = 1 := by
        apply Subtype.ext; apply Equiv.ext; intro v
        apply sub_eq_zero.1; apply (dotBilin_nondegenerate _ _).2; intro w
        rw [map_sub, sub_eq_zero]; simpa using dotBilin_dualGammaL (1 : GammaL _ _) w v
      rw [h1]; ext idx; by_cases hlt : idx.1 < model.M
      · have he : idx = inl2M model.M ⟨idx.1, hlt⟩ := Fin.ext rfl
        rw [he, (hdpow _).1, hhD_pow, map_one]; simp
      · have he : idx = inr2M model.M ⟨idx.1 - model.M, by omega⟩ := Fin.ext (by dsimp [inr2M]; omega)
        rw [he, (hdpow _).2, hhD_pow, hd1, map_one]; simp
    have hdiag_mod : model.diagGen ^ r0 = model.diagGen ^ r := by
      have hdiv := (Nat.div_add_mod r0 (orderOf u)).symm
      conv_lhs => rw [hdiv, pow_add, pow_mul, hdiag_ord, one_pow, one_mul]
    have hz_eq : z = model.diagGen ^ r * t := by
      rw [← hdiag_mod]
      refine V.hAct_inj z (V.hAp_le_A (V.hZ_le_Ap hz)) _
        ((genGroup model.aGens).mul_mem ((genGroup model.aGens).pow_mem dA.2 r0)
          (V.hAp_le_A (V.hZ_le_Ap (V.hT_le_Z ht)))) (by
        ext idx; by_cases hlt : idx.1 < model.M
        · have he : idx = inl2M model.M ⟨idx.1, hlt⟩ := Fin.ext rfl; rw [he, hzP, hrtP]
        · have he : idx = inr2M model.M ⟨idx.1 - model.M, by omega⟩ := Fin.ext (by dsimp [inr2M]; omega); rw [he, hzQ, hrtQ])
    refine ⟨(b, ⟨j, hj⟩, ⟨r, hr_lt⟩), ?_⟩
    dsimp only [surjFn, mkQ]
    have hcoe : ∀ b' : Bool, (((if b' then γA else 1 : genGroup model.aGens)) : Perm (Fin f.natDegree)) =
        if b' then model.γPerm else 1 := by
      intro b'; cases b' <;> rfl
    have ha_sub : a = ((if b then γA else 1) * fA ^ j * dA ^ r) * ⟨t, V.hAp_le_A (V.hZ_le_Ap (V.hT_le_Z ht))⟩ := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, Subgroup.coe_pow, hcoe, Subgroup.coe_mk]
      change a.1 = ((if b then model.γPerm else 1) * model.frobGen ^ j * model.diagGen ^ r) * t
      rw [ha_eq, hz_eq]; simp only [mul_assoc]
    have ht1 : QuotientGroup.mk' TA ⟨t, V.hAp_le_A (V.hZ_le_Ap (V.hT_le_Z ht))⟩ = 1 :=
      (QuotientGroup.eq_one_iff _).2 ht
    conv_rhs => rw [ha_sub, map_mul, ht1, mul_one]
  have hrel : (genGroup model.tGens).relIndex (genGroup model.aGens) = Nat.card ((genGroup model.aGens) ⧸ TA) := by
    rw [Subgroup.relIndex, Subgroup.index_eq_card]
  rw [hrel, Nat.card_eq_fintype_card]
  have hle := Fintype.card_le_of_surjective surjFn hsurj
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hle
  calc Fintype.card ((genGroup model.aGens) ⧸ TA)
      ≤ 2 * (model.e * model.q) := hle
    _ ≤ 2 * (f.natDegree * f.natDegree) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul he_n hq_n)
    _ = 2 * f.natDegree ^ 2 := by rw [sq]

/-- Discriminant + parameter bound producing `ChebHitsAt` via `OuterShared.exists_chebCert_cutoff`
for ANY valid `G3Model` and ANY `2`-tuple resolvent `(c2, R2c)` from `findTuple2FactorsP`. -/
private theorem g3_log_discr_and_T_param {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {model : G3Model f.natDegree} (hV : G3Model.Valid ℓ model)
    {c2 : ℕ} {R2c : ℤ[X]}
    (hc2 : c2 ≤ 2 * (Fintype.card (Fin 2 ↪ Fin f.natDegree)) ^ 2 + 1)
    (hR2c : R2c = (symPolySLPP f a ((tupleList 2 f.natDegree).map (tupleSLP c2))).run O)
    (hRm : R2c.Monic) (hdiscr : R2c.discr ≠ 0) (hdeg : R2c.natDegree = Fintype.card (Fin 2 ↪ Fin f.natDegree))
    (hdeg_pos : 0 < R2c.natDegree) :
    let B := 2 * f.natDegree + polySize f + 37
    let T_param := 5 * B ^ 5
    let D := f.discr.natAbs * R2c.discr.natAbs
    D ≠ 0 ∧
    f.discr.natAbs ∣ D ∧
    (∀ p ∈ R2c.discr.natAbs.primeFactors, p.Prime → (p : ℤ) ∣ (D : ℤ)) ∧
    (genGroup model.tGens).relIndex (genGroup model.aGens) + f.natDegree + polySize f + 2 ≤ T_param ∧
    Real.log (D : ℝ) ≤ (T_param : ℝ) ^ 2 ∧
    T_param ≤ (5 * 22 ^ 5 + 5) * (inSize f a + 2) ^ (5 * 22 ^ 5 + 5) := by
  obtain ⟨_, _, _, _, V⟩ := hV
  set s := polySize f
  set B := 2 * f.natDegree + s + 37
  set T_param := 5 * B ^ 5
  set D := f.discr.natAbs * R2c.discr.natAbs
  have hB37 : 37 ≤ B := by omega
  have hB2 : 2 ≤ B := by omega
  have hnB : f.natDegree ≤ B := by omega
  have hsB : s + 1 ≤ B := by omega
  have hD_ne : D ≠ 0 := mul_ne_zero (Int.natAbs_ne_zero.2 (goodInput_discr_ne_zero hg)) (Int.natAbs_ne_zero.2 hdiscr)
  have hD_dvd : f.discr.natAbs ∣ D := dvd_mul_right _ _
  have hSD : ∀ p ∈ R2c.discr.natAbs.primeFactors, p.Prime → (p : ℤ) ∣ (D : ℤ) := fun p hp _ => by
    have h1 : p ∣ R2c.discr.natAbs := (Nat.mem_primeFactors.1 hp).2.1
    exact Int.natCast_dvd_natCast.2 (dvd_mul_of_dvd_right h1 _)
  -- Bound `R2c.discr.natAbs ≤ 2 ^ (15 * B ^ 10)` using `OuterSubs.discr_natAbs_le_two_pow`!
  have hM_le : R2c.natDegree ≤ B ^ 4 := by
    rw [hdeg]
    calc Fintype.card (Fin 2 ↪ Fin f.natDegree) ≤ f.natDegree ^ 2 := OuterSubs.card_embedding_le_pow 2 f.natDegree
      _ ≤ B ^ 2 := Nat.pow_le_pow_left hnB 2
      _ ≤ B ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hN_le : OuterSubs.tupleValBound 2 s c2 ≤ B ^ (5 * B) := by
    unfold OuterSubs.tupleValBound
    have hn_pos : 1 ≤ f.natDegree := goodInput_natDegree_pos' hg
    have hcard_le : Fintype.card (Fin 2 ↪ Fin f.natDegree) ≤ f.natDegree ^ 2 := OuterSubs.card_embedding_le_pow 2 f.natDegree
    have hc2_le : c2 + 1 ≤ B ^ 5 := by
      have h1 : c2 + 1 ≤ 2 * (f.natDegree ^ 2) ^ 2 + 2 := by
        have := Nat.pow_le_pow_left hcard_le 2; omega
      have h2 : (f.natDegree ^ 2) ^ 2 = f.natDegree ^ 4 := by ring
      have h3 : 1 ≤ f.natDegree ^ 4 := Nat.one_le_pow 4 f.natDegree hn_pos
      calc c2 + 1 ≤ 2 * f.natDegree ^ 4 + 2 := h2 ▸ h1
        _ ≤ 4 * f.natDegree ^ 4 := by omega
        _ ≤ B * B ^ 4 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hnB 4)
        _ = B ^ 5 := by ring
    have hc2_sq : (c2 + 1) ^ 2 ≤ B ^ 10 := by
      calc (c2 + 1) ^ 2 ≤ (B ^ 5) ^ 2 := Nat.pow_le_pow_left hc2_le 2
        _ = B ^ 10 := by ring
    have h2s : 2 ^ (2 * (s + 1)) ≤ B ^ (2 * B) :=
      (Nat.pow_le_pow_left hB2 _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    calc (2 + 1) * (c2 + 1) ^ 2 * 2 ^ (2 * (s + 1))
        ≤ B * B ^ 10 * B ^ (2 * B) := Nat.mul_le_mul (Nat.mul_le_mul (by omega) hc2_sq) h2s
      _ = B ^ (11 + 2 * B) := by rw [← pow_succ', ← Nat.pow_add]
      _ ≤ B ^ (5 * B) := Nat.pow_le_pow_right (by omega) (by omega)
  have hR2c_discr_le : R2c.discr.natAbs ≤ 2 ^ (15 * B ^ 10) := by
    have hraw := OuterSubs.resolvent_discr_natAbs_le hO hg (by omega : 1 ≤ 2) hR2c.symm
    rw [← hdeg] at hraw
    exact OuterSubs.discr_natAbs_le_two_pow hB2 hM_le hdeg_pos hN_le hraw
  -- Log bound `Real.log D ≤ (5 * B^5)^2`
  have hlogD : Real.log (D : ℝ) ≤ (T_param : ℝ) ^ 2 := by
    have hf_pos : (0 : ℝ) < (f.discr.natAbs : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2 (goodInput_discr_ne_zero hg))
    have hr_pos : (0 : ℝ) < (R2c.discr.natAbs : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2 hdiscr)
    have hlog_mul : Real.log (D : ℝ) = Real.log (f.discr.natAbs : ℝ) + Real.log (R2c.discr.natAbs : ℝ) := by
      change Real.log ((f.discr.natAbs * R2c.discr.natAbs : ℕ) : ℝ) = _
      rw [Nat.cast_mul, Real.log_mul hf_pos.ne' hr_pos.ne']
    have hB5_ge : 3 * (f.natDegree + s + 2) ≤ B ^ 5 := by
      have h1 : 3 ≤ B ^ 4 := (by norm_num : 3 ≤ 2 ^ 4).trans (Nat.pow_le_pow_left hB2 4)
      calc 3 * (f.natDegree + s + 2) ≤ 3 * B := Nat.mul_le_mul_left 3 (by omega)
        _ ≤ B ^ 4 * B := Nat.mul_le_mul_right B h1
        _ = B ^ 5 := by ring
    have hlog_f : Real.log (f.discr.natAbs : ℝ) ≤ ((B ^ 5 : ℕ) : ℝ) ^ 2 :=
      OuterShared.log_discr_le_sq_of_bound hg.1 hB5_ge
    have hlog_r : Real.log (R2c.discr.natAbs : ℝ) ≤ 15 * (B : ℝ) ^ 10 := by
      have hle : (R2c.discr.natAbs : ℝ) ≤ (2 : ℝ) ^ (15 * B ^ 10) := by exact_mod_cast hR2c_discr_le
      have h1 := Real.log_le_log hr_pos hle
      rw [Real.log_pow] at h1
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hnn : (0 : ℝ) ≤ ((15 * B ^ 10 : ℕ) : ℝ) := Nat.cast_nonneg _
      calc Real.log (R2c.discr.natAbs : ℝ) ≤ ((15 * B ^ 10 : ℕ) : ℝ) * Real.log 2 := h1
        _ ≤ ((15 * B ^ 10 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 hnn
        _ = 15 * (B : ℝ) ^ 10 := by push_cast; ring
    have hT_sq : ((T_param : ℕ) : ℝ) ^ 2 = 25 * (B : ℝ) ^ 10 := by dsimp [T_param]; push_cast; ring
    have hB_sq : ((B ^ 5 : ℕ) : ℝ) ^ 2 = (B : ℝ) ^ 10 := by push_cast; ring
    rw [hlog_mul, hT_sq]; rw [hB_sq] at hlog_f
    have hBnn : (0 : ℝ) ≤ (B : ℝ) ^ 10 := by positivity
    linarith
  -- Index + linear terms `≤ T_param`
  have hrel_le : (genGroup model.tGens).relIndex (genGroup model.aGens) + f.natDegree + s + 2 ≤ T_param := by
    have hr : (genGroup model.tGens).relIndex (genGroup model.aGens) ≤ 2 * f.natDegree ^ 2 := g3_relIndex_le V
    have h1 : f.natDegree ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hnB 2
    have h2 : B ^ 2 ≤ B ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : B ≤ B ^ 5 := le_trans (Nat.le_self_pow (by norm_num : (2:ℕ) ≠ 0) B) h2
    calc (genGroup model.tGens).relIndex (genGroup model.aGens) + f.natDegree + s + 2
        ≤ 2 * f.natDegree ^ 2 + B := by omega
      _ ≤ 2 * B ^ 5 + B ^ 5 := by omega
      _ ≤ 5 * B ^ 5 := by omega
  -- Polynomial bound `T_param ≤ C_poly * (inSize f a + 2) ^ C_poly`
  have hT_poly : T_param ≤ (5 * 22 ^ 5 + 5) * (inSize f a + 2) ^ (5 * 22 ^ 5 + 5) := by
    have hnX : f.natDegree ≤ inSize f a := (by have := inSize_ge f a; omega)
    have hsX : s ≤ inSize f a := Nat.le_add_right _ _
    have hBX : B ≤ 22 * (inSize f a + 2) := by omega
    calc T_param = 5 * B ^ 5 := rfl
      _ ≤ 5 * (22 * (inSize f a + 2)) ^ 5 := Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hBX 5)
      _ = (5 * 22 ^ 5) * (inSize f a + 2) ^ 5 := by rw [mul_pow]; ring
      _ ≤ (5 * 22 ^ 5 + 5) * (inSize f a + 2) ^ (5 * 22 ^ 5 + 5) :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  exact ⟨hD_ne, hD_dvd, hSD, hrel_le, hlogD, hT_poly⟩

/-! ## 3. Soundness, Completeness, Cost, and `IsASBranchAlg` -/

/-- Soundness of `g3OuterChebP c` when `c` is a QRH cutoff for `C_poly := 5 * 22^5 + 5`. -/
private theorem g3OuterChebP_sound {O : GOracle} (hO : Level0Spec O) (hLit : Literature)
    {c : ℕ}
    (hCut : ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f), f.Monic → f.discr ≠ 0 →
      ∀ (T_sub A : Subgroup (Perm (Fin f.natDegree))) (ι₀ : Perm (Fin f.natDegree)),
        T_sub ≤ conjSub ι₀ (GalLab f ℓ) → conjSub ι₀ (GalLab f ℓ) ≤ A →
        (∀ a' ∈ A, ∀ t ∈ T_sub, a' * t * a'⁻¹ ∈ T_sub) →
        ∀ (S : Finset ℕ) (D T_param : ℕ),
          D ≠ 0 → f.discr.natAbs ∣ D → (∀ p ∈ S, p.Prime → (p : ℤ) ∣ (D : ℤ)) →
          T_sub.relIndex A + f.natDegree + polySize f + 2 ≤ T_param →
          Real.log (D : ℝ) ≤ (T_param : ℝ) ^ 2 →
          T_param ≤ (5 * 22 ^ 5 + 5) * (inSize f a + 2) ^ (5 * 22 ^ 5 + 5) →
          OuterShared.ChebHitsAt f ℓ T_sub ι₀ S (OuterShared.chebCertBound c f a))
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {model : G3Model f.natDegree} (hV : G3Model.Valid ℓ model)
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (g3OuterChebP c f a model).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  obtain ⟨hp, σ, ι, ιStar, V⟩ := hV
  have hV' : G3Model.Valid ℓ model := ⟨hp, σ, ι, ιStar, V⟩
  have hn2 : 2 ≤ f.natDegree := by have := V.h3M; have := model.hM; omega
  obtain ⟨c2, R2c, edgeFs, hf2_run, _, hc2_le, _, hR2c_eq, hRm, hdiscr, hdeg_pos, hcard, hdvd, hedge⟩ :=
    findTuple2FactorsP_spec hO hg hn2 V.hΓ_N V.hΓ_inv
  obtain ⟨-, hRsplit⟩ := OuterSubs.resolvent_spec (t := 2) hO hg c2 hR2c_eq.symm
  have hdeg := OuterSubs.resolvent_natDegree c2 hRsplit
  unfold g3OuterChebP at hrun; dsimp only at hrun
  split_ifs at hrun with hguard
  · simp only [Prog.run_bind, hf2_run] at hrun
    have hTG : genGroup model.tGens ≤ conjSub (1 : Perm (Fin f.natDegree)) (GalLab f ℓ) :=
      fun x hx => mem_conjSub.2 (by simpa using V.hT_le_G hx)
    have hGA : conjSub (1 : Perm (Fin f.natDegree)) (GalLab f ℓ) ≤ genGroup model.aGens := fun x hx => by
      have := mem_conjSub.1 hx; simp at this; exact V.hG_le_A this
    have hTnorm := g3_T_normal_A V
    have hZnorm := g3_Z_normal_A V
    have hAb := g3_commutator_mem_Z V
    have hord := g3_orderOf_le V
    obtain ⟨hD_ne, hD_dvd, hSD, hrel_le, hlogD, hT_poly⟩ :=
      g3_log_discr_and_T_param hO hg hV' hc2_le hR2c_eq hRm hdiscr hdeg hdeg_pos
    have hHits := hCut f a ℓ hg.1 (goodInput_discr_ne_zero hg) (genGroup model.tGens) (genGroup model.aGens) 1
      hTG hGA hTnorm R2c.discr.natAbs.primeFactors _ _ hD_ne hD_dvd hSD hrel_le hlogD hT_poly
    exact OuterShared.cyclicNormalChebCertP_sound hO hg.1 (goodInput_natDegree_pos' hg)
      V.hT_le_Z (V.hZ_le_Ap.trans V.hAp_le_A) hTnorm hZnorm hAb hTG hGA hord
      (fun p _ hd mPoly R hR ιp hco φ ℓ' hcomp =>
        g3CoordP_sound hLit hV' hRm hdeg_pos hRsplit hcard hdvd hedge p hd mPoly R hR hco φ ℓ' hcomp)
      (fun p _ hpS hd mPoly R hR =>
        g3CoordP_good hLit hg.1 hV' hRm hdiscr hdeg_pos hRsplit hcard hdvd hedge p hpS hd mPoly R hR)
      hHits hrun
  · simp at hrun

/-- Completeness of `g3OuterChebP c` when `GalLab f ℓ ⊴ genGroup model.aGens`. -/
private theorem g3OuterChebP_complete {O : GOracle} (hO : Level0Spec O) (hLit : Literature)
    {c : ℕ}
    (hCut : ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f), f.Monic → f.discr ≠ 0 →
      ∀ (T_sub A : Subgroup (Perm (Fin f.natDegree))) (ι₀ : Perm (Fin f.natDegree)),
        T_sub ≤ conjSub ι₀ (GalLab f ℓ) → conjSub ι₀ (GalLab f ℓ) ≤ A →
        (∀ a' ∈ A, ∀ t ∈ T_sub, a' * t * a'⁻¹ ∈ T_sub) →
        ∀ (S : Finset ℕ) (D T_param : ℕ),
          D ≠ 0 → f.discr.natAbs ∣ D → (∀ p ∈ S, p.Prime → (p : ℤ) ∣ (D : ℤ)) →
          T_sub.relIndex A + f.natDegree + polySize f + 2 ≤ T_param →
          Real.log (D : ℝ) ≤ (T_param : ℝ) ^ 2 →
          T_param ≤ (5 * 22 ^ 5 + 5) * (inSize f a + 2) ^ (5 * 22 ^ 5 + 5) →
          OuterShared.ChebHitsAt f ℓ T_sub ι₀ S (OuterShared.chebCertBound c f a))
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {model : G3Model f.natDegree} (hV : G3Model.Valid ℓ model)
    (htLen : model.tGens.length ≤ f.natDegree ^ 3)
    (hzLen : model.zGens.length ≤ 2 * f.natDegree ^ 3)
    (haLen : model.aGens.length ≤ 2 * f.natDegree ^ 3 + 2)
    (hGnorm : ∀ a ∈ genGroup model.aGens, ∀ g ∈ GalLab f ℓ, a * g * a⁻¹ ∈ GalLab f ℓ) :
    ∃ gens, (g3OuterChebP c f a model).run O = some gens := by
  obtain ⟨hp, σ, ι, ιStar, V⟩ := hV
  have hV' : G3Model.Valid ℓ model := ⟨hp, σ, ι, ιStar, V⟩
  have hn2 : 2 ≤ f.natDegree := by have := V.h3M; have := model.hM; omega
  obtain ⟨c2, R2c, edgeFs, hf2_run, _, hc2_le, _, hR2c_eq, hRm, hdiscr, hdeg_pos, hcard, hdvd, hedge⟩ :=
    findTuple2FactorsP_spec hO hg hn2 V.hΓ_N V.hΓ_inv
  obtain ⟨-, hRsplit⟩ := OuterSubs.resolvent_spec (t := 2) hO hg c2 hR2c_eq.symm
  have hdeg := OuterSubs.resolvent_natDegree c2 hRsplit
  have hTG : genGroup model.tGens ≤ conjSub (1 : Perm (Fin f.natDegree)) (GalLab f ℓ) :=
    fun x hx => mem_conjSub.2 (by simpa using V.hT_le_G hx)
  have hGA : conjSub (1 : Perm (Fin f.natDegree)) (GalLab f ℓ) ≤ genGroup model.aGens := fun x hx => by
    have := mem_conjSub.1 hx; simp at this; exact V.hG_le_A this
  have hTnorm := g3_T_normal_A V
  have hZnorm := g3_Z_normal_A V
  have hAb := g3_commutator_mem_Z V
  have hord := g3_orderOf_le V
  letI : ((genGroup model.tGens).subgroupOf (genGroup model.aGens)).Normal :=
    ⟨fun t ht x => hTnorm x.1 x.2 t.1 ht⟩
  haveI : IsCyclic (((genGroup model.zGens).subgroupOf (genGroup model.aGens)).map
      (QuotientGroup.mk' ((genGroup model.tGens).subgroupOf (genGroup model.aGens)))) :=
    g3_Z_mod_T_cyclic V
  obtain ⟨hD_ne, hD_dvd, hSD, hrel_le, hlogD, hT_poly⟩ :=
    g3_log_discr_and_T_param hO hg hV' hc2_le hR2c_eq hRm hdiscr hdeg hdeg_pos
  have hHits := hCut f a ℓ hg.1 (goodInput_discr_ne_zero hg) (genGroup model.tGens) (genGroup model.aGens) 1
    hTG hGA hTnorm R2c.discr.natAbs.primeFactors _ _ hD_ne hD_dvd hSD hrel_le hlogD hT_poly
  have hGnorm' : ∀ a ∈ genGroup model.aGens, ∀ g ∈ conjSub (1 : Perm (Fin f.natDegree)) (GalLab f ℓ),
      a * g * a⁻¹ ∈ conjSub (1 : Perm (Fin f.natDegree)) (GalLab f ℓ) := by
    intro a' ha' g hg'
    have h1 := mem_conjSub.1 hg'
    simp at h1
    exact mem_conjSub.2 (by simpa using hGnorm a' ha' g h1)
  obtain ⟨gens, hgens, -⟩ := OuterShared.cyclicNormalChebCertP_complete hO hg.1 (goodInput_natDegree_pos' hg)
    V.hT_le_Z (V.hZ_le_Ap.trans V.hAp_le_A) hTnorm hZnorm hAb hTG hGA hGnorm' hord
    (fun p _ hd mPoly R hR ιp hco φ ℓ' hcomp =>
      g3CoordP_sound hLit hV' hRm hdeg_pos hRsplit hcard hdvd hedge p hd mPoly R hR hco φ ℓ' hcomp)
    (fun p _ hpS hd mPoly R hR =>
      g3CoordP_good hLit hg.1 hV' hRm hdiscr hdeg_pos hRsplit hcard hdvd hedge p hpS hd mPoly R hR)
    hHits
  refine ⟨gens, ?_⟩
  unfold g3OuterChebP; dsimp only
  rw [ite_eq_left (by simp [htLen, hzLen, haLen]), Prog.run_bind, hf2_run]; exact hgens

/-- Polynomial oracle cost bound for `g3OuterChebP c`. -/
theorem g3OuterChebP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) (c : ℕ) :
    ∃ K : ℕ, ∀ f a (model : G3Model f.natDegree),
      (g3OuterChebP c f a model).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kf2, hKf2⟩ := findTuple2FactorsP_cost hO hA
  let B_fn : ℕ → ℕ := fun X => c * (X + 2) ^ c
  let κ_fn : ℕ → ℕ := fun X => 2 * X ^ 2
  let L_fn : ℕ → ℕ := fun X => 2 * X ^ 3 + 2
  have hB_poly : PolyB B_fn := polyB_mul (polyB_const c) (polyB_pow (polyB_add polyB_id (polyB_const 2)) c)
  have hκ_poly : PolyB κ_fn := polyB_mul (polyB_const 2) (polyB_pow polyB_id 2)
  have hL_poly : PolyB L_fn := polyB_add (polyB_mul (polyB_const 2) (polyB_pow polyB_id 3)) (polyB_const 2)
  obtain ⟨Kch, hKch⟩ := OuterShared.cyclicNormalChebCertP_cost_polyB hO hA 1 hB_poly hκ_poly hL_poly
  let tot : ℕ → ℕ := fun X => Kf2 * (X + 2) ^ Kf2 + Kch * (X + 2) ^ Kch
  have htot : PolyB tot := polyB_add
    (polyB_mul (polyB_const Kf2) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Kf2))
    (polyB_mul (polyB_const Kch) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Kch))
  obtain ⟨K, hK⟩ := htot
  refine ⟨K, fun f a model => (?_ : (g3OuterChebP c f a model).cost O ≤ tot (inSize f a)).trans (hK (inSize f a))⟩
  have hdeg : f.natDegree ≤ inSize f a := by have := inSize_ge f a; omega
  unfold g3OuterChebP; dsimp only
  split_ifs with hguard
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    rw [Prog.cost_bind]
    have h1 := hKf2 f a model.e1Graph
    cases hf2 : (findTuple2FactorsP f a model.e1Graph).run O with
    | none => simp only [Prog.cost_pure', add_zero]; exact h1.trans (by dsimp only [tot]; omega)
    | some tup =>
      rcases tup with ⟨c2, R2c, edgeFs⟩
      have h2 := hKch f a (OuterShared.chebCertBound c f a) (2 * f.natDegree ^ 2) 1
        model.tGens model.zGens model.aGens (g3CoordP f model c2 R2c edgeFs)
        (le_rfl)
        (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hdeg 2))
        (by dsimp only [L_fn]; have := Nat.pow_le_pow_left hdeg 3; omega)
        (by dsimp only [L_fn]; have := Nat.pow_le_pow_left hdeg 3; omega)
        (by dsimp only [L_fn]; have := Nat.pow_le_pow_left hdeg 3; omega)
        (fun p mPoly R => by rw [g3CoordP_cost]; exact Nat.zero_le _)
      exact Nat.add_le_add h1 h2
  · simp only [Prog.cost_pure']; exact Nat.zero_le _

/-- Polynomial oracle cost bound for `g3BranchP c`. -/
theorem g3BranchP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) (c : ℕ) :
    ∃ K : ℕ, ∀ f a, (g3BranchP c f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kq, hKq⟩ := g3BranchQRHFreeP_cost hO hA
  obtain ⟨Korb, hKorb⟩ := symOrbitalGraphsP_cost hO hA
  obtain ⟨Ksz, hKsz⟩ := tupleOrbFastP_size hO hA 2
  obtain ⟨Ktry, hKtry⟩ := tryG3GraphP_cost hO hA
  obtain ⟨Kch, hKch⟩ := g3OuterChebP_cost hO hA c
  let B : ℕ → ℕ := fun X =>
    Kq * (X + 2) ^ Kq +
    Korb * (X ^ 2 + X + 2) ^ Korb +
    (Ksz * (X ^ 2 + X + 2) ^ Ksz) * (Ktry * (X + 2) ^ Ktry + Kch * (X + 2) ^ Kch)
  have hB : PolyB B :=
    polyB_add
      (polyB_add
        (polyB_mul (polyB_const Kq) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Kq))
        (polyB_mul (polyB_const Korb) (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 2) polyB_id) (polyB_const 2)) Korb)))
      (polyB_mul
        (polyB_mul (polyB_const Ksz) (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 2) polyB_id) (polyB_const 2)) Ksz))
        (polyB_add
          (polyB_mul (polyB_const Ktry) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Ktry))
          (polyB_mul (polyB_const Kch) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Kch))))
  obtain ⟨K, hK⟩ := hB
  refine ⟨K, fun f a => (?_ : (g3BranchP c f a).cost O ≤ B (inSize f a)).trans (hK (inSize f a))⟩
  set X := inSize f a
  have hdeg : f.natDegree ≤ X := (by have := inSize_ge f a; omega)
  unfold g3BranchP; rw [Prog.cost_bind]
  have hc_q : (g3BranchQRHFreeP f a).cost O ≤ Kq * (X + 2) ^ Kq := hKq f a
  cases hq : (g3BranchQRHFreeP f a).run O with
  | some gens => simp only [Prog.cost_pure', add_zero]; exact hc_q.trans (by dsimp only [B]; omega)
  | none =>
    rw [Prog.cost_bind]
    have hc_orb : (symOrbitalGraphsP f a).cost O ≤ Korb * (X ^ 2 + X + 2) ^ Korb :=
      (hKorb f a).trans (Nat.mul_le_mul_left Korb (Nat.pow_le_pow_left
        (by have := Nat.pow_le_pow_left hdeg 2; omega) Korb))
    set Cstep := Ktry * (X + 2) ^ Ktry + Kch * (X + 2) ^ Kch
    have hloop_cost : ∀ gs : List GraphData, (g3BranchChebLoopP c f a gs).cost O ≤ gs.length * Cstep := by
      intro gs; induction gs with
      | nil => simp [g3BranchChebLoopP]
      | cons Γ rest ih =>
        simp only [g3BranchChebLoopP, Prog.cost_bind, List.length_cons]
        have h1 : (tryG3GraphP f a Γ).cost O ≤ Ktry * (X + 2) ^ Ktry := hKtry f a Γ
        cases ht : (tryG3GraphP f a Γ).run O with
        | none =>
          calc (tryG3GraphP f a Γ).cost O + (g3BranchChebLoopP c f a rest).cost O
              ≤ Cstep + rest.length * Cstep := Nat.add_le_add (h1.trans (by dsimp only [Cstep]; omega)) ih
            _ = (rest.length + 1) * Cstep := by ring
        | some model =>
          dsimp only; rw [Prog.cost_bind]
          have h2 : (g3OuterChebP c f a model).cost O ≤ Kch * (X + 2) ^ Kch := hKch f a model
          cases ho : (g3OuterChebP c f a model).run O with
          | some gens =>
            simp only [Prog.cost_pure', add_zero]
            calc (tryG3GraphP f a Γ).cost O + (g3OuterChebP c f a model).cost O
                ≤ Cstep := Nat.add_le_add h1 h2
              _ ≤ (rest.length + 1) * Cstep := Nat.le_mul_of_pos_left _ (by omega)
          | none =>
            calc (tryG3GraphP f a Γ).cost O + ((g3OuterChebP c f a model).cost O + (g3BranchChebLoopP c f a rest).cost O)
                = ((tryG3GraphP f a Γ).cost O + (g3OuterChebP c f a model).cost O) + (g3BranchChebLoopP c f a rest).cost O := by omega
              _ ≤ Cstep + rest.length * Cstep := Nat.add_le_add (Nat.add_le_add h1 h2) ih
              _ = (rest.length + 1) * Cstep := by ring
    have hgs_len : ((symOrbitalGraphsP f a).run O).length ≤ Ksz * (X ^ 2 + X + 2) ^ Ksz := by
      simp only [symOrbitalGraphsP, Prog.run_bind, run_stepsLinP, Prog.run_pure', List.length_map]
      exact (length_filterMap_head_le_sum _).trans ((hKsz f a).trans (Nat.mul_le_mul_left Ksz
        (Nat.pow_le_pow_left (by have := Nat.pow_le_pow_left hdeg 2; omega) Ksz)))
    have hc_loop := (hloop_cost _).trans (Nat.mul_le_mul_right _ hgs_len)
    exact (Nat.add_le_add hc_q (Nat.add_le_add hc_orb hc_loop)).trans (by dsimp only [B, Cstep]; omega)

/-- **Top-level `Spec.lean` `IsASBranchAlg` contract for Family `G3`**:
combines the QRH-free Vandermonde solver `g3BranchQRHFreeP` with the certified normal-quotient
Chebotarev outer solver `g3OuterChebP` via `OuterShared.ChebCert`. -/
theorem g3BranchP_isASBranchAlg : IsASBranchAlg IsG3Flag g3BranchP := by
  intro _hSp _hAut hLit hPrimLit hAn δ hδ hδ2 hQRH
  obtain ⟨c, hCut⟩ := OuterShared.exists_chebCert_cutoff hδ hδ2 hQRH hAn (5 * 22 ^ 5 + 5)
  refine ⟨c, fun O hO => ⟨fun f a ℓ hg _hPrim => ⟨?_, ?_⟩, fun hA => g3BranchP_cost hO hA c⟩⟩
  · -- Soundness
    intro gens hrun
    simp only [g3BranchP, Prog.run_bind] at hrun
    rcases hq : (g3BranchQRHFreeP f a).run O with _ | gq
    · rw [hq] at hrun; dsimp only at hrun; rw [Prog.run_bind] at hrun
      -- Since `g3BranchQRHFreeP` returned `none`, `frontEndP` returned `none`, so `n^8 < |G|`!
      have hfe_none : (frontEndP f a).run O = none := by
        cases hfe : (frontEndP f a).run O with
        | none => rfl
        | some g => simp [g3BranchQRHFreeP, Prog.run_bind, hfe] at hq
      have hcard_gt : f.natDegree ^ 8 < Nat.card (GalLab f ℓ) := by
        by_contra hle; push Not at hle
        obtain ⟨g, hg'⟩ := frontEndP_complete_of_card_le hO hg hle
        rw [hfe_none] at hg'; cases hg'
      obtain ⟨hspec, -⟩ := symOrbitalGraphsP_spec hO hg
      have hloop_sound : ∀ gs : List GraphData, (∀ Γ ∈ gs, Γ ∈ (symOrbitalGraphsP f a).run O) →
          (g3BranchChebLoopP c f a gs).run O = some gens → genGroup gens = GalLab f ℓ := by
        intro gs; induction gs with
        | nil => intro _ h; simp [g3BranchChebLoopP] at h
        | cons Γ rest ih =>
          intro hmem h
          simp only [g3BranchChebLoopP, Prog.run_bind] at h
          rcases ht : (tryG3GraphP f a Γ).run O with _ | model
          · rw [ht] at h; exact ih (fun G hG => hmem G (List.mem_cons_of_mem _ hG)) h
          · rw [ht] at h; dsimp only at h; rw [Prog.run_bind] at h
            rcases ho : (g3OuterChebP c f a model).run O with _ | g'
            · rw [ho] at h; exact ih (fun G hG => hmem G (List.mem_cons_of_mem _ hG)) h
            · rw [ho] at h; simp only [Prog.run_pure', Option.some.injEq] at h; subst h
              obtain ⟨hN', hsym', hirr', hinv', -⟩ := hspec Γ (hmem Γ List.mem_cons_self)
              have hV : G3Model.Valid ℓ model := by
                refine tryG3GraphP_sound hO hLit hPrimLit hg hcard_gt hN'
                  (fun u v => hsym' _ _) (fun u => hirr' _) (fun g hgG u v => ?_) ht
                have hto := hinv' g hgG u v
                simp only [GraphData.toGraph, SimpleGraph.fromRel_adj, hsym', or_self, ne_eq,
                  finCongr_apply, Fin.cast_inj, Equiv.apply_eq_iff_eq] at hto
                by_cases huv : u = v
                · subst huv; simp [hirr']
                · rw [Bool.eq_iff_iff]; exact (and_congr_right_iff.1 hto) huv
              exact g3OuterChebP_sound hO hLit hCut hg hV ho
      exact hloop_sound _ (fun _ h => h) hrun
    · rw [hq] at hrun; simp only [Prog.run_pure', Option.some.injEq] at hrun; subst hrun
      exact g3BranchQRHFreeP_sound hO hLit hPrimLit hg hq
  · -- Completeness
    intro _hAS hG3
    simp only [g3BranchP, Prog.run_bind]
    rcases hq : (g3BranchQRHFreeP f a).run O with _ | gq
    · rw [Prog.run_bind]
      obtain ⟨p, e, d, k, hp, hd0, isAnti, eF, he, hd, hk, h2k, hS, hA, hN, hcase⟩ := hG3
      have hfe_none : (frontEndP f a).run O = none := by
        cases hfe : (frontEndP f a).run O with
        | none => rfl
        | some g => simp [g3BranchQRHFreeP, Prog.run_bind, hfe] at hq
      have hcard_gt : f.natDegree ^ 8 < Nat.card (GalLab f ℓ) := by
        by_contra hle; push Not at hle
        obtain ⟨g, hg'⟩ := frontEndP_complete_of_card_le hO hg hle
        rw [hfe_none] at hg'; cases hg'
      have hnorm : ∀ a' ∈ FlagPGammaLGamma (GaloisField p e) d k (by omega) isAnti,
          ∀ g ∈ tr eF (GalLab f ℓ), a' * g * a'⁻¹ ∈ tr eF (GalLab f ℓ) := by
        rcases hcase with hle | hgcd | hnrm
        · omega
        · exfalso
          have hqrh : IsG3FlagQRHFree f ℓ :=
            ⟨p, e, d, k, hp, hd0, isAnti, eF, he, hd, hk, h2k, hS, hA, hN, Or.inr hgcd⟩
          obtain ⟨g, hg'⟩ := g3BranchQRHFreeP_complete hO hLit hPrimLit hg hqrh
          rw [hq] at hg'; cases hg'
        · exact hnrm
      have hd9 : 9 ≤ d := by
        by_contra hd9'
        have hd8 : d ≤ 8 := by omega
        have hcard : Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 8 := by
          have h1 : Nat.card (GalLab f ℓ) = Nat.card (tr eF (GalLab f ℓ)) :=
            Nat.card_congr { toFun := fun g => ⟨eF.permCongr g.1, permCongr_mem_tr g.2⟩
                             invFun := fun g => ⟨eF.symm.permCongr g.1,
                                (mem_tr (ι := eF) (G := GalLab f ℓ)).1 g.2⟩
                             left_inv := fun g => Subtype.ext (by
                               change eF.symm.permCongr (eF.permCongr (g : Perm _)) = (g : Perm _)
                               rw [← Equiv.permCongr_symm]
                               exact Equiv.symm_apply_apply _ _)
                             right_inv := fun g => Subtype.ext (by
                               change eF.permCongr (eF.symm.permCongr (g : Perm _)) = (g : Perm _)
                               rw [← Equiv.permCongr_symm]
                               exact Equiv.apply_symm_apply _ _) }
          have h2 : Nat.card (tr eF (GalLab f ℓ)) ≤ Nat.card (FlagPGammaLGamma (GaloisField p e) d k (by omega) isAnti) :=
            Subgroup.card_le_of_le hA
          have h3 := card_flagPGammaLGamma_le_pow_eight_of_le_eight p he hd hd8 hk h2k isAnti
          have h4 : Nat.card (FlagGeom (GaloisField p e) d k isAnti) = f.natDegree := by
            have := Nat.card_congr eF; rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this; exact this.symm
          rw [h4] at h3; omega
        omega
      obtain ⟨hspec, -⟩ := symOrbitalGraphsP_spec hO hg
      obtain ⟨Γ, hΓ_mem, hGN, hΓ_iff⟩ := g3_exists_e1Graph hO hg hd9 hk h2k eF hS hA hN
      obtain ⟨m0, hm0, -, -, -, -, htLen, hzLen, haLen, hA_eq⟩ :=
        tryG3GraphP_complete hO hg he hd9 hk h2k eF hS hA hN Γ hGN hΓ_iff
      obtain ⟨hN', hsym', hirr', hinv', -⟩ := hspec Γ hΓ_mem
      have hV0 : G3Model.Valid ℓ m0 := by
        refine tryG3GraphP_sound hO hLit hPrimLit hg hcard_gt hN'
          (fun u v => hsym' _ _) (fun u => hirr' _) (fun g hgG u v => ?_) hm0
        have hto := hinv' g hgG u v
        simp only [GraphData.toGraph, SimpleGraph.fromRel_adj, hsym', or_self, ne_eq,
          finCongr_apply, Fin.cast_inj, Equiv.apply_eq_iff_eq] at hto
        by_cases huv : u = v
        · subst huv; simp [hirr']
        · rw [Bool.eq_iff_iff]; exact (and_congr_right_iff.1 hto) huv
      have hGnorm0 : ∀ a' ∈ genGroup m0.aGens, ∀ g ∈ GalLab f ℓ, a' * g * a'⁻¹ ∈ GalLab f ℓ := by
        intro a' ha' g hgG
        rw [hA_eq, mem_tr] at ha'
        have hg' : eF.permCongr g ∈ tr eF (GalLab f ℓ) := permCongr_mem_tr hgG
        have hres := hnorm (eF.permCongr a') (by simpa [Equiv.permCongr_symm] using ha') (eF.permCongr g) hg'
        have hinv' : (eF.permCongr a')⁻¹ = eF.permCongr a'⁻¹ := by
          have := permCongr_symm_inv eF.symm a'
          simpa using this
        have hres' : eF.permCongr (a' * g * a'⁻¹) ∈ tr eF (GalLab f ℓ) := by
          rw [Equiv.permCongr_mul, Equiv.permCongr_mul, ← hinv']; exact hres
        have h2 := (mem_tr (ι := eF) (G := GalLab f ℓ)).1 hres'
        have h3 : ∀ y, eF.symm.permCongr (eF.permCongr y) = y := fun y => by
          rw [← Equiv.permCongr_symm]; exact Equiv.symm_apply_apply _ _
        rwa [h3] at h2
      obtain ⟨gens0, hgens0⟩ := g3OuterChebP_complete hO hLit hCut hg hV0 htLen hzLen haLen hGnorm0
      have hloop : ∀ gs : List GraphData, Γ ∈ gs →
          ∃ gens, (g3BranchChebLoopP c f a gs).run O = some gens := by
        intro gs; induction gs with
        | nil => intro h; cases h
        | cons G rest ih =>
          intro hmem; simp only [g3BranchChebLoopP, Prog.run_bind]
          rcases ht : (tryG3GraphP f a G).run O with _ | m'
          · rcases List.mem_cons.1 hmem with rfl | hrest
            · rw [hm0] at ht; cases ht
            · exact ih hrest
          · dsimp only; simp only [Prog.run_bind]
            rcases ho : (g3OuterChebP c f a m').run O with _ | gens'
            · rcases List.mem_cons.1 hmem with rfl | hrest
              · rw [hm0] at ht; obtain ⟨rfl⟩ := Option.some.inj ht; rw [hgens0] at ho; cases ho
              · exact ih hrest
            · exact ⟨gens', by simp [Prog.run_pure']⟩
      exact hloop _ hΓ_mem
    · exact ⟨gq, by simp [Prog.run_pure']⟩

end G3ChebProofs

end GaloisGroups.E2E.Primitive
