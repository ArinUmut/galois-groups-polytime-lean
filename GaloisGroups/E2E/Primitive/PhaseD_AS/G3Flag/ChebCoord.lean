import Mathlib
import GaloisGroups.E2E.OuterSubs.CoordClause
import GaloisGroups.E2E.OuterSubs.SpecGood
import GaloisGroups.E2E.OuterSubs.ResidueOrbit
import GaloisGroups.E2E.OuterSubs.ResidueEval
import GaloisGroups.E2E.OuterSubs.ResidueTransport
import GaloisGroups.E2E.OuterSubs.CoordComp
import GaloisGroups.E2E.OuterSubs.CoordGoodP2
import GaloisGroups.E2E.OuterSubs.LineIsoA
import GaloisGroups.E2E.NumberTheoryProg.P12Search
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogDefs
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogSound
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogSoundLift
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.ChebIsoMain
import GaloisGroups.E2E.NumberTheoryProg.P49Res2
import GaloisGroups.E2E.NumberTheoryProg.P49Correct
import GaloisGroups.E2E.NumberTheoryProg.P49Prog
import GaloisGroups.E2E.NumberTheory.FrobLab
import GaloisGroups.E2E.Geometry.RecognitionCorrect

/-!
# Family `G3` Mod-`p` Residue Coordinatizer (`PhaseD_AS.G3Flag.ChebCoord`)

Computable mod-`p` coordinatization pipeline for `OuterShared.cyclicNormalChebCertP` on Family `G3`:
1. `findTuple2FactorsP`: builds the separating `2`-tuple resolvent `(c, R2c)` and extracts the
   exact irreducible factors `edgeFs ⊆ factorQP R2c` cutting out the `E₁` orbital graph `Γ`
   (identical oracle queries to `Core.tupleOrbP f a 2`, hence polynomial cost).
2. `g3ResGraph` & `g3CoordP`: `0`-oracle-query residue graph reconstruction at prime `p`,
   running `flagKExtractPure`, `OuterSubs.findTableIso` + `OuterSubs.coordComp`, `liftPG2MBetween?`,
   and `liftPermBetweenInc?` (trying both unswapped and `dualSwap2M`-swapped orientations).
3. Unconditional soundness `g3CoordP_sound` (for EVERY prime `p ∤ f.discr`, NO `p ∉ S` hypothesis,
   NO `IsG3Flag` hypothesis), good-prime existence `g3CoordP_good` (for `p ∉ R2c.discr.natAbs.primeFactors`),
   and `g3CoordP_cost = 0`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Core
open GaloisGroups.E2E.NumberTheoryProg (ResRootsOK mP coeffs sepModB sepModB_iff modBE eqMod relab)
open GaloisGroups.E2E.Geometry (tr mem_tr LR IsLineIso FrameC gFrame baseList addP mulP
  zeroP oneP cvec PData permOfFun permOfFun_apply)
open scoped LinearAlgebra.Projectivization

/-! ## 1. Computable 2-Tuple Factor Extractor and Mod-`p` Coordinatizer -/

/-- Build an injective `2`-tuple embedding `Fin 2 ↪ Fin n` from distinct `u ≠ v`. -/
def resPairEmb {n : ℕ} (u v : Fin n) (h : u ≠ v) : Fin 2 ↪ Fin n :=
  ⟨fun i => if i.1 = 0 then u else v, fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Computable `2`-tuple resolvent & `E₁`-factor extractor.
Executes the exact same oracle queries as `Core.tupleOrbP f a 2` (without the extra `stepsP`). -/
def findTuple2FactorsP (f : ℤ[X]) (a : List (ℚ × ℚ)) (Γ : GraphData) :
    GProg (Option (ℕ × ℤ[X] × List ℤ[X])) := do
  let cs ← Core.candsP f a 2
  match cs.find? (fun q : ℕ × Bool => q.2) with
  | none => pure none
  | some p =>
    let c := p.1
    let N := (Core.tupleList 2 f.natDegree).length
    let θ ← Core.powQP (1 / 4) (Core.tK f 2 N c)
    let vals ← Core.valsS f a (Core.tP f 2 N c) ((Core.tupleList 2 f.natDegree).map (Core.tupleSLP c))
    let R ← Core.symPolySLPP f a ((Core.tupleList 2 f.natDegree).map (Core.tupleSLP c))
    let F ← Core.factorQP R
    let blks ← F.mapM (Core.blockP θ (Core.tK f 2 N c + 2) (Core.tupleList 2 f.natDegree) vals)
    let edgeFs := (F.zip blks).filterMap fun hb =>
      if hb.2.any fun x =>
          if hN : Γ.N = f.natDegree then
            Γ.adj (Fin.cast hN.symm (x ⟨0, by omega⟩)) (Fin.cast hN.symm (x ⟨1, by omega⟩))
          else false
      then some hb.1 else none
    pure (some (c, R, edgeFs))

/-- Reconstruct the residue `E₁` graph on `Fin n` modulo `(p, mPoly)` from `edgeFs`. -/
def g3ResGraph (n p c : ℕ) (mPoly : ℤ[X]) (R edgeFs : List ℤ[X]) : GraphData :=
  let mB := modBE p mPoly
  ⟨n, fun u v =>
    if h : u = v then false
    else
      let θ := OuterSubs.tupleValModT 2 n p mB c R (resPairEmb u v h)
      edgeFs.any fun hF =>
        eqMod p mB (OuterSubs.evalModC p mB θ (coeffs hF)) []⟩

/-- Lift a point bijection `πPG : Perm (Fin M)` between residue incidence `incPGR` and complex
incidence `incPGC` to a permutation on `Fin (2 * M) = PG ⊔ PG^*`. -/
def liftPG2MBetween? {M : ℕ} (incPGR incPGC : Fin M → Fin M → Bool) (πPG : Perm (Fin M)) :
    Option (Perm (Fin (2 * M))) :=
  let pushQ (Q : Fin M) : Option (Fin M) :=
    (List.finRange M).find? fun Q' => (List.finRange M).all fun P => incPGC (πPG P) Q' == incPGR P Q
  if ((List.finRange M).map pushQ).any Option.isNone then none
  else
    let qFn (Q : Fin M) : Fin M := (pushQ Q).getD Q
    if ((List.finRange M).map qFn).Nodup then
      some (permOfFun fun j : Fin (2 * M) =>
        if h : j.1 < M then inl2M M (πPG ⟨j.1, h⟩)
        else inr2M M (qFn ⟨j.1 - M, by omega⟩))
    else none

/-- Lift a permutation `σ : Perm (Fin M)` from residue root incidences `incR` to complex root
incidences `incC` on `Fin n`. -/
def liftPermBetweenInc? {n M : ℕ} (incR incC : Fin n → List (Fin M)) (σ : Perm (Fin M)) :
    Option (Perm (Fin n)) :=
  let push (r : Fin n) : Option (Fin n) :=
    (List.finRange n).find? fun r' => canonFinList (incC r') == canonFinList ((incR r).map σ)
  if ((List.finRange n).map push).any Option.isNone then none
  else
    let fFun (r : Fin n) : Fin n := (push r).getD r
    if ((List.finRange n).map fFun).Nodup then some (permOfFun fFun) else none

/-- Zero-oracle-query mod-`p` coordinatizer for `OuterShared.cyclicNormalChebCertP` on Family `G3`.
Checks mod-`p` separability of `R2c` via `sepModB`, runs `flagKExtractPure` on `g3ResGraph`,
matches the projective line structure via `OuterSubs.findTableIso` + `OuterSubs.coordComp`,
lifts to `PG ⊔ PG^*` via `liftPG2MBetween?`, and lifts to `Fin n` via `liftPermBetweenInc?`
(trying both unswapped and `dualSwap2M`-swapped sides). -/
def g3CoordP (f : ℤ[X]) (model : G3Model f.natDegree) (c : ℕ) (R2c : ℤ[X]) (edgeFs : List ℤ[X])
    (p : ℕ) (mPoly : ℤ[X]) (R : List ℤ[X]) : GProg (Option (Perm (Fin f.natDegree))) :=
  let n := f.natDegree
  if !(sepModB (coeffs R2c) p && (R.length == n)) then pure none
  else
    let Γp := g3ResGraph n p c mPoly R edgeFs
    match flagKExtractPure n Γp with
    | none => pure none
    | some Dp =>
      if hM : Dp.M = model.M then
        letI : NeZero model.M := ⟨Nat.ne_of_gt model.hM⟩
        let eM : Fin model.M ≃ Fin Dp.M := finCongr hM.symm
        let incPGR : Fin model.M → Fin model.M → Bool := fun P Q => Dp.incPG (eM P) (eM Q)
        let linePGR : Fin model.M → Fin model.M → Fin model.M → Bool :=
          fun x y z => Dp.linePG (eM x) (eM y) (eM z)
        let incR : Fin n → List (Fin (2 * model.M)) := fun r =>
          (Dp.inc r).map (finCongr (by omega : 2 * Dp.M = 2 * model.M))
        let Fc := gFrame model.linePG model.kd
        let Fr := gFrame linePGR model.kd
        match OuterSubs.findTableIso
            (baseList linePGR Fr) (baseList model.linePG Fc)
            (addP linePGR Fr) (mulP linePGR Fr) (zeroP Fr) (oneP Fr)
            (addP model.linePG Fc) (mulP model.linePG Fc) (zeroP Fc) (oneP Fc) with
        | none => pure none
        | some φ =>
          let πPG := OuterSubs.coordComp model.linePG linePGR Fc Fr φ
          match liftPG2MBetween? incPGR model.incPG πPG with
          | none => pure none
          | some π2M =>
            match liftPermBetweenInc? incR model.inc π2M with
            | some ιp => pure (some ιp)
            | none => pure (liftPermBetweenInc? incR model.inc (dualSwap2M model.dualBij * π2M))
      else pure none

/-! ## 2. Specification & Cost of `findTuple2FactorsP` -/

noncomputable section Specs

theorem findTuple2FactorsP_spec {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hn2 : 2 ≤ f.natDegree) {Γ : GraphData} (hN : Γ.N = f.natDegree)
    (hΓ_inv : ∀ g ∈ GalLab f ℓ, ∀ u v : Fin f.natDegree,
      Γ.adj (Fin.cast hN.symm (g u)) (Fin.cast hN.symm (g v)) =
      Γ.adj (Fin.cast hN.symm u) (Fin.cast hN.symm v)) :
    ∃ c R2c edgeFs,
      (findTuple2FactorsP f a Γ).run O = some (c, R2c, edgeFs) ∧
      1 ≤ c ∧ c ≤ 2 * (Fintype.card (Fin 2 ↪ Fin f.natDegree)) ^ 2 + 1 ∧
      Function.Injective (fun x : Fin 2 ↪ Fin f.natDegree => exprVal ℓ (tupleExpr c x)) ∧
      R2c = (symPolySLPP f a ((tupleList 2 f.natDegree).map (tupleSLP c))).run O ∧
      R2c.Monic ∧ R2c.discr ≠ 0 ∧ 0 < R2c.natDegree ∧
      (R2c.aroots (rootRing f)).card = R2c.natDegree ∧
      (∀ h ∈ edgeFs, h ∣ R2c) ∧
      (∀ (x : Fin 2 ↪ Fin f.natDegree),
        (∃ h ∈ edgeFs, aeval (exprVal ℓ (tupleExpr c x)) h = 0) ↔
          Γ.adj (Fin.cast hN.symm (x ⟨0, by omega⟩)) (Fin.cast hN.symm (x ⟨1, by omega⟩)) = true) := by
  classical
  obtain ⟨c, hc⟩ := OuterSubs.exists_cands_some hO hg 2
  have hinj : Function.Injective (fun x : Fin 2 ↪ Fin f.natDegree => exprVal ℓ (tupleExpr c x)) :=
    OuterSubs.cands_injective hO hg hc
  have hcle : c ≤ 2 * (Fintype.card (Fin 2 ↪ Fin f.natDegree)) ^ 2 + 1 := by
    have h := OuterSubs.cands_le_range hc; rwa [length_tupleList] at h
  have hc1 : 1 ≤ c := by
    have hmem := List.mem_of_find?_eq_some hc
    rw [OuterSubs.candsP_run, List.mem_map] at hmem
    obtain ⟨k, -, hk⟩ := hmem; have := congrArg Prod.fst hk; dsimp at this; omega
  set R2c := (symPolySLPP f a ((tupleList 2 f.natDegree).map (tupleSLP c))).run O
  obtain ⟨hRm, hRsplit⟩ := OuterSubs.resolvent_spec (t := 2) hO hg c rfl
  have hdiscr : R2c.discr ≠ 0 := OuterSubs.resolvent_discr_ne_zero hO hg hn2 rfl hinj
  have hdeg_pos : 0 < R2c.natDegree := by
    rw [OuterSubs.resolvent_natDegree c hRsplit]
    exact Fintype.card_pos_iff.2 ⟨⟨Fin.castLE hn2, fun _ _ h => Fin.castLE_injective hn2 h⟩⟩
  have hcard : (R2c.aroots (rootRing f)).card = R2c.natDegree :=
    OuterSubs.card_aroots_of_factors (ι := Fin 2 ↪ Fin f.natDegree) hRm hRsplit
      (fun x => OuterSubs.coe_tupleRoot ℓ c x) hinj
  obtain ⟨hF1, hF2⟩ := hO.lll R2c hRm
  set F := (factorQP R2c).run O
  have hFq : ansFactorQ O R2c = F := rfl
  rw [hFq] at hF1 hF2
  set N := Fintype.card (Fin 2 ↪ Fin f.natDegree)
  set K := tK f 2 N c
  set Ωl := tupleList 2 f.natDegree
  set blk : ℤ[X] → List (Fin 2 ↪ Fin f.natDegree) := fun h =>
    (blockP ((1 / 4) ^ K) (K + 2) Ωl (Ωl.map (tupVal O f a 2 c)) h).run O
  have hblks_run : (F.mapM (blockP ((1 / 4) ^ K) (K + 2) Ωl (Ωl.map (tupVal O f a 2 c)))).run O = F.map blk := by
    rw [Prog.run_mapM]
  have hzip_mem : ∀ h blk0, (h, blk0) ∈ F.zip (F.map blk) ↔ h ∈ F ∧ blk0 = blk h := by
    intro h blk0; rw [List.mem_iff_getElem]
    simp only [List.length_zip, List.length_map, min_self, List.getElem_zip, List.getElem_map]
    constructor
    · rintro ⟨i, hi, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨List.getElem_mem hi, rfl⟩
    · rintro ⟨hh, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hh
      exact ⟨i, hi, rfl⟩
  have haevalR : ∀ z : ℂ, aeval z R2c = ∏ x, (z - exprVal ℓ (tupleExpr c x)) := fun z => by
    rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq, hRsplit, eval_prod]
    simp [OuterSubs.tupleValC]
    rfl
  have hroots : ∀ h ∈ F, ∀ z : ℂ, aeval z h = 0 → ∃ x : Fin 2 ↪ Fin f.natDegree, z = exprVal ℓ (tupleExpr c x) := by
    intro h hh z hz
    obtain ⟨q, hq⟩ : h ∣ R2c := hF2 ▸ List.dvd_prod hh
    have h0 : aeval z R2c = 0 := by rw [hq, map_mul, hz, zero_mul]
    rw [haevalR] at h0; obtain ⟨x, -, hx⟩ := Finset.prod_eq_zero_iff.1 h0
    exact ⟨x, sub_eq_zero.1 hx⟩
  have hmemB : ∀ h ∈ F, ∀ x : Fin 2 ↪ Fin f.natDegree, x ∈ blk h ↔ aeval (exprVal ℓ (tupleExpr c x)) h = 0 := by
    intro h hh x
    simp only [blk]
    rw [mem_run_blockP hO, mem_block_iff hO hg hc1 hinj (hF1 h hh).1 (hF1 h hh).2 (hroots h hh) x]
    simp only [Ωl, mem_tupleList, true_and]
  have horb_run : (orbitsWithP f a 2 c).run O = F.map blk := by
    simp only [orbitsWithP, Prog.run_bind, run_powQP hO, run_valsS, List.map_map, Prog.run_mapM,
      run_factorQP, length_tupleList]; rfl
  have horb := orbitsWith_spec hO hg hc1 hinj
  set edgeFs := (F.zip (F.map blk)).filterMap fun hb =>
    if hb.2.any fun x =>
        if hN' : Γ.N = f.natDegree then
          Γ.adj (Fin.cast hN'.symm (x ⟨0, by omega⟩)) (Fin.cast hN'.symm (x ⟨1, by omega⟩))
        else false
    then some hb.1 else none
  have hrun : (findTuple2FactorsP f a Γ).run O = some (c, R2c, edgeFs) := by
    simp only [findTuple2FactorsP, Prog.run_bind]
    change ((match ((candsP f a 2).run O).find? (fun q : ℕ × Bool => q.2) with
      | none => pure none
      | some p => _) : GProg (Option (ℕ × ℤ[X] × List ℤ[X]))).run O = _
    rw [hc]; simp only [Prog.run_bind, run_powQP hO, run_valsS, List.map_map, Prog.run_mapM,
      run_factorQP, Prog.run_pure', length_tupleList]; rfl
  refine ⟨c, R2c, edgeFs, hrun, hc1, hcle, hinj, rfl, hRm, hdiscr, hdeg_pos, hcard, ?_, ?_⟩
  · intro h hh
    obtain ⟨⟨h', b⟩, hmem, hsome⟩ := List.mem_filterMap.1 hh
    split_ifs at hsome with hcond
    · obtain ⟨rfl⟩ := Option.some.inj hsome
      have hhF := ((hzip_mem h' b).1 hmem).1
      exact hF2 ▸ List.dvd_prod hhF
  · intro x; constructor
    · rintro ⟨h, hh, hx0⟩
      obtain ⟨⟨h', b⟩, hmem, hsome⟩ := List.mem_filterMap.1 hh
      split_ifs at hsome with hcond
      · obtain ⟨rfl⟩ := Option.some.inj hsome
        obtain ⟨hhF, rfl⟩ := (hzip_mem h' b).1 hmem
        have hxB : x ∈ blk h' := (hmemB h' hhF x).2 hx0
        obtain ⟨y, hyB, hyadj⟩ := List.any_eq_true.1 hcond

        have hsame : ∃ B ∈ (orbitsWithP f a 2 c).run O, x ∈ B ∧ y ∈ B :=
          ⟨blk h', horb_run ▸ List.mem_map_of_mem hhF, hxB, hyB⟩
        obtain ⟨π, hπ, hxy⟩ := (horb.2 x y).1 hsame
        have h0 : π (x ⟨0, by omega⟩) = y ⟨0, by omega⟩ := congrFun (congrArg DFunLike.coe hxy) ⟨0, by omega⟩
        have h1 : π (x ⟨1, by omega⟩) = y ⟨1, by omega⟩ := congrFun (congrArg DFunLike.coe hxy) ⟨1, by omega⟩
        rw [← hΓ_inv π hπ, h0, h1]; exact hyadj
    · intro hxadj
      have h0 : aeval (exprVal ℓ (tupleExpr c x)) R2c = 0 := by
        rw [haevalR]; exact Finset.prod_eq_zero (Finset.mem_univ x) (sub_self _)
      rw [← hF2, map_list_prod, List.prod_eq_zero_iff, List.mem_map] at h0
      obtain ⟨h, hhF, hx0⟩ := h0
      refine ⟨h, List.mem_filterMap.2 ⟨(h, blk h), (hzip_mem h (blk h)).2 ⟨hhF, rfl⟩, ?_⟩, hx0⟩
      have hcond : (blk h).any (fun y => if hN' : Γ.N = f.natDegree then
          Γ.adj (Fin.cast hN'.symm (y ⟨0, by omega⟩)) (Fin.cast hN'.symm (y ⟨1, by omega⟩)) else false) = true :=
        List.any_eq_true.2 ⟨x, (hmemB h hhF x).2 hx0, by rw [dite_eq_left hN]; exact hxadj⟩
      rw [ite_eq_left hcond]

/-- Polynomial oracle cost of `findTuple2FactorsP` (bounded directly by `Core.tupleOrbP f a 2`). -/
theorem findTuple2FactorsP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a Γ, (findTuple2FactorsP f a Γ).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K, hK⟩ := Core.tupleOrb_cost hO hA 2
  refine ⟨2 * K + 2, fun f a Γ => ?_⟩
  have h1 : (findTuple2FactorsP f a Γ).cost O ≤ (Core.tupleOrbP f a 2).cost O := by
    unfold findTuple2FactorsP Core.tupleOrbP
    simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
    cases hfind : ((Core.candsP f a 2).run O).find? (fun q : ℕ × Bool => q.2) with
    | none => dsimp only; simp only [Prog.cost_pure']; omega
    | some p =>
      dsimp only [Core.orbitsWithP]
      simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
      omega
  have h2 := hK f a
  have hdeg : f.natDegree ≤ inSize f a := GaloisGroups.E2E.Geometry.natDegree_le_inSize f a
  have hbase : f.natDegree ^ 2 + inSize f a + 2 ≤ (inSize f a + 2) ^ 2 := by
    nlinarith [hdeg, Nat.zero_le (inSize f a)]
  have hp : (f.natDegree ^ 2 + inSize f a + 2) ^ K ≤ (inSize f a + 2) ^ (2 * K) := by
    calc (f.natDegree ^ 2 + inSize f a + 2) ^ K
        ≤ ((inSize f a + 2) ^ 2) ^ K := Nat.pow_le_pow_left hbase K
      _ = (inSize f a + 2) ^ (2 * K) := by rw [pow_mul]
  have hfin : K * (inSize f a + 2) ^ (2 * K)
      ≤ (2 * K + 2) * (inSize f a + 2) ^ (2 * K + 2) := by
    have hX : 0 < (inSize f a + 2) ^ (2 * K) := Nat.pow_pos (by omega)
    have hle : (inSize f a + 2) ^ (2 * K) ≤ (inSize f a + 2) ^ (2 * K) * (inSize f a + 2) ^ 2 :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    calc K * (inSize f a + 2) ^ (2 * K)
        ≤ (2 * K + 2) * (inSize f a + 2) ^ (2 * K) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (2 * K + 2) * ((inSize f a + 2) ^ (2 * K) * (inSize f a + 2) ^ 2) :=
          Nat.mul_le_mul_left _ hle
      _ = (2 * K + 2) * (inSize f a + 2) ^ (2 * K + 2) := by rw [← pow_add]
  exact (h1.trans h2).trans (by
    calc K * (f.natDegree ^ 2 + inSize f a + 2) ^ K
        ≤ K * (inSize f a + 2) ^ (2 * K) := Nat.mul_le_mul_left _ hp
      _ ≤ (2 * K + 2) * (inSize f a + 2) ^ (2 * K + 2) := hfin)
/-! ## 3. Helpers for `liftPG2MBetween?`, `liftPermBetweenInc?`, and `g3ResGraph` -/

private theorem dotInc_symm_local {K : Type*} [Field K] {d : ℕ} (P Q : ℙ K (Fin d → K)) :
    dotInc P Q ↔ dotInc Q P := by
  simp only [dotInc, dotBilin_symm]

private theorem dotInc_dualGammaL_local {K : Type*} [Field K] {d : ℕ} [NeZero d]
    (h : GammaL K (Fin d → K)) (P Q : ℙ K (Fin d → K)) :
    dotInc (projHom K (Fin d → K) h P) (projHom K (Fin d → K) (dualGammaL h) Q) ↔ dotInc P Q := by
  refine Projectivization.ind (fun u hu => Projectivization.ind (fun v hv => ?_) Q) P
  change dotInc (Projectivization.mk K ((h : Perm _) u) (GammaL_apply_ne_zero h hu))
    (Projectivization.mk K ((dualGammaL h : Perm _) v) (GammaL_apply_ne_zero (dualGammaL h) hv)) ↔
    dotInc (Projectivization.mk K u hu) (Projectivization.mk K v hv)
  rw [dotInc_mk_iff, dotInc_mk_iff, dotBilin_dualGammaL]
  exact map_eq_zero_iff (gammaSigma K (Fin d → K) h) (RingEquiv.injective _)

private theorem g3ResGraph_iso {f : ℤ[X]} {ℓ ℓ' : Labelling f}
    {p c : ℕ} [hp : Fact p.Prime] {mPoly : ℤ[X]} {R : List ℤ[X]}
    (hR : ResRootsOK f p mPoly R)
    {φ : rootRing f →+* AdjoinRoot (mP p mPoly)}
    (hcomp : ResidueCompatible ℓ' φ (OuterSubs.resRho p mPoly R))
    {R2c : ℤ[X]} {edgeFs : List ℤ[X]} {Γ : GraphData} (hN : Γ.N = f.natDegree)
    (hΓ_irr : ∀ u : Fin f.natDegree, Γ.adj (Fin.cast hN.symm u) (Fin.cast hN.symm u) = false)
    (hRm : R2c.Monic) (hRsplit : R2c.map (Int.castRingHom ℂ) = ∏ x : Fin 2 ↪ Fin f.natDegree, (X - C (OuterSubs.tupleValC 2 ℓ c x)))
    (hcard : (R2c.aroots (rootRing f)).card = R2c.natDegree)
    (hdisc : ¬ (p : ℤ) ∣ R2c.discr)
    (hdvd : ∀ h ∈ edgeFs, h ∣ R2c)
    (hedge : ∀ x : Fin 2 ↪ Fin f.natDegree,
      (∃ h ∈ edgeFs, aeval (exprVal ℓ (tupleExpr c x)) h = 0) ↔
        Γ.adj (Fin.cast hN.symm (x ⟨0, by omega⟩)) (Fin.cast hN.symm (x ⟨1, by omega⟩)) = true) :
    ∀ u v : Fin f.natDegree,
      Γ.adj (Fin.cast hN.symm (relab ℓ' ℓ u)) (Fin.cast hN.symm (relab ℓ' ℓ v)) =
      (g3ResGraph f.natDegree p c mPoly R edgeFs).adj u v := by
  intro u v
  unfold g3ResGraph; dsimp only
  by_cases huv : u = v
  · subst huv; rw [dite_eq_left rfl]; exact hΓ_irr _
  · rw [dite_eq_right huv, Bool.eq_iff_iff, List.any_eq_true]
    have hlen : ∀ i : Fin 2, (resPairEmb u v huv i : ℕ) < R.length := fun i => by
      rw [hR.2.2.1]; exact (resPairEmb u v huv i).2
    have hmemA : OuterSubs.tupleRoot ℓ' c (resPairEmb u v huv) ∈ R2c.aroots (rootRing f) := by
      rw [OuterSubs.tupleRoot_relab ℓ ℓ' c (resPairEmb u v huv), mem_aroots']
      refine ⟨(hRm.map _).ne_zero, ?_⟩
      apply Subtype.val_injective
      rw [aeval_subalgebra_coe, OuterSubs.coe_tupleRoot, aeval_def, eval₂_eq_eval_map,
        algebraMap_int_eq, hRsplit, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ ((resPairEmb u v huv).trans (relab ℓ' ℓ).toEmbedding))
        (by simp [OuterSubs.tupleValC])
    have htrans : ∀ h ∈ edgeFs,
        eqMod p (modBE p mPoly)
          (OuterSubs.evalModC p (modBE p mPoly)
            (OuterSubs.tupleValModT 2 f.natDegree p (modBE p mPoly) c R (resPairEmb u v huv))
            (coeffs h)) [] = true ↔
        aeval (exprVal ℓ (tupleExpr c ((resPairEmb u v huv).trans (relab ℓ' ℓ).toEmbedding))) h = 0 := fun h hh => by
      have hval : exprVal ℓ' (tupleExpr c (resPairEmb u v huv)) =
          exprVal ℓ (tupleExpr c ((resPairEmb u v huv).trans (relab ℓ' ℓ).toEmbedding)) := by
        rw [← OuterSubs.coe_tupleRoot, OuterSubs.tupleRoot_relab ℓ ℓ' c (resPairEmb u v huv), OuterSubs.coe_tupleRoot]
      exact (OuterSubs.eqMod_evalModC_coeffs_iff hR.1
          (OuterSubs.tupleValModT 2 f.natDegree p (modBE p mPoly) c R (resPairEmb u v huv)) h).trans
        ((OuterSubs.eqMod_factor_iff_complex hR hcomp hRm hcard hdisc (hdvd h hh) c (resPairEmb u v huv) hlen hmemA).trans
          (by rw [hval]))
    have hpair0 : ((resPairEmb u v huv).trans (relab ℓ' ℓ).toEmbedding) ⟨0, by omega⟩ = relab ℓ' ℓ u := rfl
    have hpair1 : ((resPairEmb u v huv).trans (relab ℓ' ℓ).toEmbedding) ⟨1, by omega⟩ = relab ℓ' ℓ v := rfl
    rw [← hpair0, ← hpair1, ← hedge ((resPairEmb u v huv).trans (relab ℓ' ℓ).toEmbedding)]
    exact ⟨fun ⟨h, hh, h0⟩ => ⟨h, hh, (htrans h hh).2 h0⟩, fun ⟨h, hh, h0⟩ => ⟨h, hh, (htrans h hh).1 h0⟩⟩

private theorem liftPG2MBetween?_sound {M : ℕ} {incPGR incPGC : Fin M → Fin M → Bool}
    {πPG : Perm (Fin M)} {π2M : Perm (Fin (2 * M))}
    (hlift : liftPG2MBetween? incPGR incPGC πPG = some π2M) :
    ∃ qPerm : Perm (Fin M),
      (∀ P : Fin M, π2M (inl2M M P) = inl2M M (πPG P)) ∧
      (∀ Q : Fin M, π2M (inr2M M Q) = inr2M M (qPerm Q)) ∧
      (∀ P Q : Fin M, incPGC (πPG P) (qPerm Q) = incPGR P Q) := by
  unfold liftPG2MBetween? at hlift
  dsimp only at hlift
  split_ifs at hlift with hany hnd
  · obtain ⟨rfl⟩ := Option.some.inj hlift
    have hsome : ∀ Q : Fin M, ∃ Q' : Fin M,
        ((List.finRange M).find? fun Q' => (List.finRange M).all fun P => incPGC (πPG P) Q' == incPGR P Q) = some Q' := fun Q => by
      cases hf : (List.finRange M).find? fun Q' => (List.finRange M).all fun P => incPGC (πPG P) Q' == incPGR P Q with
      | none => exfalso; apply hany; exact List.any_eq_true.2 ⟨none, List.mem_map.2 ⟨Q, List.mem_finRange Q, hf⟩, rfl⟩
      | some Q' => exact ⟨Q', rfl⟩
    let qFn : Fin M → Fin M := fun Q =>
      ((List.finRange M).find? fun Q' => (List.finRange M).all fun P => incPGC (πPG P) Q' == incPGR P Q).getD Q
    have hq_inj : Function.Injective qFn := fun a b hab => by
      have h1 : qFn a = ((List.finRange M).map qFn)[a.1]'(by simp [a.2]) := by simp [List.getElem_map]
      have h2 : qFn b = ((List.finRange M).map qFn)[b.1]'(by simp [b.2]) := by simp [List.getElem_map]
      rw [h1, h2] at hab; exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hab)
    let qPerm : Perm (Fin M) := Equiv.ofBijective qFn ((Fintype.bijective_iff_injective_and_card _).2 ⟨hq_inj, rfl⟩)
    let f2M : Fin (2 * M) → Fin (2 * M) := fun j =>
      if h : j.1 < M then inl2M M (πPG ⟨j.1, h⟩) else inr2M M (qFn ⟨j.1 - M, by omega⟩)
    have hf_inj : Function.Injective f2M := fun a b hab => by
      dsimp only [f2M] at hab
      by_cases ha : a.1 < M <;> by_cases hb : b.1 < M <;> simp only [ha, hb, ↓reduceDIte] at hab
      · have h1 : (⟨a.1, ha⟩ : Fin M) = ⟨b.1, hb⟩ := by
          apply πPG.injective
          apply Fin.ext
          simpa [inl2M] using congrArg Fin.val hab
        exact Fin.ext (by simpa using congrArg Fin.val h1)
      · exfalso
        have hv := congrArg Fin.val hab
        simp only [inl2M, inr2M] at hv
        have := (πPG ⟨a.1, ha⟩).2
        omega
      · exfalso
        have hv := congrArg Fin.val hab
        simp only [inl2M, inr2M] at hv
        have := (πPG ⟨b.1, hb⟩).2
        omega
      · apply Fin.ext
        have hv := congrArg Fin.val hab
        simp only [inr2M] at hv
        have hq1 : qFn ⟨a.1 - M, by omega⟩ = qFn ⟨b.1 - M, by omega⟩ := Fin.ext (by omega)
        have hq2 : (⟨a.1 - M, by omega⟩ : Fin M) = ⟨b.1 - M, by omega⟩ := hq_inj hq1
        have h3 : a.1 - M = b.1 - M := by simpa using congrArg Fin.val hq2
        omega
    refine ⟨qPerm, fun P => ?_, fun Q => ?_, fun P Q => ?_⟩
    · rw [permOfFun_apply hf_inj]; dsimp only [f2M, inl2M]; rw [dite_eq_left P.2]
    · rw [permOfFun_apply hf_inj]; dsimp only [f2M, inr2M]; rw [dite_eq_right (by omega)]
      congr 1; simp [qPerm, show M + Q.1 - M = Q.1 by omega]
    · obtain ⟨Q', hQ'⟩ := hsome Q
      have hqeq : qPerm Q = Q' := by change qFn Q = Q'; simp [qFn, hQ']
      rw [hqeq]
      have hall := List.all_eq_true.1 (List.find?_some (p := fun Q' =>
        (List.finRange M).all fun P => incPGC (πPG P) Q' == incPGR P Q) hQ')
      exact beq_iff_eq.1 (hall P (List.mem_finRange P))

private theorem liftPermBetweenInc?_sound_B {n M : ℕ} {B_R B_C : Fin M → List (Fin n)}
    {σ : Perm (Fin M)} {ιp : Perm (Fin n)}
    (hlift : liftPermBetweenInc?
      (fun r => (List.finRange M).filter fun j => decide (r ∈ B_R j))
      (fun r => (List.finRange M).filter fun j => decide (r ∈ B_C j)) σ = some ιp) :
    ∀ j : Fin M, (B_R j).toFinset.map ιp.toEmbedding = (B_C (σ j)).toFinset := by
  set incR : Fin n → List (Fin M) := fun r => (List.finRange M).filter fun j => decide (r ∈ B_R j)
  set incC : Fin n → List (Fin M) := fun r => (List.finRange M).filter fun j => decide (r ∈ B_C j)
  unfold liftPermBetweenInc? at hlift
  dsimp only at hlift
  split_ifs at hlift with hany hnd
  · obtain ⟨rfl⟩ := Option.some.inj hlift
    have hsome : ∀ r : Fin n, ∃ r' : Fin n,
        ((List.finRange n).find? fun r' => canonFinList (incC r') == canonFinList ((incR r).map σ)) = some r' := fun r => by
      cases hf : (List.finRange n).find? fun r' => canonFinList (incC r') == canonFinList ((incR r).map σ) with
      | none => exfalso; apply hany; exact List.any_eq_true.2 ⟨none, List.mem_map.2 ⟨r, List.mem_finRange r, hf⟩, rfl⟩
      | some r' => exact ⟨r', rfl⟩
    let fFun : Fin n → Fin n := fun r =>
      ((List.finRange n).find? fun r' => canonFinList (incC r') == canonFinList ((incR r).map σ)).getD r
    have hf_inj : Function.Injective fFun := fun a b hab => by
      have h1 : fFun a = ((List.finRange n).map fFun)[a.1]'(by simp [a.2]) := by simp [List.getElem_map]
      have h2 : fFun b = ((List.finRange n).map fFun)[b.1]'(by simp [b.2]) := by simp [List.getElem_map]
      rw [h1, h2] at hab; exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hab)
    have hf_inc : ∀ r : Fin n, canonFinList (incC (permOfFun fFun r)) = canonFinList ((incR r).map σ) := fun r => by
      rw [permOfFun_apply hf_inj]
      obtain ⟨r', hr'⟩ := hsome r
      have heq : fFun r = r' := by simp [fFun, hr']
      rw [heq]
      exact beq_iff_eq.1 (List.find?_some (p := fun r' => canonFinList (incC r') == canonFinList ((incR r).map σ)) hr')
    intro j; ext y; obtain ⟨r, rfl⟩ := (permOfFun fFun).surjective y
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, List.mem_toFinset]
    have hfin : (incC (permOfFun fFun r)).toFinset = ((incR r).map σ).toFinset := by
      ext x
      have h := congrArg (fun L => x ∈ L) (hf_inc r)
      simpa [canonFinList] using h
    have hmem := congrArg (σ j ∈ ·) hfin
    simp only [incC, incR, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
      List.mem_map, σ.injective.eq_iff, exists_eq_right] at hmem
    have hiff : (r ∈ B_R j) ↔ ((permOfFun fFun) r ∈ B_C (σ j)) := by rw [hmem]
    constructor
    · rintro ⟨a, ha, he⟩
      rw [← hiff]
      have haeq : a = r := (permOfFun fFun).injective he
      rwa [haeq] at ha
    · intro hr
      exact ⟨r, hiff.mpr hr, rfl⟩

private theorem flagKExtractPure_unfoldLocal {n : ℕ} {Γ : GraphData} {D : FlagKData n}
    (hD : flagKExtractPure n Γ = some D) :
    (∀ x y z : Fin D.M, D.linePG x y z = ((x != y) && (List.finRange D.M).all fun Q =>
      !D.incPG x Q || !D.incPG y Q || D.incPG z Q)) ∧
    3 * D.M ≤ n ∧ ((List.finRange n).map fun r => canonFinList (D.inc r)).Nodup := by
  have hite_opt : ∀ {α : Type _} (b : Bool) (o : Option α) (y : α),
      (if b = true then o else none) = some y → b = true ∧ o = some y := fun b o y h => by
    cases b with | false => cases h | true => exact ⟨rfl, h⟩
  have hite_some : ∀ {α : Type _} (b : Bool) (x y : α),
      (if b = true then some x else none) = some y → b = true ∧ x = y := fun b x y h => by
    cases b with | false => cases h | true => exact ⟨rfl, Option.some.inj h⟩
  have hfinish : ∀ {M k : ℕ} {B_PG B_PGstar : Fin M → List (Fin n)},
      (if hM : 0 < M then
        if 3 * M ≤ n then
          let cnt (P Q : Fin M) : ℕ := (interFinList (B_PG P) (B_PGstar Q)).length
          let allVals := (List.finRange M).flatMap fun P => (List.finRange M).map fun Q => cnt P Q
          match allVals.eraseDups with
          | [v1, v2] =>
            let n1 := (allVals.filter (· == v1)).length
            let n2 := (allVals.filter (· == v2)).length
            if 0 < n1 && 0 < n2 && n1 != n2 then
              let cMin := if n1 < n2 then v1 else v2
              let incPG : Fin M → Fin M → Bool := fun P Q => cnt P Q == cMin
              let linePG : Fin M → Fin M → Fin M → Bool := fun x y z =>
                (x != y) && (List.finRange M).all fun Q => !incPG x Q || !incPG y Q || incPG z Q
              let D0 : FlagKData n := ⟨M, hM, k, B_PG, B_PGstar, incPG, linePG, cMin⟩
              let incNd := ((List.finRange n).map fun r => canonFinList (D0.inc r)).Nodup
              if isInjectiveSubsetsB D0.B_all && incNd then some D0 else none
            else none
          | _ => none
        else none
      else none) = some D →
      (∀ x y z : Fin D.M, D.linePG x y z = ((x != y) && (List.finRange D.M).all fun Q =>
        !D.incPG x Q || !D.incPG y Q || D.incPG z Q)) ∧
      3 * D.M ≤ n ∧ ((List.finRange n).map fun r => canonFinList (D.inc r)).Nodup := by
    intro M k B_PG B_PGstar h
    by_cases hM : 0 < M
    · rw [dite_eq_left hM] at h
      by_cases h3M : 3 * M ≤ n
      · rw [ite_eq_left h3M] at h
        dsimp only at h
        split at h
        · obtain ⟨_, h⟩ := hite_opt _ _ _ h
          obtain ⟨hok, hEq⟩ := hite_some _ _ _ h
          subst hEq
          exact ⟨fun _ _ _ => rfl, h3M, of_decide_eq_true (Bool.and_eq_true_iff.1 hok).2⟩
        · cases h
      · rw [ite_eq_right h3M] at h; cases h
    · rw [dite_eq_right hM] at h; cases h
  unfold flagKExtractPure at hD
  cases hEF : extractFibersPure n Γ with
  | none => rw [hEF] at hD; cases hD
  | some ef =>
    rcases ef with ⟨NK, F1, F2, G1, G2⟩
    rw [hEF] at hD; dsimp only at hD
    by_cases h1 : (isCompleteGraphB G1 && isCompleteGraphB G2) = true
    · rw [ite_eq_left h1] at hD; exact hfinish hD
    · rw [ite_eq_right h1] at hD
      by_cases h2 : (isStrictGrassB G1 && isStrictGrassB G2) = true
      · rw [ite_eq_left h2] at hD
        cases hg1 : grassDescent G1 with
        | none => simp [hg1] at hD
        | some g1 =>
          cases hg2 : grassDescent G2 with
          | none => simp [hg1, hg2] at hD
          | some g2 =>
            rcases g1 with ⟨q1, M1, lines1, psi1⟩; rcases g2 with ⟨q2, M2, lines2, psi2⟩
            simp only [hg1, hg2] at hD
            cases hv1 : verifyGrassB G1 q1 M1 lines1 psi1 with
            | none => simp [hv1] at hD
            | some v1 =>
              cases hv2 : verifyGrassB G2 q2 M2 lines2 psi2 with
              | none => simp [hv1, hv2] at hD
              | some v2 =>
                rcases v1 with ⟨d1, k1⟩; rcases v2 with ⟨d2, k2⟩
                simp only [hv1, hv2] at hD
                by_cases hEq : q1 = q2 ∧ d1 = d2 ∧ k1 = k2 ∧ M1 = M2
                · rw [dite_eq_left hEq] at hD; exact hfinish hD
                · rw [dite_eq_right hEq] at hD; cases hD
      · rw [ite_eq_right h2] at hD; cases hD

private theorem flagKExtractPure_linePG_eq' {n : ℕ} {Γ : GraphData} {D : FlagKData n}
    (hD : flagKExtractPure n Γ = some D) (x y z : Fin D.M) :
    D.linePG x y z = ((x != y) && (List.finRange D.M).all fun Q =>
      !D.incPG x Q || !D.incPG y Q || D.incPG z Q) :=
  (flagKExtractPure_unfoldLocal hD).1 x y z
/-! ## 4. Unconditional Soundness of `g3CoordP` -/

set_option maxHeartbeats 800000 in
/-- **Unconditional Soundness of `g3CoordP`**: for ANY valid `G3Model` and ANY prime `p ∤ f.discr`
(without assuming `p ∉ S` or `IsG3Flag`), if `g3CoordP` returns `some ιp`, then
`ιp * relab ℓ ℓ' * 1⁻¹ ∈ genGroup model.aGens`. -/
theorem g3CoordP_sound {O : GOracle} (hLit : Literature)
    {f : ℤ[X]} {ℓ : Labelling f} {model : G3Model f.natDegree}
    (hV : G3Model.Valid ℓ model)
    {c : ℕ} {R2c : ℤ[X]} {edgeFs : List ℤ[X]}
    (hRm : R2c.Monic) (hdeg_pos : 0 < R2c.natDegree)
    (hRsplit : R2c.map (Int.castRingHom ℂ) = ∏ x : Fin 2 ↪ Fin f.natDegree, (X - C (OuterSubs.tupleValC 2 ℓ c x)))
    (hcard : (R2c.aroots (rootRing f)).card = R2c.natDegree)
    (hdvd : ∀ h ∈ edgeFs, h ∣ R2c)
    (hedge : ∀ x : Fin 2 ↪ Fin f.natDegree,
      (∃ h ∈ edgeFs, aeval (exprVal ℓ (tupleExpr c x)) h = 0) ↔
        model.e1Graph.adj (Fin.cast (by
          obtain ⟨_, _, _, _, V⟩ := hV; exact V.hΓ_N.symm) (x ⟨0, by omega⟩))
          (Fin.cast (by obtain ⟨_, _, _, _, V⟩ := hV; exact V.hΓ_N.symm) (x ⟨1, by omega⟩)) = true)
    (p : ℕ) [Fact p.Prime] (_hd : ¬ (p : ℤ) ∣ f.discr) (mPoly : ℤ[X]) (R : List ℤ[X])
    (hR : ResRootsOK f p mPoly R)
    {ιp : Perm (Fin f.natDegree)}
    (hrun : (g3CoordP f model c R2c edgeFs p mPoly R).run O = some ιp)
    (φ : rootRing f →+* AdjoinRoot (mP p mPoly)) (ℓ' : Labelling f)
    (hcomp : ResidueCompatible ℓ' φ (fun i =>
      AdjoinRoot.mk (mP p mPoly) ((R.getD i 0).map (Int.castRingHom (ZMod p))))) :
    ιp * relab ℓ ℓ' * (1 : Perm (Fin f.natDegree))⁻¹ ∈ genGroup model.aGens := by
  classical
  obtain ⟨hp, σ, ι, ιStar, V⟩ := hV
  letI : NeZero (model.kd + 3) := ⟨by have := V.hd9; omega⟩
  letI : NeZero model.M := ⟨Nat.ne_of_gt model.hM⟩
  letI : Fintype (GaloisField model.p model.e) := Fintype.ofFinite _
  simp only [inv_one, mul_one]
  unfold g3CoordP at hrun
  simp only at hrun
  split_ifs at hrun with hsep
  · simp at hrun
  · have hsep_true : sepModB (coeffs R2c) p = true := by
      by_contra h; exact hsep (by simp [Bool.eq_false_iff.2 h])
    have hdisc : ¬ (p : ℤ) ∣ R2c.discr := (sepModB_iff hRm hdeg_pos p).1 hsep_true
    set Γp := g3ResGraph f.natDegree p c mPoly R edgeFs
    have hΓ_iso : ∀ u v : Fin f.natDegree,
        model.e1Graph.adj (Fin.cast V.hΓ_N.symm (relab ℓ' ℓ u)) (Fin.cast V.hΓ_N.symm (relab ℓ' ℓ v)) =
        Γp.adj u v :=
      g3ResGraph_iso hR hcomp V.hΓ_N V.hΓ_irr hRm hRsplit hcard hdisc hdvd hedge
    rcases hDp : flagKExtractPure f.natDegree Γp with _ | Dp
    · rw [hDp] at hrun; simp at hrun
    · rw [hDp] at hrun; dsimp only at hrun
      split_ifs at hrun with hM
      · obtain ⟨cMin, hDm⟩ := V.hΓ_extract
        set Dm : FlagKData f.natDegree := ⟨model.M, model.hM, model.k, model.B_PG, model.B_PGstar, model.incPG, model.linePG, cMin⟩
        obtain ⟨-, sw, e1', e2', hB1, hB2, hinc_eq⟩ :=
          flagKExtractPure_equivariant (n := f.natDegree) (Γ₁ := Γp) (Γ₂ := model.e1Graph) (D₁ := Dp) (D₂ := Dm) rfl V.hΓ_N (relab ℓ' ℓ) hΓ_iso hDp hDm
        let eM : Fin model.M ≃ Fin Dp.M := finCongr hM.symm
        let e1 : Perm (Fin model.M) := eM.trans e1'
        let e2 : Perm (Fin model.M) := eM.trans e2'
        let B_R : Fin (2 * model.M) → List (Fin f.natDegree) := fun j =>
          Dp.B_all (finCongr (by omega : 2 * model.M = 2 * Dp.M) j)
        have hincR_eq : (fun r => (Dp.inc r).map (finCongr (by omega : 2 * Dp.M = 2 * model.M))) =
            fun r => (List.finRange (2 * model.M)).filter fun j => decide (r ∈ B_R j) := by
          funext r
          have hfin : (List.finRange (2 * Dp.M)).map (finCongr (by omega : 2 * Dp.M = 2 * model.M)) =
              List.finRange (2 * model.M) := by
            rw [← List.ofFn_eq_map, ← List.ofFn_id]
            rw [List.ofFn_congr (by omega : 2 * Dp.M = 2 * model.M)]
            rw [List.ofFn_inj]
            funext i
            exact Fin.ext rfl
          rw [FlagKData.inc, ← hfin, List.filter_map]
          congr 1
        -- Extract `πPG`, `π2M`, `qPerm`, and `σ_used`
        cases hft : OuterSubs.findTableIso
            (baseList (fun x y z => Dp.linePG (eM x) (eM y) (eM z)) (gFrame (fun x y z => Dp.linePG (eM x) (eM y) (eM z)) model.kd))
            (baseList model.linePG (gFrame model.linePG model.kd))
            (addP (fun x y z => Dp.linePG (eM x) (eM y) (eM z)) (gFrame (fun x y z => Dp.linePG (eM x) (eM y) (eM z)) model.kd))
            (mulP (fun x y z => Dp.linePG (eM x) (eM y) (eM z)) (gFrame (fun x y z => Dp.linePG (eM x) (eM y) (eM z)) model.kd))
            (zeroP (gFrame (fun x y z => Dp.linePG (eM x) (eM y) (eM z)) model.kd))
            (oneP (gFrame (fun x y z => Dp.linePG (eM x) (eM y) (eM z)) model.kd))
            (addP model.linePG (gFrame model.linePG model.kd))
            (mulP model.linePG (gFrame model.linePG model.kd))
            (zeroP (gFrame model.linePG model.kd))
            (oneP (gFrame model.linePG model.kd)) with
        | none => rw [hft] at hrun; simp at hrun
        | some φT =>
          rw [hft] at hrun; dsimp only at hrun
          set πPG := OuterSubs.coordComp model.linePG (fun x y z => Dp.linePG (eM x) (eM y) (eM z))
            (gFrame model.linePG model.kd) (gFrame (fun x y z => Dp.linePG (eM x) (eM y) (eM z)) model.kd) φT
          cases hl2 : liftPG2MBetween? (fun P Q => Dp.incPG (eM P) (eM Q)) model.incPG πPG with
          | none => rw [hl2] at hrun; simp at hrun
          | some π2M =>
            rw [hl2] at hrun; dsimp only at hrun
            obtain ⟨qPerm, hπ2_L, hπ2_R, hπ_inc⟩ := liftPG2MBetween?_sound hl2
            -- `ιp` lifted either `π2M` (`usedSwap = false`) or `dualSwap2M model.dualBij * π2M` (`usedSwap = true`)!
            have hused : ∃ (usedSwap : Bool),
                let σ_used := if usedSwap then dualSwap2M model.dualBij * π2M else π2M
                ∀ j : Fin (2 * model.M), (B_R j).toFinset.map ιp.toEmbedding = (model.B_all (σ_used j)).toFinset := by
              cases hlA : liftPermBetweenInc? (fun r => (Dp.inc r).map (finCongr (by omega : 2 * Dp.M = 2 * model.M))) model.inc π2M with
              | some ι' =>
                rw [hlA] at hrun; simp only [Prog.run_pure', Option.some.injEq] at hrun; subst hrun
                rw [hincR_eq] at hlA
                exact ⟨false, liftPermBetweenInc?_sound_B hlA⟩
              | none =>
                rw [hlA] at hrun; simp only [Prog.run_pure'] at hrun
                rw [hincR_eq] at hrun
                exact ⟨true, liftPermBetweenInc?_sound_B hrun⟩
            obtain ⟨usedSwap, hιp_B⟩ := hused
            -- Build the bijection `dE : Perm (Fin model.M)` for `model.dualBij`
            let dE : Perm (Fin model.M) := ι.trans ιStar.symm
            have hdE_eq : ∀ P, dE P = model.dualBij P := fun P => ιStar.injective (by simp [dE, V.hDualBij])
            have hdE_symm : ∀ Q, dE.symm Q = model.dualBijInv Q := fun Q => by
              have hinv := V.hγ_act
              have hbij : Function.Bijective model.dualBij := by
                have : model.dualBij = dE := funext fun P => (hdE_eq P).symm
                rw [this]; exact dE.bijective
              have h1 := dualSwap2M_spec (M := model.M) hbij
              -- `model.dualBij (model.dualBijInv Q) = Q`
              have hfind : ∃ P : Fin model.M, model.dualBij P = Q := hbij.2 Q
              have hval : model.dualBij (model.dualBijInv Q) = Q := by
                unfold G3Model.dualBijInv
                rcases hf : (List.finRange model.M).find? fun P => model.dualBij P == Q with _ | P
                · exfalso; obtain ⟨P, hP⟩ := hfind
                  exact (List.find?_eq_none.1 hf P (List.mem_finRange P)) (beq_iff_eq.2 hP)
                · exact beq_iff_eq.1 (List.find?_some (p := fun P => model.dualBij P == Q) hf)
              exact dE.injective (by rw [Equiv.apply_symm_apply, hdE_eq, hval])
            have hdualSwap_L : ∀ P, dualSwap2M model.dualBij (inl2M model.M P) = inr2M model.M (dE P) := fun P => by
              have hbij : Function.Bijective model.dualBij := by
                have : model.dualBij = dE := funext fun P => (hdE_eq P).symm; rw [this]; exact dE.bijective
              rw [(dualSwap2M_spec hbij).1 P, hdE_eq]
            have hdualSwap_R : ∀ Q, dualSwap2M model.dualBij (inr2M model.M Q) = inl2M model.M (dE.symm Q) := fun Q => by
              have hbij : Function.Bijective model.dualBij := by
                have : model.dualBij = dE := funext fun P => (hdE_eq P).symm; rw [this]; exact dE.bijective
              rw [(dualSwap2M_spec hbij).2.1 Q]; apply congrArg (inl2M model.M)
              apply dE.injective; rw [Equiv.apply_symm_apply, hdE_eq]
              exact (dualSwap2M_spec hbij).2.2.1 Q
            -- Construct `α, β : Perm (Fin model.M)` preserving `model.incPG`
            let α : Perm (Fin model.M) := if sw then (e1.symm.trans dE).symm.trans πPG else e1.symm.trans πPG
            -- Wait: check `α` directly! If `sw = false`: `α P₀ = πPG (e1.symm P₀)` and `β Q₀ = qPerm (e2.symm Q₀)`.
            -- If `sw = true`: `α P₀ = πPG (e1.symm (dE P₀))` and `β Q₀ = qPerm (e2.symm (dE.symm Q₀))`.
            let α₀ : Perm (Fin model.M) := if sw then (dE.trans e1.symm).trans πPG else e1.symm.trans πPG
            let β₀ : Perm (Fin model.M) := if sw then (dE.symm.trans e2.symm).trans qPerm else e2.symm.trans qPerm
            have hαβ_inc : ∀ P Q : Fin model.M, model.incPG (α₀ P) (β₀ Q) = model.incPG P Q := fun P Q => by
              cases hsw : sw <;> simp only [α₀, β₀, hsw, Bool.false_eq_true, ↓reduceIte, Equiv.trans_apply]
              · rw [hπ_inc (e1.symm P) (e2.symm Q)]
                have h := hinc_eq (eM (e1.symm P)) (eM (e2.symm Q))
                simp only [hsw, Bool.false_eq_true, ↓reduceIte, Dm] at h
                have he1 : e1' (eM (e1.symm P)) = P := by change e1 (e1.symm P) = P; simp
                have he2 : e2' (eM (e2.symm Q)) = Q := by change e2 (e2.symm Q) = Q; simp
                rw [← h, he1, he2]
              · rw [hπ_inc (e1.symm (dE P)) (e2.symm (dE.symm Q))]
                have h := hinc_eq (eM (e1.symm (dE P))) (eM (e2.symm (dE.symm Q)))
                simp only [hsw, ↓reduceIte, Dm] at h
                have he1 : e1' (eM (e1.symm (dE P))) = dE P := by change e1 (e1.symm (dE P)) = dE P; simp
                have he2 : e2' (eM (e2.symm (dE.symm Q))) = dE.symm Q := by change e2 (e2.symm (dE.symm Q)) = dE.symm Q; simp
                rw [← h, he1, he2, Bool.eq_iff_iff, V.hIncPG, V.hIncPG]
                have h1 : ι (dE.symm Q) = ιStar Q := by simp [dE]
                have h2 : ιStar (dE P) = ι P := by simp [dE]
                rw [h1, h2, dotInc_symm_local]
            -- `α₀` preserves `LR model.linePG`, so by FTPG `∃ h ∈ GammaL` representing `(α₀, β₀)`!
            have hα_line : ∀ x y z : Fin model.M, x ≠ y → (LR model.linePG x y z ↔ LR model.linePG (α₀ x) (α₀ y) (α₀ z)) := by
              intro x y z hxy
              have hL := flagKExtractPure_linePG_eq' hDm
              simp only [Dm] at hL
              simp only [LR, hL, Dm, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
                List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
                α₀.injective.ne_iff]
              refine and_congr_right fun _ => ?_
              constructor
              · intro hall Q
                obtain ⟨Q0, rfl⟩ := β₀.surjective Q
                rw [hαβ_inc, hαβ_inc, hαβ_inc]; exact hall Q0
              · intro hall Q
                have := hall (β₀ Q); rwa [hαβ_inc, hαβ_inc, hαβ_inc] at this
            have hPG : ι.permCongr α₀ ∈ PGammaL (GaloisField model.p model.e) (Fin (model.kd + 3) → GaloisField model.p model.e) :=
              OuterSubs.permCongr_mem_pgammaL (by have := V.hd9; omega) hLit V.hLineIso hα_line
            rw [PGammaL_eq_range] at hPG
            obtain ⟨h, hh⟩ := hPG
            have hP_act : ∀ P : Fin model.M, ι (α₀ P) = projHom _ _ h (ι P) := fun P => by
              have := congrFun (congrArg DFunLike.coe hh) (ι P); simpa [Equiv.permCongr_apply] using this.symm
            have hQ_act : ∀ Q : Fin model.M, ιStar (β₀ Q) = projHom _ _ (dualGammaL h) (ιStar Q) := fun Q => by
              apply dotInc_ext_right; intro X
              obtain ⟨P, rfl⟩ := (ι.trans (projHom _ _ h)).surjective X
              change dotInc (projHom _ _ h (ι P)) (ιStar (β₀ Q)) ↔ dotInc (projHom _ _ h (ι P)) (projHom _ _ (dualGammaL h) (ιStar Q))
              rw [dotInc_dualGammaL_local, ← hP_act P, ← V.hIncPG, ← V.hIncPG, hαβ_inc]
            obtain ⟨g_h, hg_h_Ap, hg_hP, hg_hQ⟩ := V.hPGammaL_surj h
            have hg_hP' : ∀ P, permOnSubsetFamily model.B_all g_h (inl2M model.M P) = inl2M model.M (α₀ P) := fun P => by
              rw [hg_hP P, ← hP_act P, Equiv.symm_apply_apply]
            have hg_hQ' : ∀ Q, permOnSubsetFamily model.B_all g_h (inr2M model.M Q) = inr2M model.M (β₀ Q) := fun Q => by
              rw [hg_hQ Q, ← hQ_act Q, Equiv.symm_apply_apply]
            -- Pick `g₀ ∈ genGroup model.aGens` matching `ιp * relab ℓ ℓ'` on ALL `model.B_all j`!
            let g₀ : Perm (Fin f.natDegree) :=
              if usedSwap then
                (if sw then model.γPerm * g_h * model.γPerm else model.γPerm * g_h)
              else
                (if sw then g_h * model.γPerm else g_h)
            have hg₀_mem : g₀ ∈ genGroup model.aGens := by
              have h1 := V.hAp_le_A hg_h_Ap
              cases usedSwap <;> cases sw <;> simp only [g₀]
              · exact h1
              · exact (genGroup model.aGens).mul_mem h1 V.hγ_mem
              · exact (genGroup model.aGens).mul_mem V.hγ_mem h1
              · exact (genGroup model.aGens).mul_mem ((genGroup model.aGens).mul_mem V.hγ_mem h1) V.hγ_mem
            -- Prove `∀ j, (model.B_all j).toFinset.map (ιp * relab ℓ ℓ') = (model.B_all j).toFinset.map g₀`!
            have hB_eq : ∀ j : Fin (2 * model.M),
                (model.B_all j).toFinset.map (ιp * relab ℓ ℓ').toEmbedding =
                (model.B_all j).toFinset.map g₀.toEmbedding := by
              -- Relate `(B_R k).map (relab ℓ' ℓ)` to `model.B_all`
              have hBR_L : ∀ P : Fin model.M,
                  (B_R (inl2M model.M P)).toFinset.map (relab ℓ' ℓ).toEmbedding =
                  (model.B_all (if sw then inr2M model.M (e1 P) else inl2M model.M (e1 P))).toFinset := fun P => by
                have h := hB1 (eM P)
                have hEqL : B_R (inl2M model.M P) = Dp.B_all (inl2M Dp.M (eM P)) := by
                  simp [B_R, inl2M, eM]
                rw [hEqL, h]; cases sw <;> rfl
              have hBR_R : ∀ Q : Fin model.M,
                  (B_R (inr2M model.M Q)).toFinset.map (relab ℓ' ℓ).toEmbedding =
                  (model.B_all (if sw then inl2M model.M (e2 Q) else inr2M model.M (e2 Q))).toFinset := fun Q => by
                have h := hB2 (eM Q)
                have hEqR : B_R (inr2M model.M Q) = Dp.B_all (inr2M Dp.M (eM Q)) := by
                  simp only [B_R, inr2M, eM, finCongr_apply, Fin.cast_mk]
                  congr 1; apply Fin.ext; dsimp; omega
                rw [hEqR, h]; cases sw <;> rfl
              have hmap_comp : ∀ (S : Finset (Fin f.natDegree)),
                  (S.map (relab ℓ' ℓ).toEmbedding).map (ιp * relab ℓ ℓ').toEmbedding = S.map ιp.toEmbedding := fun S => by
                rw [Finset.map_map]; congr 1; ext x
                change ((ιp * relab ℓ ℓ') (relab ℓ' ℓ x)).val = (ιp x).val
                rw [Perm.mul_apply]; have : relab ℓ ℓ' (relab ℓ' ℓ x) = x := by
                  change ((relab ℓ' ℓ)⁻¹ * relab ℓ' ℓ) x = x; simp
                rw [this]
              have hact_mul : ∀ {x y : Perm (Fin f.natDegree)}, x ∈ genGroup model.aGens → y ∈ genGroup model.aGens →
                  ∀ k, (model.B_all k).toFinset.map (x * y).toEmbedding =
                    (model.B_all (permOnSubsetFamily model.B_all x (permOnSubsetFamily model.B_all y k))).toFinset := by
                intro x y hx hy k
                have hcomp : (model.B_all k).toFinset.map (x * y).toEmbedding =
                    ((model.B_all k).toFinset.map y.toEmbedding).map x.toEmbedding := by rw [Finset.map_map]; rfl
                rw [hcomp, permOnSubsetFamily_apply V.hA_sub hy k, permOnSubsetFamily_apply V.hA_sub hx]
              intro j
              by_cases hj : j.1 < model.M
              · have hje : j = inl2M model.M ⟨j.1, hj⟩ := Fin.ext rfl
                set P := (⟨j.1, hj⟩ : Fin model.M); rw [hje]
                cases hsw : sw <;> cases hus : usedSwap <;>
                  simp only [g₀, hsw, hus, Bool.false_eq_true, ↓reduceIte] at hBR_L hBR_R hιp_B ⊢
                · rw [← Equiv.apply_symm_apply e1 P, ← hBR_L (e1.symm P), hmap_comp, hBR_L (e1.symm P), hιp_B,
                    hπ2_L, permOnSubsetFamily_apply V.hA_sub (V.hAp_le_A hg_h_Ap), hg_hP']
                  simp [α₀, hsw]
                · rw [← Equiv.apply_symm_apply e1 P, ← hBR_L (e1.symm P), hmap_comp, hBR_L (e1.symm P), hιp_B,
                    Perm.mul_apply, hπ2_L, hdualSwap_L,
                    hact_mul V.hγ_mem (V.hAp_le_A hg_h_Ap), hg_hP', V.hγ_act.1, hdE_eq]
                  simp [α₀, hsw]
                · rw [← Equiv.apply_symm_apply e2 P, ← hBR_R (e2.symm P), hmap_comp, hBR_R (e2.symm P), hιp_B,
                    hπ2_R, hact_mul (V.hAp_le_A hg_h_Ap) V.hγ_mem, V.hγ_act.1, ← hdE_eq, hg_hQ']
                  simp [β₀, hsw]
                · rw [← Equiv.apply_symm_apply e2 P, ← hBR_R (e2.symm P), hmap_comp, hBR_R (e2.symm P), hιp_B,
                    Perm.mul_apply, hπ2_R, hdualSwap_R,
                    hact_mul ((genGroup model.aGens).mul_mem V.hγ_mem (V.hAp_le_A hg_h_Ap)) V.hγ_mem,
                    V.hγ_act.1, ← hdE_eq, ← Perm.mul_apply]
                  have h1 : (model.B_all (permOnSubsetFamily model.B_all (model.γPerm * g_h) (inr2M model.M (dE P)))).toFinset =
                      (model.B_all (inl2M model.M (dE.symm (β₀ (dE P))))).toFinset := by
                    rw [← permOnSubsetFamily_apply V.hA_sub ((genGroup model.aGens).mul_mem V.hγ_mem (V.hAp_le_A hg_h_Ap)),
                      hact_mul V.hγ_mem (V.hAp_le_A hg_h_Ap), hg_hQ', V.hγ_act.2, ← hdE_symm]
                  simpa [β₀, hsw] using h1.symm
              · have hje : j = inr2M model.M ⟨j.1 - model.M, by omega⟩ := Fin.ext (by dsimp [inr2M]; omega)
                set Q := (⟨j.1 - model.M, by omega⟩ : Fin model.M); rw [hje]
                cases hsw : sw <;> cases hus : usedSwap <;>
                  simp only [g₀, hsw, hus, Bool.false_eq_true, ↓reduceIte] at hBR_L hBR_R hιp_B ⊢
                · rw [← Equiv.apply_symm_apply e2 Q, ← hBR_R (e2.symm Q), hmap_comp, hBR_R (e2.symm Q), hιp_B,
                    hπ2_R, permOnSubsetFamily_apply V.hA_sub (V.hAp_le_A hg_h_Ap), hg_hQ']
                  simp [β₀, hsw]
                · rw [← Equiv.apply_symm_apply e2 Q, ← hBR_R (e2.symm Q), hmap_comp, hBR_R (e2.symm Q), hιp_B,
                    Perm.mul_apply, hπ2_R, hdualSwap_R,
                    hact_mul V.hγ_mem (V.hAp_le_A hg_h_Ap), hg_hQ', V.hγ_act.2, ← hdE_symm]
                  simp [β₀, hsw]
                · rw [← Equiv.apply_symm_apply e1 Q, ← hBR_L (e1.symm Q), hmap_comp, hBR_L (e1.symm Q), hιp_B,
                    hπ2_L, hact_mul (V.hAp_le_A hg_h_Ap) V.hγ_mem, V.hγ_act.2, ← hdE_symm, hg_hP']
                  simp [α₀, hsw]
                · rw [← Equiv.apply_symm_apply e1 Q, ← hBR_L (e1.symm Q), hmap_comp, hBR_L (e1.symm Q), hιp_B,
                    Perm.mul_apply, hπ2_L, hdualSwap_L,
                    hact_mul ((genGroup model.aGens).mul_mem V.hγ_mem (V.hAp_le_A hg_h_Ap)) V.hγ_mem,
                    V.hγ_act.2, ← hdE_symm, ← Perm.mul_apply]
                  have h1 : (model.B_all (permOnSubsetFamily model.B_all (model.γPerm * g_h) (inl2M model.M (dE.symm Q)))).toFinset =
                      (model.B_all (inr2M model.M (dE (α₀ (dE.symm Q))))).toFinset := by
                    rw [← permOnSubsetFamily_apply V.hA_sub ((genGroup model.aGens).mul_mem V.hγ_mem (V.hAp_le_A hg_h_Ap)),
                      hact_mul V.hγ_mem (V.hAp_le_A hg_h_Ap), hg_hP', V.hγ_act.1, ← hdE_eq]
                  simpa [α₀, hsw] using h1.symm
            -- Equal action on `model.B_all` + `V.hInc_nd` forces `ιp * relab ℓ ℓ' = g₀ ∈ genGroup model.aGens`!
            have heq_perm : ιp * relab ℓ ℓ' = g₀ := by
              have hfix : ∀ k : Fin (2 * model.M),
                  (model.B_all k).toFinset.map (g₀⁻¹ * (ιp * relab ℓ ℓ')).toEmbedding = (model.B_all k).toFinset := fun k => by
                have hc : (model.B_all k).toFinset.map (g₀⁻¹ * (ιp * relab ℓ ℓ')).toEmbedding =
                    ((model.B_all k).toFinset.map (ιp * relab ℓ ℓ').toEmbedding).map g₀⁻¹.toEmbedding := by
                  rw [Finset.map_map]; rfl
                rw [hc, hB_eq k, Finset.map_map]
                simp
              have hfix_id : g₀⁻¹ * (ιp * relab ℓ ℓ') = 1 := by
                ext r; simp only [Perm.one_apply]
                have hnd := (List.nodup_map_iff_inj_on (List.nodup_finRange f.natDegree)).1 V.hInc_nd
                refine congrArg Fin.val (hnd ((g₀⁻¹ * (ιp * relab ℓ ℓ')) r) (List.mem_finRange _) r (List.mem_finRange _) ?_)
                unfold canonFinList; congr 1; funext k
                rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
                simp only [G3Model.inc, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
                have := congrArg ((g₀⁻¹ * (ιp * relab ℓ ℓ')) r ∈ ·) (hfix k)
                simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.apply_eq_iff_eq,
                  exists_eq_right, List.mem_toFinset] at this
                exact Iff.of_eq this.symm
              calc ιp * relab ℓ ℓ' = g₀ * (g₀⁻¹ * (ιp * relab ℓ ℓ')) := by group
                _ = g₀ * 1 := by rw [hfix_id]
                _ = g₀ := mul_one g₀
            rw [heq_perm]; exact hg₀_mem
      · simp at hrun

/-! ## 5. Good-Prime Existence (`g3CoordP_good`) and Cost (`g3CoordP_cost`) -/

private theorem exists_residueCompatibleLocal {f : ℤ[X]} (hf : f.Monic) (ℓ : Labelling f)
    {p : ℕ} [hp : Fact p.Prime] (hd : ¬ (p : ℤ) ∣ f.discr)
    {mPoly : ℤ[X]} {R : List ℤ[X]} (hR : ResRootsOK f p mPoly R) :
    ∃ (φ : rootRing f →+* AdjoinRoot (mP p mPoly)) (ℓ' : Labelling f),
      ResidueCompatible ℓ' φ (fun i =>
        AdjoinRoot.mk (mP p mPoly) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) := by
  classical
  obtain ⟨π, hπG, hπfr⟩ := GaloisGroups.E2E.NumberTheory.exists_frobLab hf ℓ hd
  obtain ⟨σ, 𝔓, h𝔓, hp𝔓, -, -⟩ := GaloisGroups.E2E.NumberTheoryProg.frob_of_frobLab ℓ hπG hπfr
  haveI := h𝔓
  haveI := GaloisGroups.E2E.NumberTheoryProg.isMaximal_quot hf 𝔓 hp𝔓
  haveI : CharP (rootRing f ⧸ 𝔓) p := GaloisGroups.E2E.NumberTheoryProg.charP_quot 𝔓 hp𝔓
  letI : Algebra (ZMod p) (rootRing f ⧸ 𝔓) := (ZMod.castHom (dvd_refl p) _).toAlgebra
  obtain ⟨φ, ℓ', -, hcomp⟩ := GaloisGroups.E2E.NumberTheoryProg.exists_compat hf ℓ hd 𝔓 hp𝔓 hR
  exact ⟨φ, ℓ', hcomp⟩
set_option maxHeartbeats 800000 in
/-- **Good-Prime Existence of `g3CoordP`**: for ANY valid `G3Model` and ANY prime `p ∤ f.discr`
with `p ∉ R2c.discr.natAbs.primeFactors`, `g3CoordP` returns `some ιp`. -/
theorem g3CoordP_good {O : GOracle} (hLit : Literature)
    {f : ℤ[X]} (hf : f.Monic) {ℓ : Labelling f} {model : G3Model f.natDegree}
    (hV : G3Model.Valid ℓ model)
    {c : ℕ} {R2c : ℤ[X]} {edgeFs : List ℤ[X]}
    (hRm : R2c.Monic) (hdiscr : R2c.discr ≠ 0) (hdeg_pos : 0 < R2c.natDegree)
    (hRsplit : R2c.map (Int.castRingHom ℂ) = ∏ x : Fin 2 ↪ Fin f.natDegree, (X - C (OuterSubs.tupleValC 2 ℓ c x)))
    (hcard : (R2c.aroots (rootRing f)).card = R2c.natDegree)
    (hdvd : ∀ h ∈ edgeFs, h ∣ R2c)
    (hedge : ∀ x : Fin 2 ↪ Fin f.natDegree,
      (∃ h ∈ edgeFs, aeval (exprVal ℓ (tupleExpr c x)) h = 0) ↔
        model.e1Graph.adj (Fin.cast (by
          obtain ⟨_, _, _, _, V⟩ := hV; exact V.hΓ_N.symm) (x ⟨0, by omega⟩))
          (Fin.cast (by obtain ⟨_, _, _, _, V⟩ := hV; exact V.hΓ_N.symm) (x ⟨1, by omega⟩)) = true)
    (p : ℕ) [hp : Fact p.Prime] (hpS : p ∉ R2c.discr.natAbs.primeFactors)
    (hd : ¬ (p : ℤ) ∣ f.discr) (mPoly : ℤ[X]) (R : List ℤ[X]) (hR : ResRootsOK f p mPoly R) :
    ∃ ιp, (g3CoordP f model c R2c edgeFs p mPoly R).run O = some ιp := by
  classical
  obtain ⟨hmp, σ, ι, ιStar, V⟩ := hV
  letI : NeZero (model.kd + 3) := ⟨by have := V.hd9; omega⟩
  letI : NeZero model.M := ⟨Nat.ne_of_gt model.hM⟩
  letI : Fintype (GaloisField model.p model.e) := Fintype.ofFinite _
  -- Obtain a residue-compatible labelling `(φ, ℓ')` at `(p, mPoly, R)`!
  obtain ⟨φ, ℓ', hcomp⟩ := exists_residueCompatibleLocal hf ℓ hd hR
  have hdisc : ¬ (p : ℤ) ∣ R2c.discr :=
    OuterSubs.not_dvd_discr_of_not_mem_primeFactors hp.out hdiscr hpS
  have hsep : sepModB (coeffs R2c) p = true := (sepModB_iff hRm hdeg_pos p).2 hdisc
  have hRlen : (R.length == f.natDegree) = true := beq_iff_eq.2 hR.2.2.1
  set Γp := g3ResGraph f.natDegree p c mPoly R edgeFs
  have hΓ_iso : ∀ u v : Fin f.natDegree,
      model.e1Graph.adj (Fin.cast V.hΓ_N.symm (relab ℓ' ℓ u)) (Fin.cast V.hΓ_N.symm (relab ℓ' ℓ v)) =
      Γp.adj u v :=
    g3ResGraph_iso hR hcomp V.hΓ_N V.hΓ_irr hRm hRsplit hcard hdisc hdvd hedge
  have hΓ_iso_inv : ∀ u v : Fin f.natDegree,
      Γp.adj (relab ℓ ℓ' u) (relab ℓ ℓ' v) =
      model.e1Graph.adj (Fin.cast V.hΓ_N.symm u) (Fin.cast V.hΓ_N.symm v) := fun u v => by
    have h := (hΓ_iso (relab ℓ ℓ' u) (relab ℓ ℓ' v)).symm
    have h1 : relab ℓ' ℓ (relab ℓ ℓ' u) = u := by change (relab ℓ' ℓ * (relab ℓ' ℓ)⁻¹) u = u; simp
    have h2 : relab ℓ' ℓ (relab ℓ ℓ' v) = v := by change (relab ℓ' ℓ * (relab ℓ' ℓ)⁻¹) v = v; simp
    rwa [h1, h2] at h
  obtain ⟨cMin, hDm⟩ := V.hΓ_extract
  set Dm : FlagKData f.natDegree := ⟨model.M, model.hM, model.k, model.B_PG, model.B_PGstar, model.incPG, model.linePG, cMin⟩
  obtain ⟨Dp, hDp⟩ := flagKExtractPure_isSome_of_iso V.hΓ_N rfl (relab ℓ ℓ') hΓ_iso_inv hDm
  obtain ⟨hM_eq, sw, e1', e2', hB1, hB2, hinc_eq⟩ :=
    flagKExtractPure_equivariant (n := f.natDegree) (Γ₁ := Γp) (Γ₂ := model.e1Graph) (D₁ := Dp) (D₂ := Dm) rfl V.hΓ_N (relab ℓ' ℓ) hΓ_iso hDp hDm
  have hM : Dp.M = model.M := hM_eq
  let eM : Fin model.M ≃ Fin Dp.M := finCongr hM.symm
  let e1 : Perm (Fin model.M) := eM.trans e1'
  let e2 : Perm (Fin model.M) := eM.trans e2'
  let dE : Perm (Fin model.M) := ι.trans ιStar.symm
  have hdE_eq : ∀ P, dE P = model.dualBij P := fun P => ιStar.injective (by simp [dE, V.hDualBij])
  set incPGR : Fin model.M → Fin model.M → Bool := fun P Q => Dp.incPG (eM P) (eM Q)
  set linePGR : Fin model.M → Fin model.M → Fin model.M → Bool := fun x y z => Dp.linePG (eM x) (eM y) (eM z)
  set Fc := gFrame model.linePG model.kd
  set Fr := gFrame linePGR model.kd
  -- Build the line isomorphism `ψr : Fin model.M ≃ ℙ K (Fin d → K)` for `linePGR`!
  let γ1 : Perm (Fin model.M) := if sw then e1.trans dE.symm else e1
  let γ2 : Perm (Fin model.M) := if sw then e2.trans dE else e2
  have hγ_inc : ∀ P Q : Fin model.M, incPGR P Q = model.incPG (γ1 P) (γ2 Q) := fun P Q => by
    have h := hinc_eq (eM P) (eM Q)
    cases hsw : sw <;> simp only [γ1, γ2, incPGR, hsw, Bool.false_eq_true, ↓reduceIte, Equiv.trans_apply, Dm] at h ⊢
    · exact h.symm
    · rw [← h, Bool.eq_iff_iff, V.hIncPG, V.hIncPG]
      have h1 : ι (dE.symm (e1 P)) = ιStar (e1 P) := by simp [dE]
      have h2 : ιStar (dE (e2 Q)) = ι (e2 Q) := by simp [dE]
      rw [h1, h2, dotInc_symm_local]; rfl
  have hγ_line : ∀ x y z : Fin model.M, x ≠ y → (LR linePGR x y z ↔ LR model.linePG (γ1 x) (γ1 y) (γ1 z)) := by
    intro x y z hxy
    have hLr := flagKExtractPure_linePG_eq' hDp
    have hLc := flagKExtractPure_linePG_eq' hDm
    simp only [Dm] at hLc
    simp only [LR, linePGR, hLr, hLc, Dm, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
      List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      γ1.injective.ne_iff, eM.injective.ne_iff]
    refine and_congr_right fun _ => ?_
    constructor
    · intro hall Q
      obtain ⟨Q0, rfl⟩ := γ2.surjective Q
      rw [← hγ_inc, ← hγ_inc, ← hγ_inc]; exact hall (eM Q0)
    · intro hall Q
      obtain ⟨Q0, rfl⟩ := eM.surjective Q
      have := hall (γ2 Q0); rwa [← hγ_inc, ← hγ_inc, ← hγ_inc] at this
  let ψr : Fin model.M ≃ ℙ (GaloisField model.p model.e) (Fin (model.kd + 3) → GaloisField model.p model.e) :=
    γ1.trans ι
  have hψr : IsLineIso (LR linePGR) OnLine ψr := fun x y z hxy =>
    (hγ_line x y z hxy).trans (V.hLineIso (γ1 x) (γ1 y) (γ1 z) (γ1.injective.ne hxy))
  -- Apply the `CoordGoodP2` recipe to obtain `φT` and `πPG = coordComp` preserving `LR`!
  have hfrC := GaloisGroups.E2E.Geometry.isFrame_greedy (Lb := model.linePG) (k := model.kd) V.hLineIso
  have hyfC := GaloisGroups.E2E.Geometry.thirdPts_yfC (Lb := model.linePG) (k := model.kd) V.hLineIso
  obtain ⟨σc, ιc, Dc, -, -, -⟩ := OuterSubs.exists_pdata_line (Lb := model.linePG) (F := Fc) (k := model.kd) V.hLineIso hfrC hyfC
  have hfrR := GaloisGroups.E2E.Geometry.isFrame_greedy (Lb := linePGR) (k := model.kd) hψr
  have hyfR := GaloisGroups.E2E.Geometry.thirdPts_yfC (Lb := linePGR) (k := model.kd) hψr
  obtain ⟨σr, ιr, Dr, hιr, -, -⟩ := OuterSubs.exists_pdata_line (Lb := linePGR) (F := Fr) (k := model.kd) hψr hfrR hyfR
  obtain ⟨φT, hφfind, hφiso⟩ := OuterSubs.findTableIso_exists_of_pdata Dc Dr
  have hσ' := OuterSubs.matchTableMap_isTableIso Dc Dr hφiso
  obtain ⟨ιc', Dc', -, -⟩ := GaloisGroups.E2E.Geometry.pdata_of_table (Lb := model.linePG) (F := Fc) (k := model.kd) ι V.hLineIso hfrC hyfC hσ'
  have hιc' : IsLineIso (LR model.linePG) OnLine ιc' := OuterSubs.pdata_isLineIso V.hLineIso Dc' hfrC hyfC
  set πPG := OuterSubs.coordComp model.linePG linePGR Fc Fr φT
  have hcomp_eq : ∀ x : Fin model.M, ιc' (πPG x) = ιr x := fun x =>
    OuterSubs.coordComp_proj_eq Dc' Dr
      (fun y hy => OuterSubs.matchTableMap_apply Dc Dr hφiso hy)
      (fun y hy => (hφiso.2.2 y hy y hy).1.1.1) x
  have hπPG_line : ∀ x y z : Fin model.M, x ≠ y → (LR linePGR x y z ↔ LR model.linePG (πPG x) (πPG y) (πPG z)) := by
    intro x y z hxy
    calc LR linePGR x y z ↔ OnLine (ιr x) (ιr y) (ιr z) := hιr x y z hxy
      _ ↔ OnLine (ιc' (πPG x)) (ιc' (πPG y)) (ιc' (πPG z)) := by rw [hcomp_eq, hcomp_eq, hcomp_eq]
      _ ↔ LR model.linePG (πPG x) (πPG y) (πPG z) := (hιc' (πPG x) (πPG y) (πPG z) (πPG.injective.ne hxy)).symm
  -- By FTPG on `α := γ1.symm.trans πPG`, get `h ∈ GammaL` so `liftPG2MBetween?` succeeds!
  let α : Perm (Fin model.M) := γ1.symm.trans πPG
  have hα_line : ∀ x y z : Fin model.M, x ≠ y → (LR model.linePG x y z ↔ LR model.linePG (α x) (α y) (α z)) := by
    intro x y z hxy
    have h1 := (hγ_line (γ1.symm x) (γ1.symm y) (γ1.symm z) (γ1.symm.injective.ne hxy)).symm
    simp only [Equiv.apply_symm_apply] at h1
    exact h1.trans (hπPG_line (γ1.symm x) (γ1.symm y) (γ1.symm z) (γ1.symm.injective.ne hxy))
  have hPG := OuterSubs.permCongr_mem_pgammaL (by have := V.hd9; omega) hLit V.hLineIso hα_line
  rw [PGammaL_eq_range] at hPG
  obtain ⟨h, hh⟩ := hPG
  have hP_act : ∀ P : Fin model.M, ι (α P) = projHom _ _ h (ι P) := fun P => by
    have := congrFun (congrArg DFunLike.coe hh) (ι P); simpa [Equiv.permCongr_apply] using this.symm
  let β : Perm (Fin model.M) := ιStar.symm.permCongr (projHom _ _ (dualGammaL h))
  let qExp : Perm (Fin model.M) := γ2.trans β
  have hqExp_inc : ∀ P Q : Fin model.M, model.incPG (πPG P) (qExp Q) = incPGR P Q := fun P Q => by
    rw [hγ_inc P Q, Bool.eq_iff_iff, V.hIncPG, V.hIncPG]
    have h1 : ι (πPG P) = projHom _ _ h (ι (γ1 P)) := by simpa [α] using hP_act (γ1 P)
    have h2 : ιStar (qExp Q) = projHom _ _ (dualGammaL h) (ιStar (γ2 Q)) := by simp [qExp, β, Equiv.permCongr_apply]
    rw [h1, h2, dotInc_dualGammaL_local]
  have hpushQ_eq : ∀ Q : Fin model.M,
      ((List.finRange model.M).find? fun Q' => (List.finRange model.M).all fun P => model.incPG (πPG P) Q' == incPGR P Q) =
      some (qExp Q) := fun Q => by
    rcases hf : (List.finRange model.M).find? fun Q' =>
        (List.finRange model.M).all fun P => model.incPG (πPG P) Q' == incPGR P Q with _ | Q'
    · exfalso
      exact (List.find?_eq_none.1 hf (qExp Q) (List.mem_finRange _))
        (List.all_eq_true.2 fun P _ => beq_iff_eq.2 (hqExp_inc P Q))
    · congr 1; apply ιStar.injective; apply dotInc_ext_right; intro X
      obtain ⟨P, rfl⟩ := (πPG.trans ι).surjective X
      have hs := List.all_eq_true.1 (List.find?_some (p := fun Q' =>
        (List.finRange model.M).all fun P => model.incPG (πPG P) Q' == incPGR P Q) hf)
      change dotInc (ι (πPG P)) (ιStar Q') ↔ dotInc (ι (πPG P)) (ιStar (qExp Q))
      rw [← V.hIncPG, ← V.hIncPG, beq_iff_eq.1 (hs P (List.mem_finRange P)), hqExp_inc P Q]
  have hl2_some : ∃ π2M : Perm (Fin (2 * model.M)),
      liftPG2MBetween? incPGR model.incPG πPG = some π2M ∧
      (∀ P, π2M (inl2M model.M P) = inl2M model.M (πPG P)) ∧
      (∀ Q, π2M (inr2M model.M Q) = inr2M model.M (qExp Q)) := by
    have hnot_none : ((List.finRange model.M).map fun Q =>
        (List.finRange model.M).find? fun Q' => (List.finRange model.M).all fun P => model.incPG (πPG P) Q' == incPGR P Q).any Option.isNone = false := by
      rw [List.any_eq_false]; rintro o ho hoN
      obtain ⟨Q, -, rfl⟩ := List.mem_map.1 ho; rw [hpushQ_eq Q] at hoN; simp at hoN
    have hqFn_eq : (fun Q => ((List.finRange model.M).find? fun Q' =>
        (List.finRange model.M).all fun P => model.incPG (πPG P) Q' == incPGR P Q).getD Q) = qExp := by
      funext Q; simp [hpushQ_eq Q]
    have hnd : ((List.finRange model.M).map qExp).Nodup :=
      (List.nodup_finRange model.M).map qExp.injective
    let qFn : Fin model.M → Fin model.M := fun Q =>
      ((List.finRange model.M).find? fun Q' => (List.finRange model.M).all fun P =>
        model.incPG (πPG P) Q' == incPGR P Q).getD Q
    have hqFn_eq : qFn = qExp := by
      funext Q; simp [qFn, hpushQ_eq Q]
    let π2M0 : Perm (Fin (2 * model.M)) :=
      permOfFun fun j : Fin (2 * model.M) =>
        if h : j.1 < model.M then inl2M model.M (πPG ⟨j.1, h⟩)
        else inr2M model.M (qFn ⟨j.1 - model.M, by omega⟩)
    refine ⟨π2M0, ?_, ?_, ?_⟩
    · unfold liftPG2MBetween?; dsimp only
      rw [ite_eq_right (by simp [hnot_none])]
      have hnd' : (List.map (fun Q => ((List.finRange model.M).find? fun Q' =>
          (List.finRange model.M).all fun P => model.incPG (πPG P) Q' == incPGR P Q).getD Q)
          (List.finRange model.M)).Nodup := by
        have h : (List.map qFn (List.finRange model.M)).Nodup := by rwa [hqFn_eq]
        simpa [qFn] using h
      rw [ite_eq_left hnd']
    · intro P; dsimp only [π2M0]; rw [permOfFun_apply (by
        intro a b hab
        by_cases ha : a.1 < model.M <;> by_cases hb : b.1 < model.M <;> simp only [ha, hb, ↓reduceDIte] at hab
        · have h1 : πPG ⟨a.1, ha⟩ = πPG ⟨b.1, hb⟩ := by
            apply Fin.ext
            simpa [inl2M] using congrArg Fin.val hab
          have h2 : (⟨a.1, ha⟩ : Fin model.M) = ⟨b.1, hb⟩ := πPG.injective h1
          exact Fin.ext (by simpa using congrArg Fin.val h2)
        · exfalso; have := congrArg Fin.val hab; dsimp [inl2M, inr2M] at this; have := (πPG ⟨a.1, ha⟩).2; omega
        · exfalso; have := congrArg Fin.val hab; dsimp [inl2M, inr2M] at this; have := (πPG ⟨b.1, hb⟩).2; omega
        · have hv := congrArg Fin.val hab
          dsimp [inr2M] at hv
          rw [hqFn_eq] at hv
          have hq : qExp ⟨a.1 - model.M, by omega⟩ = qExp ⟨b.1 - model.M, by omega⟩ := by
            apply Fin.ext
            omega
          have hq2 := qExp.injective hq
          have hval : a.1 - model.M = b.1 - model.M := by simpa using congrArg Fin.val hq2
          omega)]
      dsimp only [inl2M]
      apply Fin.ext
      simp [P.2]
    · intro Q; dsimp only [π2M0]; rw [permOfFun_apply (by
        intro a b hab
        by_cases ha : a.1 < model.M <;> by_cases hb : b.1 < model.M <;> simp only [ha, hb, ↓reduceDIte] at hab
        · have h1 : πPG ⟨a.1, ha⟩ = πPG ⟨b.1, hb⟩ := by
            apply Fin.ext
            simpa [inl2M] using congrArg Fin.val hab
          have h2 : (⟨a.1, ha⟩ : Fin model.M) = ⟨b.1, hb⟩ := πPG.injective h1
          exact Fin.ext (by simpa using congrArg Fin.val h2)
        · exfalso; have := congrArg Fin.val hab; dsimp [inl2M, inr2M] at this; have := (πPG ⟨a.1, ha⟩).2; omega
        · exfalso; have := congrArg Fin.val hab; dsimp [inl2M, inr2M] at this; have := (πPG ⟨b.1, hb⟩).2; omega
        · have hv := congrArg Fin.val hab
          dsimp [inr2M] at hv
          rw [hqFn_eq] at hv
          have hq : qExp ⟨a.1 - model.M, by omega⟩ = qExp ⟨b.1 - model.M, by omega⟩ := by
            apply Fin.ext
            omega
          have hq2 := qExp.injective hq
          have hval : a.1 - model.M = b.1 - model.M := by simpa using congrArg Fin.val hq2
          omega)]
      dsimp only [inr2M]
      by_cases h : model.M + Q.1 < model.M
      · omega
      · simp only [h, ↓reduceDIte]
        congr 1
        have h1 : (⟨model.M + Q.1 - model.M, by have := Q.2; omega⟩ : Fin model.M) = Q := by
          apply Fin.ext
          show model.M + Q.1 - model.M = Q.1
          omega
        rw [h1]
        have hq := congrArg Fin.val (congrFun hqFn_eq Q)
        omega
  obtain ⟨π2M, hl2, hπ2_L, hπ2_R⟩ := hl2_some
  -- Build the witness permutation `ι0 : Perm (Fin f.natDegree)` realizing `σ_target` on `incR → model.inc`!
  obtain ⟨g_h, hg_h_Ap, hg_hP, hg_hQ⟩ := V.hPGammaL_surj h
  let g_wit : Perm (Fin f.natDegree) := if sw then model.γPerm * g_h * model.γPerm else g_h
  have hg_wit_A : g_wit ∈ genGroup model.aGens := by
    have h1 := V.hAp_le_A hg_h_Ap
    cases sw <;> simp only [g_wit, Bool.false_eq_true, ↓reduceIte]
    · exact h1
    · exact (genGroup model.aGens).mul_mem ((genGroup model.aGens).mul_mem V.hγ_mem h1) V.hγ_mem
  let σ_target : Perm (Fin (2 * model.M)) := if sw then dualSwap2M model.dualBij * π2M else π2M
  let ι0 : Perm (Fin f.natDegree) := g_wit * relab ℓ' ℓ
  set incR : Fin f.natDegree → List (Fin (2 * model.M)) :=
    fun r => (Dp.inc r).map (finCongr (by omega : 2 * Dp.M = 2 * model.M))
  -- Prove `∀ r, canonFinList (model.inc (ι0 r)) = canonFinList ((incR r).map σ_target)`!
  have hι0_inc : ∀ r : Fin f.natDegree,
      canonFinList (model.inc (ι0 r)) = canonFinList ((incR r).map σ_target) := by
    let B_R : Fin (2 * model.M) → List (Fin f.natDegree) := fun j =>
      Dp.B_all (finCongr (by omega : 2 * model.M = 2 * Dp.M) j)
    have hbij : Function.Bijective model.dualBij := by
      have : model.dualBij = dE := funext fun P => (hdE_eq P).symm; rw [this]; exact dE.bijective
    have hdualSwap_L : ∀ P, dualSwap2M model.dualBij (inl2M model.M P) = inr2M model.M (dE P) := fun P => by
      rw [(dualSwap2M_spec hbij).1 P, hdE_eq]
    have hdualSwap_R : ∀ Q, dualSwap2M model.dualBij (inr2M model.M Q) = inl2M model.M (dE.symm Q) := fun Q => by
      rw [(dualSwap2M_spec hbij).2.1 Q]; apply congrArg (inl2M model.M)
      apply dE.injective; rw [Equiv.apply_symm_apply, hdE_eq]
      exact (dualSwap2M_spec hbij).2.2.1 Q
    have hdE_symm : ∀ Q, dE.symm Q = model.dualBijInv Q := fun Q => by
      apply dE.injective; rw [Equiv.apply_symm_apply, hdE_eq]
      unfold G3Model.dualBijInv
      rcases hf : (List.finRange model.M).find? fun P => model.dualBij P == Q with _ | P
      · exfalso; obtain ⟨P, hP⟩ := hbij.2 Q
        exact (List.find?_eq_none.1 hf P (List.mem_finRange P)) (beq_iff_eq.2 hP)
      · have h : model.dualBij P = Q := beq_iff_eq.1 (List.find?_some (p := fun P => model.dualBij P == Q) hf)
        simpa using h.symm
    have hact_mul : ∀ {x y : Perm (Fin f.natDegree)}, x ∈ genGroup model.aGens → y ∈ genGroup model.aGens →
        ∀ k, (model.B_all k).toFinset.map (x * y).toEmbedding =
          (model.B_all (permOnSubsetFamily model.B_all x (permOnSubsetFamily model.B_all y k))).toFinset := by
      intro x y hx hy k
      have hc : (model.B_all k).toFinset.map (x * y).toEmbedding =
          ((model.B_all k).toFinset.map y.toEmbedding).map x.toEmbedding := by rw [Finset.map_map]; rfl
      rw [hc, permOnSubsetFamily_apply V.hA_sub hy k, permOnSubsetFamily_apply V.hA_sub hx]
    have hB_map : ∀ j : Fin (2 * model.M),
        (B_R j).toFinset.map ι0.toEmbedding = (model.B_all (σ_target j)).toFinset := by
      intro j
      have hc : (B_R j).toFinset.map ι0.toEmbedding =
          ((B_R j).toFinset.map (relab ℓ' ℓ).toEmbedding).map g_wit.toEmbedding := by
        rw [Finset.map_map]; rfl
      rw [hc]
      by_cases hj : j.1 < model.M
      · have hje : j = inl2M model.M ⟨j.1, hj⟩ := Fin.ext rfl
        set P := (⟨j.1, hj⟩ : Fin model.M); rw [hje]
        have h1 : B_R (inl2M model.M P) = Dp.B_all (inl2M Dp.M (eM P)) := by simp [B_R, inl2M, eM]
        rw [h1, hB1 (eM P)]
        have hDmB : Dm.B_all = model.B_all := by
          funext j'
          simp [FlagKData.B_all, G3Model.B_all, Dm]
        rw [hDmB]
        cases hsw : sw <;> simp only [g_wit, σ_target, hsw, Bool.false_eq_true, ↓reduceIte]
        · rw [permOnSubsetFamily_apply V.hA_sub (V.hAp_le_A hg_h_Ap), hg_hP, hπ2_L]
          have : ι.symm (projHom _ _ h (ι (e1 P))) = πPG P := by
            rw [← hP_act (e1 P), Equiv.symm_apply_apply]; simp [α, γ1, hsw]
          exact congrArg (fun x => (model.B_all (inl2M model.M x)).toFinset) this
        · rw [hact_mul ((genGroup model.aGens).mul_mem V.hγ_mem (V.hAp_le_A hg_h_Ap)) V.hγ_mem,
            V.hγ_act.2, ← hdE_symm,
            ← permOnSubsetFamily_apply V.hA_sub ((genGroup model.aGens).mul_mem V.hγ_mem (V.hAp_le_A hg_h_Ap)),
            hact_mul V.hγ_mem (V.hAp_le_A hg_h_Ap), hg_hP, V.hγ_act.1, ← hdE_eq, Perm.mul_apply, hπ2_L, hdualSwap_L]
          have : ι.symm (projHom _ _ h (ι (dE.symm (e1 P)))) = πPG P := by
            rw [← hP_act (dE.symm (e1 P)), Equiv.symm_apply_apply]; simp [α, γ1, hsw]
          exact congrArg (fun x => (model.B_all (inr2M model.M (dE x))).toFinset) this
      · have hje : j = inr2M model.M ⟨j.1 - model.M, by omega⟩ := Fin.ext (by dsimp [inr2M]; omega)
        set Q := (⟨j.1 - model.M, by omega⟩ : Fin model.M); rw [hje]
        have h1 : B_R (inr2M model.M Q) = Dp.B_all (inr2M Dp.M (eM Q)) := by
          simp only [B_R, inr2M, eM, finCongr_apply, Fin.cast_mk]; congr 1; apply Fin.ext; dsimp; omega
        rw [h1, hB2 (eM Q)]
        have hDmB : Dm.B_all = model.B_all := by
          funext j'
          simp [FlagKData.B_all, G3Model.B_all, Dm]
        rw [hDmB]
        cases hsw : sw <;> simp only [g_wit, σ_target, hsw, Bool.false_eq_true, ↓reduceIte]
        · rw [permOnSubsetFamily_apply V.hA_sub (V.hAp_le_A hg_h_Ap), hg_hQ, hπ2_R]
          simp [qExp, β, γ2, e2, e1, Equiv.trans_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply, hsw]
        · rw [hact_mul ((genGroup model.aGens).mul_mem V.hγ_mem (V.hAp_le_A hg_h_Ap)) V.hγ_mem,
            V.hγ_act.1, ← hdE_eq,
            ← permOnSubsetFamily_apply V.hA_sub ((genGroup model.aGens).mul_mem V.hγ_mem (V.hAp_le_A hg_h_Ap)),
            hact_mul V.hγ_mem (V.hAp_le_A hg_h_Ap), hg_hQ, V.hγ_act.2, ← hdE_symm, Perm.mul_apply, hπ2_R, hdualSwap_R]
          simp [qExp, β, γ2, e2, e1, Equiv.trans_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply, hsw]
    intro r; unfold canonFinList; congr 1; funext k
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    obtain ⟨j, rfl⟩ := σ_target.surjective k
    have hmem := congrArg (ι0 r ∈ ·) (hB_map j)
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.apply_eq_iff_eq, exists_eq_right,
      List.mem_toFinset] at hmem
    simp only [G3Model.inc, incR, FlagKData.inc, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, List.mem_map, Equiv.apply_eq_iff_eq, exists_eq_right]
    rw [← hmem]
    constructor
    · intro hr; refine ⟨finCongr (by omega : 2 * model.M = 2 * Dp.M) j, hr, by simp⟩
    · rintro ⟨j0, hj0, hj0eq⟩
      have : j0 = finCongr (by omega : 2 * model.M = 2 * Dp.M) j := by
        apply (finCongr (by omega : 2 * Dp.M = 2 * model.M)).injective; simpa using hj0eq
      rw [this] at hj0
      simpa [B_R] using hj0
  -- Hence `liftPermBetweenInc? incR model.inc σ_target = some ι0`!
  have hlift_target : liftPermBetweenInc? incR model.inc σ_target = some ι0 := by
    have hfind : ∀ r : Fin f.natDegree,
        ((List.finRange f.natDegree).find? fun r' => canonFinList (model.inc r') == canonFinList ((incR r).map σ_target)) =
        some (ι0 r) := fun r => by
      rcases hf : (List.finRange f.natDegree).find? fun r' =>
          canonFinList (model.inc r') == canonFinList ((incR r).map σ_target) with _ | r'
      · exfalso
        exact (List.find?_eq_none.1 hf (ι0 r) (List.mem_finRange _)) (beq_iff_eq.2 (hι0_inc r))
      · congr 1
        have hnd := (List.nodup_map_iff_inj_on (List.nodup_finRange f.natDegree)).1 V.hInc_nd
        exact hnd r' (List.mem_finRange _) (ι0 r) (List.mem_finRange _)
          ((beq_iff_eq.1 (List.find?_some (p := fun r' => canonFinList (model.inc r') == canonFinList ((incR r).map σ_target)) hf)).trans (hι0_inc r).symm)
    have hany : ((List.finRange f.natDegree).map fun r =>
        (List.finRange f.natDegree).find? fun r' => canonFinList (model.inc r') == canonFinList ((incR r).map σ_target)).any Option.isNone = false := by
      rw [List.any_eq_false]; rintro o ho hoN
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 ho; rw [hfind r] at hoN; simp at hoN
    have hfEq : (fun r => ((List.finRange f.natDegree).find? fun r' =>
        canonFinList (model.inc r') == canonFinList ((incR r).map σ_target)).getD r) = ι0 := by
      funext r; simp [hfind r]
    unfold liftPermBetweenInc?; dsimp only
    rw [ite_eq_right (by simp [hany]), hfEq, ite_eq_left ((List.nodup_finRange _).map ι0.injective)]
    congr 1; ext r; rw [permOfFun_apply ι0.injective]
  -- Finish `g3CoordP`!
  unfold g3CoordP; dsimp only
  rw [ite_eq_right (by simp [hsep, hRlen]), hDp]; dsimp only
  rw [dite_eq_left hM, hφfind]; dsimp only
  rw [hl2]; dsimp only
  cases hsw : sw <;> simp only [σ_target, hsw, Bool.false_eq_true, ↓reduceIte] at hlift_target
  · rw [hlift_target]; exact ⟨ι0, rfl⟩
  · cases htry : liftPermBetweenInc? incR model.inc π2M with
    | some ι' => exact ⟨ι', rfl⟩
    | none => rw [hlift_target]; exact ⟨ι0, rfl⟩

/-- `g3CoordP` makes ZERO oracle queries! -/
theorem g3CoordP_cost (O : GOracle) (f : ℤ[X]) (model : G3Model f.natDegree)
    (c : ℕ) (R2c : ℤ[X]) (edgeFs : List ℤ[X]) (p : ℕ) (mPoly : ℤ[X]) (R : List ℤ[X]) :
    (g3CoordP f model c R2c edgeFs p mPoly R).cost O = 0 := by
  unfold g3CoordP
  dsimp only
  split_ifs
  · rfl
  · cases flagKExtractPure f.natDegree _ with
    | none => rfl
    | some Dp =>
      dsimp only
      split_ifs
      · cases OuterSubs.findTableIso _ _ _ _ _ _ _ _ _ _ with
        | none => rfl
        | some φ =>
          dsimp only
          cases liftPG2MBetween? _ _ _ with
          | none => rfl
          | some π2M =>
            dsimp only
            cases liftPermBetweenInc? _ _ π2M <;> rfl
      · rfl

end Specs

end GaloisGroups.E2E.Primitive
