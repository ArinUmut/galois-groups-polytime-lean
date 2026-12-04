import GaloisGroups.E2E.Primitive.CartProdCore
import GaloisGroups.E2E.Primitive.SymPolyNF
import GaloisGroups.E2E.Primitive.PhaseC_HA.SharedK0

set_option autoImplicit false

/-!
# Coordinate-Field Tower Base (`CartProdCore.CoordTowerBase`)

Shared resolvent-factor-orbit engine (`resFactorWithOrbitsP`, `firstSomeLabResP`) and
coordinate-field tower base (`CoordTowerData`, `buildCoordTowerBaseP`) for a product-action
decomposition `Fin n ≃ (Fin l → Fin m)`.
-/

namespace GaloisGroups.E2E.Primitive.CartProdCore

open Polynomial Equiv
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

/-! ## Section 1: Computable Definitions -/

section ComputableDefs

def castFin? (N : ℕ) {M : ℕ} (x : Fin M) : Option (Fin N) :=
  if h : x.1 < N then some ⟨x.1, h⟩ else none

/-- Factor monic separable `H` with labelled approximations `b`, returning `(factor, orbit)` pairs.
Uncharged local steps: `filterMap` and casts (charged via `stepsLinP`). -/
def resFactorWithOrbitsP (H : ℤ[X]) (b : List (ℚ × ℚ)) (N : ℕ) :
    GProg (List (ℤ[X] × List (Fin N))) := do
  let F ← Core.factorQP H
  F.mapM fun h => do
    let rs ← Core.approxP h (Core.sepPrec H)
    let idxs ← rs.mapM fun r => Core.matchLabelP H b r
    stepsLinP (rs.length + 1)
    pure (h, (idxs.filterMap id).filterMap (castFin? N))

/-- Shared search over `cands` invoking `labResFastP`.
Uncharged local steps: candidate dispatch and SLP construction (`stepBudget` via `stepsLinP`). -/
def firstSomeLabResP {α : Type} (f : ℤ[X]) (a : List (ℚ × ℚ)) (N stepBudget : ℕ)
    (cands : List α) (E : α → Fin N → SLP f.natDegree) :
    GProg (Option (α × ℤ[X] × List (ℚ × ℚ))) :=
  firstSomeM (fun x => do
    stepsLinP stepBudget
    let res ← labResFastP f a N (E x)
    pure (res.map fun hb => (x, hb.1, hb.2))) cands

def coordFiber {n : ℕ} (cand : CartProdCand n) (c : Fin cand.l) (x : Fin cand.m) : List (Fin n) :=
  (List.finRange n).filter fun u => decide (cand.coord u c = x)

def coordFiberE {n : ℕ} (cand : CartProdCand n) (c₀ : ℤ) (c : Fin cand.l) (x : Fin cand.m) : SExpr n :=
  SExpr.prodE ((coordFiber cand c x).map fun u => SExpr.sub (.const c₀) (.var u))

def coordFiberSLP {n : ℕ} (cand : CartProdCand n) (c₀ : ℤ) (c : Fin cand.l) (x : Fin cand.m) : SLP n :=
  (coordFiberE cand c₀ c x).toSLP

def coordTopE {n : ℕ} (cand : CartProdCand n) (c₀ c₁ : ℤ) (c : Fin cand.l) : SExpr n :=
  SExpr.prodE ((List.finRange cand.m).map fun x => SExpr.sub (.const c₁) (coordFiberE cand c₀ c x))

def coordTopSLP {n : ℕ} (cand : CartProdCand n) (c₀ c₁ : ℤ) (c : Fin cand.l) : SLP n :=
  (coordTopE cand c₀ c₁ c).toSLP

def coordRootRadius (g : ℤ[X]) : ℕ := (polySize g + 1) * g.natDegree ^ 2 + 1

def coordBlockEnum {n : ℕ} (cand : CartProdCand n) : Fin (cand.l * cand.m) ≃ Fin cand.l × Fin cand.m :=
  finProdFinEquiv.symm

def coordConjPairs {n : ℕ} (cand : CartProdCand n) (c₀ c₁ : ℤ) (c : Fin cand.l)
    (orb : List (Fin cand.l)) : List (SLP n × List (SLP n)) :=
  let mk : Fin cand.l → SLP n × List (SLP n) := fun c' =>
    (coordTopSLP cand c₀ c₁ c', (List.finRange cand.m).map fun x => coordFiberSLP cand c₀ c' x)
  mk c :: (orb.filter fun c' => decide (c' ≠ c)).map mk

/-- Coordinate-field tower base data for a Cartesian product candidate `cand`. -/
structure CoordTowerData (n : ℕ) (cand : CartProdCand n) where
  c₀ : ℤ
  c₁ : ℤ
  blockPoly : ℤ[X]
  blockApprox : List (ℚ × ℚ)
  topPoly : ℤ[X]
  topApprox : List (ℚ × ℚ)
  coordMinPoly : Fin cand.l → ℤ[X]
  coordOrbit : Fin cand.l → List (Fin cand.l)
  baseNF : Fin cand.l → NFData
  slicePoly : Fin cand.l → NFPoly
  sliceApprox : Fin cand.l → List (ℚ × ℚ)

def findFiberResP (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree) :
    GProg (Option (ℤ × ℤ[X] × List (ℚ × ℚ))) :=
  firstSomeLabResP f a (cand.l * cand.m) (cand.l * cand.m * (f.natDegree + 1) + 1)
    ((List.range ((cand.l * cand.m) ^ 2 * f.natDegree + 1)).map fun k => ((k + 1 : ℕ) : ℤ))
    fun c₀ idx => let p := coordBlockEnum cand idx; coordFiberSLP cand c₀ p.1 p.2

def findTopResP (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree) (c₀ : ℤ) :
    GProg (Option (ℤ × ℤ[X] × List (ℚ × ℚ))) :=
  firstSomeLabResP f a cand.l (cand.l * (f.natDegree + cand.m + 1) + 1)
    ((List.range (cand.l ^ 2 * cand.m + 1)).map fun k => ((k + 1 : ℕ) : ℤ))
    fun c₁ c => coordTopSLP cand c₀ c₁ c

/-- **Coordinate-field tower base builder (`buildCoordTowerBaseP`).**
Uncharged local steps: orbit lookup and assembling `coordConjPairs` (charged via `stepsLinP`). -/
def buildCoordTowerBaseP (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree) :
    GProg (Option (CoordTowerData f.natDegree cand)) := do
  match ← findFiberResP f a cand with
  | none => pure none
  | some (c₀, blockPoly, blockApprox) =>
    match ← findTopResP f a cand c₀ with
    | none => pure none
    | some (c₁, topPoly, topApprox) => do
      let facOrbs ← resFactorWithOrbitsP topPoly topApprox cand.l
      stepsLinP (cand.l * (facOrbs.length + 1) + cand.l * cand.l * (cand.m + 1) + 1)
      let findOrb : Fin cand.l → Option (ℤ[X] × List (Fin cand.l)) := fun c =>
        facOrbs.find? fun p => decide (c ∈ p.2)
      if hAll : ∀ c : Fin cand.l, (findOrb c).isSome then
        let coordMinPoly : Fin cand.l → ℤ[X] := fun c => ((findOrb c).get (hAll c)).1
        let coordOrbit : Fin cand.l → List (Fin cand.l) := fun c => ((findOrb c).get (hAll c)).2
        let nfList ← (List.finRange cand.l).mapM fun c => do
          let Vc := coordMinPoly c
          let cApp ← Core.labApproxP topPoly topApprox (Core.sepPrec Vc)
          pure (⟨Vc, cApp.getD c.1 (0, 0), coordRootRadius Vc⟩ : NFData)
        let baseNF : Fin cand.l → NFData := fun c => nfList.getD c.1 ⟨coordMinPoly c, (0, 0), 0⟩
        let sliceList ← (List.finRange cand.l).mapM fun c => do
          let conjPairs := coordConjPairs cand c₀ c₁ c (coordOrbit c)
          let h_c ← symPolyNFP f a (baseNF c) conjPairs
          let a_c ← PhaseC_HA.approxSLPRootsP f a (PhaseC_HA.symSepPrec f conjPairs)
            ((List.finRange cand.m).map fun x => coordFiberSLP cand c₀ c x)
          pure (h_c, a_c)
        let slicePoly : Fin cand.l → NFPoly := fun c => (sliceList.getD c.1 ([], [])).1
        let sliceApprox : Fin cand.l → List (ℚ × ℚ) := fun c => (sliceList.getD c.1 ([], [])).2
        pure (some ⟨c₀, c₁, blockPoly, blockApprox, topPoly, topApprox,
          coordMinPoly, coordOrbit, baseNF, slicePoly, sliceApprox⟩)
      else pure none

section ComputabilityChecks
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.castFin?
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.resFactorWithOrbitsP
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.firstSomeLabResP
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.coordFiber
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.coordFiberE
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.coordFiberSLP
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.coordTopE
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.coordTopSLP
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.coordRootRadius
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.coordBlockEnum
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.coordConjPairs
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.findFiberResP
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.findTopResP
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.buildCoordTowerBaseP
end ComputabilityChecks

end ComputableDefs

/-! ## Section 2: Group Definitions, Separation & Shared Engines -/

noncomputable section Proofs

local macro "polyB_auto" : tactic =>
  `(tactic| repeat first
    | assumption | exact polyB_id | exact polyB_const _
    | apply polyB_add | apply polyB_mul | apply polyB_pow | apply polyB_cbd)

section HelpersAndEngines

variable {O : GOracle}

/-- Component stabilizer group `H_c = G_{B_c}|_{Fin m} ≤ Sym(Fin m)`. -/
def coordCompGroup {n : ℕ} (cand : CartProdCand n) (G : Subgroup (Perm (Fin n)))
    (c : Fin cand.l) : Subgroup (Perm (Fin cand.m)) :=
  ((G.comap cand.wrToPerm).subgroupOf (Wr.stabCoord c)).map (Wr.compAt c)

theorem mem_coordCompGroup {n : ℕ} (cand : CartProdCand n) (G : Subgroup (Perm (Fin n)))
    (c : Fin cand.l) (σ : Perm (Fin cand.m)) :
    σ ∈ coordCompGroup cand G c ↔
      ∃ w : Wr cand.m cand.l, cand.wrToPerm w ∈ G ∧ w.right c = c ∧ w.left c = σ := by
  simp only [coordCompGroup, Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.mem_comap]
  exact ⟨fun ⟨⟨w, hrc⟩, hw, h⟩ => ⟨w, hw, hrc, h⟩, fun ⟨w, hw, hrc, h⟩ => ⟨⟨w, hrc⟩, hw, h⟩⟩

theorem cbd_mono {K a b : ℕ} (h : a ≤ b) : cbd K a ≤ cbd K b :=
  Nat.mul_le_mul_left K (Nat.pow_le_pow_left (by omega) K)

theorem polySize_ge_one (g : ℤ[X]) : 1 ≤ polySize g := by
  unfold polySize
  exact le_trans (by unfold bitLen; omega)
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.succ_pos _)))

theorem sum_map_le_of_forall {α : Type*} (L : List α) (f g : α → ℕ)
    (h : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

theorem cost_firstSomeM_le {α β : Type} (O : GOracle) (p : α → GProg (Option β))
    (l : List α) {c : ℕ} (hc : ∀ x ∈ l, (p x).cost O ≤ c) :
    (firstSomeM p l).cost O ≤ l.length * c := by
  induction l with
  | nil => simp [firstSomeM]
  | cons x xs ih =>
    simp only [firstSomeM, Prog.cost_bind, List.length_cons, Nat.succ_mul]
    have hx := hc x List.mem_cons_self
    cases (p x).run O with
    | some _ => simp only [Prog.cost_pure', add_zero]; omega
    | none => dsimp only; have := ih fun y hy => hc y (List.mem_cons_of_mem x hy); omega

theorem mul_le_pow_of_ge_two {l m : ℕ} (hl : 2 ≤ l) (hm : 2 ≤ m) : l * m ≤ m ^ l := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl; clear hl; rw [Nat.add_comm]
  induction k with
  | zero => calc (0 + 2) * m = 2 * m := by ring
      _ ≤ m * m := Nat.mul_le_mul_right m hm
      _ = m ^ (0 + 2) := by ring
  | succ k ih =>
    have h1 : m ≤ m ^ (k + 2) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < m by omega) (show 1 ≤ k + 2 by omega)
    calc (k + 1 + 2) * m = (k + 2) * m + m := by ring
      _ ≤ m ^ (k + 2) + m ^ (k + 2) := Nat.add_le_add ih h1
      _ = 2 * m ^ (k + 2) := by ring
      _ ≤ m * m ^ (k + 2) := Nat.mul_le_mul_right _ hm
      _ = m ^ (k + 1 + 2) := by ring

theorem cartProdCand_mul_le {n : ℕ} (cand : CartProdCand n) :
    cand.l * cand.m ≤ n ∧ cand.l ≤ n ∧ cand.m ≤ n := by
  have hlm : cand.l * cand.m ≤ n := (mul_le_pow_of_ge_two cand.hl cand.hm).trans cand.hpow.symm.le
  exact ⟨hlm, (Nat.le_mul_of_pos_right _ (by have := cand.hm; omega)).trans hlm,
    (Nat.le_mul_of_pos_left _ (by have := cand.hl; omega)).trans hlm⟩

theorem bitLen_le_natAbs_add_two (z : ℤ) : bitLen z ≤ z.natAbs + 2 := by
  unfold bitLen; have := Nat.size_le.2 (Nat.lt_two_pow_self (n := z.natAbs)); omega

theorem exists_nat_not_mem_finset (B : ℕ) (bad : Finset ℂ) (hbad : bad.card ≤ B) :
    ∃ r ∈ (List.range (B + 1)).map (fun k : ℕ => k + 1), (r : ℂ) ∉ bad := by
  classical
  let cands : List ℕ := (List.range (B + 1)).map fun k : ℕ => k + 1
  let candsC : Finset ℂ := (cands.map fun r : ℕ => (r : ℂ)).toFinset
  have hcard : candsC.card = B + 1 := by
    have hnd : (cands.map fun r : ℕ => (r : ℂ)).Nodup :=
      (List.nodup_range.map fun a b h => by omega).map fun a b h => Nat.cast_injective h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_map, List.length_range]
  have hex : ∃ w ∈ candsC, w ∉ bad := by
    by_contra h; push Not at h; have := Finset.card_le_card h; omega
  obtain ⟨w, hwC, hwbad⟩ := hex
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hwC)
  exact ⟨r, hr, hwbad⟩

theorem prod_sep_exists {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ι → Finset ℂ)
    (hS_inj : Function.Injective S) (D : ℕ) (hD : ∀ i, (S i).card ≤ D) :
    ∃ c ∈ (List.range (Fintype.card ι ^ 2 * D + 1)).map (fun k => ((k + 1 : ℕ) : ℤ)),
      Function.Injective fun i : ι => ∏ z ∈ S i, ((c : ℂ) - z) := by
  classical
  let P : ι → ℂ[X] := fun i => ∏ z ∈ S i, (X - C z)
  have hP_ne : ∀ i j : ι, i ≠ j → P i - P j ≠ 0 := fun i j hij h0 => by
    have hr := congrArg Polynomial.roots (sub_eq_zero.1 h0)
    have hms : ∀ k, (P k).roots = (S k).val := fun k => by
      dsimp only [P]; rw [Finset.prod_eq_multiset_prod]; exact roots_multiset_prod_X_sub_C (S k).val
    rw [hms i, hms j] at hr; exact hij (hS_inj (Finset.val_injective hr))
  let pairs : Finset (ι × ι) := Finset.univ.offDiag
  let bad : Finset ℂ := pairs.biUnion fun ij => (P ij.1 - P ij.2).roots.toFinset
  have hbad : bad.card ≤ Fintype.card ι ^ 2 * D := by
    have hdeg : ∀ i, (P i).natDegree ≤ D := fun i => by
      rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]; simpa using hD i
    calc bad.card ≤ ∑ ij ∈ pairs, ((P ij.1 - P ij.2).roots.toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _ij ∈ pairs, D := Finset.sum_le_sum fun ij _ =>
          (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
            ((natDegree_sub_le _ _).trans (max_le (hdeg ij.1) (hdeg ij.2))))
      _ = pairs.card * D := by simp
      _ ≤ (Fintype.card ι * Fintype.card ι) * D := Nat.mul_le_mul_right D ((Finset.card_le_univ _).trans (by simp))
      _ = Fintype.card ι ^ 2 * D := by ring
  obtain ⟨r, hr, hr_bad⟩ := exists_nat_not_mem_finset _ bad hbad
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
  refine ⟨((k + 1 : ℕ) : ℤ), List.mem_map.2 ⟨k, hk, rfl⟩, fun i j hij => ?_⟩
  by_contra hne
  have hroot : (((k + 1 : ℕ) : ℂ)) ∈ (P i - P j).roots := by
    rw [mem_roots (hP_ne i j hne), IsRoot, eval_sub]; simpa [P, eval_prod] using sub_eq_zero.2 hij
  exact hr_bad (Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩,
    Multiset.mem_toFinset.2 hroot⟩)

theorem resFactorWithOrbitsP_spec (hO : Level0Spec O)
    {f : ℤ[X]} {ℓ : Labelling f} {N : ℕ} {H : ℤ[X]} {b : List (ℚ × ℚ)}
    (E : Fin N → SLP f.natDegree) (act : Perm (Fin f.natDegree) → Fin N → Fin N)
    (heq : Core.Equivariant ℓ act fun j => (E j).toMvPolynomial)
    (hinj : Function.Injective fun j : Fin N => slpVal ℓ (E j))
    (hH : H.map (Int.castRingHom ℂ) = ∏ j : Fin N, (X - C (slpVal ℓ (E j))))
    (hb : ApproxLabels b fun j : Fin N => slpVal ℓ (E j)) :
    let res := (resFactorWithOrbitsP H b N).run O
    (∀ p ∈ res, p.1.Monic ∧ Irreducible p.1 ∧ p.1 ∣ H ∧ p.2.Nodup ∧ p.2.length = p.1.natDegree ∧
      ∀ x : Fin N, x ∈ p.2 ↔ Polynomial.aeval (slpVal ℓ (E x)) p.1 = 0) ∧
    (∀ x : Fin N, ∃ p ∈ res, x ∈ p.2) ∧
    (∀ x y : Fin N, (∃ p ∈ res, x ∈ p.2 ∧ y ∈ p.2) ↔ ∃ π ∈ GalLab f ℓ, act π x = y) ∧
    (∀ p ∈ res, ∀ x ∈ p.2, ∀ y : Fin N, y ∈ p.2 ↔ ∃ π ∈ GalLab f ℓ, act π x = y) := by
  classical
  have hHm : H.Monic := monic_of_prod hH
  have hHs : (fQ H).Separable := separable_of_prod hinj hH
  have hdeg : H.natDegree = N := natDegree_of_prod hH
  let ℓH := labelOfProd hinj hH
  have hSep : Core.SepInput H b ℓH := ⟨hHm, hHs, labelledBy_of_approx hinj hH hb⟩
  obtain ⟨hF1, hF2⟩ := hO.lll H hHm
  set F := ansFactorQ O H
  set v : Fin N → ℂ := fun j => slpVal ℓ (E j)
  have hv_eq : ∀ j : Fin N, v j = exprVal ℓ (E j).toMvPolynomial := fun j => slpVal_eq_exprVal ℓ (E j)
  have hinj_ex : Function.Injective fun j : Fin N => exprVal ℓ (E j).toMvPolynomial := fun i j h =>
    hinj ((hv_eq i).trans (h.trans (hv_eq j).symm))
  have haevalH : ∀ z : ℂ, Polynomial.aeval z H = ∏ j : Fin N, (z - v j) := fun z => by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      show algebraMap ℤ ℂ = Int.castRingHom ℂ from RingHom.ext_int _ _, hH, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; rfl
  have hfactor : ∀ h ∈ F,
      let B := ((((Core.approxP h (Core.sepPrec H)).run O).map
        fun r => (Core.matchLabelP H b r).run O).filterMap id).filterMap (castFin? N)
      h.Monic ∧ Irreducible h ∧ h ∣ H ∧ B.Nodup ∧ B.length = h.natDegree ∧
      ∀ x : Fin N, x ∈ B ↔ Polynomial.aeval (v x) h = 0 := by
    intro h hh
    have hh_mon : h.Monic := (hF1 h hh).1; have hh_irr : Irreducible h := (hF1 h hh).2
    have hh_sep : (fQ h).Separable := (irreducible_map_rat hh_mon.isPrimitive hh_irr).separable
    have hdvd : h ∣ H := hF2 ▸ List.dvd_prod hh
    set rs := (Core.approxP h (Core.sepPrec H)).run O
    obtain ⟨e, he⟩ := hO.pan h (Core.sepPrec H) hh_mon hh_sep
    have hcard_rs : rs.length = h.natDegree := by
      have h1 := Fintype.card_congr e
      rw [Fintype.card_fin, Polynomial.card_rootSet_eq_natDegree hh_sep (IsAlgClosed.splits _), natDegree_fQ] at h1
      exact h1
    have hroot_of : ∀ idx : Fin rs.length, ∃ x : Fin N,
        (e idx : ℂ) = v x ∧ (Core.matchLabelP H b rs[idx]).run O = some ((finCongr hdeg).symm x) := by
      intro idx; set z : ℂ := (e idx : ℂ)
      have haev_h : Polynomial.aeval z h = 0 := by rw [← Core.aeval_fQ]; exact (Polynomial.mem_rootSet.1 (e idx).2).2
      have haev_H : Polynomial.aeval z H = 0 := by obtain ⟨q, hq⟩ := hdvd; rw [hq, map_mul, haev_h, zero_mul]
      rw [haevalH] at haev_H; obtain ⟨x, -, hx⟩ := Finset.prod_eq_zero_iff.1 haev_H
      have heq_vx : z = v x := sub_eq_zero.1 hx
      let j' : Fin H.natDegree := (finCongr hdeg).symm x
      have hj'val : (ℓH j' : ℂ) = z := by rw [labelOfProd_apply, Equiv.apply_symm_apply]; exact heq_vx.symm
      refine ⟨x, heq_vx, Core.matchLabel_spec' hO hSep rs[idx] j' fun k hkj' => ?_⟩
      have hdist : ‖toC rs[idx] - (ℓH j' : ℂ)‖ < (2 : ℝ) ^ (-((Core.sepPrec H : ℕ) : ℤ)) := by rw [hj'val]; exact he idx
      have hsep := Core.rootSep hHm hHs (ℓH j').2 (ℓH k).2 (fun h => hkj' (ℓH.injective (Subtype.ext h)).symm)
      set s : ℝ := ((2 : ℝ) ^ ((polySize H + 1) * H.natDegree ^ 2))⁻¹
      have hpow : (2 : ℝ) ^ (-((Core.sepPrec H : ℕ) : ℤ)) = s / 8 := by
        simp only [Core.sepPrec, s, zpow_neg, zpow_natCast, pow_add]; norm_num; ring
      rw [hpow] at hdist
      have hspos : 0 < s := by positivity
      linarith
    choose idxMap hidxVal hidxMatch using hroot_of
    have hidxMap_inj : Function.Injective idxMap := fun i j hij =>
      e.injective (Subtype.ext ((hidxVal i).trans ((congrArg v hij).trans (hidxVal j).symm)))
    have hB_eq : ((((Core.approxP h (Core.sepPrec H)).run O).map
        fun r => (Core.matchLabelP H b r).run O).filterMap id).filterMap (castFin? N) =
        (List.finRange rs.length).map idxMap := by
      have hrs : rs = (List.finRange rs.length).map fun idx => rs[idx] := List.ext_getElem (by simp) fun i _ _ => by simp
      conv_lhs => rw [show (Core.approxP h (Core.sepPrec H)).run O = rs from rfl, hrs]
      rw [List.map_map, List.filterMap_map]
      have h1 : (id ∘ (fun r => (Core.matchLabelP H b r).run O) ∘ fun idx : Fin rs.length => rs[idx]) =
          some ∘ fun idx => (finCongr hdeg).symm (idxMap idx) := funext fun idx => hidxMatch idx
      rw [h1, ← List.filterMap_map, List.filterMap_some, List.filterMap_map]
      have h2 : (castFin? N ∘ fun idx : Fin rs.length => (finCongr hdeg).symm (idxMap idx)) = some ∘ idxMap :=
        funext fun idx => by
          simp only [Function.comp_apply, castFin?]
          change (if h : (idxMap idx).1 < N then some ⟨(idxMap idx).1, h⟩ else none) = some (idxMap idx)
          rw [dite_eq_left (idxMap idx).2]
      rw [h2, ← List.filterMap_map, List.filterMap_some]
    refine ⟨hh_mon, hh_irr, hdvd, hB_eq ▸ (List.nodup_finRange _).map hidxMap_inj,
      by rw [hB_eq, List.length_map, List.length_finRange, hcard_rs], fun x => ?_⟩
    rw [hB_eq, List.mem_map]
    constructor
    · rintro ⟨idx, -, rfl⟩; rw [← hidxVal idx, ← Core.aeval_fQ]; exact (Polynomial.mem_rootSet.1 (e idx).2).2
    · intro hx
      have hx_mem : v x ∈ (fQ h).rootSet ℂ := Polynomial.mem_rootSet.2 ⟨(hh_mon.map _).ne_zero, by rw [Core.aeval_fQ]; exact hx⟩
      exact ⟨e.symm ⟨v x, hx_mem⟩, List.mem_finRange _, hinj ((hidxVal _).symm.trans (congrArg Subtype.val (e.apply_symm_apply _)))⟩
  have hres_eq : (resFactorWithOrbitsP H b N).run O = F.map fun h =>
      (h, ((((Core.approxP h (Core.sepPrec H)).run O).map
        fun r => (Core.matchLabelP H b r).run O).filterMap id).filterMap (castFin? N)) := by
    simp only [resFactorWithOrbitsP, Prog.run_bind, Prog.run_mapM, Prog.run_pure', F]; rfl
  have hprop : ∀ p ∈ (resFactorWithOrbitsP H b N).run O, p.1.Monic ∧ Irreducible p.1 ∧ p.1 ∣ H ∧
      p.2.Nodup ∧ p.2.length = p.1.natDegree ∧ ∀ x : Fin N, x ∈ p.2 ↔ Polynomial.aeval (v x) p.1 = 0 := by
    rw [hres_eq]; rintro _ hp; obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hp; exact hfactor h hh
  have hcov : ∀ x : Fin N, ∃ p ∈ (resFactorWithOrbitsP H b N).run O, x ∈ p.2 := fun x => by
    have h0 : Polynomial.aeval (v x) F.prod = 0 := by rw [hF2, haevalH]; exact Finset.prod_eq_zero (Finset.mem_univ x) (sub_self _)
    rw [map_list_prod, List.prod_eq_zero_iff] at h0; obtain ⟨h, hh, hz⟩ := List.mem_map.1 h0
    exact ⟨(h, _), hres_eq ▸ List.mem_map.2 ⟨h, hh, rfl⟩, ((hfactor h hh).2.2.2.2.2 x).2 hz⟩
  have hmem : ∀ p ∈ (resFactorWithOrbitsP H b N).run O, ∀ x ∈ p.2, ∀ y : Fin N,
      y ∈ p.2 ↔ ∃ π ∈ GalLab f ℓ, act π x = y := fun p hp x hx y => by
    obtain ⟨hpm, hpi, -, -, -, hpiff⟩ := hprop p hp
    have hx0 : Polynomial.aeval (exprVal ℓ (E x).toMvPolynomial) p.1 = 0 := by rw [← hv_eq x]; exact (hpiff x).1 hx
    exact ⟨fun hy => Core.orbit_of_factor ℓ act _ heq hinj_ex hpm hpi hx0 (by rw [← hv_eq y]; exact (hpiff y).1 hy),
      fun horb => (hpiff y).2 (by rw [hv_eq y]; exact Core.factor_of_orbit ℓ act _ heq hinj_ex horb hx0)⟩
  refine ⟨hprop, hcov, fun x y => ⟨fun ⟨p, hp, hx, hy⟩ => (hmem p hp x hx y).1 hy, fun horb => ?_⟩, hmem⟩
  obtain ⟨p, hp, hx⟩ := hcov x; exact ⟨p, hp, hx, (hmem p hp x hx y).2 horb⟩

theorem resFactorWithOrbitsP_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (H : ℤ[X]) (b : List (ℚ × ℚ)) (N : ℕ),
      let res := (resFactorWithOrbitsP H b N).run O
      (resFactorWithOrbitsP H b N).cost O ≤ cbd K (inSize H b) ∧
      (res.map fun p => p.2.length).sum + res.length + (res.map fun p => polySize p.1).sum ≤ cbd K (inSize H b) := by
  obtain ⟨Km, hKm⟩ := Core.matchLabel_cost hO hA
  obtain ⟨K₀, hK₀⟩ := hO.cost; obtain ⟨KA, hKA⟩ := hA
  let SP : ℕ → ℕ := fun X => (X + 1) * X ^ 2 + 3
  let FH : ℕ → ℕ := fun X => cbd KA X
  let RS : ℕ → ℕ := fun X => cbd KA (FH X + SP X); let Ac : ℕ → ℕ := fun X => cbd K₀ (FH X + SP X)
  let Mc : ℕ → ℕ := fun X => cbd Km (2 * X + RS X); let Sc : ℕ → ℕ := fun X => (RS X + 1) * (K₀ * 3 ^ K₀)
  let G : ℕ → ℕ := fun X => cbd K₀ X + FH X * (Ac X + RS X * Mc X + Sc X) + FH X * RS X + 2 * FH X
  have hG : PolyB G := by dsimp only [G, Sc, Mc, Ac, RS, FH, SP]; polyB_auto
  obtain ⟨K, hK⟩ := hG; refine ⟨K, fun H b N => ?_⟩
  set X := inSize H b with hX; have hGX : G X ≤ cbd K X := hK X
  have hH_le : polySize H ≤ X := by simp [X, inSize]
  have hdeg_le : H.natDegree ≤ X := (natDegree_le_polySize H).trans hH_le
  have hsp_le : Core.sepPrec H ≤ SP X := by
    have := Nat.mul_le_mul (show polySize H + 1 ≤ X + 1 by omega) (Nat.pow_le_pow_left hdeg_le 2); simp only [Core.sepPrec, SP]; omega
  set F := ansFactorQ O H
  have hF_sum : (F.map polySize).sum ≤ FH X := by
    have : (F.map polySize).sum + 1 ≤ FH X := (hKA (.factorQ H)).trans (cbd_mono hH_le); omega
  have hF_len : F.length ≤ FH X :=
    (by induction F with | nil => simp | cons g gs ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; have := polySize_ge_one g; omega : F.length ≤ (F.map polySize).sum).trans hF_sum
  have hmem_sz : ∀ h ∈ F, polySize h ≤ FH X := fun h hh => (List.le_sum_of_mem (List.mem_map_of_mem hh)).trans hF_sum
  have hrs_le : ∀ h ∈ F, approxListSize (ansRoots O h (Core.sepPrec H)) ≤ RS X := fun h hh =>
    (hKA (.approxRoots h (Core.sepPrec H))).trans (cbd_mono (by have := hmem_sz h hh; simp [Query.size]; omega))
  have hrs_len : ∀ h ∈ F, (ansRoots O h (Core.sepPrec H)).length ≤ RS X := fun h hh => (length_le_approxListSize _).trans (hrs_le h hh)
  have hcost : (resFactorWithOrbitsP H b N).cost O ≤ cbd K₀ X + FH X * (Ac X + RS X * Mc X + Sc X) := by
    unfold resFactorWithOrbitsP; rw [Prog.cost_bind]
    refine Nat.add_le_add ((hK₀ (.factorQ H)).trans (cbd_mono hH_le))
      ((Prog.cost_mapM_le O _ F fun h hh => ?_).trans (Nat.mul_le_mul_right _ hF_len))
    simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
    have hc1 : (Core.approxP h (Core.sepPrec H)).cost O ≤ Ac X :=
      (hK₀ (.approxRoots h (Core.sepPrec H))).trans (cbd_mono (by have := hmem_sz h hh; simp [Query.size]; omega))
    have hc2 : ((ansRoots O h (Core.sepPrec H)).mapM fun r => Core.matchLabelP H b r).cost O ≤ RS X * Mc X :=
      (Prog.cost_mapM_le O _ _ fun r hr =>
        (hKm H b r).trans (cbd_mono (by
          have h1 : approxSize r ≤ RS X := (List.le_sum_of_mem (List.mem_map_of_mem hr)).trans (by have := hrs_le h hh; unfold approxListSize at this; omega)
          rw [← hX]; omega))).trans (Nat.mul_le_mul_right _ (hrs_len h hh))
    have hc3 : (stepsLinP ((ansRoots O h (Core.sepPrec H)).length + 1)).cost O ≤ Sc X :=
      (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ (by have := hrs_len h hh; omega))
    change (Core.approxP h (Core.sepPrec H)).cost O +
      (((ansRoots O h (Core.sepPrec H)).mapM fun r => Core.matchLabelP H b r).cost O +
        (stepsLinP ((ansRoots O h (Core.sepPrec H)).length + 1)).cost O) ≤ _
    omega
  have hout : let res := (resFactorWithOrbitsP H b N).run O
      (res.map fun p => p.2.length).sum + res.length + (res.map fun p => polySize p.1).sum ≤ FH X * RS X + 2 * FH X := by
    have hres_eq : (resFactorWithOrbitsP H b N).run O = F.map fun h =>
        (h, ((((Core.approxP h (Core.sepPrec H)).run O).map fun r => (Core.matchLabelP H b r).run O).filterMap id).filterMap (castFin? N)) := by
      simp only [resFactorWithOrbitsP, Prog.run_bind, Prog.run_mapM, Prog.run_pure', F]; rfl
    dsimp only; rw [hres_eq, List.length_map, List.map_map, List.map_map]
    dsimp only [Function.comp_def]
    have h1 : (F.map fun h => ((((Core.approxP h (Core.sepPrec H)).run O).map
        fun r => (Core.matchLabelP H b r).run O).filterMap id |>.filterMap (castFin? N)).length).sum ≤ FH X * RS X :=
      (SExpr.sum_map_le F _ (RS X) fun h hh =>
        (List.length_filterMap_le _ _).trans ((List.length_filterMap_le _ _).trans
          (by rw [List.length_map]; exact hrs_len h hh))).trans (Nat.mul_le_mul_right _ hF_len)
    change _ + F.length + (F.map polySize).sum ≤ _; omega
  exact ⟨hcost.trans ((by dsimp only [G]; omega : _ ≤ G X).trans hGX), hout.trans ((by dsimp only [G]; omega : _ ≤ G X).trans hGX)⟩

theorem firstSomeLabResP_mem {α : Type} {f : ℤ[X]} {a : List (ℚ × ℚ)} {N stepBudget : ℕ}
    {cands : List α} {E : α → Fin N → SLP f.natDegree} {x : α} {H : ℤ[X]} {b : List (ℚ × ℚ)}
    (hres : (firstSomeLabResP f a N stepBudget cands E).run O = some (x, H, b)) :
    x ∈ cands ∧ (labResFastP f a N (E x)).run O = some (H, b) := by
  obtain ⟨x', hx', hrun⟩ := firstSomeM_eq_some hres
  simp only [Prog.run_bind, Prog.run_pure', Option.map_eq_some_iff] at hrun
  obtain ⟨hb, hlab, heq⟩ := hrun; have hx_eq : x' = x := congrArg Prod.fst heq; subst hx_eq
  have hhb : hb = (H, b) := Prod.ext (congrArg (fun p => p.2.1) heq) (congrArg (fun p => p.2.2) heq)
  rw [hhb] at hlab; exact ⟨hx', hlab⟩

theorem firstSomeLabResP_sound (hO : Level0Spec O) {α : Type} {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {ℓ : Labelling f} (hg : GoodInput f a ℓ) {N stepBudget : ℕ} {cands : List α}
    {E : α → Fin N → SLP f.natDegree}
    (hstab : ∀ x ∈ cands, ∀ π ∈ GalLab f ℓ,
      (Finset.univ.val.map fun j => slpVal ℓ ((E x j).relabel π)) = Finset.univ.val.map fun j => slpVal ℓ (E x j))
    {x : α} {H : ℤ[X]} {b : List (ℚ × ℚ)}
    (hres : (firstSomeLabResP f a N stepBudget cands E).run O = some (x, H, b)) :
    x ∈ cands ∧ (Function.Injective fun j : Fin N => slpVal ℓ (E x j)) ∧
    H.map (Int.castRingHom ℂ) = ∏ j : Fin N, (X - C (slpVal ℓ (E x j))) ∧
    ApproxLabels b (fun j : Fin N => slpVal ℓ (E x j)) := by
  obtain ⟨hx, hlab⟩ := firstSomeLabResP_mem hres
  obtain ⟨hnone, hsome⟩ := labResFastP_spec hO hg N (E x) (hstab x hx)
  have hinj : Function.Injective fun j => slpVal ℓ (E x j) := by
    by_contra hni; have := hnone.2 hni; rw [hlab] at this; cases this
  obtain ⟨hH, hb⟩ := hsome H b hlab; exact ⟨hx, hinj, hH, hb⟩

theorem firstSomeLabResP_complete (hO : Level0Spec O) {α : Type} {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {ℓ : Labelling f} (hg : GoodInput f a ℓ) {N stepBudget : ℕ} {cands : List α}
    {E : α → Fin N → SLP f.natDegree} {x : α} (hx : x ∈ cands)
    (hstab : ∀ π ∈ GalLab f ℓ,
      (Finset.univ.val.map fun j => slpVal ℓ ((E x j).relabel π)) = Finset.univ.val.map fun j => slpVal ℓ (E x j))
    (hinj : Function.Injective fun j : Fin N => slpVal ℓ (E x j)) :
    ∃ x' H b, (firstSomeLabResP f a N stepBudget cands E).run O = some (x', H, b) := by
  obtain ⟨hnone, -⟩ := labResFastP_spec hO hg N (E x) hstab
  cases hlab : (labResFastP f a N (E x)).run O with
  | none => exact absurd (hnone.1 hlab) (fun h => h hinj)
  | some hb =>
    unfold firstSomeLabResP
    let step : α → GProg (Option (α × ℤ[X] × List (ℚ × ℚ))) := fun y => do
      stepsLinP stepBudget
      let res ← labResFastP f a N (E y)
      pure (res.map fun p => (y, p.1, p.2))
    have hstep : (step x).run O = some (x, hb.1, hb.2) := by
      simp only [step, Prog.run_bind, hlab, Prog.run_pure', Option.map_some]
    obtain ⟨out, hout⟩ := firstSomeM_isSome (O := O) (g := step) hx hstep
    exact ⟨out.1, out.2.1, out.2.2, hout⟩

theorem firstSomeLabResP_cost (hO : Level0Spec O) (hA : AnsSizeBound O)
    {Bc BN Bs Bm : ℕ → ℕ} (hBc : PolyB Bc) (hBN : PolyB BN) (hBs : PolyB Bs) (hBm : PolyB Bm) :
    ∃ K : ℕ, ∀ {α : Type} (f : ℤ[X]) (a : List (ℚ × ℚ)) (N stepBudget : ℕ)
      (cands : List α) (E : α → Fin N → SLP f.natDegree),
      let X := inSize f a
      cands.length ≤ Bc X → N ≤ BN X → stepBudget ≤ Bs X →
      (∀ x ∈ cands, ∀ j : Fin N, slpMeasure (E x j) ≤ Bm X) →
      (firstSomeLabResP f a N stepBudget cands E).cost O ≤ cbd K X ∧
      (∀ x H b, (firstSomeLabResP f a N stepBudget cands E).run O = some (x, H, b) → inSize H b ≤ cbd K X) := by
  obtain ⟨Kl, hKl⟩ := labResFastP_cost hO hA; obtain ⟨K₀, hK₀⟩ := hO.cost
  let Arg : ℕ → ℕ := fun X => 2 * X + BN X + BN X * Bm X
  let Body : ℕ → ℕ := fun X => Bs X * (K₀ * 3 ^ K₀) + cbd Kl (Arg X)
  have hG : PolyB fun X => (Bc X + 1) * Body X := by dsimp only [Body, Arg]; polyB_auto
  obtain ⟨K, hK⟩ := hG; refine ⟨K, fun {α} f a N stepBudget cands E hcl hN hs hm => ?_⟩
  set X := inSize f a; have hdeg : f.natDegree ≤ X := (natDegree_le_polySize f).trans (by simp [X, inSize])
  have harg : ∀ x ∈ cands, f.natDegree + inSize f a + N + ∑ j : Fin N, slpMeasure (E x j) ≤ Arg X := fun x hx => by
    have hsum : ∑ j : Fin N, slpMeasure (E x j) ≤ BN X * Bm X :=
      (Finset.sum_le_sum fun j _ => hm x hx j).trans (by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]; exact Nat.mul_le_mul_right _ hN)
    dsimp only [Arg]; omega
  have hGX : (Bc X + 1) * Body X ≤ cbd K X := hK X
  refine ⟨(cost_firstSomeM_le O _ cands fun x hx => ?_).trans
      ((Nat.mul_le_mul_right _ hcl).trans ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hGX)),
    fun x H b hres => ?_⟩
  · simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
    have h1 := (cost_stepsLinP hK₀ stepBudget).trans (Nat.mul_le_mul_right _ hs)
    have h2 : (labResFastP f a N (E x)).cost O ≤ cbd Kl (Arg X) := (hKl f a N (E x)).2.trans (cbd_mono (harg x hx))
    dsimp only [Body]; omega
  · obtain ⟨hx, hlab⟩ := firstSomeLabResP_mem hres
    have h1 : inSize H b ≤ cbd Kl (Arg X) := (hKl f a N (E x)).1 H b hlab |>.trans (cbd_mono (harg x hx))
    exact h1.trans ((by dsimp only [Body]; omega : cbd Kl (Arg X) ≤ Body X).trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hGX))

end HelpersAndEngines

/-! ## Section 3: Coordinate-Field Tower Base Proofs -/

section CoordTowerProofs

variable {O : GOracle}

theorem mem_coordFiber {n : ℕ} (cand : CartProdCand n) (c : Fin cand.l) (x : Fin cand.m) (u : Fin n) :
    u ∈ coordFiber cand c x ↔ cand.coord u c = x := by simp [coordFiber]

theorem nodup_coordFiber {n : ℕ} (cand : CartProdCand n) (c : Fin cand.l) (x : Fin cand.m) :
    (coordFiber cand c x).Nodup := (List.nodup_finRange n).filter _

theorem length_coordFiber_le {n : ℕ} (cand : CartProdCand n) (c : Fin cand.l) (x : Fin cand.m) :
    (coordFiber cand c x).length ≤ n := (List.length_filter_le _ _).trans (by simp)

theorem coordFiber_injective {n : ℕ} (cand : CartProdCand n) :
    Function.Injective fun p : Fin cand.l × Fin cand.m => (coordFiber cand p.1 p.2).toFinset := by
  rintro ⟨c₁, x₁⟩ ⟨c₂, x₂⟩ heq; dsimp only at heq
  by_cases hc : c₁ = c₂
  · subst hc
    have hu : cand.coordInv (fun _ => x₁) ∈ (coordFiber cand c₁ x₁).toFinset := by
      rw [List.mem_toFinset, mem_coordFiber, cand.coord_coordInv]
    rw [heq, List.mem_toFinset, mem_coordFiber, cand.coord_coordInv] at hu; exact Prod.ext rfl hu
  · have hm : 2 ≤ cand.m := cand.hm
    let y : Fin cand.m := if x₂ = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hy : y ≠ x₂ := by
      dsimp only [y]; split_ifs with h
      · rw [h]; intro e; have := congrArg Fin.val e; simp at this
      · exact Ne.symm h
    let z : Fin cand.l → Fin cand.m := Function.update (fun _ => y) c₁ x₁
    have hu : cand.coordInv z ∈ (coordFiber cand c₁ x₁).toFinset := by
      rw [List.mem_toFinset, mem_coordFiber, cand.coord_coordInv]; simp [z]
    rw [heq, List.mem_toFinset, mem_coordFiber, cand.coord_coordInv] at hu
    simp [z, Function.update_of_ne (Ne.symm hc)] at hu; exact absurd hu hy

theorem slpVal_coordFiberSLP {f : ℤ[X]} (ℓ : Labelling f) (cand : CartProdCand f.natDegree)
    (c₀ : ℤ) (c : Fin cand.l) (x : Fin cand.m) :
    slpVal ℓ (coordFiberSLP cand c₀ c x) = ∏ u ∈ (coordFiber cand c x).toFinset, ((c₀ : ℂ) - (ℓ u : ℂ)) := by
  unfold coordFiberSLP coordFiberE slpVal
  rw [SExpr.eval_toSLP, SExpr.eval_prodE, List.map_map, ← List.prod_toFinset _ (nodup_coordFiber cand c x)]; rfl

theorem slpVal_relabel_coordFiberSLP {f : ℤ[X]} (ℓ : Labelling f) (cand : CartProdCand f.natDegree)
    (c₀ : ℤ) (w : Wr cand.m cand.l) (c : Fin cand.l) (x : Fin cand.m) :
    slpVal ℓ ((coordFiberSLP cand c₀ c x).relabel (cand.wrToPerm w)) =
      slpVal ℓ (coordFiberSLP cand c₀ (w.right c) (w.left (w.right c) x)) := by
  unfold coordFiberSLP coordFiberE slpVal
  rw [eval_relabel_eq, SExpr.eval_toSLP, SExpr.eval_toSLP, SExpr.eval_prodE, SExpr.eval_prodE,
    List.map_map, List.map_map, ← List.prod_toFinset _ (nodup_coordFiber cand c x),
    ← List.prod_toFinset _ (nodup_coordFiber cand (w.right c) (w.left (w.right c) x))]
  have hinv_r : w.right⁻¹ (w.right c) = c := show (w.right⁻¹ * w.right) c = c by rw [inv_mul_cancel]; rfl
  refine Finset.prod_bij (fun u _ => cand.wrToPerm w u) ?_ (fun _ _ _ _ h => (cand.wrToPerm w).injective h)
    ?_ fun _ _ => rfl
  · intro u hu; rw [List.mem_toFinset, mem_coordFiber] at hu ⊢; rw [cand.coord_wrToPerm, hinv_r, hu]
  · intro v hv; rw [List.mem_toFinset, mem_coordFiber] at hv
    have hwa : cand.wrToPerm w ((cand.wrToPerm w)⁻¹ v) = v := show (cand.wrToPerm w * (cand.wrToPerm w)⁻¹) v = v by rw [mul_inv_cancel]; rfl
    refine ⟨(cand.wrToPerm w)⁻¹ v, ?_, hwa⟩; rw [List.mem_toFinset, mem_coordFiber]
    have h1 := cand.coord_wrToPerm w ((cand.wrToPerm w)⁻¹ v) (w.right c)
    rw [hwa, hinv_r, hv] at h1; exact (w.left (w.right c)).injective h1.symm

theorem slpVal_coordTopSLP {f : ℤ[X]} (ℓ : Labelling f) (cand : CartProdCand f.natDegree)
    (c₀ c₁ : ℤ) (c : Fin cand.l) :
    slpVal ℓ (coordTopSLP cand c₀ c₁ c) = ∏ x : Fin cand.m, ((c₁ : ℂ) - slpVal ℓ (coordFiberSLP cand c₀ c x)) := by
  unfold coordTopSLP coordTopE slpVal
  rw [SExpr.eval_toSLP, SExpr.eval_prodE, List.map_map, prod_univ_eq_prod_finRange]
  exact congrArg List.prod (List.map_congr_left fun x _ => by simp [SExpr.eval, coordFiberSLP, SExpr.eval_toSLP])

theorem slpVal_relabel_coordTopSLP {f : ℤ[X]} (ℓ : Labelling f) (cand : CartProdCand f.natDegree)
    (c₀ c₁ : ℤ) (w : Wr cand.m cand.l) (c : Fin cand.l) :
    slpVal ℓ ((coordTopSLP cand c₀ c₁ c).relabel (cand.wrToPerm w)) =
      slpVal ℓ (coordTopSLP cand c₀ c₁ (w.right c)) := by
  have h1 : slpVal ℓ ((coordTopSLP cand c₀ c₁ c).relabel (cand.wrToPerm w)) =
      ∏ x : Fin cand.m, ((c₁ : ℂ) - slpVal ℓ ((coordFiberSLP cand c₀ c x).relabel (cand.wrToPerm w))) := by
    unfold coordTopSLP coordTopE slpVal
    rw [eval_relabel_eq, SExpr.eval_toSLP, SExpr.eval_prodE, List.map_map, prod_univ_eq_prod_finRange]
    exact congrArg List.prod (List.map_congr_left fun x _ => by simp [SExpr.eval, coordFiberSLP, eval_relabel_eq, SExpr.eval_toSLP])
  rw [h1, slpVal_coordTopSLP]; simp_rw [slpVal_relabel_coordFiberSLP ℓ cand c₀ w c]
  exact Fintype.prod_equiv (w.left (w.right c)) _ _ fun _ => rfl

def wrOfMem {f : ℤ[X]} {ℓ : Labelling f} {cand : CartProdCand f.natDegree}
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range) {π : Perm (Fin f.natDegree)} (hπ : π ∈ GalLab f ℓ) :
    Wr cand.m cand.l := (hle hπ).choose

theorem wrToPerm_wrOfMem {f : ℤ[X]} {ℓ : Labelling f} {cand : CartProdCand f.natDegree}
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range) {π : Perm (Fin f.natDegree)} (hπ : π ∈ GalLab f ℓ) :
    cand.wrToPerm (wrOfMem hle hπ) = π := (hle hπ).choose_spec

theorem wrOfMem_eq {f : ℤ[X]} {ℓ : Labelling f} {cand : CartProdCand f.natDegree}
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range) {w : Wr cand.m cand.l}
    (hw : cand.wrToPerm w ∈ GalLab f ℓ) : wrOfMem hle hw = w :=
  cand.wrToPerm_injective (wrToPerm_wrOfMem hle hw)

def wrOfAut {f : ℤ[X]} {ℓ : Labelling f} {cand : CartProdCand f.natDegree}
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range) [Fact (((fQ f).map (algebraMap ℚ ℂ)).Splits)] :
    (rootField (fQ f) ℂ ≃ₐ[ℚ] rootField (fQ f) ℂ) →* Wr cand.m cand.l where
  toFun φ := wrOfMem hle (permOfAut_mem (fQ f) ℂ ℓ φ)
  map_one' := cand.wrToPerm_injective <| by
    rw [show cand.wrToPerm (wrOfMem hle (permOfAut_mem (fQ f) ℂ ℓ 1)) = permOfAut (fQ f) ℂ ℓ 1 from wrToPerm_wrOfMem hle _, map_one]
    apply Equiv.ext; intro i; apply ℓ.injective; apply Subtype.ext; rw [coe_permOfAut]; rfl
  map_mul' φ₁ φ₂ := cand.wrToPerm_injective <| by
    rw [map_mul, show cand.wrToPerm (wrOfMem hle (permOfAut_mem (fQ f) ℂ ℓ (φ₁ * φ₂))) = permOfAut (fQ f) ℂ ℓ (φ₁ * φ₂) from wrToPerm_wrOfMem hle _,
      show cand.wrToPerm (wrOfMem hle (permOfAut_mem (fQ f) ℂ ℓ φ₁)) = permOfAut (fQ f) ℂ ℓ φ₁ from wrToPerm_wrOfMem hle _,
      show cand.wrToPerm (wrOfMem hle (permOfAut_mem (fQ f) ℂ ℓ φ₂)) = permOfAut (fQ f) ℂ ℓ φ₂ from wrToPerm_wrOfMem hle _]
    apply Equiv.ext; intro i; apply ℓ.injective; apply Subtype.ext; rw [Perm.mul_apply, coe_permOfAut, coe_permOfAut]
    have h2 : (⟨(ℓ (permOfAut (fQ f) ℂ ℓ φ₂ i) : ℂ), mem_rootField (fQ f) ℂ (ℓ _).2⟩ : rootField (fQ f) ℂ) =
        φ₂ ⟨(ℓ i : ℂ), mem_rootField (fQ f) ℂ (ℓ i).2⟩ := Subtype.ext (coe_permOfAut (fQ f) ℂ ℓ φ₂ i)
    rw [h2]; rfl

theorem wrToPerm_wrOfAut {f : ℤ[X]} {ℓ : Labelling f} {cand : CartProdCand f.natDegree}
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range) [Fact (((fQ f).map (algebraMap ℚ ℂ)).Splits)]
    (φ : rootField (fQ f) ℂ ≃ₐ[ℚ] rootField (fQ f) ℂ) :
    cand.wrToPerm (wrOfAut hle φ) = permOfAut (fQ f) ℂ ℓ φ :=
  wrToPerm_wrOfMem hle (permOfAut_mem (fQ f) ℂ ℓ φ)

theorem range_wrOfAut {f : ℤ[X]} {ℓ : Labelling f} {cand : CartProdCand f.natDegree}
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range) [Fact (((fQ f).map (algebraMap ℚ ℂ)).Splits)] :
    (wrOfAut hle).range = (GalLab f ℓ).comap cand.wrToPerm := by
  ext w; simp only [MonoidHom.mem_range, Subgroup.mem_comap]
  constructor
  · rintro ⟨φ, rfl⟩; rw [wrToPerm_wrOfAut]; exact permOfAut_mem (fQ f) ℂ ℓ φ
  · intro hw
    obtain ⟨φ, hφ⟩ := (mem_galPermGroup_iff_adjoin (fQ f) ℂ ℓ (cand.wrToPerm w)).1 hw
    refine ⟨φ, cand.wrToPerm_injective ?_⟩
    rw [wrToPerm_wrOfAut]
    apply Equiv.ext; intro i; apply ℓ.injective; apply Subtype.ext; rw [coe_permOfAut, hφ i]

theorem slpVal_aut_eq {f : ℤ[X]} (ℓ : Labelling f) [Fact (((fQ f).map (algebraMap ℚ ℂ)).Splits)]
    (φ : rootField (fQ f) ℂ ≃ₐ[ℚ] rootField (fQ f) ℂ) (P : SLP f.natDegree) :
    (φ ⟨slpVal ℓ P, slpVal_eq_exprVal ℓ P ▸ exprVal_mem_rootField ℓ P.toMvPolynomial⟩ : ℂ) =
      slpVal ℓ (P.relabel (permOfAut (fQ f) ℂ ℓ φ)) := by
  have heq : (⟨slpVal ℓ P, slpVal_eq_exprVal ℓ P ▸ exprVal_mem_rootField ℓ P.toMvPolynomial⟩ :
      rootField (fQ f) ℂ) = MvPolynomial.aeval (labL ℓ) P.toMvPolynomial :=
    Subtype.ext (by change slpVal ℓ P = _; rw [coe_aeval_labL, slpVal_eq_exprVal])
  rw [heq, algEquiv_aeval_labL, coe_aeval_labL, slpVal_relabel_eq_exprVal_rename]

/-- Permutation on `Fin l × Fin m` induced by `Wr.blockAct w`. -/
def wrBlockPerm {m l : ℕ} (w : Wr m l) : Perm (Fin l × Fin m) where
  toFun := Wr.blockAct w
  invFun := Wr.blockAct w⁻¹
  left_inv p := by rw [← Wr.blockAct_mul, inv_mul_cancel, Wr.blockAct_one]
  right_inv p := by rw [← Wr.blockAct_mul, mul_inv_cancel, Wr.blockAct_one]

theorem coordFiber_stable {f : ℤ[X]} (ℓ : Labelling f) (cand : CartProdCand f.natDegree)
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range) (c₀ : ℤ) :
    ∀ π ∈ GalLab f ℓ,
      (Finset.univ.val.map fun idx : Fin (cand.l * cand.m) =>
        slpVal ℓ ((coordFiberSLP cand c₀ (coordBlockEnum cand idx).1 (coordBlockEnum cand idx).2).relabel π)) =
      Finset.univ.val.map fun idx : Fin (cand.l * cand.m) =>
        slpVal ℓ (coordFiberSLP cand c₀ (coordBlockEnum cand idx).1 (coordBlockEnum cand idx).2) := by
  intro π hπ; set w := wrOfMem hle hπ; have hw : cand.wrToPerm w = π := wrToPerm_wrOfMem hle hπ
  let e : Perm (Fin (cand.l * cand.m)) := (coordBlockEnum cand).trans ((wrBlockPerm w).trans (coordBlockEnum cand).symm)
  have hfun : (fun idx => slpVal ℓ ((coordFiberSLP cand c₀ (coordBlockEnum cand idx).1 (coordBlockEnum cand idx).2).relabel π)) =
      (fun idx => slpVal ℓ (coordFiberSLP cand c₀ (coordBlockEnum cand idx).1 (coordBlockEnum cand idx).2)) ∘ e :=
    funext fun idx => by rw [← hw, slpVal_relabel_coordFiberSLP]; simp [e, wrBlockPerm, Wr.blockAct]
  rw [hfun, univ_map_eq_finRange_map, univ_map_eq_finRange_map, multiset_map_comp_perm]

theorem coordTop_stable {f : ℤ[X]} (ℓ : Labelling f) (cand : CartProdCand f.natDegree)
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range) (c₀ c₁ : ℤ) :
    ∀ π ∈ GalLab f ℓ,
      (Finset.univ.val.map fun c : Fin cand.l => slpVal ℓ ((coordTopSLP cand c₀ c₁ c).relabel π)) =
      Finset.univ.val.map fun c : Fin cand.l => slpVal ℓ (coordTopSLP cand c₀ c₁ c) := by
  intro π hπ; set w := wrOfMem hle hπ; have hw := wrToPerm_wrOfMem hle hπ
  have hfun : (fun c => slpVal ℓ ((coordTopSLP cand c₀ c₁ c).relabel π)) =
      (fun c => slpVal ℓ (coordTopSLP cand c₀ c₁ c)) ∘ w.right := funext fun c => by rw [← hw, slpVal_relabel_coordTopSLP]; rfl
  rw [hfun, univ_map_eq_finRange_map, univ_map_eq_finRange_map, multiset_map_comp_perm]

theorem coordFiber_sep_exists {f : ℤ[X]} (ℓ : Labelling f) (cand : CartProdCand f.natDegree) :
    ∃ c₀ ∈ (List.range ((cand.l * cand.m) ^ 2 * f.natDegree + 1)).map (fun k => ((k + 1 : ℕ) : ℤ)),
      Function.Injective fun p : Fin cand.l × Fin cand.m => slpVal ℓ (coordFiberSLP cand c₀ p.1 p.2) := by
  classical
  let S : Fin cand.l × Fin cand.m → Finset ℂ := fun p => (coordFiber cand p.1 p.2).toFinset.image fun u => (ℓ u : ℂ)
  have hℓ_inj : Function.Injective (fun u : Fin f.natDegree => (ℓ u : ℂ)) := fun _ _ h => ℓ.injective (Subtype.ext h)
  obtain ⟨c₀, hc₀, hinj⟩ := prod_sep_exists S (fun _ _ h => coordFiber_injective cand (Finset.image_injective hℓ_inj h))
    f.natDegree (fun p => Finset.card_image_le.trans ((List.toFinset_card_le _).trans (length_coordFiber_le cand p.1 p.2)))
  rw [show Fintype.card (Fin cand.l × Fin cand.m) = cand.l * cand.m by simp] at hc₀
  refine ⟨c₀, hc₀, fun p q hpq => hinj ?_⟩
  have hv : ∀ r : Fin cand.l × Fin cand.m, (∏ z ∈ S r, ((c₀ : ℂ) - z)) = slpVal ℓ (coordFiberSLP cand c₀ r.1 r.2) :=
    fun r => by rw [slpVal_coordFiberSLP, Finset.prod_image (fun _ _ _ _ h => hℓ_inj h)]
  exact (hv p).trans (hpq.trans (hv q).symm)

theorem coordTop_sep_exists {f : ℤ[X]} (ℓ : Labelling f) (cand : CartProdCand f.natDegree) (c₀ : ℤ)
    (hc₀ : Function.Injective fun p : Fin cand.l × Fin cand.m => slpVal ℓ (coordFiberSLP cand c₀ p.1 p.2)) :
    ∃ c₁ ∈ (List.range (cand.l ^ 2 * cand.m + 1)).map (fun k => ((k + 1 : ℕ) : ℤ)),
      Function.Injective fun c : Fin cand.l => slpVal ℓ (coordTopSLP cand c₀ c₁ c) := by
  classical
  let θ : Fin cand.l × Fin cand.m → ℂ := fun p => slpVal ℓ (coordFiberSLP cand c₀ p.1 p.2)
  let S : Fin cand.l → Finset ℂ := fun c => Finset.univ.image fun x : Fin cand.m => θ (c, x)
  have hS_inj : Function.Injective S := fun c₁ c₂ heq => by
    have hm : 0 < cand.m := by have := cand.hm; omega
    have hmem : θ (c₁, ⟨0, hm⟩) ∈ S c₂ := by rw [← heq]; exact Finset.mem_image.2 ⟨⟨0, hm⟩, Finset.mem_univ _, rfl⟩
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hmem
    exact (congrArg Prod.fst (hc₀ (a₁ := (c₂, y)) (a₂ := (c₁, ⟨0, hm⟩)) hy)).symm
  obtain ⟨c₁, hc₁, hinj⟩ := prod_sep_exists S hS_inj cand.m (fun _ => Finset.card_image_le.trans (by simp))
  rw [Fintype.card_fin] at hc₁
  refine ⟨c₁, hc₁, fun c₁' c₂' h => hinj ?_⟩
  have hv : ∀ c : Fin cand.l, (∏ z ∈ S c, ((c₁ : ℂ) - z)) = slpVal ℓ (coordTopSLP cand c₀ c₁ c) := fun c => by
    rw [slpVal_coordTopSLP, Finset.prod_image fun x _ y _ hxy => congrArg Prod.snd (hc₀ (a₁ := (c, x)) (a₂ := (c, y)) hxy)]
  exact (hv c₁').trans (h.trans (hv c₂').symm)

theorem findFiberResP_complete (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (cand : CartProdCand f.natDegree) (hle : GalLab f ℓ ≤ cand.wrToPerm.range) :
    ∃ c₀ H b, (findFiberResP f a cand).run O = some (c₀, H, b) := by
  obtain ⟨c₀, hc₀, hinj⟩ := coordFiber_sep_exists ℓ cand
  exact firstSomeLabResP_complete hO hg hc₀ (coordFiber_stable ℓ cand hle c₀) fun _ _ h => (coordBlockEnum cand).injective (hinj h)

theorem findFiberResP_sound (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (cand : CartProdCand f.natDegree) (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    {c₀ : ℤ} {H : ℤ[X]} {b : List (ℚ × ℚ)} (hres : (findFiberResP f a cand).run O = some (c₀, H, b)) :
    let E : Fin (cand.l * cand.m) → SLP f.natDegree := fun idx =>
      coordFiberSLP cand c₀ (coordBlockEnum cand idx).1 (coordBlockEnum cand idx).2
    (Function.Injective fun p : Fin cand.l × Fin cand.m => slpVal ℓ (coordFiberSLP cand c₀ p.1 p.2)) ∧
    H.map (Int.castRingHom ℂ) = ∏ idx : Fin (cand.l * cand.m), (X - C (slpVal ℓ (E idx))) ∧
    ApproxLabels b (fun idx => slpVal ℓ (E idx)) := by
  obtain ⟨-, hinj, hH, hb⟩ := firstSomeLabResP_sound hO hg (fun c _ => coordFiber_stable ℓ cand hle c) hres
  exact ⟨fun p q h => (coordBlockEnum cand).symm.injective (hinj (by simpa using h)), hH, hb⟩

theorem findTopResP_complete (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (cand : CartProdCand f.natDegree) (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    {c₀ : ℤ} (hc₀ : Function.Injective fun p : Fin cand.l × Fin cand.m => slpVal ℓ (coordFiberSLP cand c₀ p.1 p.2)) :
    ∃ c₁ H b, (findTopResP f a cand c₀).run O = some (c₁, H, b) := by
  obtain ⟨c₁, hc₁, hinj⟩ := coordTop_sep_exists ℓ cand c₀ hc₀
  exact firstSomeLabResP_complete hO hg hc₁ (coordTop_stable ℓ cand hle c₀ c₁) hinj

theorem findTopResP_sound (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (cand : CartProdCand f.natDegree) (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    {c₀ c₁ : ℤ} {H : ℤ[X]} {b : List (ℚ × ℚ)} (hres : (findTopResP f a cand c₀).run O = some (c₁, H, b)) :
    (Function.Injective fun c : Fin cand.l => slpVal ℓ (coordTopSLP cand c₀ c₁ c)) ∧
    H.map (Int.castRingHom ℂ) = ∏ c : Fin cand.l, (X - C (slpVal ℓ (coordTopSLP cand c₀ c₁ c))) ∧
    ApproxLabels b (fun c : Fin cand.l => slpVal ℓ (coordTopSLP cand c₀ c₁ c)) := by
  obtain ⟨-, hinj, hH, hb⟩ := firstSomeLabResP_sound hO hg (fun c₁ _ => coordTop_stable ℓ cand hle c₀ c₁) hres
  exact ⟨hinj, hH, hb⟩

/-- Relative Galois group of `h_c(X) = ∏_x (X - θ_{c,x}) ∈ L_c[X]` equals `coordCompGroup`. -/
theorem galPermGroup_slice_eq_coordCompGroup {f : ℤ[X]} {ℓ : Labelling f}
    (hm : f.Monic) (hirr : Irreducible f) {cand : CartProdCand f.natDegree}
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range) {c₀ c₁ : ℤ} {c : Fin cand.l}
    (hθ_inj : Function.Injective fun p : Fin cand.l × Fin cand.m => slpVal ℓ (coordFiberSLP cand c₀ p.1 p.2))
    (hη_inj : Function.Injective fun c' : Fin cand.l => slpVal ℓ (coordTopSLP cand c₀ c₁ c'))
    {Kc : NFData} (hKc_field : Kc.field = IntermediateField.adjoin ℚ {slpVal ℓ (coordTopSLP cand c₀ c₁ c)})
    {hc : NFPoly} (hhc_C : hc.toC Kc = ∏ x : Fin cand.m, (X - C (slpVal ℓ (coordFiberSLP cand c₀ c x))))
    (e_c : Fin cand.m ≃ (hc.toK Kc).rootSet ℂ)
    (he_val : ∀ x : Fin cand.m, (e_c x : ℂ) = slpVal ℓ (coordFiberSLP cand c₀ c x)) :
    galPermGroup (hc.toK Kc) ℂ e_c = coordCompGroup cand (GalLab f ℓ) c := by
  classical
  have hsep_f : (fQ f).Separable := (irreducible_map_rat hm.isPrimitive hirr).separable
  have : Fact (((fQ f).map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  set Lf := rootField (fQ f) ℂ
  have : IsGalois ℚ Lf := isGalois_adjoin_rootSet (fQ f) hsep_f (IsAlgClosed.splits _)
  have : FiniteDimensional ℚ Lf := finiteDimensional_adjoin_rootSet (fQ f) (IsAlgClosed.splits _)
  have hη_mem : slpVal ℓ (coordTopSLP cand c₀ c₁ c) ∈ Lf := slpVal_eq_exprVal ℓ _ ▸ exprVal_mem_rootField ℓ _
  have hSub : Kc.field ≤ Lf := by
    rw [hKc_field, IntermediateField.adjoin_le_iff]; intro z hz; rw [Set.mem_singleton_iff] at hz; exact hz ▸ hη_mem
  let : Algebra Kc.field Lf := (IntermediateField.inclusion hSub).toAlgebra
  have : IsScalarTower ℚ Kc.field Lf := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Kc.field Lf ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsGalois Kc.field Lf := IsGalois.tower_top_of_isGalois ℚ Kc.field Lf
  have : FiniteDimensional Kc.field Lf := FiniteDimensional.right ℚ Kc.field Lf
  let v : Fin cand.m → Lf := fun x =>
    ⟨slpVal ℓ (coordFiberSLP cand c₀ c x), slpVal_eq_exprVal ℓ _ ▸ exprVal_mem_rootField ℓ _⟩
  have hv_inj : Function.Injective v := fun x y h =>
    congrArg Prod.snd (hθ_inj (a₁ := (c, x)) (a₂ := (c, y)) (congrArg Subtype.val h))
  have hφ_stab : ∀ φ : Lf ≃ₐ[Kc.field] Lf, (wrOfAut hle (φ.restrictScalars ℚ)).right c = c := fun φ => by
    apply hη_inj
    have hfix : (φ ⟨slpVal ℓ (coordTopSLP cand c₀ c₁ c), hη_mem⟩ : ℂ) = slpVal ℓ (coordTopSLP cand c₀ c₁ c) :=
      congrArg Subtype.val (φ.commutes ⟨slpVal ℓ (coordTopSLP cand c₀ c₁ c),
        hKc_field ▸ IntermediateField.mem_adjoin_simple_self ℚ _⟩)
    have hact := slpVal_aut_eq ℓ (φ.restrictScalars ℚ) (coordTopSLP cand c₀ c₁ c)
    rw [← wrToPerm_wrOfAut hle (φ.restrictScalars ℚ), slpVal_relabel_coordTopSLP] at hact
    exact hact.symm.trans hfix
  let act : (Lf ≃ₐ[Kc.field] Lf) →* Perm (Fin cand.m) :=
    { toFun := fun φ => (wrOfAut hle (φ.restrictScalars ℚ)).left c
      map_one' := by change (wrOfAut hle 1).left c = 1; rw [map_one]; rfl
      map_mul' := fun φ₁ φ₂ => by
        change (wrOfAut hle (φ₁.restrictScalars ℚ * φ₂.restrictScalars ℚ)).left c = _
        rw [map_mul, Wr.mul_left_apply, Perm.inv_eq_iff_eq.2 (hφ_stab φ₁).symm] }
  have hveq : ∀ (φ : Lf ≃ₐ[Kc.field] Lf) (x : Fin cand.m), v (act φ x) = φ (v x) := fun φ x => by
    apply Subtype.val_injective; have hact := slpVal_aut_eq ℓ (φ.restrictScalars ℚ) (coordFiberSLP cand c₀ c x)
    rw [← wrToPerm_wrOfAut hle (φ.restrictScalars ℚ), slpVal_relabel_coordFiberSLP, hφ_stab φ] at hact
    exact hact.symm
  have hP : (hc.toK Kc).map (algebraMap Kc.field Lf) = ∏ x : Fin cand.m, (X - C (v x)) := by
    apply Polynomial.map_injective (algebraMap Lf ℂ) (algebraMap Lf ℂ).injective
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq Kc.field Lf ℂ, NFPoly.map_toK, hhc_C, Polynomial.map_prod]
    exact Finset.prod_congr rfl fun x _ => by simp [v]
  have : Fact (((hc.toK Kc).map (algebraMap Kc.field ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  ext π; rw [mem_galPermGroup_resolvent_of_tower act v hv_inj hveq (hc.toK Kc) hP (Equiv.refl _) e_c he_val, mem_coordCompGroup]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨wrOfAut hle (φ.restrictScalars ℚ), ?_, hφ_stab φ, Equiv.ext hφ⟩
    rw [wrToPerm_wrOfAut]; exact permOfAut_mem (fQ f) ℂ ℓ _
  · rintro ⟨w, hwG, hrc, rfl⟩
    have hw_r : w ∈ (wrOfAut hle).range := by rw [range_wrOfAut hle]; exact hwG
    obtain ⟨φQ, hφQ⟩ := hw_r
    have hfix_η : φQ ⟨slpVal ℓ (coordTopSLP cand c₀ c₁ c), hη_mem⟩ = ⟨slpVal ℓ (coordTopSLP cand c₀ c₁ c), hη_mem⟩ := by
      apply Subtype.val_injective; have hact := slpVal_aut_eq ℓ φQ (coordTopSLP cand c₀ c₁ c)
      rw [← wrToPerm_wrOfAut hle φQ, hφQ, slpVal_relabel_coordTopSLP, hrc] at hact
      exact hact
    have hfix_adj : ∀ y ∈ IntermediateField.adjoin ℚ {slpVal ℓ (coordTopSLP cand c₀ c₁ c)},
        ∀ (hyL : y ∈ Lf), φQ ⟨y, hyL⟩ = ⟨y, hyL⟩ := by
      intro y hy
      induction hy using IntermediateField.adjoin_induction with
      | mem x hx => intro hyL; rw [Set.mem_singleton_iff] at hx; subst hx; exact hfix_η
      | algebraMap r => intro hyL; exact φQ.commutes r
      | add x y hx hy ihx ihy =>
        intro hyL; change φQ ((⟨x, hSub (hKc_field ▸ hx)⟩ : Lf) + ⟨y, hSub (hKc_field ▸ hy)⟩) = _
        rw [map_add, ihx _, ihy _]; rfl
      | mul x y hx hy ihx ihy =>
        intro hyL; change φQ ((⟨x, hSub (hKc_field ▸ hx)⟩ : Lf) * ⟨y, hSub (hKc_field ▸ hy)⟩) = _
        rw [map_mul, ihx _, ihy _]; rfl
      | inv x hx ihx =>
        intro hyL; change φQ ((⟨x, hSub (hKc_field ▸ hx)⟩ : Lf)⁻¹) = _
        rw [map_inv₀, ihx _]; rfl
    have hfix_K : ∀ z : Kc.field, φQ (algebraMap Kc.field Lf z) = algebraMap Kc.field Lf z :=
      fun ⟨z, hz⟩ => hfix_adj z (hKc_field ▸ hz) (hSub hz)
    exact ⟨{ φQ with commutes' := hfix_K }, fun x => by change (wrOfAut hle φQ).left c x = _; rw [hφQ]; rfl⟩

/-- Specification of `CoordTowerData` returned by `buildCoordTowerBaseP`. -/
structure CoordTowerSpec {f : ℤ[X]} (ℓ : Labelling f) {cand : CartProdCand f.natDegree}
    (td : CoordTowerData f.natDegree cand) : Prop where
  theta_inj : Function.Injective fun p : Fin cand.l × Fin cand.m => slpVal ℓ (coordFiberSLP cand td.c₀ p.1 p.2)
  eta_inj : Function.Injective fun c : Fin cand.l => slpVal ℓ (coordTopSLP cand td.c₀ td.c₁ c)
  blockPoly_prod : td.blockPoly.map (Int.castRingHom ℂ) =
    ∏ idx : Fin (cand.l * cand.m), (X - C (slpVal ℓ (coordFiberSLP cand td.c₀ (coordBlockEnum cand idx).1 (coordBlockEnum cand idx).2)))
  blockPoly_monic : td.blockPoly.Monic
  blockPoly_sep : (fQ td.blockPoly).Separable
  blockPoly_deg : td.blockPoly.natDegree = cand.l * cand.m
  blockApprox_spec : ApproxLabels td.blockApprox
    fun idx => slpVal ℓ (coordFiberSLP cand td.c₀ (coordBlockEnum cand idx).1 (coordBlockEnum cand idx).2)
  topPoly_prod : td.topPoly.map (Int.castRingHom ℂ) =
    ∏ c : Fin cand.l, (X - C (slpVal ℓ (coordTopSLP cand td.c₀ td.c₁ c)))
  topPoly_monic : td.topPoly.Monic
  topPoly_sep : (fQ td.topPoly).Separable
  topPoly_deg : td.topPoly.natDegree = cand.l
  topApprox_spec : ApproxLabels td.topApprox fun c => slpVal ℓ (coordTopSLP cand td.c₀ td.c₁ c)
  topLabelled : LabelledBy (fQ td.topPoly) td.topApprox (labelOfProd eta_inj topPoly_prod)
  topGal : (GalLab td.topPoly (labelOfProd eta_inj topPoly_prod)).map
    (Equiv.permCongrHom (finCongr (natDegree_of_prod topPoly_prod))).toMonoidHom =
    ((GalLab f ℓ).comap cand.wrToPerm).map SemidirectProduct.rightHom
  coord_spec : ∀ c : Fin cand.l,
    let ηc := slpVal ℓ (coordTopSLP cand td.c₀ td.c₁ c)
    (td.coordMinPoly c).Monic ∧ Irreducible (td.coordMinPoly c) ∧ td.coordMinPoly c ∣ td.topPoly ∧
    c ∈ td.coordOrbit c ∧ (td.coordOrbit c).Nodup ∧ (td.coordOrbit c).length = (td.coordMinPoly c).natDegree ∧
    (∀ c' : Fin cand.l, c' ∈ td.coordOrbit c ↔ ∃ w ∈ (GalLab f ℓ).comap cand.wrToPerm, w.right c = c') ∧
    (td.baseNF c).Valid ∧ (td.baseNF c).μ = td.coordMinPoly c ∧ (td.baseNF c).gen = ηc ∧
    (td.baseNF c).field = IntermediateField.adjoin ℚ {ηc} ∧
    ((td.slicePoly c).toK (td.baseNF c)).Monic ∧ ((td.slicePoly c).toK (td.baseNF c)).Separable ∧
    ((td.slicePoly c).toK (td.baseNF c)).natDegree = cand.m ∧
    (td.slicePoly c).toC (td.baseNF c) = ∏ x : Fin cand.m, (X - C (slpVal ℓ (coordFiberSLP cand td.c₀ c x))) ∧
    ∃ (hlen : (td.sliceApprox c).length = cand.m)
      (e_c : Fin cand.m ≃ ((td.slicePoly c).toK (td.baseNF c)).rootSet ℂ),
      (∀ x : Fin cand.m, (e_c x : ℂ) = slpVal ℓ (coordFiberSLP cand td.c₀ c x)) ∧
      LabelledBy ((td.slicePoly c).toK (td.baseNF c)) (td.sliceApprox c) ((finCongr hlen).trans e_c) ∧
      galPermGroup ((td.slicePoly c).toK (td.baseNF c)) ℂ e_c = coordCompGroup cand (GalLab f ℓ) c

private theorem list_len_filter_ne {α : Type*} [DecidableEq α] (l : List α) (x : α) (hnd : l.Nodup) (hx : x ∈ l) :
    (l.filter fun y => decide (y ≠ x)).length + 1 = l.length := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    by_cases hax : a = x
    · subst hax; simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have : as.filter (fun y => decide (y ≠ a)) = as := List.filter_eq_self.2 fun y hy =>
        decide_eq_true fun h : y = a => hnd.1 (h ▸ hy)
      rw [this]
    · have hdec : decide (a ≠ x) = true := decide_eq_true hax
      simp only [List.filter_cons, hdec, ↓reduceIte, List.length_cons]
      have hxas : x ∈ as := (List.mem_cons.1 hx).resolve_left (Ne.symm hax)
      have := ih hnd.2 hxas; omega

private theorem labelledBy_cast {F : Type*} [Field F] [Algebra F ℂ] {p : F[X]}
    {a₁ a₂ : List (ℚ × ℚ)} (ha : a₁ = a₂) {m₁ m₂ : ℕ}
    {h₁ : a₁.length = m₁} {h₂ : a₂.length = m₂} {hm : m₂ = m₁}
    {e₁ : Fin m₁ ≃ p.rootSet ℂ} (hlab : LabelledBy p a₁ ((finCongr h₁).trans e₁)) :
    LabelledBy p a₂ ((finCongr h₂).trans ((finCongr hm).trans e₁)) := by
  subst ha; subst hm; exact hlab

private theorem topGal_eq_rightHom {f : ℤ[X]} {ℓ : Labelling f} (hm : f.Monic) (hirr : Irreducible f)
    {cand : CartProdCand f.natDegree} (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    {c₀ c₁ : ℤ} {topPoly : ℤ[X]}
    (hη_inj : Function.Injective fun c : Fin cand.l => slpVal ℓ (coordTopSLP cand c₀ c₁ c))
    (hTop : topPoly.map (Int.castRingHom ℂ) = ∏ c : Fin cand.l, (X - C (slpVal ℓ (coordTopSLP cand c₀ c₁ c)))) :
    (GalLab topPoly (labelOfProd hη_inj hTop)).map
      (Equiv.permCongrHom (finCongr (natDegree_of_prod hTop))).toMonoidHom =
    ((GalLab f ℓ).comap cand.wrToPerm).map SemidirectProduct.rightHom := by
  classical
  have hsep_f : (fQ f).Separable := (irreducible_map_rat hm.isPrimitive hirr).separable
  have : Fact (((fQ f).map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  have : Fact (((fQ topPoly).map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  set Lf := rootField (fQ f) ℂ
  have : IsGalois ℚ Lf := isGalois_adjoin_rootSet (fQ f) hsep_f (IsAlgClosed.splits _)
  have : FiniteDimensional ℚ Lf := finiteDimensional_adjoin_rootSet (fQ f) (IsAlgClosed.splits _)
  let vTop : Fin cand.l → Lf := fun c =>
    ⟨slpVal ℓ (coordTopSLP cand c₀ c₁ c), slpVal_eq_exprVal ℓ _ ▸ exprVal_mem_rootField ℓ _⟩
  have hvTop_inj : Function.Injective vTop := fun _ _ h => hη_inj (congrArg Subtype.val h)
  let actG : (Lf ≃ₐ[ℚ] Lf) →* Perm (Fin cand.l) := SemidirectProduct.rightHom.comp (wrOfAut hle)
  have hveqG : ∀ (φ : Lf ≃ₐ[ℚ] Lf) (c : Fin cand.l), vTop (actG φ c) = φ (vTop c) := fun φ c => by
    apply Subtype.val_injective; have h1 := slpVal_aut_eq ℓ φ (coordTopSLP cand c₀ c₁ c)
    rw [← wrToPerm_wrOfAut hle φ, slpVal_relabel_coordTopSLP] at h1; exact h1.symm
  have hPTop : (fQ topPoly).map (algebraMap ℚ Lf) = ∏ c : Fin cand.l, (X - C (vTop c)) := by
    apply Polynomial.map_injective (algebraMap Lf ℂ) (algebraMap Lf ℂ).injective
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℚ Lf ℂ, map_fQ_of_prod hTop, Polynomial.map_prod]
    exact Finset.prod_congr rfl fun c _ => by simp [vTop]
  ext τ; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
  refine ⟨fun ⟨π, hπ, hτ⟩ => ?_, fun ⟨w, hw, hτ⟩ => ?_⟩
  · subst hτ
    rw [GalLab, mem_galPermGroup_resolvent_of_tower actG vTop hvTop_inj hveqG (fQ topPoly)
      hPTop (finCongr (natDegree_of_prod hTop)) (labelOfProd hη_inj hTop) (fun _ => rfl)] at hπ
    obtain ⟨φ, hφ⟩ := hπ
    exact ⟨wrOfAut hle φ, (range_wrOfAut hle) ▸ ⟨φ, rfl⟩, Equiv.ext fun c => by
      change _ = (finCongr (natDegree_of_prod hTop)).permCongr π c
      simpa [actG, Equiv.permCongr_apply] using hφ ((finCongr (natDegree_of_prod hTop)).symm c)⟩
  · subst hτ; have hw_r : w ∈ (wrOfAut hle).range := by rw [range_wrOfAut hle]; exact hw
    obtain ⟨φ, hφ⟩ := hw_r
    refine ⟨(finCongr (natDegree_of_prod hTop)).symm.permCongr w.right, ?_,
      by apply Equiv.ext; intro c; change (finCongr (natDegree_of_prod hTop)).permCongr _ c = _; simp [Equiv.permCongr_apply]⟩
    rw [GalLab, mem_galPermGroup_resolvent_of_tower actG vTop hvTop_inj hveqG (fQ topPoly)
      hPTop (finCongr (natDegree_of_prod hTop)) (labelOfProd hη_inj hTop) (fun _ => rfl)]
    exact ⟨φ, fun i => by simp [actG, hφ, Equiv.permCongr_apply]⟩

private theorem coordBaseNF_valid {Vc : ℤ[X]} {z : ℚ × ℚ} {η : ℂ} {Lc : NFData}
    (hLc : Lc = ⟨Vc, z, coordRootRadius Vc⟩) (hMon : Vc.Monic) (hIrr : Irreducible Vc)
    (hroot : η ∈ (fQ Vc).rootSet ℂ) (hdist : ‖η - toC z‖ < (2 : ℝ) ^ (-(Core.sepPrec Vc : ℤ))) :
    Lc.Valid ∧ Lc.μ = Vc ∧ Lc.gen = η ∧ Lc.field = IntermediateField.adjoin ℚ {η} := by
  have hSep : (fQ Vc).Separable := (irreducible_map_rat hMon.isPrimitive hIrr).separable
  have hpow1 : (2 : ℝ) ^ (-(Core.sepPrec Vc : ℤ)) < (2 : ℝ) ^ (-(coordRootRadius Vc : ℤ)) :=
    zpow_lt_zpow_right₀ (by norm_num) (by simp only [Core.sepPrec, coordRootRadius]; omega)
  have hnear : η ∈ Lc.nearRoots := by rw [hLc]; exact ⟨hroot, hdist.trans hpow1⟩
  have huniq : ∃! θ', θ' ∈ Lc.nearRoots := by
    refine ⟨η, hnear, fun β hβ => ?_⟩; rw [hLc] at hβ; by_contra hne
    have hsep := Core.rootSep hMon hSep hroot hβ.1 (Ne.symm hne)
    have htri := norm_sub_le (η - toC z) (β - toC z); simp only [sub_sub_sub_cancel_right] at htri
    have hrad2 : (2 : ℝ) * (2 : ℝ) ^ (-(coordRootRadius Vc : ℤ)) =
        ((2 : ℝ) ^ ((polySize Vc + 1) * Vc.natDegree ^ 2))⁻¹ := by
      simp only [coordRootRadius, zpow_neg, zpow_natCast, pow_add, mul_inv]; norm_num; ring
    linarith [hdist, hpow1, hβ.2]
  have hval : Lc.Valid := ⟨hLc ▸ hMon, hLc ▸ hIrr, huniq⟩
  have hgen : Lc.gen = η := huniq.unique (Lc.gen_mem_nearRoots hval) hnear
  exact ⟨hval, by rw [hLc], hgen, by unfold NFData.field; rw [hgen]⟩

private theorem coordSlice_spec (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {cand : CartProdCand f.natDegree} (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    {c₀ c₁ : ℤ} {c : Fin cand.l} {orb : List (Fin cand.l)} {Lc : NFData}
    (hθ_inj : Function.Injective fun p : Fin cand.l × Fin cand.m => slpVal ℓ (coordFiberSLP cand c₀ p.1 p.2))
    (hη_inj : Function.Injective fun c' : Fin cand.l => slpVal ℓ (coordTopSLP cand c₀ c₁ c'))
    (hLc_field : Lc.field = IntermediateField.adjoin ℚ {slpVal ℓ (coordTopSLP cand c₀ c₁ c)})
    (hSymSpec : SymPolyNFSpec f a ℓ Lc (coordConjPairs cand c₀ c₁ c orb))
    {sl : NFPoly × List (ℚ × ℚ)}
    (hsl : sl = ((symPolyNFP f a Lc (coordConjPairs cand c₀ c₁ c orb)).run O,
      (PhaseC_HA.approxSLPRootsP f a (PhaseC_HA.symSepPrec f (coordConjPairs cand c₀ c₁ c orb))
        ((List.finRange cand.m).map fun x => coordFiberSLP cand c₀ c x)).run O)) :
    (sl.1.toK Lc).Monic ∧ (sl.1.toK Lc).Separable ∧ (sl.1.toK Lc).natDegree = cand.m ∧
    sl.1.toC Lc = ∏ x : Fin cand.m, (X - C (slpVal ℓ (coordFiberSLP cand c₀ c x))) ∧
    ∃ (hlen : sl.2.length = cand.m) (e_c : Fin cand.m ≃ (sl.1.toK Lc).rootSet ℂ),
      (∀ x : Fin cand.m, (e_c x : ℂ) = slpVal ℓ (coordFiberSLP cand c₀ c x)) ∧
      LabelledBy (sl.1.toK Lc) sl.2 ((finCongr hlen).trans e_c) ∧
      galPermGroup (sl.1.toK Lc) ℂ e_c = coordCompGroup cand (GalLab f ℓ) c := by
  classical
  set cp := coordConjPairs cand c₀ c₁ c orb
  obtain ⟨hSlMon, hSlC⟩ := symPolyNF_spec hO hSymSpec
  have hSlC_prod : ((symPolyNFP f a Lc cp).run O).toC Lc = ∏ x : Fin cand.m, (X - C (slpVal ℓ (coordFiberSLP cand c₀ c x))) := by
    rw [hSlC]; simp only [cp, coordConjPairs, List.head?_cons, Option.map_some, Option.getD_some, List.map_map, prod_univ_eq_prod_finRange]; rfl
  have hSlSep : (((symPolyNFP f a Lc cp).run O).toK Lc).Separable := by
    rw [toK_separable_iff, hSlC_prod]
    exact separable_prod_X_sub_C_iff.2 fun x y h => congrArg Prod.snd (hθ_inj (a₁ := (c, x)) (a₂ := (c, y)) h)
  have hSlDeg : (((symPolyNFP f a Lc cp).run O).toK Lc).natDegree = cand.m := by
    rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap Lc.field ℂ).injective, NFPoly.map_toK, hSlC_prod,
      natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]; simp
  obtain ⟨hlen0, e0, he0_val, -, hlab0⟩ := PhaseC_HA.evalApprox_symPolyNF_roots_label hO hSymSpec hSlSep
  have hE0_eq : (cp.head?.map Prod.snd).getD [] = (List.finRange cand.m).map fun x => coordFiberSLP cand c₀ c x := rfl
  set a_c := (PhaseC_HA.approxSLPRootsP f a (PhaseC_HA.symSepPrec f cp)
    ((List.finRange cand.m).map fun x => coordFiberSLP cand c₀ c x)).run O
  have hlen_m : a_c.length = cand.m := by simpa [a_c, hE0_eq] using hlen0
  have hm_eq : cand.m = ((cp.head?.map Prod.snd).getD []).length := by simp [hE0_eq]
  let e_c : Fin cand.m ≃ (((symPolyNFP f a Lc cp).run O).toK Lc).rootSet ℂ := (finCongr hm_eq).trans e0
  have he_c_val : ∀ x : Fin cand.m, (e_c x : ℂ) = slpVal ℓ (coordFiberSLP cand c₀ c x) := fun x => by
    change (e0 (finCongr hm_eq x) : ℂ) = _; rw [he0_val (finCongr hm_eq x)]; simp [hE0_eq]
  have hlab_c : LabelledBy (((symPolyNFP f a Lc cp).run O).toK Lc) a_c ((finCongr hlen_m).trans e_c) :=
    labelledBy_cast (congrArg (fun E => (PhaseC_HA.approxSLPRootsP f a (PhaseC_HA.symSepPrec f cp) E).run O) hE0_eq) hlab0
  have hgal_c := galPermGroup_slice_eq_coordCompGroup hg.1 hg.2.1 hle hθ_inj hη_inj hLc_field hSlC_prod e_c he_c_val
  subst hsl
  exact ⟨hSlMon, hSlSep, hSlDeg, hSlC_prod, hlen_m, e_c, he_c_val, hlab_c, hgal_c⟩

/-- **Soundness of `buildCoordTowerBaseP`**. -/
theorem buildCoordTowerBaseP_sound (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {cand : CartProdCand f.natDegree} (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    {td : CoordTowerData f.natDegree cand}
    (hrun : (buildCoordTowerBaseP f a cand).run O = some td) :
    CoordTowerSpec ℓ td := by
  classical
  unfold buildCoordTowerBaseP at hrun; rw [Prog.run_bind] at hrun
  cases hfib : (findFiberResP f a cand).run O with
  | none => rw [hfib] at hrun; simp at hrun
  | some fib =>
    rcases fib with ⟨c₀, blockPoly, blockApprox⟩
    rw [hfib] at hrun; simp only [Prog.run_bind] at hrun
    cases htop : (findTopResP f a cand c₀).run O with
    | none => rw [htop] at hrun; simp at hrun
    | some top =>
      rcases top with ⟨c₁, topPoly, topApprox⟩
      rw [htop] at hrun; simp only [Prog.run_bind] at hrun
      set facOrbs := (resFactorWithOrbitsP topPoly topApprox cand.l).run O
      set findOrb : Fin cand.l → Option (ℤ[X] × List (Fin cand.l)) := fun c => facOrbs.find? fun p => decide (c ∈ p.2)
      split_ifs at hrun with hAll
      · simp only [Prog.run_bind, Prog.run_pure', Option.some.injEq] at hrun; subst hrun
        obtain ⟨hθ_inj, hBlock, hBlockApp⟩ := findFiberResP_sound hO hg cand hle hfib
        obtain ⟨hη_inj, hTop, hTopApp⟩ := findTopResP_sound hO hg cand hle htop
        have hTopMon : topPoly.Monic := monic_of_prod hTop
        have hTopSep : (fQ topPoly).Separable := separable_of_prod hη_inj hTop
        have hTopDeg : topPoly.natDegree = cand.l := natDegree_of_prod hTop
        have hTopLab : LabelledBy (fQ topPoly) topApprox (labelOfProd hη_inj hTop) := labelledBy_of_approx hη_inj hTop hTopApp
        have hTopSepIn : Core.SepInput topPoly topApprox (labelOfProd hη_inj hTop) := ⟨hTopMon, hTopSep, hTopLab⟩
        let actTop : Perm (Fin f.natDegree) → Fin cand.l → Fin cand.l := fun π c =>
          if hπ : π ∈ GalLab f ℓ then (wrOfMem hle hπ).right c else c
        have heqTop : Core.Equivariant ℓ actTop fun c => (coordTopSLP cand c₀ c₁ c).toMvPolynomial := by
          intro π hπ c
          rw [← slpVal_relabel_eq_exprVal_rename, ← slpVal_eq_exprVal,
            show actTop π c = (wrOfMem hle hπ).right c from dite_eq_left hπ]
          set w := wrOfMem hle hπ; have hw := wrToPerm_wrOfMem hle hπ
          rw [← hw, slpVal_relabel_coordTopSLP]
        obtain ⟨hFacProp, -, -, hFacMem⟩ := resFactorWithOrbitsP_spec hO
          (fun c => coordTopSLP cand c₀ c₁ c) actTop heqTop hη_inj hTop hTopApp
        have hTopGal := topGal_eq_rightHom hg.1 hg.2.1 hle hη_inj hTop
        refine ⟨hθ_inj, hη_inj, hBlock, monic_of_prod hBlock,
          separable_of_prod (fun _ _ h => (coordBlockEnum cand).injective (hθ_inj h)) hBlock,
          natDegree_of_prod hBlock, hBlockApp, hTop, hTopMon, hTopSep, hTopDeg, hTopApp, hTopLab, hTopGal, fun c => ?_⟩
        have hget_mem : (findOrb c).get (hAll c) ∈ facOrbs := List.mem_of_find?_eq_some (Option.some_get (hAll c)).symm
        have hc_in_orb : c ∈ ((findOrb c).get (hAll c)).2 := by simpa using List.find?_some (Option.some_get (hAll c)).symm
        obtain ⟨hVcMon, hVcIrr, hVcDvd, hOrbNd, hOrbLen, hOrbIff⟩ := hFacProp _ hget_mem
        set Vc := ((findOrb c).get (hAll c)).1; set orb := ((findOrb c).get (hAll c)).2
        have horb_equiv : ∀ c' : Fin cand.l, c' ∈ orb ↔ ∃ w ∈ (GalLab f ℓ).comap cand.wrToPerm, w.right c = c' := fun c' => by
          rw [hFacMem _ hget_mem c hc_in_orb c']
          exact ⟨fun ⟨π, hπ, hact⟩ => by
              rw [show actTop π c = (wrOfMem hle hπ).right c from dite_eq_left hπ] at hact
              exact ⟨wrOfMem hle hπ, by rw [Subgroup.mem_comap, wrToPerm_wrOfMem hle]; exact hπ, hact⟩,
            fun ⟨w, hwG, hwc'⟩ => ⟨cand.wrToPerm w, hwG, by
              rw [show actTop (cand.wrToPerm w) c = (wrOfMem hle hwG).right c from dite_eq_left hwG, wrOfMem_eq hle hwG, hwc']⟩⟩
        set nfList := ((List.finRange cand.l).mapM fun c' => do
          let Vc' := ((findOrb c').get (hAll c')).1
          let cApp ← Core.labApproxP topPoly topApprox (Core.sepPrec Vc')
          pure (⟨Vc', cApp.getD c'.1 (0, 0), coordRootRadius Vc'⟩ : NFData)).run O
        have hnf_eq : nfList.getD c.1 ⟨Vc, (0, 0), 0⟩ =
            ⟨Vc, ((Core.labApproxP topPoly topApprox (Core.sepPrec Vc)).run O).getD c.1 (0, 0), coordRootRadius Vc⟩ := by
          simp only [nfList, Prog.run_mapM]
          rw [List.getD_eq_getElem _ _ (by simp [c.2]), List.getElem_map, List.getElem_finRange]; simp [Vc]
        set Lc : NFData := nfList.getD c.1 ⟨Vc, (0, 0), 0⟩
        have hηc_root : slpVal ℓ (coordTopSLP cand c₀ c₁ c) ∈ (fQ Vc).rootSet ℂ :=
          Polynomial.mem_rootSet.2 ⟨(hVcMon.map _).ne_zero, by rw [Core.aeval_fQ]; exact (hOrbIff c).1 hc_in_orb⟩
        have hLc_dist : ‖slpVal ℓ (coordTopSLP cand c₀ c₁ c) -
            toC (((Core.labApproxP topPoly topApprox (Core.sepPrec Vc)).run O).getD c.1 (0, 0))‖ <
            (2 : ℝ) ^ (-(Core.sepPrec Vc : ℤ)) := by
          rw [norm_sub_rev]; simpa [labelOfProd_apply] using (Core.labApprox_spec' hO hTopSepIn (Core.sepPrec Vc)).2 ((finCongr hTopDeg).symm c)
        obtain ⟨hLc_valid, hμ_eq, hLc_gen, hLc_field⟩ := coordBaseNF_valid hnf_eq hVcMon hVcIrr hηc_root hLc_dist
        set cp := coordConjPairs cand c₀ c₁ c orb
        have hcp_len : cp.length = Lc.μ.natDegree := by
          have := list_len_filter_ne orb c hOrbNd hc_in_orb
          simp only [cp, coordConjPairs, List.length_cons, List.length_map, hnf_eq]; omega
        have hSymSpec : SymPolyNFSpec f a ℓ Lc cp := by
          refine ⟨hg, hLc_valid, hcp_len, (coordTopSLP cand c₀ c₁ c, (List.finRange cand.m).map fun x => coordFiberSLP cand c₀ c x),
            List.mem_cons_self, rfl, hLc_gen.symm, ?_, ?_, ?_, ?_, ?_⟩
          · intro π hπ hfix; set w := wrOfMem hle hπ; have hw := wrToPerm_wrOfMem hle hπ
            have hrc : w.right c = c := hη_inj <| by
              change slpVal ℓ (coordTopSLP cand c₀ c₁ (w.right c)) = slpVal ℓ (coordTopSLP cand c₀ c₁ c)
              rw [← slpVal_relabel_coordTopSLP ℓ cand c₀ c₁ w c, hw, hfix, hLc_gen]
            simp only [List.map_map]
            have hfun : ((fun Q => slpVal ℓ (Q.relabel π)) ∘ fun x => coordFiberSLP cand c₀ c x) =
                (fun x => slpVal ℓ (coordFiberSLP cand c₀ c x)) ∘ w.left c := funext fun x => by
              simp only [Function.comp_apply]; rw [← hw, slpVal_relabel_coordFiberSLP, hrc]
            rw [hfun]; exact multiset_map_comp_perm _ (w.left c)
          · intro p hp; rcases List.mem_cons.1 hp with rfl | hp'
            · rfl
            · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hp'; simp
          · have hnd_cs : (c :: orb.filter fun c' => decide (c' ≠ c)).Nodup := List.nodup_cons.2 ⟨by simp, hOrbNd.filter _⟩
            have hmap : cp.map (fun p => slpVal ℓ p.1) =
                (c :: orb.filter fun c' => decide (c' ≠ c)).map fun c' => slpVal ℓ (coordTopSLP cand c₀ c₁ c') := by
              simp [cp, coordConjPairs, List.map_map]
            rw [hmap]; exact hnd_cs.map hη_inj
          · intro p hp; rw [hnf_eq]
            have : ∃ c' ∈ orb, p.1 = coordTopSLP cand c₀ c₁ c' := by
              rcases List.mem_cons.1 hp with rfl | hp'
              · exact ⟨c, hc_in_orb, rfl⟩
              · obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hp'; exact ⟨c', (List.mem_filter.1 hc').1, rfl⟩
            obtain ⟨c', hc', hp1⟩ := this; rw [hp1]
            exact Polynomial.mem_rootSet.2 ⟨(hVcMon.map _).ne_zero, by rw [Core.aeval_fQ]; exact (hOrbIff c').1 hc'⟩
          · intro p hp
            have : ∃ c' ∈ orb, p = (coordTopSLP cand c₀ c₁ c', (List.finRange cand.m).map fun x => coordFiberSLP cand c₀ c' x) := by
              rcases List.mem_cons.1 hp with rfl | hp'
              · exact ⟨c, hc_in_orb, rfl⟩
              · obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hp'; exact ⟨c', (List.mem_filter.1 hc').1, rfl⟩
            obtain ⟨c', hc', rfl⟩ := this; obtain ⟨w, hwG, hwc'⟩ := (horb_equiv c').1 hc'
            refine ⟨cand.wrToPerm w, hwG, by rw [slpVal_relabel_coordTopSLP, hwc'], ?_⟩
            simp only [List.map_map]
            have hfun : ((fun Q => slpVal ℓ (Q.relabel (cand.wrToPerm w))) ∘ fun x => coordFiberSLP cand c₀ c x) =
                (fun x => slpVal ℓ (coordFiberSLP cand c₀ c' x)) ∘ w.left c' := funext fun x => by
              simp only [Function.comp_apply]; rw [slpVal_relabel_coordFiberSLP, hwc']
            rw [hfun]; exact (multiset_map_comp_perm _ (w.left c')).symm
        set sliceList := ((List.finRange cand.l).mapM fun c' => do
          let conjPairs := coordConjPairs cand c₀ c₁ c' ((findOrb c').get (hAll c')).2
          let h_c ← symPolyNFP f a (nfList.getD c'.1 ⟨((findOrb c').get (hAll c')).1, (0, 0), 0⟩) conjPairs
          let a_c ← PhaseC_HA.approxSLPRootsP f a (PhaseC_HA.symSepPrec f conjPairs)
            ((List.finRange cand.m).map fun x => coordFiberSLP cand c₀ c' x)
          pure (h_c, a_c)).run O
        have hsl_eq : sliceList.getD c.1 ([], []) = ((symPolyNFP f a Lc cp).run O,
             (PhaseC_HA.approxSLPRootsP f a (PhaseC_HA.symSepPrec f cp)
               ((List.finRange cand.m).map fun x => coordFiberSLP cand c₀ c x)).run O) := by
          simp only [sliceList, Prog.run_mapM]
          rw [List.getD_eq_getElem _ _ (by simp [c.2]), List.getElem_map, List.getElem_finRange]; simp [Prog.run_bind, Lc, cp, orb, Vc]
        have hslice_all := coordSlice_spec hO hg hle hθ_inj hη_inj hLc_field hSymSpec hsl_eq
        exact ⟨hVcMon, hVcIrr, hVcDvd, hc_in_orb, hOrbNd, hOrbLen, horb_equiv, hLc_valid, hμ_eq, hLc_gen, hLc_field,
          hslice_all.1, hslice_all.2.1, hslice_all.2.2.1, hslice_all.2.2.2.1, hslice_all.2.2.2.2⟩
      · simp at hrun

/-- **Completeness of `buildCoordTowerBaseP`**. -/
theorem buildCoordTowerBaseP_complete (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (cand : CartProdCand f.natDegree) (hle : GalLab f ℓ ≤ cand.wrToPerm.range) :
    ∃ td : CoordTowerData f.natDegree cand, (buildCoordTowerBaseP f a cand).run O = some td := by
  classical
  obtain ⟨c₀, blockPoly, blockApprox, hfib⟩ := findFiberResP_complete hO hg cand hle
  obtain ⟨hθ_inj, -, -⟩ := findFiberResP_sound hO hg cand hle hfib
  obtain ⟨c₁, topPoly, topApprox, htop⟩ := findTopResP_complete hO hg cand hle hθ_inj
  obtain ⟨hη_inj, hTop, hTopApp⟩ := findTopResP_sound hO hg cand hle htop
  let actTop : Perm (Fin f.natDegree) → Fin cand.l → Fin cand.l := fun π c =>
    if hπ : π ∈ GalLab f ℓ then (wrOfMem hle hπ).right c else c
  have heqTop : Core.Equivariant ℓ actTop fun c => (coordTopSLP cand c₀ c₁ c).toMvPolynomial := by
    intro π hπ c
    rw [← slpVal_relabel_eq_exprVal_rename, ← slpVal_eq_exprVal,
      show actTop π c = (wrOfMem hle hπ).right c from dite_eq_left hπ]
    set w := wrOfMem hle hπ; have hw := wrToPerm_wrOfMem hle hπ; rw [← hw, slpVal_relabel_coordTopSLP]
  obtain ⟨-, hFacCov, -, -⟩ := resFactorWithOrbitsP_spec hO
    (fun c => coordTopSLP cand c₀ c₁ c) actTop heqTop hη_inj hTop hTopApp
  have hAll : ∀ c : Fin cand.l,
      (((resFactorWithOrbitsP topPoly topApprox cand.l).run O).find? fun p => decide (c ∈ p.2)).isSome :=
    fun c => List.find?_isSome.2 <| by obtain ⟨p, hp, hcp⟩ := hFacCov c; exact ⟨p, hp, by simpa using hcp⟩
  unfold buildCoordTowerBaseP
  rw [Prog.run_bind, hfib]; dsimp only; rw [Prog.run_bind, htop]; dsimp only
  rw [Prog.run_bind, Prog.run_bind, dite_eq_left hAll, Prog.run_bind, Prog.run_bind, Prog.run_pure']
  exact ⟨_, rfl⟩

theorem coordFiberE_bounds {n : ℕ} (cand : CartProdCand n) (c₀ : ℤ)
    (c : Fin cand.l) (x : Fin cand.m) :
    (coordFiberE cand c₀ c x).nodes ≤ n * 4 + 1 ∧
    (coordFiberE cand c₀ c x).cbits ≤ n * bitLen c₀ + 2 ∧
    (coordFiberE cand c₀ c x).tdeg ≤ n * 2 + 1 := by
  have hlen := length_coordFiber_le cand c x
  refine ⟨?_, ?_, ?_⟩
  · rw [coordFiberE, SExpr.nodes_prodE]
    have h1 := SExpr.sum_map_le ((coordFiber cand c x).map fun u => SExpr.sub (.const c₀) (.var u))
      (fun e => e.nodes + 1) 4 fun e he => by obtain ⟨u, -, rfl⟩ := List.mem_map.1 he; simp [SExpr.nodes]
    rw [List.length_map] at h1; omega
  · rw [coordFiberE, SExpr.cbits_prodE]
    have h1 := SExpr.sum_map_le ((coordFiber cand c x).map fun u => SExpr.sub (.const c₀) (.var u))
      SExpr.cbits (bitLen c₀) fun e he => by obtain ⟨u, -, rfl⟩ := List.mem_map.1 he; simp [SExpr.cbits]
    rw [List.length_map] at h1; have := Nat.mul_le_mul_right (bitLen c₀) hlen; omega
  · rw [coordFiberE, SExpr.tdeg_prodE]
    have h1 := SExpr.sum_map_le ((coordFiber cand c x).map fun u => SExpr.sub (.const c₀) (.var u))
      SExpr.tdeg 2 fun e he => by obtain ⟨u, -, rfl⟩ := List.mem_map.1 he; simp [SExpr.tdeg]
    rw [List.length_map] at h1; omega

theorem slpMeasure_coordFiberSLP_le {n : ℕ} (cand : CartProdCand n) (c₀ : ℤ) (c : Fin cand.l) (x : Fin cand.m) :
    slpMeasure (coordFiberSLP cand c₀ c x) ≤ n * (bitLen c₀ + 7) + 5 := by
  obtain ⟨hn, hc, hd⟩ := coordFiberE_bounds cand c₀ c x
  unfold slpMeasure coordFiberSLP
  have := SExpr.size_toSLP (coordFiberE cand c₀ c x); have := SExpr.deg_toSLP_le (coordFiberE cand c₀ c x)
  have : n * (bitLen c₀ + 7) = n * bitLen c₀ + n * 7 := by ring
  omega

theorem slpMeasure_coordTopSLP_le {n : ℕ} (cand : CartProdCand n) (c₀ c₁ : ℤ) (c : Fin cand.l) :
    slpMeasure (coordTopSLP cand c₀ c₁ c) ≤ cand.m * (n * (bitLen c₀ + 7) + bitLen c₁ + 12) + 5 := by
  unfold slpMeasure coordTopSLP coordTopE
  have hsz := SExpr.size_toSLP (SExpr.prodE ((List.finRange cand.m).map fun x => SExpr.sub (.const c₁) (coordFiberE cand c₀ c x)))
  have hdeg := SExpr.deg_toSLP_le (SExpr.prodE ((List.finRange cand.m).map fun x => SExpr.sub (.const c₁) (coordFiberE cand c₀ c x)))
  rw [hsz, SExpr.nodes_prodE, SExpr.cbits_prodE]; rw [SExpr.tdeg_prodE] at hdeg
  have h1 := SExpr.sum_map_le ((List.finRange cand.m).map fun x => SExpr.sub (.const c₁) (coordFiberE cand c₀ c x))
    (fun e => e.nodes + 1) (n * 4 + 4) fun e he => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 he; have := (coordFiberE_bounds cand c₀ c x).1; simp [SExpr.nodes]; omega
  have h2 := SExpr.sum_map_le ((List.finRange cand.m).map fun x => SExpr.sub (.const c₁) (coordFiberE cand c₀ c x))
    SExpr.cbits (bitLen c₁ + n * bitLen c₀ + 2) fun e he => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 he; have := (coordFiberE_bounds cand c₀ c x).2.1; simp [SExpr.cbits]; omega
  have h3 := SExpr.sum_map_le ((List.finRange cand.m).map fun x => SExpr.sub (.const c₁) (coordFiberE cand c₀ c x))
    SExpr.tdeg (n * 2 + 2) fun e he => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 he; have := (coordFiberE_bounds cand c₀ c x).2.2; simp [SExpr.tdeg]; omega
  simp only [List.length_map, List.length_finRange] at h1 h2 h3
  have : cand.m * (n * (bitLen c₀ + 7) + bitLen c₁ + 12) =
      cand.m * (n * 4 + 4) + cand.m * (bitLen c₁ + n * bitLen c₀ + 2) + cand.m * (n * 2 + 2) + cand.m * (n + 4) := by ring
  omega

theorem findFiberResP_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a (cand : CartProdCand f.natDegree),
      (findFiberResP f a cand).cost O ≤ cbd K (inSize f a) ∧
      ∀ c₀ H b, (findFiberResP f a cand).run O = some (c₀, H, b) →
        c₀.natAbs ≤ (inSize f a) ^ 3 + 1 ∧ inSize H b ≤ cbd K (inSize f a) := by
  let Bc : ℕ → ℕ := fun X => X ^ 3 + 1
  let Bs : ℕ → ℕ := fun X => X * (X + 1) + 1
  let Bm : ℕ → ℕ := fun X => X * (X ^ 3 + 10) + 5
  obtain ⟨K, hK⟩ := firstSomeLabResP_cost hO hA (Bc := Bc) (BN := id) (Bs := Bs) (Bm := Bm)
    (by dsimp only [Bc]; polyB_auto) polyB_id (by dsimp only [Bs]; polyB_auto) (by dsimp only [Bm]; polyB_auto)
  refine ⟨K, fun f a cand => ?_⟩
  set X := inSize f a with hX; have hdeg : f.natDegree ≤ X := (natDegree_le_polySize f).trans (by simp [X, inSize])
  have hlm : cand.l * cand.m ≤ X := (cartProdCand_mul_le cand).1.trans hdeg
  have hcl : (cand.l * cand.m) ^ 2 * f.natDegree + 1 ≤ Bc X := by
    have := Nat.mul_le_mul (Nat.pow_le_pow_left hlm 2) hdeg
    have : X ^ 2 * X = X ^ 3 := by ring
    dsimp only [Bc]; omega
  obtain ⟨hc, hout⟩ := hK f a (cand.l * cand.m) (cand.l * cand.m * (f.natDegree + 1) + 1)
    ((List.range ((cand.l * cand.m) ^ 2 * f.natDegree + 1)).map fun k => ((k + 1 : ℕ) : ℤ))
    (fun c₀ idx => let p := coordBlockEnum cand idx; coordFiberSLP cand c₀ p.1 p.2)
    (by rw [List.length_map, List.length_range, ← hX]; exact hcl)
    (by rw [← hX]; exact hlm)
    (by rw [← hX]; have := Nat.mul_le_mul hlm (Nat.add_le_add_right hdeg 1); dsimp only [Bs]; omega)
    fun c₀ hc₀ idx => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hc₀; rw [List.mem_range] at hk
      have hbl : bitLen ((k + 1 : ℕ) : ℤ) ≤ X ^ 3 + 3 :=
        (bitLen_le_natAbs_add_two _).trans (by rw [Int.natAbs_natCast]; dsimp only [Bc] at hcl; omega)
      refine (slpMeasure_coordFiberSLP_le cand _ _ _).trans ?_
      rw [← hX]; have := Nat.mul_le_mul hdeg (show bitLen ((k + 1 : ℕ) : ℤ) + 7 ≤ X ^ 3 + 10 by omega); dsimp only [Bm]; omega
  refine ⟨hc, fun c₀ H b hres => ⟨?_, hout c₀ H b hres⟩⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 (firstSomeLabResP_mem hres).1; rw [List.mem_range] at hk
  rw [Int.natAbs_natCast]; dsimp only [Bc] at hcl; omega

theorem findTopResP_cost (hO : Level0Spec O) (hA : AnsSizeBound O) {B0 : ℕ → ℕ} (hB0 : PolyB B0) :
    ∃ K : ℕ, ∀ f a (cand : CartProdCand f.natDegree) (c₀ : ℤ),
      bitLen c₀ ≤ B0 (inSize f a) →
      (findTopResP f a cand c₀).cost O ≤ cbd K (inSize f a) ∧
      ∀ c₁ H b, (findTopResP f a cand c₀).run O = some (c₁, H, b) →
        c₁.natAbs ≤ (inSize f a) ^ 3 + 1 ∧ inSize H b ≤ cbd K (inSize f a) := by
  let Bc : ℕ → ℕ := fun X => X ^ 3 + 1
  let Bs : ℕ → ℕ := fun X => X * (2 * X + 1) + 1
  let Bm : ℕ → ℕ := fun X => X * (X * (B0 X + 7) + (X ^ 3 + 3) + 12) + 5
  obtain ⟨K, hK⟩ := firstSomeLabResP_cost hO hA (Bc := Bc) (BN := id) (Bs := Bs) (Bm := Bm)
    (by dsimp only [Bc]; polyB_auto) polyB_id (by dsimp only [Bs]; polyB_auto) (by dsimp only [Bm]; polyB_auto)
  refine ⟨K, fun f a cand c₀ hc₀ => ?_⟩
  set X := inSize f a with hX
  have hdeg : f.natDegree ≤ X := (natDegree_le_polySize f).trans (by simp [X, inSize])
  have hl : cand.l ≤ X := (cartProdCand_mul_le cand).2.1.trans hdeg
  have hm_le : cand.m ≤ X := (cartProdCand_mul_le cand).2.2.trans hdeg
  have hcl : cand.l ^ 2 * cand.m + 1 ≤ Bc X := by
    have := Nat.mul_le_mul (Nat.pow_le_pow_left hl 2) hm_le
    have : X ^ 2 * X = X ^ 3 := by ring
    dsimp only [Bc]; omega
  obtain ⟨hc, hout⟩ := hK f a cand.l (cand.l * (f.natDegree + cand.m + 1) + 1)
    ((List.range (cand.l ^ 2 * cand.m + 1)).map fun k => ((k + 1 : ℕ) : ℤ))
    (fun c₁ c => coordTopSLP cand c₀ c₁ c)
    (by rw [List.length_map, List.length_range, ← hX]; exact hcl)
    (by rw [← hX]; exact hl)
    (by rw [← hX]; have := Nat.mul_le_mul hl (show f.natDegree + cand.m + 1 ≤ 2 * X + 1 by omega); dsimp only [Bs]; omega)
    fun c₁ hc₁ c => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hc₁; rw [List.mem_range] at hk
      have hbl1 : bitLen ((k + 1 : ℕ) : ℤ) ≤ X ^ 3 + 3 :=
        (bitLen_le_natAbs_add_two _).trans (by rw [Int.natAbs_natCast]; dsimp only [Bc] at hcl; omega)
      refine (slpMeasure_coordTopSLP_le cand c₀ _ c).trans ?_
      rw [← hX]; have h1 := Nat.mul_le_mul hdeg (show bitLen c₀ + 7 ≤ B0 X + 7 by omega)
      have := Nat.mul_le_mul hm_le (show f.natDegree * (bitLen c₀ + 7) + bitLen ((k + 1 : ℕ) : ℤ) + 12 ≤
        X * (B0 X + 7) + (X ^ 3 + 3) + 12 by omega); dsimp only [Bm]; omega
  refine ⟨hc, fun c₁ H b hres => ⟨?_, hout c₁ H b hres⟩⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 (firstSomeLabResP_mem hres).1; rw [List.mem_range] at hk
  rw [Int.natAbs_natCast]; dsimp only [Bc] at hcl; omega

private theorem symSepPrec_le_of_conjMeasure {f : ℤ[X]}
    {cp : List (SLP f.natDegree × List (SLP f.natDegree))} {B X : ℕ}
    (hB : conjMeasure cp ≤ B) (hpf : polySize f ≤ X) :
    PhaseC_HA.symSepPrec f cp ≤
      ((B + 1) * ((B + 1) ^ 2 * (B + 1) + 1) * (X + 2) + 1) * B ^ 2 + 2 := by
  have hM : (cp.map fun p => p.2.length).sum ≤ B :=
    (sum_map_le_of_forall cp _ _ fun p _ => by omega : _ ≤
      (cp.map fun p => slpMeasure p.1 + p.2.length + (p.2.map slpMeasure).sum).sum).trans (by unfold conjMeasure at hB; omega)
  have hΔ : conjDelta cp ≤ (B + 1) * ((B + 1) ^ 2 * (B + 1) + 1) := by
    unfold conjDelta
    have key : ∀ (l : List (SLP f.natDegree × List (SLP f.natDegree))) (acc : ℕ),
        acc ≤ (B + 1) * ((B + 1) ^ 2 * (B + 1) + 1) →
        (∀ p ∈ l, slpMeasure p.1 ≤ B ∧ p.2.length ≤ B ∧ ∀ Q ∈ p.2, slpMeasure Q ≤ B) →
        l.foldl (fun acc p => max acc (slpΔ p.1 + (p.2.map slpΔ).sum)) acc ≤ (B + 1) * ((B + 1) ^ 2 * (B + 1) + 1) := by
      intro l; induction l with
      | nil => intro acc hacc _; exact hacc
      | cons p ps ih =>
        intro acc hacc hl; obtain ⟨h1, h2, h3⟩ := hl p List.mem_cons_self
        refine ih _ (max_le hacc ?_) fun q hq => hl q (List.mem_cons_of_mem p hq)
        have hs1 := slpΔ_le p.1 h1
        have hs2 : (p.2.map slpΔ).sum ≤ B * ((B + 1) ^ 2 * (B + 1) + 1) :=
          (SExpr.sum_map_le p.2 slpΔ _ fun Q hQ => slpΔ_le Q (h3 Q hQ)).trans (Nat.mul_le_mul_right _ h2)
        have : (B + 1) * ((B + 1) ^ 2 * (B + 1) + 1) = B * ((B + 1) ^ 2 * (B + 1) + 1) + ((B + 1) ^ 2 * (B + 1) + 1) := by ring
        omega
    refine key cp 0 (Nat.zero_le _) fun p hp => ?_
    have hs := List.le_sum_of_mem (List.mem_map_of_mem (f := fun p : SLP f.natDegree × List (SLP f.natDegree) =>
      slpMeasure p.1 + p.2.length + (p.2.map slpMeasure).sum) hp)
    unfold conjMeasure at hB
    exact ⟨by omega, by omega, fun Q hQ => (List.le_sum_of_mem (List.mem_map_of_mem (f := slpMeasure) hQ)).trans (by omega)⟩
  unfold PhaseC_HA.symSepPrec; dsimp only
  have := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul hΔ (show polySize f + 2 ≤ X + 2 by omega)) 1) (Nat.pow_le_pow_left hM 2)
  omega

/-- **Polynomial cost bound for `buildCoordTowerBaseP`**. -/
theorem buildCoordTowerBaseP_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a (cand : CartProdCand f.natDegree),
      (buildCoordTowerBaseP f a cand).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kfib, hKfib⟩ := findFiberResP_cost hO hA
  let B0 : ℕ → ℕ := fun X => X ^ 3 + 3
  have hB0 : PolyB B0 := by dsimp only [B0]; polyB_auto
  obtain ⟨Ktop, hKtop⟩ := findTopResP_cost hO hA hB0
  obtain ⟨Kfac, hKfac⟩ := resFactorWithOrbitsP_cost hO hA
  obtain ⟨Klab, hKlab⟩ := Core.labApprox_cost hO hA
  obtain ⟨Ksym, hKsym⟩ := symPolyNF_cost hO hA; obtain ⟨Kapp, hKapp⟩ := PhaseC_HA.approxSLPRootsP_cost hO hA
  obtain ⟨K₀, hK₀⟩ := hO.cost; obtain ⟨KA, hKA⟩ := hA
  let TopSz : ℕ → ℕ := fun X => cbd Ktop X; let FacB : ℕ → ℕ := fun X => cbd Kfac (TopSz X)
  let SepB : ℕ → ℕ := fun X => (FacB X + 1) * (FacB X) ^ 2 + 3; let LabC : ℕ → ℕ := fun X => cbd Klab (TopSz X + SepB X)
  let LabP : ℕ → ℕ := fun X => (TopSz X + SepB X) + Core.matchExp (TopSz X + SepB X) (TopSz X + SepB X + 2) + 2
  let LabSz : ℕ → ℕ := fun X => cbd KA (TopSz X + LabP X) + 6; let NFB : ℕ → ℕ := fun X => FacB X + LabSz X + SepB X + 7
  let Mfib : ℕ → ℕ := fun X => X * (B0 X + 7) + 5; let Mtop : ℕ → ℕ := fun X => X * (X * (B0 X + 7) + B0 X + 12) + 5
  let CMeas : ℕ → ℕ := fun X => (FacB X + 1) * (Mtop X + X * Mfib X + X + 1)
  let SymP : ℕ → ℕ := fun X => ((CMeas X + 1) * ((CMeas X + 1) ^ 2 * (CMeas X + 1) + 1) * (X + 2) + 1) * (CMeas X) ^ 2 + 2
  let SymC : ℕ → ℕ := fun X => cbd Ksym (2 * X + NFB X + CMeas X); let AppC : ℕ → ℕ := fun X => cbd Kapp (3 * X + X * Mfib X + SymP X)
  let StepB : ℕ → ℕ := fun X => (X * (FacB X + 1) + X * X * (X + 1) + 1) * (K₀ * 3 ^ K₀)
  let G : ℕ → ℕ := fun X => cbd Kfib X + cbd Ktop X + FacB X + StepB X + X * LabC X + X * (SymC X + AppC X)
  have hTopSz : PolyB TopSz := (by dsimp only [TopSz]; polyB_auto); have hFacB : PolyB FacB := (by dsimp only [FacB]; polyB_auto)
  have hSepB : PolyB SepB := (by dsimp only [SepB]; polyB_auto); have hLabC : PolyB LabC := (by dsimp only [LabC]; polyB_auto)
  have hTopSep : PolyB fun X => TopSz X + SepB X := polyB_add hTopSz hSepB
  have hLabP : PolyB LabP := (by
    dsimp only [LabP]
    exact polyB_add (polyB_add hTopSep (polyB_comp (h := fun Y => Core.matchExp Y (Y + 2))
      (g := fun X => TopSz X + SepB X) Core.polyB_matchExp hTopSep)) (polyB_const 2))
  have hLabSz : PolyB LabSz := (by dsimp only [LabSz]; polyB_auto); have hNFB : PolyB NFB := (by dsimp only [NFB]; polyB_auto)
  have hMfib : PolyB Mfib := (by dsimp only [Mfib]; polyB_auto); have hMtop : PolyB Mtop := (by dsimp only [Mtop]; polyB_auto)
  have hCMeas : PolyB CMeas := (by dsimp only [CMeas]; polyB_auto)
  have hC1 : PolyB fun X => CMeas X + 1 := polyB_add hCMeas (polyB_const 1)
  have hSymP : PolyB SymP := polyB_add (polyB_mul (polyB_add (polyB_mul (polyB_mul hC1
    (polyB_add (polyB_mul (polyB_pow hC1 2) hC1) (polyB_const 1))) (polyB_add polyB_id (polyB_const 2)))
    (polyB_const 1)) (polyB_pow hCMeas 2)) (polyB_const 2)
  have hSymC : PolyB SymC := (by dsimp only [SymC]; polyB_auto); have hAppC : PolyB AppC := (by dsimp only [AppC]; polyB_auto)
  have hStepB : PolyB StepB := (by dsimp only [StepB]; polyB_auto); have hG : PolyB G := (by dsimp only [G]; polyB_auto)
  obtain ⟨K, hK⟩ := hG; refine ⟨K, fun f a cand => ?_⟩
  set X := inSize f a with hX; have hGX : G X ≤ cbd K X := hK X
  have hdeg : f.natDegree ≤ X := (natDegree_le_polySize f).trans (by simp [X, inSize])
  have hl : cand.l ≤ X := (cartProdCand_mul_le cand).2.1.trans hdeg
  have hm_le : cand.m ≤ X := (cartProdCand_mul_le cand).2.2.trans hdeg
  obtain ⟨hfib_c, hfib_out⟩ := hKfib f a cand
  rw [← hX] at hfib_c hfib_out
  unfold buildCoordTowerBaseP; rw [Prog.cost_bind]
  cases hfib : (findFiberResP f a cand).run O with
  | none => dsimp only; simp only [Prog.cost_pure', add_zero]; exact hfib_c.trans ((by dsimp only [G]; omega : _ ≤ G X).trans hGX)
  | some fib =>
    rcases fib with ⟨c₀, blockPoly, blockApprox⟩; dsimp only; rw [Prog.cost_bind]
    have hc₀_bl : bitLen c₀ ≤ B0 X := (bitLen_le_natAbs_add_two c₀).trans (by have := (hfib_out c₀ blockPoly blockApprox hfib).1; dsimp only [B0]; omega)
    obtain ⟨htop_c, htop_out⟩ := hKtop f a cand c₀ (by rw [← hX]; exact hc₀_bl)
    rw [← hX] at htop_c htop_out
    cases htop : (findTopResP f a cand c₀).run O with
    | none => dsimp only; simp only [Prog.cost_pure', add_zero]; exact (Nat.add_le_add hfib_c htop_c).trans ((by dsimp only [G]; omega : _ ≤ G X).trans hGX)
    | some top =>
      rcases top with ⟨c₁, topPoly, topApprox⟩; dsimp only; rw [Prog.cost_bind, Prog.cost_bind]
      obtain ⟨hc₁_abs, htop_sz⟩ := htop_out c₁ topPoly topApprox htop
      have hc₁_bl : bitLen c₁ ≤ B0 X := (bitLen_le_natAbs_add_two c₁).trans (by dsimp only [B0]; omega)
      obtain ⟨hfac_c0, hfac_o0⟩ := hKfac topPoly topApprox cand.l
      have hfac_c : (resFactorWithOrbitsP topPoly topApprox cand.l).cost O ≤ FacB X := hfac_c0.trans (cbd_mono htop_sz)
      have hfac_o := hfac_o0.trans (cbd_mono htop_sz)
      set facOrbs := (resFactorWithOrbitsP topPoly topApprox cand.l).run O
      have hstep_c : (stepsLinP (cand.l * (facOrbs.length + 1) + cand.l * cand.l * (cand.m + 1) + 1)).cost O ≤ StepB X :=
        (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ (by
          have h1 := Nat.mul_le_mul hl (show facOrbs.length + 1 ≤ FacB X + 1 by dsimp only [FacB, TopSz] at *; omega)
          have h2 := Nat.mul_le_mul (Nat.mul_le_mul hl hl) (show cand.m + 1 ≤ X + 1 by omega)
          dsimp only [FacB, TopSz] at h1 ⊢; omega))
      split_ifs with hAll
      · rw [Prog.cost_bind, Prog.cost_bind]; simp only [Prog.cost_pure', add_zero]
        have hVc_sz : ∀ c : Fin cand.l, polySize ((facOrbs.find? fun p => decide (c ∈ p.2)).get (hAll c)).1 ≤ FacB X := fun c =>
          (List.le_sum_of_mem (List.mem_map_of_mem (f := fun p : ℤ[X] × List (Fin cand.l) => polySize p.1)
            (List.mem_of_find?_eq_some (Option.some_get (hAll c)).symm))).trans (by dsimp only [FacB, TopSz] at hfac_o ⊢; omega)
        have hOrb_len : ∀ c : Fin cand.l, ((facOrbs.find? fun p => decide (c ∈ p.2)).get (hAll c)).2.length ≤ FacB X := fun c =>
          (List.le_sum_of_mem (List.mem_map_of_mem (f := fun p : ℤ[X] × List (Fin cand.l) => p.2.length)
            (List.mem_of_find?_eq_some (Option.some_get (hAll c)).symm))).trans (by dsimp only [FacB, TopSz] at hfac_o ⊢; omega)
        have hVc_sep : ∀ c : Fin cand.l, Core.sepPrec ((facOrbs.find? fun p => decide (c ∈ p.2)).get (hAll c)).1 ≤ SepB X := fun c => by
          set Vc := ((facOrbs.find? fun p => decide (c ∈ p.2)).get (hAll c)).1
          have hs : polySize Vc ≤ FacB X := hVc_sz c
          have := Nat.mul_le_mul (show polySize Vc + 1 ≤ FacB X + 1 by omega)
            (Nat.pow_le_pow_left ((natDegree_le_polySize Vc).trans hs) 2)
          simp only [Core.sepPrec, SepB]; omega
        have hnf_cost : ((List.finRange cand.l).mapM fun c => do
            let cApp ← Core.labApproxP topPoly topApprox (Core.sepPrec ((facOrbs.find? fun (p : ℤ[X] × List (Fin cand.l)) => decide (c ∈ p.2)).get (hAll c)).1)
            pure (⟨((facOrbs.find? fun (p : ℤ[X] × List (Fin cand.l)) => decide (c ∈ p.2)).get (hAll c)).1,
              cApp.getD c.1 (0, 0),
              coordRootRadius ((facOrbs.find? fun (p : ℤ[X] × List (Fin cand.l)) => decide (c ∈ p.2)).get (hAll c)).1⟩ : NFData)).cost O ≤ X * LabC X :=
          (Prog.cost_mapM_le O _ _ (c := LabC X) fun c _ => by
            simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
            exact (hKlab topPoly topApprox _).trans (cbd_mono (by have := hVc_sep c; dsimp only [TopSz] at *; omega))).trans
            (by rw [List.length_finRange]; exact Nat.mul_le_mul_right _ hl)
        set nfList := ((List.finRange cand.l).mapM fun c => do
          let cApp ← Core.labApproxP topPoly topApprox (Core.sepPrec ((facOrbs.find? fun (p : ℤ[X] × List (Fin cand.l)) => decide (c ∈ p.2)).get (hAll c)).1)
          pure (⟨((facOrbs.find? fun (p : ℤ[X] × List (Fin cand.l)) => decide (c ∈ p.2)).get (hAll c)).1,
            cApp.getD c.1 (0, 0),
            coordRootRadius ((facOrbs.find? fun (p : ℤ[X] × List (Fin cand.l)) => decide (c ∈ p.2)).get (hAll c)).1⟩ : NFData)).run O
        have hnf_sz : ∀ c : Fin cand.l, (nfList.getD c.1 ⟨((facOrbs.find? fun p => decide (c ∈ p.2)).get (hAll c)).1, (0, 0), 0⟩).size ≤ NFB X := fun c => by
          set Vc := ((facOrbs.find? fun p => decide (c ∈ p.2)).get (hAll c)).1
          have h1 : polySize Vc ≤ FacB X := hVc_sz c
          have h2 : Core.sepPrec Vc ≤ SepB X := hVc_sep c
          have heq : nfList.getD c.1 ⟨Vc, (0, 0), 0⟩ =
              ⟨Vc, ((Core.labApproxP topPoly topApprox (Core.sepPrec Vc)).run O).getD c.1 (0, 0), coordRootRadius Vc⟩ := by
            simp only [nfList, Prog.run_mapM]; rw [List.getD_eq_getElem _ _ (by simp [c.2]), List.getElem_map, List.getElem_finRange]; simp [Vc]
          rw [heq]; unfold NFData.size
          have ha_sz : approxSize (((Core.labApproxP topPoly topApprox (Core.sepPrec Vc)).run O).getD c.1 (0, 0)) ≤ LabSz X := by
            set cApp := (Core.labApproxP topPoly topApprox (Core.sepPrec Vc)).run O
            by_cases hc_lt : c.1 < cApp.length
            · rw [List.getD_eq_getElem _ _ hc_lt]
              rcases Core.labApprox_mem hO (List.getElem_mem hc_lt) with hw | hw
              · have h1a : approxSize cApp[c.1] ≤ approxListSize (ansRoots O topPoly (Core.matchPrec topPoly topApprox (Core.sepPrec Vc))) :=
                  (List.le_sum_of_mem (List.mem_map_of_mem hw)).trans (by unfold approxListSize; omega)
                have hP' : Core.matchPrec topPoly topApprox (Core.sepPrec Vc) ≤ LabP X := by
                  have hmp := Core.matchPrec_le topPoly topApprox (Core.sepPrec Vc)
                  have hme := Core.matchExp_mono (n := inSize topPoly topApprox + Core.sepPrec Vc)
                    (n' := TopSz X + SepB X) (T := inSize topPoly topApprox + Core.sepPrec Vc + 2)
                    (T' := TopSz X + SepB X + 2) (by dsimp only [TopSz] at *; omega) (by dsimp only [TopSz] at *; omega)
                  dsimp only [LabP, TopSz] at *; omega
                have htop_ps : polySize topPoly ≤ TopSz X := by
                  have : polySize topPoly ≤ inSize topPoly topApprox := by simp [inSize]
                  dsimp only [TopSz]; omega
                have hka := (hKA (.approxRoots topPoly (Core.matchPrec topPoly topApprox (Core.sepPrec Vc)))).trans
                  (cbd_mono (by simp [Query.size]; omega : Query.size (.approxRoots topPoly _) ≤ TopSz X + LabP X))
                exact h1a.trans (hka.trans (by dsimp only [LabSz]; omega))
              · rw [hw]; simp [approxSize, ratSize, bitLen, LabSz]
            · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hc_lt)]; simp [approxSize, ratSize, bitLen, LabSz]
          have hrad : coordRootRadius Vc ≤ SepB X := by simp only [coordRootRadius, Core.sepPrec] at h2 ⊢; omega
          dsimp only [NFB]; omega
        have hfib_m : ∀ c' x, slpMeasure (coordFiberSLP cand c₀ c' x) ≤ Mfib X := fun c' x =>
          (slpMeasure_coordFiberSLP_le cand c₀ c' x).trans (by have := Nat.mul_le_mul hdeg (show bitLen c₀ + 7 ≤ B0 X + 7 by omega); dsimp only [Mfib]; omega)
        have htop_m : ∀ c', slpMeasure (coordTopSLP cand c₀ c₁ c') ≤ Mtop X := fun c' =>
          (slpMeasure_coordTopSLP_le cand c₀ c₁ c').trans (by
            have h1 := Nat.mul_le_mul hdeg (show bitLen c₀ + 7 ≤ B0 X + 7 by omega)
            have := Nat.mul_le_mul hm_le (show f.natDegree * (bitLen c₀ + 7) + bitLen c₁ + 12 ≤ X * (B0 X + 7) + B0 X + 12 by omega); dsimp only [Mtop]; omega)
        have hfib_sum : ∀ c', (((List.finRange cand.m).map fun x => coordFiberSLP cand c₀ c' x).map slpMeasure).sum ≤ X * Mfib X := fun c' => by
          rw [List.map_map]; exact (SExpr.sum_map_le _ _ (Mfib X) fun x _ => hfib_m c' x).trans (by rw [List.length_finRange]; exact Nat.mul_le_mul_right _ hm_le)
        have hcm_le : ∀ c : Fin cand.l,
            conjMeasure (coordConjPairs cand c₀ c₁ c ((facOrbs.find? fun p => decide (c ∈ p.2)).get (hAll c)).2) ≤ CMeas X := fun c => by
          unfold conjMeasure coordConjPairs
          have hp : ∀ c', slpMeasure (coordTopSLP cand c₀ c₁ c') + ((List.finRange cand.m).map fun x => coordFiberSLP cand c₀ c' x).length +
              (((List.finRange cand.m).map fun x => coordFiberSLP cand c₀ c' x).map slpMeasure).sum ≤ Mtop X + X * Mfib X + X := fun c' => by
            have h1 := htop_m c'; have h2 := hfib_sum c'; rw [List.length_map, List.length_finRange]; omega
          simp only [List.length_cons, List.length_map, List.length_finRange, List.map_cons, List.sum_cons, List.map_map]
          have hflen : (((facOrbs.find? fun p => decide (c ∈ p.2)).get (hAll c)).2.filter fun c' => decide (c' ≠ c)).length ≤ FacB X :=
            (List.length_filter_le _ _).trans (hOrb_len c)
          have h2 : ((((facOrbs.find? fun p => decide (c ∈ p.2)).get (hAll c)).2.filter fun c' => decide (c' ≠ c)).map
              ((fun p : SLP f.natDegree × List (SLP f.natDegree) => slpMeasure p.1 + p.2.length + (p.2.map slpMeasure).sum) ∘
                fun c' => (coordTopSLP cand c₀ c₁ c', (List.finRange cand.m).map fun x => coordFiberSLP cand c₀ c' x))).sum ≤
              FacB X * (Mtop X + X * Mfib X + X) :=
            (SExpr.sum_map_le _ _ (Mtop X + X * Mfib X + X) fun c' _ => hp c').trans (Nat.mul_le_mul_right _ hflen)
          have h1 := hp c; rw [List.length_map, List.length_finRange, List.map_map] at h1
          have hmul : (FacB X + 1) * (Mtop X + X * Mfib X + X + 1) =
              FacB X * (Mtop X + X * Mfib X + X) + (Mtop X + X * Mfib X + X) + FacB X + 1 := by ring
          dsimp only [CMeas]; omega
        have hslice_cost : ((List.finRange cand.l).mapM fun (c : Fin cand.l) => do
            let h_c ← symPolyNFP f a (nfList.getD c.1 ⟨((facOrbs.find? fun (p : ℤ[X] × List (Fin cand.l)) => decide (c ∈ p.2)).get (hAll c)).1, (0, 0), 0⟩)
              (coordConjPairs cand c₀ c₁ c ((facOrbs.find? fun (p : ℤ[X] × List (Fin cand.l)) => decide (c ∈ p.2)).get (hAll c)).2)
            let a_c ← PhaseC_HA.approxSLPRootsP f a
              (PhaseC_HA.symSepPrec f (coordConjPairs cand c₀ c₁ c ((facOrbs.find? fun (p : ℤ[X] × List (Fin cand.l)) => decide (c ∈ p.2)).get (hAll c)).2))
              ((List.finRange cand.m).map fun x => coordFiberSLP cand c₀ c x)
            pure (h_c, a_c)).cost O ≤ X * (SymC X + AppC X) :=
          (Prog.cost_mapM_le O _ _ (c := SymC X + AppC X) fun c _ => by
            simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
            set cp := coordConjPairs cand c₀ c₁ c ((facOrbs.find? fun (p : ℤ[X] × List (Fin cand.l)) => decide (c ∈ p.2)).get (hAll c)).2
            set Lc := nfList.getD c.1 ⟨((facOrbs.find? fun (p : ℤ[X] × List (Fin cand.l)) => decide (c ∈ p.2)).get (hAll c)).1, (0, 0), 0⟩
            have hLc_sz : Lc.size ≤ NFB X := hnf_sz c
            have hcp_cm : conjMeasure cp ≤ CMeas X := hcm_le c
            have hs1 : (symPolyNFP f a Lc cp).cost O ≤ SymC X :=
              (hKsym f a Lc cp).2.trans (cbd_mono (by rw [← hX]; omega))
            have hprec : PhaseC_HA.symSepPrec f cp ≤ SymP X :=
              symSepPrec_le_of_conjMeasure hcp_cm (by simp [X, inSize])
            have hs2 : (PhaseC_HA.approxSLPRootsP f a (PhaseC_HA.symSepPrec f cp)
                ((List.finRange cand.m).map fun x => coordFiberSLP cand c₀ c x)).cost O ≤ AppC X :=
              (hKapp f a _ _).2.trans (cbd_mono (by
                rw [← hX]; have hlen : ((List.finRange cand.m).map fun x => coordFiberSLP cand c₀ c x).length = cand.m := by simp
                have := hfib_sum c; omega))
            omega).trans (by rw [List.length_finRange]; exact Nat.mul_le_mul_right _ hl)
        exact (by dsimp only [G]; omega : _ ≤ G X).trans hGX
      · simp only [Prog.cost_pure', add_zero]; exact (by dsimp only [G]; omega : _ ≤ G X).trans hGX

end CoordTowerProofs

end Proofs

end GaloisGroups.E2E.Primitive.CartProdCore
