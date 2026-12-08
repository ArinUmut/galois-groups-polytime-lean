import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.SubgroupInvLeafBase

/-!
# Primitive Leaf of `NormalSubgroupInv` (`primInvOnPtsP`)

This module implements `primInvOnPtsP` — the primitive leaf case of Theorem 3.1
(`Full_B_Algorithm.md` §3.2) — together with its full correctness specification
(`primInvOnPtsP_spec`) and polynomial/single-exponential cost bound (`cost_primInvOnPtsP`).

Case split on the primitive induced block action `G_B ≤ Perm (Fin d)` (`d = B.length ≥ 2`):
* **Giant (`5 ≤ d`, `A_d ≤ G_B`)**:
  - `U_B = ⊥` (`U = K_blk`, so `|G_B| = [G : U] ≤ M`): Horner linear form over `blockProdAtSLP`s
    separated via `sepFromOneP` against `actionOrbitBFSP` (`≤ max M 1` cosets).
  - `U_B = A_d` (`G_B = S_d`): Vandermonde determinant `vdmPtsSLP` over `blockProdAtSLP`s.
* **Non-giant (`|G_B| ≤ 4^d` by Praeger–Saxl)**: enumerate `U_B` and `G_B / U_B` in `4^d`, lift via
  `actionOrbitBFSP`, separate `K_blk` with `Horner`, and symmetrize with `symmetrizeSLPP`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Polynomial Finset BigOperators SimpleQuotients
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive.OuterShared

section PrimInvOnPts

/-- Look up a preimage in `orb : List (Perm (Fin d) × Perm (Fin (n + d)))`, ensuring `1 ↦ 1`. -/
def liftLookup (n d : ℕ) (orb : List (Perm (Fin d) × Perm (Fin (n + d))))
    (σ : Perm (Fin d)) : Perm (Fin n) :=
  if normPerm σ == 1 then 1
  else
    match orb.find? (fun p => p.1 == normPerm σ) with
    | some p => fstPerm n d p.2
    | none => 1

#assert_computable GaloisGroups.E2E.Primitive.liftLookup

private def primInvElseP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
    (B : List (List (Fin f.natDegree)))
    (gGens : List (Perm (Fin f.natDegree)))
    (gBGens uBGens : List (Perm (Fin B.length))) (c₀ : ℤ) : GProg (SLP f.natDegree) := do
  let n := f.natDegree
  let d := B.length
  let ys := B.map (blockProdAtSLP n c₀)
  let liftGens := gGens.map fun g => pairPerm g (blockPermOf B g)
  let cap := 4 ^ d
  let orbRaw ← actionOrbitBFSP (fun p σ => normPerm (sndPerm n d p * σ)) liftGens
    (1 : Perm (Fin d)) cap
  let orb := orbRaw.take cap
  let uEltsRaw ← allGroupEltsP d uBGens cap
  let uElts := uEltsRaw.take cap
  let tsGBRaw ← cosetSubgroupBFSP d gBGens (memGenP d uBGens) cap
  let tsGB := tsGBRaw.2.take cap
  let ts_UK := uElts.map (liftLookup n d orb)
  let ts_GU := tsGB.map (liftLookup n d orb)
  let gNonId := (orb.filter fun p => p.1 != 1).map (fun p => fstPerm n d p.2)
  let c₁ ← findSepIntP 0 (d * gNonId.length) fun c =>
    sepFromOneP f a (cap * M + 1) (composeSLPs ys (hornerPtsSLP d (List.finRange d) c)) gNonId
  let z₀ := composeSLPs ys (hornerPtsSLP d (List.finRange d) c₁)
  symmetrizeSLPP f a M z₀ ts_UK ts_GU

#assert_computable GaloisGroups.E2E.Primitive.primInvElseP

/-- Primitive leaf of `NormalSubgroupInv`: given a `G`-block system `B` on `pts` (`2 ≤ B.length`)
whose induced block action `G_B` is primitive, with `U_B ◁ G_B`, `U ≠ G`, and
`G ⊓ ker(blockPermOf B) ≤ U`, construct an SLP `z` with `z.VarsIn pts` and `Stab_G(z) = U`. -/
def primInvOnPtsP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
    (B : List (List (Fin f.natDegree)))
    (gGens : List (Perm (Fin f.natDegree)))
    (gBGens uBGens : List (Perm (Fin B.length))) : GProg (SLP f.natDegree) := do
  let n := f.natDegree
  let d := B.length
  let c₀ ← sepBlockProdsP f a (d * d * M + d) B
  let ys := B.map (blockProdAtSLP n c₀)
  let ord ← groupOrderP d gBGens
  let liftGens := gGens.map fun g => pairPerm g (blockPermOf B g)
  if _hgiant : 5 ≤ d ∧ d.factorial ≤ 2 * ord then
    if _htriv : uBGens.all (fun u => normPerm u == 1) then
      let orbRaw ← actionOrbitBFSP (fun p σ => normPerm (sndPerm n d p * σ)) liftGens
        (1 : Perm (Fin d)) (max M 1)
      let orb := orbRaw.take (max M 1)
      let gNonId := (orb.filter fun p => p.1 != 1).map (fun p => fstPerm n d p.2)
      let c₁ ← findSepIntP 0 (d * gNonId.length) fun c =>
        sepFromOneP f a (max M 1) (composeSLPs ys (hornerPtsSLP d (List.finRange d) c)) gNonId
      pure (composeSLPs ys (hornerPtsSLP d (List.finRange d) c₁))
    else
      pure (composeSLPs ys (vdmPtsSLP d (List.finRange d)))
  else
    primInvElseP f a M B gGens gBGens uBGens c₀

#assert_computable GaloisGroups.E2E.Primitive.primInvOnPtsP

private lemma hornerFinRange_eval {d : ℕ} (c : ℤ) (y : Fin d → ℂ) :
    (hornerPtsSLP d (List.finRange d) c).eval y = ∑ j : Fin d, (c : ℂ) ^ j.1 * y j := by
  rw [(hornerPtsSLP_spec.{0} (List.finRange d) c).2.2.2.2.2.2]
  exact Fintype.sum_equiv (finCongr List.length_finRange) _ _ fun j => by simp

private lemma vdmFinRange_eval {d : ℕ} (y : Fin d → ℂ) :
    (vdmPtsSLP d (List.finRange d)).eval y = (Matrix.vandermonde y).det := by
  rw [(vdmPtsSLP_spec.{0} (List.finRange d)).2.2.2.2.2.2]
  have hre : (Matrix.vandermonde fun j : Fin (List.finRange d).length => y (List.finRange d)[j.1]) =
      Matrix.reindexAlgEquiv ℂ ℂ (finCongr List.length_finRange).symm (Matrix.vandermonde y) := by
    ext i j
    simp
  rw [hre, Matrix.det_reindexAlgEquiv]

private lemma pairStable_liftGens {n : ℕ} (gGens : List (Perm (Fin n))) (B : List (List (Fin n))) :
    ∀ p ∈ (gGens.map fun g => pairPerm g (blockPermOf B g)), PairStableElt n B.length p := by
  intro p hp
  obtain ⟨g, _, rfl⟩ := List.mem_map.1 hp
  intro x
  simp [pairPerm]

private lemma fst_snd_mem_liftGens {n : ℕ} {pts : List (Fin n)} {B : List (List (Fin n))}
    {gGens : List (Perm (Fin n))} (hB : IsPtsBlockSystem pts B (genGroup gGens))
    (hGpts : ∀ g ∈ genGroup gGens, ∀ x ∈ pts, g x ∈ pts)
    {p : Perm (Fin (n + B.length))}
    (hp : p ∈ genGroup (gGens.map fun g => pairPerm g (blockPermOf B g))) :
    fstPerm n B.length p ∈ genGroup gGens ∧
    sndPerm n B.length p = blockPermOf B (fstPerm n B.length p) := by
  let liftGens := gGens.map fun g => pairPerm g (blockPermOf B g)
  let G := genGroup gGens
  let φ : G →* Perm (Fin B.length) := induceOnPtsBlocksHom pts B G hB hGpts
  change p ∈ genGroup liftGens at hp
  unfold genGroup at hp
  induction hp using Subgroup.closure_induction with
  | mem q hq =>
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hq
    rw [fstPerm_pairPerm, sndPerm_pairPerm]
    exact ⟨mem_genGroup_of_mem hg, rfl⟩
  | one =>
    rw [fstPerm_one, sndPerm_one]
    refine ⟨G.one_mem, (φ.map_one).symm⟩
  | mul a b ha hb iha ihb =>
    have hpa : PairStableElt n B.length a := pairStableElt_genGroup (pairStable_liftGens gGens B) a ha
    have hpb : PairStableElt n B.length b := pairStableElt_genGroup (pairStable_liftGens gGens B) b hb
    rw [fstPerm_mul hpa hpb, sndPerm_mul hpa hpb, iha.2, ihb.2]
    refine ⟨G.mul_mem iha.1 ihb.1, ?_⟩
    exact (φ.map_mul ⟨fstPerm n B.length a, iha.1⟩ ⟨fstPerm n B.length b, ihb.1⟩).symm
  | inv a ha iha =>
    have hpa : PairStableElt n B.length a := pairStableElt_genGroup (pairStable_liftGens gGens B) a ha
    rw [fstPerm_inv hpa, sndPerm_inv hpa, iha.2]
    refine ⟨G.inv_mem iha.1, ?_⟩
    exact (φ.map_inv ⟨fstPerm n B.length a, iha.1⟩).symm

private lemma isLeftAction_sndPerm {n d : ℕ} (S : Subgroup (Perm (Fin (n + d))))
    (hS : ∀ p ∈ S, PairStableElt n d p) :
    IsLeftActionOn S (fun p (σ : Perm (Fin d)) => normPerm (sndPerm n d p * σ)) := by
  refine ⟨fun x => by simp [sndPerm_one, normPerm_eq], fun g h hg hh x => ?_⟩
  simp only [normPerm_eq, sndPerm_mul (hS g hg) (hS h hh), mul_assoc]

private lemma card_nonGiant_perm_le {d : ℕ} (hd : 2 ≤ d)
    {G_B : Subgroup (Perm (Fin d))}
    (hPrim : MulAction.IsPreprimitive G_B (Fin d))
    (hPS : PraegerSaxl1980)
    (hnot : ¬ (5 ≤ d ∧ d.factorial ≤ 2 * Nat.card G_B)) :
    Nat.card G_B ≤ 4 ^ d := by
  by_cases hd5 : 5 ≤ d
  · have hng : ¬ IsGiant G_B := by
      rw [isGiant_iff_card_ge (by omega)]
      intro hge
      exact hnot ⟨hd5, hge⟩
    exact (hPS (Fin d) G_B (by simp; omega) hPrim hng).le.trans (by simp)
  · have hcard : Nat.card G_B ≤ d.factorial := by
      calc Nat.card G_B ≤ Nat.card (⊤ : Subgroup (Perm (Fin d))) := Subgroup.card_le_of_le le_top
        _ = d.factorial := by rw [Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    have hd_fac : d.factorial ≤ 4 ^ d := by
      interval_cases d <;> norm_num
    exact hcard.trans hd_fac

private lemma ys_eval_relabel_eq {f : ℤ[X]} (ℓ : Labelling f)
    {pts : List (Fin f.natDegree)} {B : List (List (Fin f.natDegree))}
    {G : Subgroup (Perm (Fin f.natDegree))} (hB : IsPtsBlockSystem pts B G)
    (hGpts : ∀ g ∈ G, ∀ x ∈ pts, g x ∈ pts) (c₀ : ℤ)
    {g : Perm (Fin f.natDegree)} (hg : g ∈ G) (s : Fin B.length) :
    let ys := B.map (blockProdAtSLP f.natDegree c₀)
    slpVal ℓ ((ys.getD s.1 ⟨[]⟩).relabel g) =
      slpVal ℓ (ys.getD (blockPermOf B g s).1 ⟨[]⟩) := by
  intro ys
  rw [List.getD_eq_getElem _ _ (by simp [ys, s.2]),
    List.getD_eq_getElem _ _ (by simp [ys, (blockPermOf B g s).2]),
    List.getElem_map, List.getElem_map]
  exact slpVal_relabel_blockProdAtSLP_pts ℓ hB hGpts c₀ hg s

private lemma horner_ys_relabel_eval {f : ℤ[X]} (ℓ : Labelling f)
    {pts : List (Fin f.natDegree)} {B : List (List (Fin f.natDegree))}
    {G : Subgroup (Perm (Fin f.natDegree))} (hB : IsPtsBlockSystem pts B G)
    (hGpts : ∀ g ∈ G, ∀ x ∈ pts, g x ∈ pts) (c₀ c : ℤ)
    {g : Perm (Fin f.natDegree)} (hg : g ∈ G) :
    let ys := B.map (blockProdAtSLP f.natDegree c₀)
    let y : Fin B.length → ℂ := fun j => slpVal ℓ (ys.getD j.1 ⟨[]⟩)
    slpVal ℓ ((composeSLPs ys (hornerPtsSLP B.length (List.finRange B.length) c)).relabel g) =
      ∑ j : Fin B.length, (c : ℂ) ^ j.1 * y (blockPermOf B g j) := by
  intro ys y
  rw [slpVal_composeSLPs_relabel, hornerFinRange_eval]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ys_eval_relabel_eq ℓ hB hGpts c₀ hg j]

private lemma horner_ys_ker_fix {f : ℤ[X]} (ℓ : Labelling f)
    {pts : List (Fin f.natDegree)} {B : List (List (Fin f.natDegree))}
    {G : Subgroup (Perm (Fin f.natDegree))} (hB : IsPtsBlockSystem pts B G)
    (hGpts : ∀ g ∈ G, ∀ x ∈ pts, g x ∈ pts) (c₀ c : ℤ)
    {k : Perm (Fin f.natDegree)} (hk : k ∈ G) (hk_ker : blockPermOf B k = 1) :
    let ys := B.map (blockProdAtSLP f.natDegree c₀)
    let z := composeSLPs ys (hornerPtsSLP B.length (List.finRange B.length) c)
    slpVal ℓ (z.relabel k) = slpVal ℓ z := by
  intro ys z
  rw [horner_ys_relabel_eval ℓ hB hGpts c₀ c hk, hk_ker]
  have h1 := horner_ys_relabel_eval ℓ hB hGpts c₀ c G.one_mem
  have h1' : blockPermOf B (1 : Perm (Fin f.natDegree)) = 1 :=
    (induceOnPtsBlocksHom pts B G hB hGpts).map_one
  simp only [slp_relabel_one, h1'] at h1
  simpa using h1.symm

private lemma horner_ys_exists_sep {f : ℤ[X]} (ℓ : Labelling f)
    {pts : List (Fin f.natDegree)} {B : List (List (Fin f.natDegree))}
    {G : Subgroup (Perm (Fin f.natDegree))} (hB : IsPtsBlockSystem pts B G)
    (hGpts : ∀ g ∈ G, ∀ x ∈ pts, g x ∈ pts) (c₀ : ℤ)
    (hinj : Function.Injective fun j : Fin B.length =>
      slpVal ℓ (blockProdAtSLP f.natDegree c₀ B[j]))
    (gNonId : List (Perm (Fin f.natDegree)))
    (hgNonId : ∀ g ∈ gNonId, g ∈ G ∧ blockPermOf B g ≠ 1) :
    let ys := B.map (blockProdAtSLP f.natDegree c₀)
    ∃ c : ℕ, c ≤ B.length * gNonId.length ∧
      ∀ g ∈ gNonId,
        slpVal ℓ ((composeSLPs ys (hornerPtsSLP B.length (List.finRange B.length) (c : ℤ))).relabel g) ≠
          slpVal ℓ (composeSLPs ys (hornerPtsSLP B.length (List.finRange B.length) (c : ℤ))) := by
  intro ys
  let y : Fin B.length → ℂ := fun j => slpVal ℓ (ys.getD j.1 ⟨[]⟩)
  have hy_inj : Function.Injective y := fun i j hij => hinj (by
    simpa [y, ys, List.getD_eq_getElem, i.2, j.2] using hij)
  let polyOf : Perm (Fin f.natDegree) → ℂ[X] := fun g =>
    ∑ j : Fin B.length, C (y (blockPermOf B g j) - y j) * X ^ j.1
  let ps := gNonId.map polyOf
  have hps_ne : ∀ p ∈ ps, p ≠ 0 := by
    intro p hp
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hp
    have hne1 : blockPermOf B g ≠ 1 := (hgNonId g hg).2
    have hex : ∃ j₀ : Fin B.length, blockPermOf B g j₀ ≠ j₀ := by
      by_contra h
      push Not at h
      exact hne1 (Equiv.Perm.ext h)
    obtain ⟨j₀, hj₀⟩ := hex
    intro h0
    have hc := congrArg (fun q : ℂ[X] => q.coeff j₀.1) h0
    change (Polynomial.lcoeff ℂ j₀.1) _ = _ at hc
    rw [map_sum] at hc
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hc
    rw [Finset.sum_eq_single j₀] at hc
    · simp only [↓reduceIte, coeff_zero] at hc
      exact hj₀ (hy_inj (sub_eq_zero.1 hc))
    · intro k _ hk
      have hne_val : j₀.1 ≠ k.1 := fun h => hk (Fin.ext h.symm)
      simp [hne_val]
    · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  have hdeg : ∀ p ∈ ps, p.natDegree ≤ B.length := by
    intro p hp
    obtain ⟨g, _, rfl⟩ := List.mem_map.1 hp
    refine (natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun j _ => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt j.2)
  have hsum : (ps.map Polynomial.natDegree).sum ≤ B.length * gNonId.length := by
    have h1 := List.sum_le_length_nsmul (ps.map Polynomial.natDegree) B.length fun d hd => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hd
      exact hdeg p hp
    simpa [ps, List.length_map, smul_eq_mul, mul_comm] using h1
  obtain ⟨c, hc_le, hc_ne⟩ := exists_nat_eval_ne_zero ps hps_ne
  refine ⟨c, hc_le.trans hsum, fun g hg heq => ?_⟩
  have hne := hc_ne (polyOf g) (List.mem_map.2 ⟨g, hg, rfl⟩)
  have hev : (polyOf g).eval (c : ℂ) = 0 := by
    simp only [polyOf, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, sub_mul]
    rw [Finset.sum_sub_distrib]
    have hL := horner_ys_relabel_eval ℓ hB hGpts c₀ (c : ℤ) (hgNonId g hg).1
    have hR := horner_ys_relabel_eval ℓ hB hGpts c₀ (c : ℤ) G.one_mem
    have h1' : blockPermOf B (1 : Perm (Fin f.natDegree)) = 1 :=
      (induceOnPtsBlocksHom pts B G hB hGpts).map_one
    simp only [slp_relabel_one, h1', Equiv.Perm.one_apply, Int.cast_natCast] at hR
    simp only [Int.cast_natCast] at hL
    have hLR : ∑ j : Fin B.length, y (blockPermOf B g j) * (c : ℂ) ^ j.1 =
        ∑ j : Fin B.length, y j * (c : ℂ) ^ j.1 := by
      have := hL.symm.trans (heq.trans hR)
      dsimp only [y, ys]
      simpa [mul_comm] using this
    exact sub_eq_zero.2 hLR
  exact hne hev

private lemma leaf_sym_meas_arith {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    2 + p * (8 * q + 2) ≤ 40 * p * q ∧ 1 + p * (8 * q + 1) ≤ 40 * p * q :=
  ⟨by nlinarith only [hp, hq], by nlinarith only [hp, hq]⟩

theorem primInvOnPtsP_spec {O : GOracle} (hO : Level0Spec O) (hPS : PraegerSaxl1980)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {M : ℕ} {pts : List (Fin f.natDegree)} {B : List (List (Fin f.natDegree))}
    (hd : 2 ≤ B.length) {gGens uGens : List (Perm (Fin f.natDegree))}
    (hB : IsPtsBlockSystem pts B (genGroup gGens))
    (hGpts : ∀ g ∈ genGroup gGens, ∀ x ∈ pts, g x ∈ pts)
    (hGG : genGroup gGens ≤ GalLab f ℓ) (hUG : genGroup uGens ≤ genGroup gGens)
    (hUidx : (genGroup uGens).relIndex (GalLab f ℓ) ≤ M)
    (hNorm : ∀ g ∈ genGroup gGens, ∀ u ∈ genGroup uGens, g * u * g⁻¹ ∈ genGroup uGens)
    (hK_le_U : ∀ g ∈ genGroup gGens, blockPermOf B g = 1 → g ∈ genGroup uGens)
    (hUne : genGroup uGens ≠ genGroup gGens)
    {gBGens uBGens : List (Perm (Fin B.length))}
    (hPrim : MulAction.IsPreprimitive (genGroup gBGens) (Fin B.length))
    (hBG : genGroup gBGens = (⊤ : Subgroup (genGroup gGens)).map (induceOnPtsBlocksHom pts B (genGroup gGens) hB hGpts))
    (hBU : genGroup uBGens = ((genGroup uGens).subgroupOf (genGroup gGens)).map (induceOnPtsBlocksHom pts B (genGroup gGens) hB hGpts)) :
    let z := (primInvOnPtsP f a M B gGens gBGens uBGens).run O
    let n := f.natDegree
    let d := B.length
    z.WellFormed ∧
    z.VarsIn pts ∧
    z.ConstBitsLe (10 * n + 4 * Nat.size (M + 2) + 20) ∧
    z.gates.length ≤ 40 * (4 ^ d) * d * (n + 2) ∧
    z.deg ≤ 40 * (4 ^ d) * d * (n + 2) ∧
    (∀ g ∈ genGroup gGens, slpVal ℓ (z.relabel g) = slpVal ℓ z ↔ g ∈ genGroup uGens) := by
  classical
  intro z n d
  let G := genGroup gGens
  let U := genGroup uGens
  let φ : G →* Perm (Fin d) := induceOnPtsBlocksHom pts B G hB hGpts
  let G_B := genGroup gBGens
  let U_B := genGroup uBGens
  have hBnd_le : ∀ b ∈ B, b.length ≤ n := fun b hb =>
    (hB.2.1 b hb).2.1.length_le_card.trans (by simp [n])
  have hc₀_spec := sepBlockProdsP_spec hO hg (M := M) hB hGpts hGG hUG hUidx
  set c₀ := (sepBlockProdsP f a (d * d * M + d) B).run O
  set ys := B.map (blockProdAtSLP n c₀)
  have hinj_c₀ : Function.Injective fun j : Fin d => slpVal ℓ (blockProdAtSLP n c₀ B[j]) :=
    hc₀_spec.2.2
  have hys_wf : ∀ y ∈ ys, y.WellFormed := fun y hy => by
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hy
    exact (blockProdAtSLP_spec.{0} n c₀ b).1
  have hys_vars : ∀ y ∈ ys, y.VarsIn pts := fun y hy => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    exact SLP.varsIn_mono (fun x hx => (hB.2.1 b hb).2.2 x hx) (blockProdAtSLP_varsIn c₀ b)
  have hc₀_bit : bitLen c₀ ≤ 4 * n + 2 := by
    have hc0_nat : c₀.natAbs ≤ n ^ 3 := by
      rw [← Int.ofNat_le, Int.natAbs_of_nonneg hc₀_spec.1, Nat.cast_pow]
      exact hc₀_spec.2.1
    have hlt : c₀.natAbs < 2 ^ (3 * n + 1) := by
      calc c₀.natAbs ≤ n ^ 3 := hc0_nat
        _ < (2 ^ n) ^ 3 := Nat.pow_lt_pow_left (Nat.lt_pow_self (a := 2) (by omega)) (by omega)
        _ = 2 ^ (3 * n) := by rw [← pow_mul]; ring_nf
        _ < 2 ^ (3 * n + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
    unfold bitLen
    have := Nat.size_le.2 hlt
    omega
  have hys_bits : ∀ y ∈ ys, y.ConstBitsLe (10 * n + 4 * Nat.size (M + 2) + 20) := fun y hy => by
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hy
    exact blockProdAtSLP_constBitsLe (hc₀_bit.trans (by omega)) (by omega) b
  have hys_meas : ((List.range d).map fun s => (ys.getD s ⟨[]⟩).gates.length).sum ≤ d * (3 * n + 2) ∧
      ((List.range d).map fun s => (ys.getD s ⟨[]⟩).deg).foldr max 1 ≤ 2 * n + 1 := by
    have h1_each : ∀ s ∈ List.range d, (ys.getD s ⟨[]⟩).gates.length ≤ 3 * n + 2 ∧
        (ys.getD s ⟨[]⟩).deg ≤ 2 * n + 1 := by
      intro s hs
      have hsB : s < B.length := List.mem_range.1 hs
      have hsd : s < ys.length := by simpa [ys] using hsB
      rw [List.getD_eq_getElem _ _ hsd, List.getElem_map]
      have hsp := blockProdAtSLP_spec.{0} n c₀ (B[s]'hsB)
      have hb := hBnd_le _ (List.getElem_mem hsB)
      omega
    have hsum1 : ((List.range d).map fun s => (ys.getD s ⟨[]⟩).gates.length).sum ≤
        (List.range d).length * (3 * n + 2) := by
      refine List.sum_le_length_nsmul _ (3 * n + 2) (fun k hk => ?_) |>.trans (by simp [List.length_map])
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hk
      exact (h1_each s hs).1
    rw [List.length_range] at hsum1
    have hfold : ∀ (l : List ℕ), (∀ x ∈ l, x ≤ 2 * n + 1) → l.foldr max 1 ≤ 2 * n + 1 := by
      intro l; induction l with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hx; exact max_le (hx x List.mem_cons_self) (ih fun y hy => hx y (List.mem_cons_of_mem _ hy))
    refine ⟨hsum1, hfold _ fun k hk => ?_⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hk
    exact (h1_each s hs).2
  have hpts_len : d ≤ n := by
    have hcard : d ≤ pts.length := by
      have : (Finset.univ : Finset (Fin d)).card ≤ pts.toFinset.card := by
        let choosePt : Fin d → Fin n := fun i => (B[i]).head ((hB.2.1 _ (List.getElem_mem _)).1)
        refine Finset.card_le_card_of_injOn choosePt (fun i _ => ?_) (fun i _ j _ hij => ?_)
        · simp only [Finset.mem_coe, List.mem_toFinset]
          exact (hB.2.1 _ (List.getElem_mem _)).2.2 _ (List.head_mem _)
        · have hi := List.head_mem ((hB.2.1 _ (List.getElem_mem _)).1 : B[i] ≠ [])
          have hj := List.head_mem ((hB.2.1 _ (List.getElem_mem _)).1 : B[j] ≠ [])
          have hj_eq : choosePt i ∈ B[j] := by change choosePt i = choosePt j at hij; rw [hij]; exact hj
          exact (hB.2.2.1 _ ((hB.2.1 _ (List.getElem_mem _)).2.2 _ hi)).unique hi hj_eq
      simpa using this.trans pts.toFinset_card_le
    exact hcard.trans (hB.1.length_le_card.trans (by simp [n]))
  let liftGens := gGens.map fun g => pairPerm g (blockPermOf B g)
  have hS_lift : ∀ p ∈ genGroup liftGens, PairStableElt n d p :=
    pairStableElt_genGroup (pairStable_liftGens gGens B)
  have hact := isLeftAction_sndPerm (genGroup liftGens) hS_lift
  have hlift_cov : ∀ g₀ ∈ G, ∃ q ∈ genGroup liftGens,
      fstPerm n d q = g₀ ∧ sndPerm n d q = blockPermOf B g₀ := by
    intro g₀ hg₀
    dsimp only [G] at hg₀
    unfold genGroup at hg₀
    induction hg₀ using Subgroup.closure_induction with
    | mem x hx =>
      exact ⟨pairPerm x (blockPermOf B x), mem_genGroup_of_mem (List.mem_map.2 ⟨x, hx, rfl⟩),
        fstPerm_pairPerm _ _, sndPerm_pairPerm _ _⟩
    | one =>
      exact ⟨1, (genGroup liftGens).one_mem, fstPerm_one n d,
        by rw [sndPerm_one]; exact (φ.map_one).symm⟩
    | mul x y hx hy ihx ihy =>
      obtain ⟨qx, hqx, hqx1, hqx2⟩ := ihx
      obtain ⟨qy, hqy, hqy1, hqy2⟩ := ihy
      have hpx := hS_lift qx hqx
      have hpy := hS_lift qy hqy
      refine ⟨qx * qy, (genGroup liftGens).mul_mem hqx hqy,
        by rw [fstPerm_mul hpx hpy, hqx1, hqy1], ?_⟩
      rw [sndPerm_mul hpx hpy, hqx2, hqy2]
      exact (φ.map_mul ⟨x, hx⟩ ⟨y, hy⟩).symm
    | inv x hx ihx =>
      obtain ⟨qx, hqx, hqx1, hqx2⟩ := ihx
      have hpx := hS_lift qx hqx
      refine ⟨qx⁻¹, (genGroup liftGens).inv_mem hqx,
        by rw [fstPerm_inv hpx, hqx1], ?_⟩
      rw [sndPerm_inv hpx, hqx2]
      exact (φ.map_inv ⟨x, hx⟩).symm
  have hlkp_mem : ∀ (orb : List (Perm (Fin d) × Perm (Fin (n + d))))
      (horb_p : ∀ p ∈ orb, p.2 ∈ genGroup liftGens ∧ sndPerm n d p.2 = p.1)
      (σ : Perm (Fin d)) (hσ : ∃ p ∈ orb, p.1 = σ),
      liftLookup n d orb σ ∈ G ∧ blockPermOf B (liftLookup n d orb σ) = σ := by
    intro orb horb_p σ hσ
    dsimp only [liftLookup]
    by_cases h1 : (normPerm σ == 1) = true
    · rw [ite_eq_left h1]
      have hσ1 : σ = 1 := by simpa [normPerm_eq] using h1
      subst hσ1
      exact ⟨G.one_mem, φ.map_one⟩
    · rw [ite_eq_right h1]
      have hex : (orb.find? (fun p => p.1 == normPerm σ)).isSome := by
        rw [List.find?_isSome]
        obtain ⟨p, hp, hpeq⟩ := hσ
        exact ⟨p, hp, by simp [normPerm_eq, hpeq]⟩
      obtain ⟨p, hp_find⟩ := Option.isSome_iff_exists.1 hex
      have hp_mem := List.mem_of_find?_eq_some hp_find
      have hp_eq : p.1 = σ := by
        have := List.find?_some hp_find
        simpa [normPerm_eq, beq_iff_eq] using this
      rw [hp_find]
      have hfs := fst_snd_mem_liftGens hB hGpts (horb_p p hp_mem).1
      refine ⟨hfs.1, ?_⟩
      rw [← hfs.2, (horb_p p hp_mem).2, hp_eq]
  have hφ_mul : ∀ x ∈ G, ∀ y ∈ G,
      blockPermOf B (x⁻¹ * y) = (blockPermOf B x)⁻¹ * blockPermOf B y := fun x hx y hy => by
    have h1 := φ.map_mul ⟨x⁻¹, G.inv_mem hx⟩ ⟨y, hy⟩
    have h2 := φ.map_inv ⟨x, hx⟩
    exact h1.trans (congrArg (· * blockPermOf B y) h2)
  have hUB_norm : ∀ x ∈ G_B, ∀ u ∈ U_B, x * u * x⁻¹ ∈ U_B := by
    intro x hx u hu
    dsimp only [G_B, U_B] at hx hu ⊢
    rw [hBG] at hx; rw [hBU] at hu
    rcases hx with ⟨g, _, rfl⟩
    rcases hu with ⟨u₀, hu₀, rfl⟩
    simp only [SetLike.mem_coe, Subgroup.mem_subgroupOf] at hu₀
    have hconj := hNorm g.1 g.2 u₀.1 hu₀
    rw [hBU]
    refine ⟨⟨g.1 * u₀.1 * g.1⁻¹, G.mul_mem (G.mul_mem g.2 u₀.2) (G.inv_mem g.2)⟩,
      Subgroup.mem_subgroupOf.2 hconj, ?_⟩
    have hgu : (⟨g.1 * u₀.1 * g.1⁻¹, G.mul_mem (G.mul_mem g.2 u₀.2) (G.inv_mem g.2)⟩ : G) =
        g * u₀ * g⁻¹ := rfl
    rw [hgu, φ.map_mul, φ.map_mul, φ.map_inv]
  have hUB_le_GB : U_B ≤ G_B := by
    intro u hu
    dsimp only [U_B, G_B] at hu ⊢
    rw [hBU] at hu; rcases hu with ⟨u₀, _, rfl⟩
    rw [hBG]
    exact ⟨u₀, Subgroup.mem_top _, rfl⟩
  have hmem_U_iff : ∀ g ∈ G, g ∈ U ↔ blockPermOf B g ∈ U_B := by
    intro g hg
    constructor
    · intro hgU
      dsimp only [U_B]
      rw [hBU]
      exact ⟨⟨g, hg⟩, Subgroup.mem_subgroupOf.2 hgU, rfl⟩
    · intro hbg
      dsimp only [U_B] at hbg
      rw [hBU] at hbg
      rcases hbg with ⟨u, hu, hu_eq⟩
      simp only [SetLike.mem_coe, Subgroup.mem_subgroupOf] at hu
      have hker : blockPermOf B (u.1⁻¹ * g) = 1 := by
        have := congrArg (fun p : Perm (Fin d) => (φ u)⁻¹ * p) hu_eq
        change (φ u)⁻¹ * φ u = (φ u)⁻¹ * φ ⟨g, hg⟩ at this
        rw [inv_mul_cancel] at this
        have hm' := hφ_mul u.1 u.2 g hg
        exact hm'.trans this.symm
      have hmem_K := hK_le_U (u.1⁻¹ * g) (G.mul_mem (G.inv_mem u.2) hg) hker
      simpa [mul_assoc] using U.mul_mem hu hmem_K
  have hUB_ne_GB : U_B ≠ G_B := by
    intro heq
    apply hUne
    refine le_antisymm hUG fun g hg => ?_
    rw [hmem_U_iff g hg, heq]
    dsimp only [G_B]
    rw [hBG]
    exact ⟨⟨g, hg⟩, Subgroup.mem_top _, rfl⟩
  dsimp only [z, primInvOnPtsP]
  rw [Prog.run_bind, Prog.run_bind, run_groupOrderP]
  by_cases hgiant : 5 ≤ d ∧ d.factorial ≤ 2 * Nat.card G_B
  · rw [dite_eq_left hgiant]
    have hA_le_GB : alternatingGroup (Fin d) ≤ G_B :=
      (isGiant_iff_card_ge (by omega) G_B).2 hgiant.2
    by_cases htriv : (uBGens.all fun u => normPerm u == 1) = true
    · rw [dite_eq_left htriv]
      have hU_bot : U_B = ⊥ := by
        rw [eq_bot_iff]
        intro u hu
        have : ∀ x ∈ uBGens, x = 1 := fun x hx => by
          simpa [normPerm_eq] using (List.all_eq_true.1 htriv) x hx
        exact (Subgroup.closure_le (⊥ : Subgroup (Perm (Fin d)))).2 (fun x hx => by simp [this x hx]) hu
      have hU_eq_K : ∀ g ∈ G, g ∈ U ↔ blockPermOf B g = 1 := fun g hg => by
        rw [hmem_U_iff g hg, hU_bot, Subgroup.mem_bot]
      have hcard_GB_le_M : Nat.card G_B ≤ M := by
        have hU_rel_G : U.relIndex G = Nat.card G_B := by
          have hUNorm : (U.subgroupOf G).Normal := ⟨fun ⟨u, huG⟩ hu ⟨g, hgG⟩ => by
            simp only [Subgroup.mem_subgroupOf] at hu ⊢
            exact hNorm g hgG u hu⟩
          have he : G_B ≃* (G ⧸ U.subgroupOf G) := by
            let ψ : G →* G_B :=
              { toFun := fun g => ⟨φ g, by dsimp only [G_B]; rw [hBG]; exact ⟨g, Subgroup.mem_top _, rfl⟩⟩
                map_one' := Subtype.ext φ.map_one
                map_mul' := fun x y => Subtype.ext (φ.map_mul x y) }
            have hψ_surj : Function.Surjective ψ := fun ⟨σ, hσ⟩ => by
              dsimp only [G_B] at hσ
              rw [hBG] at hσ; rcases hσ with ⟨g, _, rfl⟩; exact ⟨g, Subtype.ext rfl⟩
            have hψ_ker : ψ.ker = U.subgroupOf G := by
              ext g
              simp only [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.mem_subgroupOf, hU_eq_K g.1 g.2]
              rfl
            exact (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).symm.trans
              (QuotientGroup.quotientMulEquivOfEq hψ_ker)
          exact (Nat.card_congr he.toEquiv).symm
        have hrel_mul := Subgroup.relIndex_mul_relIndex U G (GalLab f ℓ) hUG hGG
        have hG_pos : 0 < G.relIndex (GalLab f ℓ) := by
          change 0 < Nat.card (GalLab f ℓ ⧸ G.subgroupOf (GalLab f ℓ))
          exact Nat.card_pos
        calc Nat.card G_B = U.relIndex G := hU_rel_G.symm
          _ ≤ U.relIndex G * G.relIndex (GalLab f ℓ) := Nat.le_mul_of_pos_right _ hG_pos
          _ = U.relIndex (GalLab f ℓ) := hrel_mul
          _ ≤ M := hUidx
      have hfin : ∃ S : Finset (Perm (Fin d)), S.card ≤ max M 1 ∧
          ∀ p ∈ genGroup liftGens, normPerm (sndPerm n d p * 1) ∈ S := by
        let S : Finset (Perm (Fin d)) := (G_B : Set (Perm (Fin d))).toFinset
        refine ⟨S, ?_, fun p hp => ?_⟩
        · rw [← Nat.card_eq_card_toFinset]; exact hcard_GB_le_M.trans (le_max_left M 1)
        · have hfs := fst_snd_mem_liftGens hB hGpts hp
          simp only [S, Set.mem_toFinset, SetLike.mem_coe, normPerm_eq, mul_one]
          rw [hfs.2]
          dsimp only [G_B]; rw [hBG]; exact ⟨⟨_, hfs.1⟩, Subgroup.mem_top _, rfl⟩
      have horb_spec := actionOrbitBFSP_spec O (le_max_right M 1) hact hfin
      set orbRaw := (actionOrbitBFSP (fun p σ => normPerm (sndPerm n d p * σ)) liftGens
        (1 : Perm (Fin d)) (max M 1)).run O
      have horb_take : orbRaw.take (max M 1) = orbRaw := List.take_of_length_le horb_spec.2.1
      simp only [Prog.run_bind, Prog.run_pure']
      rw [horb_take]
      set gNonId := (orbRaw.filter fun p => p.1 != 1).map (fun p => fstPerm n d p.2)
      have hgNonId : ∀ g ∈ gNonId, g ∈ G ∧ blockPermOf B g ≠ 1 := by
        intro g hg_m
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg_m
        obtain ⟨hp_orb, hp_ne⟩ := List.mem_filter.1 hp
        have hfs := fst_snd_mem_liftGens hB hGpts (horb_spec.2.2.1 p hp_orb).1
        refine ⟨hfs.1, ?_⟩
        have hne1 : p.1 ≠ 1 := by simpa using hp_ne
        have hpeq := (horb_spec.2.2.1 p hp_orb).2
        simp only [normPerm_eq, mul_one] at hpeq
        rwa [← hfs.2, hpeq]
      obtain ⟨c_ex, hc_le, hc_sep⟩ := horner_ys_exists_sep ℓ hB hGpts c₀ hinj_c₀ gNonId hgNonId
      let test : ℤ → GProg Bool := fun c =>
        sepFromOneP f a (max M 1) (composeSLPs ys (hornerPtsSLP d (List.finRange d) c)) gNonId
      have hgal_orb : ∀ c : ℤ,
          ∃ Eset : Finset ℂ,
            Eset.card ≤ max M 1 + 1 ∧
            (∀ e ∈ Eset, ∃ π : Perm (Fin n),
              e = slpVal ℓ ((composeSLPs ys (hornerPtsSLP d (List.finRange d) c)).relabel π)) ∧
            (∀ π ∈ GalLab f ℓ, ∀ e ∈ Eset, ∀ σ : Perm (Fin n),
              e = slpVal ℓ ((composeSLPs ys (hornerPtsSLP d (List.finRange d) c)).relabel σ) →
              slpVal ℓ ((composeSLPs ys (hornerPtsSLP d (List.finRange d) c)).relabel ⇑(π * σ)) ∈ Eset) ∧
            (∀ p ∈ gNonId.map fun g => ((1 : Perm (Fin n)), g),
              slpVal ℓ ((composeSLPs ys (hornerPtsSLP d (List.finRange d) c)).relabel p.1) ∈ Eset ∧
              slpVal ℓ ((composeSLPs ys (hornerPtsSLP d (List.finRange d) c)).relabel p.2) ∈ Eset) := by
        intro c
        refine galOrbit_finset_of_stab (f := f) (ℓ := ℓ) (M := max M 1)
          (hUG.trans hGG) (hUidx.trans (le_max_left M 1)) (fun u hu => ?_)
          (pairs := gNonId.map fun g => ((1 : Perm (Fin n)), g)) (fun p hp => ?_)
        · have huG : u ∈ G := hUG hu
          rw [hU_eq_K u huG] at hu
          exact horner_ys_ker_fix ℓ hB hGpts c₀ c huG hu
        · obtain ⟨g, hg_m, rfl⟩ := List.mem_map.1 hp
          exact ⟨(GalLab f ℓ).one_mem, hGG (hgNonId g hg_m).1⟩
      have hex : ∃ k : ℕ, k ≤ d * gNonId.length ∧ (test ((0 + k : ℕ) : ℤ)).run O = true := by
        refine ⟨c_ex, hc_le, ?_⟩
        rw [Nat.zero_add]
        dsimp only [test, sepFromOneP]
        rw [sepPairsRelabelP_spec hO hg (hgal_orb (c_ex : ℤ))]
        intro p hp
        obtain ⟨g, hg_m, rfl⟩ := List.mem_map.1 hp
        rw [slp_relabel_one]
        exact (hc_sep g hg_m).symm
      have hc1_spec := findSepIntP_spec O 0 (d * gNonId.length) test hex
      set c₁ := (findSepIntP 0 (d * gNonId.length) test).run O
      have hc1_sep : ∀ g ∈ gNonId,
          slpVal ℓ ((composeSLPs ys (hornerPtsSLP d (List.finRange d) c₁)).relabel g) ≠
            slpVal ℓ (composeSLPs ys (hornerPtsSLP d (List.finRange d) c₁)) := by
        have htrue := hc1_spec.2.2
        dsimp only [test, sepFromOneP] at htrue
        rw [sepPairsRelabelP_spec hO hg (hgal_orb c₁)] at htrue
        intro g hg_m heq
        exact htrue ((1 : Perm (Fin n)), g) (List.mem_map.2 ⟨g, hg_m, rfl⟩)
          (by rw [slp_relabel_one]; exact heq.symm)
      have hgNonId_len : gNonId.length ≤ max M 1 := by
        calc gNonId.length = (orbRaw.filter fun p => p.1 != 1).length := List.length_map _
          _ ≤ orbRaw.length := List.length_filter_le _ _
          _ ≤ max M 1 := horb_spec.2.1
      have hc1_bit : bitLen c₁ ≤ 10 * n + 4 * Nat.size (M + 2) + 20 := by
        have h1 := hc1_spec.1; have h2 := hc1_spec.2.1
        have hdg_le : d * gNonId.length ≤ d * max M 1 := Nat.mul_le_mul_left d hgNonId_len
        have hnat : c₁.natAbs ≤ d * max M 1 := by omega
        have hd2 : d < 2 ^ d := Nat.lt_pow_self (a := 2) (by omega)
        have hm_pow : M + 2 < 2 ^ Nat.size (M + 2) := Nat.size_le.1 le_rfl
        have hlt : c₁.natAbs < 2 ^ (d + Nat.size (M + 2)) := by
          calc c₁.natAbs ≤ d * max M 1 := hnat
            _ ≤ d * (M + 2) := Nat.mul_le_mul_left d (by omega)
            _ < 2 ^ d * 2 ^ Nat.size (M + 2) := Nat.mul_lt_mul'' hd2 hm_pow
            _ = 2 ^ (d + Nat.size (M + 2)) := (pow_add 2 d _).symm
        unfold bitLen
        have := Nat.size_le.2 hlt
        omega
      have hG_horner := hornerPtsSLP_spec.{0} (List.finRange d) c₁
      have hmeas := composeSLPs_measure_le ys (hornerPtsSLP d (List.finRange d) c₁)
      have hG_len : (hornerPtsSLP d (List.finRange d) c₁).gates.length ≤ 3 * d + 2 := by
        simpa using hG_horner.2.2.1.le
      have hG_deg : (hornerPtsSLP d (List.finRange d) c₁).deg ≤ 2 * d + 1 := by
        simpa using hG_horner.2.2.2.1
      have h4d_pos : 1 ≤ 4 ^ d := Nat.one_le_pow d 4 (by omega)
      refine ⟨composeSLPs_wellFormed hys_wf hG_horner.1,
        composeSLPs_varsIn hys_vars,
        composeSLPs_constBitsLe (by omega) hys_bits (hG_horner.2.2.2.2.2.1 (by omega) hc1_bit),
        ?_, ?_, fun g hgG => ?_⟩
      · calc (composeSLPs ys (hornerPtsSLP d (List.finRange d) c₁)).gates.length
            ≤ 1 + ((List.range d).map fun s => (ys.getD s ⟨[]⟩).gates.length).sum +
                (hornerPtsSLP d (List.finRange d) c₁).gates.length + 1 := hmeas.1
          _ ≤ 1 + d * (3 * n + 2) + (3 * d + 2) + 1 := by omega
          _ ≤ 40 * d * (n + 2) := by nlinarith only [hd, hpts_len]
          _ = 40 * 1 * d * (n + 2) := by ring
          _ ≤ 40 * (4 ^ d) * d * (n + 2) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 40 h4d_pos))
      · calc (composeSLPs ys (hornerPtsSLP d (List.finRange d) c₁)).deg
            ≤ max (((List.range d).map fun s => (ys.getD s ⟨[]⟩).deg).foldr max 1)
                ((hornerPtsSLP d (List.finRange d) c₁).deg *
                  (((List.range d).map fun s => (ys.getD s ⟨[]⟩).deg).foldr max 1 + 1)) := hmeas.2.2.2
          _ ≤ max (2 * n + 1) ((2 * d + 1) * (2 * n + 2)) := max_le_max hys_meas.2
              (Nat.mul_le_mul hG_deg (by omega))
          _ ≤ 40 * d * (n + 2) := max_le (by nlinarith only [hd, hpts_len]) (by nlinarith only [hd, hpts_len])
          _ = 40 * 1 * d * (n + 2) := by ring
          _ ≤ 40 * (4 ^ d) * d * (n + 2) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 40 h4d_pos))
      · rw [hU_eq_K g hgG]
        constructor
        · intro heq
          by_contra hne
          obtain ⟨q, hq, _, hq2⟩ := hlift_cov g hgG
          obtain ⟨p, hp, hp1⟩ := horb_spec.2.2.2.1 q hq
          have hp_eq : p.1 = blockPermOf B g := by
            have hp1' : p.1 = sndPerm n d q := by simpa [normPerm_eq, mul_one] using hp1
            exact hp1'.trans hq2
          have hp_filt : p ∈ orbRaw.filter fun p => p.1 != 1 :=
            List.mem_filter.2 ⟨hp, by simp [hp_eq, hne]⟩
          let g' := fstPerm n d p.2
          have hg'_mem : g' ∈ gNonId := List.mem_map.2 ⟨p, hp_filt, rfl⟩
          have hg'_prop := hgNonId g' hg'_mem
          have hk_ker : blockPermOf B (g'⁻¹ * g) = 1 := by
            have hfs := fst_snd_mem_liftGens hB hGpts (horb_spec.2.2.1 p hp).1
            have hpeq := (horb_spec.2.2.1 p hp).2
            simp only [normPerm_eq, mul_one] at hpeq
            have hg'B : blockPermOf B g' = blockPermOf B g := by rw [← hfs.2, hpeq, hp_eq]
            have hmul := hφ_mul _ hg'_prop.1 _ hgG
            rw [hmul, hg'B, inv_mul_cancel]
          have hk_fix := horner_ys_ker_fix ℓ hB hGpts c₀ c₁
            (G.mul_mem (G.inv_mem hg'_prop.1) hgG) hk_ker
          have hcomp : slpVal ℓ ((composeSLPs ys (hornerPtsSLP d (List.finRange d) c₁)).relabel g) =
              slpVal ℓ ((composeSLPs ys (hornerPtsSLP d (List.finRange d) c₁)).relabel g') := by
            have hgg' : g = g' * (g'⁻¹ * g) := by group
            conv_lhs => rw [hgg', ← slp_relabel_comp]
            exact slpVal_relabel_eq_of_mem_galLab (hGG hg'_prop.1) hk_fix
          exact hc1_sep g' hg'_mem (hcomp.symm.trans heq)
        · intro hker
          exact horner_ys_ker_fix ℓ hB hGpts c₀ c₁ hgG hker
    · rw [dite_eq_right htriv, Prog.run_pure']
      have hU_ne_bot : U_B ≠ ⊥ := by
        intro hbot
        apply htriv
        rw [List.all_eq_true]
        intro u hu
        have hu_mem : u ∈ U_B := mem_genGroup_of_mem hu
        rw [hbot, Subgroup.mem_bot] at hu_mem
        simp [normPerm_eq, hu_mem]
      have hU_alt := alt_of_giant_normal_ne_bot hgiant.1 hA_le_GB hUB_le_GB hUB_ne_GB hUB_norm hU_ne_bot
      have hG_vdm := vdmPtsSLP_spec.{0} (List.finRange d)
      have hmeas := composeSLPs_measure_le ys (vdmPtsSLP d (List.finRange d))
      have hG_len : (vdmPtsSLP d (List.finRange d)).gates.length ≤ d * d + d + 1 := by
        have := hG_vdm.2.2.2.1
        simp only [List.length_finRange] at this
        have hdd : d * (d - 1) ≤ d * d := Nat.mul_le_mul_left d (Nat.sub_le d 1)
        omega
      have hG_deg : (vdmPtsSLP d (List.finRange d)).deg ≤ d * d + 1 := by
        have := hG_vdm.2.2.2.2.1
        simp only [List.length_finRange] at this
        omega
      have hd_4d : d ≤ 4 ^ d := (Nat.lt_pow_self (a := 2) (by omega)).le.trans
        (Nat.pow_le_pow_left (by omega : 2 ≤ 4) d)
      have hdd4 : 4 ≤ d * d := Nat.mul_le_mul hd hd
      refine ⟨composeSLPs_wellFormed hys_wf hG_vdm.1,
        composeSLPs_varsIn hys_vars,
        composeSLPs_constBitsLe (by omega) hys_bits (hG_vdm.2.2.1 (by omega)),
        ?_, ?_, fun g hgG => ?_⟩
      · calc (composeSLPs ys (vdmPtsSLP d (List.finRange d))).gates.length
            ≤ 1 + ((List.range d).map fun s => (ys.getD s ⟨[]⟩).gates.length).sum +
                (vdmPtsSLP d (List.finRange d)).gates.length + 1 := hmeas.1
          _ ≤ d * (3 * n + 2) + (d * d + d + 3) := by omega
          _ ≤ (d * d) * (3 * n + 2) + 4 * (d * d) := by
              have hdl : d ≤ d * d := Nat.le_mul_of_pos_right d (by omega)
              exact Nat.add_le_add (Nat.mul_le_mul_right (3 * n + 2) hdl) (by omega)
          _ = (d * d) * (3 * n + 6) := by ring
          _ ≤ (d * d) * (40 * (n + 2)) := Nat.mul_le_mul_left _ (by omega)
          _ = 40 * d * d * (n + 2) := by ring
          _ ≤ 40 * (4 ^ d) * d * (n + 2) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 40 hd_4d))
      · calc (composeSLPs ys (vdmPtsSLP d (List.finRange d))).deg
            ≤ max (((List.range d).map fun s => (ys.getD s ⟨[]⟩).deg).foldr max 1)
                ((vdmPtsSLP d (List.finRange d)).deg *
                  (((List.range d).map fun s => (ys.getD s ⟨[]⟩).deg).foldr max 1 + 1)) := hmeas.2.2.2
          _ ≤ max (2 * n + 1) ((d * d + 1) * (2 * n + 2)) := max_le_max hys_meas.2
              (Nat.mul_le_mul hG_deg (by omega))
          _ ≤ 40 * (d * d) * (n + 2) := max_le (by nlinarith only [hd, hdd4]) (by
              have h1 : d * d + 1 ≤ 2 * (d * d) := by omega
              have h2 : 2 * n + 2 ≤ 2 * (n + 2) := by omega
              calc (d * d + 1) * (2 * n + 2) ≤ (2 * (d * d)) * (2 * (n + 2)) := Nat.mul_le_mul h1 h2
                _ = 4 * (d * d) * (n + 2) := by ring
                _ ≤ 40 * (d * d) * (n + 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
          _ = 40 * d * d * (n + 2) := by ring
          _ ≤ 40 * (4 ^ d) * d * (n + 2) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 40 hd_4d))
      · let y : Fin d → ℂ := fun j => slpVal ℓ (ys.getD j.1 ⟨[]⟩)
        have hy_eq : ∀ k : Fin d, y k = slpVal ℓ (blockProdAtSLP n c₀ B[k]) := fun k => by
          dsimp only [y, ys]
          rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact k.2), List.getElem_map]
          rfl
        have hy_inj : Function.Injective y := fun i j hij => hinj_c₀ (by
          dsimp only; rw [← hy_eq i, ← hy_eq j]; exact hij)
        have hvdm_ne : (Matrix.vandermonde y).det ≠ 0 := vdm_det_ne_zero_of_injective hy_inj
        have hLHS : slpVal ℓ ((composeSLPs ys (vdmPtsSLP d (List.finRange d))).relabel g) =
            (Equiv.Perm.sign (blockPermOf B g) : ℂ) * (Matrix.vandermonde y).det := by
          rw [slpVal_composeSLPs_relabel, vdmFinRange_eval]
          have heq_fun : (fun s : Fin d => slpVal ℓ ((ys.getD s.1 ⟨[]⟩).relabel g)) =
              y ∘ blockPermOf B g := funext fun s => ys_eval_relabel_eq ℓ hB hGpts c₀ hgG s
          rw [heq_fun]
          exact vdm_det_comp_perm y (blockPermOf B g)
        have hRHS : slpVal ℓ (composeSLPs ys (vdmPtsSLP d (List.finRange d))) =
            (Matrix.vandermonde y).det := by
          unfold slpVal
          rw [composeSLPs_eval, vdmFinRange_eval]
          rfl
        rw [hLHS, hRHS, hmem_U_iff g hgG, hU_alt.1, Equiv.Perm.mem_alternatingGroup]
        constructor
        · intro heq
          have h1 : ((Equiv.Perm.sign (blockPermOf B g) : ℂ) - 1) * (Matrix.vandermonde y).det = 0 := by
            linear_combination heq
          rcases mul_eq_zero.1 h1 with hzero | hdet
          · rcases Int.units_eq_one_or (Equiv.Perm.sign (blockPermOf B g)) with hpos | hneg
            · exact hpos
            · rw [hneg] at hzero; norm_num at hzero
          · exact absurd hdet hvdm_ne
        · intro hsign; rw [hsign]; simp
  · rw [dite_eq_right hgiant]
    have hcard_GB_le : Nat.card G_B ≤ 4 ^ d := card_nonGiant_perm_le hd hPrim hPS hgiant
    have hcap1 : 1 ≤ 4 ^ d := Nat.one_le_pow d 4 (by omega)
    have hfin : ∃ S : Finset (Perm (Fin d)), S.card ≤ 4 ^ d ∧
        ∀ p ∈ genGroup liftGens, normPerm (sndPerm n d p * 1) ∈ S := by
      let S : Finset (Perm (Fin d)) := (G_B : Set (Perm (Fin d))).toFinset
      refine ⟨S, ?_, fun p hp => ?_⟩
      · rw [← Nat.card_eq_card_toFinset]; exact hcard_GB_le
      · have hfs := fst_snd_mem_liftGens hB hGpts hp
        simp only [S, Set.mem_toFinset, SetLike.mem_coe, normPerm_eq, mul_one]
        rw [hfs.2]
        dsimp only [G_B]; rw [hBG]
        exact ⟨⟨_, hfs.1⟩, Subgroup.mem_top _, rfl⟩
    have horb_spec := actionOrbitBFSP_spec O hcap1 hact hfin
    set orbRaw := (actionOrbitBFSP (fun p σ => normPerm (sndPerm n d p * σ)) liftGens
      (1 : Perm (Fin d)) (4 ^ d)).run O
    have hcard_UB_le : Nat.card U_B ≤ 4 ^ d := (Subgroup.card_le_of_le hUB_le_GB).trans hcard_GB_le
    have huElts_spec := allGroupEltsP_spec O uBGens hcap1 hcard_UB_le
    set uEltsRaw := (allGroupEltsP d uBGens (4 ^ d)).run O
    have hUB_idx : U_B.relIndex G_B ≤ 4 ^ d := by
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (U_B.subgroupOf G_B)
      have hpos : 0 < Nat.card (U_B.subgroupOf G_B) := Nat.card_pos
      have h1 : U_B.relIndex G_B ≤ Nat.card G_B := by
        change Nat.card (G_B ⧸ U_B.subgroupOf G_B) ≤ Nat.card G_B
        exact (Nat.le_mul_of_pos_right _ hpos).trans_eq hmul.symm
      exact h1.trans hcard_GB_le
    have htsGB_spec := cosetSubgroupBFSP_spec O gBGens (memGenP d uBGens) (4 ^ d) U_B
      hUB_le_GB (fun σ _ => memGenP_spec O d uBGens σ) hUB_idx
    set tsGBRaw := (cosetSubgroupBFSP d gBGens (memGenP d uBGens) (4 ^ d)).run O
    have horb_take : orbRaw.take (4 ^ d) = orbRaw := List.take_of_length_le horb_spec.2.1
    have huElts_take : uEltsRaw.take (4 ^ d) = uEltsRaw := List.take_of_length_le huElts_spec.2.2.1
    have htsGB_take : tsGBRaw.2.take (4 ^ d) = tsGBRaw.2 :=
      List.take_of_length_le (htsGB_spec.2.2.2.2.trans (le_of_eq (max_eq_left hcap1)))
    simp only [primInvElseP, Prog.run_bind]
    rw [horb_take, huElts_take, htsGB_take]
    have horb_all : ∀ σ ∈ G_B, ∃ p ∈ orbRaw, p.1 = σ := fun σ hσ => by
      dsimp only [G_B] at hσ
      rw [hBG] at hσ
      rcases hσ with ⟨g, _, rfl⟩
      obtain ⟨q, hq, _, hq2⟩ := hlift_cov g.1 g.2
      obtain ⟨p, hp, hp1⟩ := horb_spec.2.2.2.1 q hq
      have hp1' : p.1 = sndPerm n d q := by simpa [normPerm_eq, mul_one] using hp1
      exact ⟨p, hp, hp1'.trans hq2⟩
    set ts_UK := uEltsRaw.map (liftLookup n d orbRaw)
    set ts_GU := tsGBRaw.2.map (liftLookup n d orbRaw)
    set gNonId := (orbRaw.filter fun p => p.1 != 1).map (fun p => fstPerm n d p.2)
    have hgNonId : ∀ g ∈ gNonId, g ∈ G ∧ blockPermOf B g ≠ 1 := by
      intro g hg_m
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg_m
      obtain ⟨hp_orb, hp_ne⟩ := List.mem_filter.1 hp
      have hfs := fst_snd_mem_liftGens hB hGpts (horb_spec.2.2.1 p hp_orb).1
      refine ⟨hfs.1, ?_⟩
      have hne1 : p.1 ≠ 1 := by simpa using hp_ne
      have hpeq := (horb_spec.2.2.1 p hp_orb).2
      simp only [normPerm_eq, mul_one] at hpeq
      rwa [← hfs.2, hpeq]
    let K_blk' : Subgroup (Perm (Fin n)) :=
      { carrier := { g | g ∈ G ∧ blockPermOf B g = 1 }
        one_mem' := ⟨G.one_mem, φ.map_one⟩
        mul_mem' := fun {a b} ha hb => ⟨G.mul_mem ha.1 hb.1, by
          have := φ.map_mul ⟨a, ha.1⟩ ⟨b, hb.1⟩
          change blockPermOf B (a * b) = blockPermOf B a * blockPermOf B b at this
          rw [this, ha.2, hb.2, mul_one]⟩
        inv_mem' := fun {a} ha => ⟨G.inv_mem ha.1, by
          have := φ.map_inv ⟨a, ha.1⟩
          change blockPermOf B a⁻¹ = (blockPermOf B a)⁻¹ at this
          rw [this, ha.2, inv_one]⟩ }
    have hK_le_G : K_blk' ≤ G := fun _ h => h.1
    have hK_le_U' : K_blk' ≤ U := fun g hg => hK_le_U g hg.1 hg.2
    have hK_idx_M : K_blk'.relIndex (GalLab f ℓ) ≤ 4 ^ d * M := by
      have hKU_rel : K_blk'.relIndex U ≤ 4 ^ d := by
        let mapKU : U ⧸ K_blk'.subgroupOf U → U_B := Quotient.lift (fun u : U =>
            (⟨blockPermOf B u.1, by dsimp only [U_B]; rw [hBU]; exact ⟨⟨u.1, hUG u.2⟩, Subgroup.mem_subgroupOf.2 u.2, rfl⟩⟩ : U_B)) fun a b hab => by
          have hab' := (QuotientGroup.leftRel_apply).1 hab
          have hker : blockPermOf B (a.1⁻¹ * b.1) = 1 := hab'.2
          have hmul := hφ_mul a.1 (hUG a.2) b.1 (hUG b.2)
          rw [hmul] at hker
          exact Subtype.ext (inv_mul_eq_one.1 hker)
        have hinj : Function.Injective mapKU := by
          refine Quotient.ind₂ fun a b h => Quotient.sound ?_
          change (QuotientGroup.leftRel _) a b
          rw [QuotientGroup.leftRel_apply]
          have heq : blockPermOf B a.1 = blockPermOf B b.1 := congrArg Subtype.val h
          refine ⟨G.mul_mem (G.inv_mem (hUG a.2)) (hUG b.2), ?_⟩
          change blockPermOf B (a.1⁻¹ * b.1) = 1
          have hmul := hφ_mul a.1 (hUG a.2) b.1 (hUG b.2)
          rw [hmul, heq, inv_mul_cancel]
        calc K_blk'.relIndex U = Nat.card (U ⧸ K_blk'.subgroupOf U) := rfl
          _ ≤ Nat.card U_B := Nat.card_le_card_of_injective mapKU hinj
          _ ≤ 4 ^ d := hcard_UB_le
      have hmul := Subgroup.relIndex_mul_relIndex K_blk' U (GalLab f ℓ) hK_le_U' (hUG.trans hGG)
      rw [← hmul]
      exact Nat.mul_le_mul hKU_rel hUidx
    obtain ⟨c_ex, hc_le, hc_sep⟩ := horner_ys_exists_sep ℓ hB hGpts c₀ hinj_c₀ gNonId hgNonId
    let test : ℤ → GProg Bool := fun c =>
      sepFromOneP f a (4 ^ d * M + 1) (composeSLPs ys (hornerPtsSLP d (List.finRange d) c)) gNonId
    have hgal_orb : ∀ c : ℤ,
        ∃ Eset : Finset ℂ,
          Eset.card ≤ (4 ^ d * M + 1) + 1 ∧
          (∀ e ∈ Eset, ∃ π : Perm (Fin n),
            e = slpVal ℓ ((composeSLPs ys (hornerPtsSLP d (List.finRange d) c)).relabel π)) ∧
          (∀ π ∈ GalLab f ℓ, ∀ e ∈ Eset, ∀ σ : Perm (Fin n),
            e = slpVal ℓ ((composeSLPs ys (hornerPtsSLP d (List.finRange d) c)).relabel σ) →
            slpVal ℓ ((composeSLPs ys (hornerPtsSLP d (List.finRange d) c)).relabel ⇑(π * σ)) ∈ Eset) ∧
          (∀ p ∈ gNonId.map fun g => ((1 : Perm (Fin n)), g),
            slpVal ℓ ((composeSLPs ys (hornerPtsSLP d (List.finRange d) c)).relabel p.1) ∈ Eset ∧
            slpVal ℓ ((composeSLPs ys (hornerPtsSLP d (List.finRange d) c)).relabel p.2) ∈ Eset) := by
      intro c
      refine galOrbit_finset_of_stab (f := f) (ℓ := ℓ) (M := 4 ^ d * M + 1)
        (hK_le_G.trans hGG) (hK_idx_M.trans (Nat.le_succ _)) (fun k hk => ?_)
        (pairs := gNonId.map fun g => ((1 : Perm (Fin n)), g)) (fun p hp => ?_)
      · exact horner_ys_ker_fix ℓ hB hGpts c₀ c hk.1 hk.2
      · obtain ⟨g, hg_m, rfl⟩ := List.mem_map.1 hp
        exact ⟨(GalLab f ℓ).one_mem, hGG (hgNonId g hg_m).1⟩
    have hex : ∃ k : ℕ, k ≤ d * gNonId.length ∧ (test ((0 + k : ℕ) : ℤ)).run O = true := by
      refine ⟨c_ex, hc_le, ?_⟩
      rw [Nat.zero_add]
      dsimp only [test, sepFromOneP]
      rw [sepPairsRelabelP_spec hO hg (hgal_orb (c_ex : ℤ))]
      intro p hp
      obtain ⟨g, hg_m, rfl⟩ := List.mem_map.1 hp
      rw [slp_relabel_one]
      exact (hc_sep g hg_m).symm
    have hc1_spec := findSepIntP_spec O 0 (d * gNonId.length) test hex
    set c₁ := (findSepIntP 0 (d * gNonId.length) test).run O
    have hc1_sep : ∀ g ∈ gNonId,
        slpVal ℓ ((composeSLPs ys (hornerPtsSLP d (List.finRange d) c₁)).relabel g) ≠
          slpVal ℓ (composeSLPs ys (hornerPtsSLP d (List.finRange d) c₁)) := by
      have htrue := hc1_spec.2.2
      dsimp only [test, sepFromOneP] at htrue
      rw [sepPairsRelabelP_spec hO hg (hgal_orb c₁)] at htrue
      intro g hg_m heq
      exact htrue ((1 : Perm (Fin n)), g) (List.mem_map.2 ⟨g, hg_m, rfl⟩)
        (by rw [slp_relabel_one]; exact heq.symm)
    set z₀ := composeSLPs ys (hornerPtsSLP d (List.finRange d) c₁)
    have hG_horner := hornerPtsSLP_spec.{0} (List.finRange d) c₁
    have hz₀_wf : z₀.WellFormed := composeSLPs_wellFormed hys_wf hG_horner.1
    have hz₀_vars : z₀.VarsIn pts := composeSLPs_varsIn hys_vars
    have hgNonId_len : gNonId.length ≤ 4 ^ d := by
      calc gNonId.length = (orbRaw.filter fun p => p.1 != 1).length := List.length_map _
        _ ≤ orbRaw.length := List.length_filter_le _ _
        _ ≤ 4 ^ d := horb_spec.2.1
    have hc1_bit : bitLen c₁ ≤ 10 * n + 4 * Nat.size (M + 2) + 20 := by
      have h1 := hc1_spec.1; have h2 := hc1_spec.2.1
      have hdg_le : d * gNonId.length ≤ d * 4 ^ d := Nat.mul_le_mul_left d hgNonId_len
      have hnat : c₁.natAbs ≤ d * 4 ^ d := by omega
      have hlt : c₁.natAbs < 2 ^ (3 * n + 1) := by
        have hd2 : d < 2 ^ n :=
          (Nat.lt_pow_self (a := 2) (by omega)).trans_le (Nat.pow_le_pow_right (by omega) hpts_len)
        have h4d : 4 ^ d ≤ 2 ^ (2 * n) := by
          calc 4 ^ d = 2 ^ (2 * d) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
            _ ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by omega) (by omega)
        calc c₁.natAbs ≤ d * 4 ^ d := hnat
          _ < 2 ^ n * 4 ^ d := Nat.mul_lt_mul_of_pos_right hd2 hcap1
          _ ≤ 2 ^ n * 2 ^ (2 * n) := Nat.mul_le_mul_left _ h4d
          _ = 2 ^ (3 * n) := by rw [← pow_add]; ring_nf
          _ < 2 ^ (3 * n + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
      unfold bitLen; have := Nat.size_le.2 hlt; omega
    have hz₀_bits : z₀.ConstBitsLe (10 * n + 4 * Nat.size (M + 2) + 20) :=
      composeSLPs_constBitsLe (by omega) hys_bits (hG_horner.2.2.2.2.2.1 (by omega) hc1_bit)
    have horb_p : ∀ p ∈ orbRaw, p.2 ∈ genGroup liftGens ∧ sndPerm n d p.2 = p.1 := fun p hp => by
      have h := horb_spec.2.2.1 p hp
      simp only [normPerm_eq, mul_one] at h
      exact h
    have htr_UK : IsLeftTransversal U K_blk' ts_UK := by
      refine ⟨fun t ht => ?_, ?_, fun t₁ h1 t₂ h2 hmem => ?_, fun u hu => ?_⟩
      · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 ht
        have hσ_mem : σ ∈ U_B := (huElts_spec.2.2.2 σ).1 hσ
        obtain ⟨hmemG, hblock⟩ := hlkp_mem orbRaw horb_p σ (horb_all σ (hUB_le_GB hσ_mem))
        exact (hmem_U_iff _ hmemG).2 (by rw [hblock]; exact hσ_mem)
      · rw [List.nodup_map_iff_inj_on huElts_spec.1]
        intro σ₁ h1 σ₂ h2 heq
        have p1 := (hlkp_mem orbRaw horb_p σ₁ (horb_all σ₁ (hUB_le_GB ((huElts_spec.2.2.2 σ₁).1 h1)))).2
        have p2 := (hlkp_mem orbRaw horb_p σ₂ (horb_all σ₂ (hUB_le_GB ((huElts_spec.2.2.2 σ₂).1 h2)))).2
        rw [← p1, ← p2, heq]
      · obtain ⟨σ₁, hσ₁, rfl⟩ := List.mem_map.1 h1
        obtain ⟨σ₂, hσ₂, rfl⟩ := List.mem_map.1 h2
        have hl1 := hlkp_mem orbRaw horb_p σ₁ (horb_all σ₁ (hUB_le_GB ((huElts_spec.2.2.2 σ₁).1 hσ₁)))
        have hl2 := hlkp_mem orbRaw horb_p σ₂ (horb_all σ₂ (hUB_le_GB ((huElts_spec.2.2.2 σ₂).1 hσ₂)))
        have hmul := hφ_mul _ hl1.1 _ hl2.1
        have hke : blockPermOf B ((liftLookup n d orbRaw σ₁)⁻¹ * liftLookup n d orbRaw σ₂) = 1 := hmem.2
        rw [hke, hl1.2, hl2.2] at hmul
        have hσeq : σ₁ = σ₂ := inv_mul_eq_one.1 hmul.symm
        subst hσeq; rfl
      · have hσ : blockPermOf B u ∈ U_B := by
          dsimp only [U_B]; rw [hBU]; exact ⟨⟨u, hUG hu⟩, Subgroup.mem_subgroupOf.2 hu, rfl⟩
        have hmem_l : blockPermOf B u ∈ uEltsRaw := (huElts_spec.2.2.2 _).2 hσ
        refine ⟨liftLookup n d orbRaw (blockPermOf B u), List.mem_map.2 ⟨_, hmem_l, rfl⟩, ?_⟩
        have hl := hlkp_mem orbRaw horb_p (blockPermOf B u) (horb_all _ (hUB_le_GB hσ))
        refine ⟨G.mul_mem (G.inv_mem hl.1) (hUG hu), ?_⟩
        have hmul := hφ_mul _ hl.1 _ (hUG hu)
        rw [hmul, hl.2, inv_mul_cancel]
    have htr_GU : IsLeftTransversal G U ts_GU := by
      have hts_B := htsGB_spec.2.2.1
      refine ⟨fun t ht => ?_, ?_, fun t₁ h1 t₂ h2 hmem => ?_, fun g hg => ?_⟩
      · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 ht
        exact (hlkp_mem orbRaw horb_p σ (horb_all σ (hts_B.1 σ hσ))).1
      · rw [List.nodup_map_iff_inj_on hts_B.2.1]
        intro σ₁ h1 σ₂ h2 heq
        have p1 := (hlkp_mem orbRaw horb_p σ₁ (horb_all σ₁ (hts_B.1 σ₁ h1))).2
        have p2 := (hlkp_mem orbRaw horb_p σ₂ (horb_all σ₂ (hts_B.1 σ₂ h2))).2
        rw [← p1, ← p2, heq]
      · obtain ⟨σ₁, hσ₁, rfl⟩ := List.mem_map.1 h1
        obtain ⟨σ₂, hσ₂, rfl⟩ := List.mem_map.1 h2
        have hl1 := hlkp_mem orbRaw horb_p σ₁ (horb_all σ₁ (hts_B.1 σ₁ hσ₁))
        have hl2 := hlkp_mem orbRaw horb_p σ₂ (horb_all σ₂ (hts_B.1 σ₂ hσ₂))
        have hmul := hφ_mul _ hl1.1 _ hl2.1
        rw [hl1.2, hl2.2] at hmul
        have hUB_mem : σ₁⁻¹ * σ₂ ∈ U_B := by
          rw [← hmul, ← hmem_U_iff _ (G.mul_mem (G.inv_mem hl1.1) hl2.1)]
          exact hmem
        have hσeq := hts_B.2.2.1 σ₁ hσ₁ σ₂ hσ₂ hUB_mem
        subst hσeq; rfl
      · have hσG : blockPermOf B g ∈ G_B := by
          dsimp only [G_B]; rw [hBG]; exact ⟨⟨g, hg⟩, Subgroup.mem_top _, rfl⟩
        obtain ⟨σ, hσ, hσ_U⟩ := hts_B.2.2.2 _ hσG
        refine ⟨liftLookup n d orbRaw σ, List.mem_map.2 ⟨σ, hσ, rfl⟩, ?_⟩
        have hl := hlkp_mem orbRaw horb_p σ (horb_all σ (hts_B.1 σ hσ))
        rw [hmem_U_iff _ (G.mul_mem (G.inv_mem hl.1) hg)]
        have hmul := hφ_mul _ hl.1 _ hg
        rwa [hmul, hl.2]
    have hh_GU : ts_GU.head? = some 1 := by
      have hhead := htsGB_spec.2.2.2.1
      cases hts : tsGBRaw.2 with
      | nil => simp [hts] at hhead
      | cons σ tl =>
        rw [hts] at hhead
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        dsimp only [ts_GU]
        rw [hts, List.map_cons, List.head?_cons]
        simp [liftLookup, normPerm_eq]
    have hz₀_stab : ∀ g ∈ G, slpVal ℓ (z₀.relabel g) = slpVal ℓ z₀ ↔ g ∈ K_blk' := by
      intro g hgG
      constructor
      · intro heq
        refine ⟨hgG, ?_⟩
        by_contra hne
        obtain ⟨p, hp, hp1⟩ := horb_all (blockPermOf B g) (by
          dsimp only [G_B]; rw [hBG]; exact ⟨⟨g, hgG⟩, Subgroup.mem_top _, rfl⟩)
        have hp_filt : p ∈ orbRaw.filter fun p => p.1 != 1 :=
          List.mem_filter.2 ⟨hp, by simp [hp1, hne]⟩
        let g' := fstPerm n d p.2
        have hg'_mem : g' ∈ gNonId := List.mem_map.2 ⟨p, hp_filt, rfl⟩
        have hg'_prop := hgNonId g' hg'_mem
        have hk_ker : blockPermOf B (g'⁻¹ * g) = 1 := by
          have hfs := fst_snd_mem_liftGens hB hGpts (horb_spec.2.2.1 p hp).1
          have hpeq := (horb_spec.2.2.1 p hp).2
          simp only [normPerm_eq, mul_one] at hpeq
          have hg'B : blockPermOf B g' = blockPermOf B g := by rw [← hfs.2, hpeq, hp1]
          have hmul := hφ_mul _ hg'_prop.1 _ hgG
          rw [hmul, hg'B, inv_mul_cancel]
        have hk_fix := horner_ys_ker_fix ℓ hB hGpts c₀ c₁
          (G.mul_mem (G.inv_mem hg'_prop.1) hgG) hk_ker
        have hcomp : slpVal ℓ (z₀.relabel g) = slpVal ℓ (z₀.relabel g') := by
          have hgg' : g = g' * (g'⁻¹ * g) := by group
          conv_lhs => rw [hgg', ← slp_relabel_comp]
          exact slpVal_relabel_eq_of_mem_galLab (hGG hg'_prop.1) hk_fix
        exact hc1_sep g' hg'_mem (hcomp.symm.trans heq)
      · intro hk; exact horner_ys_ker_fix ℓ hB hGpts c₀ c₁ hk.1 hk.2
    have hsym_spec := symmetrizeSLPP_spec hO hg hGG hUG hK_le_U' hUidx htr_UK htr_GU hh_GU hz₀_wf hz₀_stab
    have hsym_vars := symmetrizeSLPP_varsIn O (f := f) (a := a) (M := M)
      hz₀_vars (ts_AK := ts_GU) fun c hc x hx => hGpts c (hUG (htr_UK.1 c hc)) x hx
    have hlen_UK : ts_UK.length ≤ 4 ^ d := by
      dsimp only [ts_UK]; rw [List.length_map]; exact huElts_spec.2.2.1
    have hlen_GU : ts_GU.length ≤ 4 ^ d := by
      dsimp only [ts_GU]; rw [List.length_map]; exact htsGB_spec.2.2.2.2.trans (le_of_eq (max_eq_left hcap1))
    have hbit_prod : bitLen ((ts_UK.length * ts_GU.tail.length : ℕ) : ℤ) ≤
        10 * n + 4 * Nat.size (M + 2) + 20 := by
      have htail : ts_GU.tail.length ≤ 4 ^ d := by
        have hsub : ts_GU.tail.length ≤ ts_GU.length := by simp only [List.length_tail]; exact Nat.sub_le _ 1
        exact hsub.trans hlen_GU
      have h44 : ts_UK.length * ts_GU.tail.length < 2 ^ (4 * n + 1) := by
        have h4d2 : 4 ^ d ≤ 2 ^ (2 * n) := by
          calc 4 ^ d = 2 ^ (2 * d) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
            _ ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by omega) (by omega)
        calc ts_UK.length * ts_GU.tail.length ≤ 4 ^ d * 4 ^ d := Nat.mul_le_mul hlen_UK htail
          _ ≤ 2 ^ (2 * n) * 2 ^ (2 * n) := Nat.mul_le_mul h4d2 h4d2
          _ = 2 ^ (4 * n) := by rw [← pow_add]; ring_nf
          _ < 2 ^ (4 * n + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
      exact (bitLen_natCast_lt_pow h44).trans (by omega)
    have hmeas_z0 := composeSLPs_measure_le ys (hornerPtsSLP d (List.finRange d) c₁)
    have hG_len : (hornerPtsSLP d (List.finRange d) c₁).gates.length ≤ 3 * d + 2 := by
      simpa using hG_horner.2.2.1.le
    have hG_deg : (hornerPtsSLP d (List.finRange d) c₁).deg ≤ 2 * d + 1 := by
      simpa using hG_horner.2.2.2.1
    have hz0_g : z₀.gates.length ≤ 8 * d * (n + 2) := by
      have hsum : ((List.range d).map fun s => (ys.getD s ⟨[]⟩).gates.length).sum ≤ d * (3 * n + 2) := hys_meas.1
      have hstep1 : z₀.gates.length ≤ 1 + d * (3 * n + 2) + (3 * d + 2) + 1 := by
        have := hmeas_z0.1; linarith only [this, hsum, hG_len]
      have hstep2 : 1 + d * (3 * n + 2) + (3 * d + 2) + 1 ≤ 8 * d * (n + 2) := by nlinarith only [hd]
      exact hstep1.trans hstep2
    have hz0_d : z₀.deg ≤ 8 * d * (n + 2) := by
      have hdm : max (2 * n + 1) ((2 * d + 1) * (2 * n + 2)) ≤ 8 * d * (n + 2) :=
        max_le (by nlinarith only [hd]) (by nlinarith only [hd])
      exact hmeas_z0.2.2.2.trans ((max_le_max hys_meas.2 (Nat.mul_le_mul hG_deg (by omega))).trans hdm)
    have h40 := leaf_sym_meas_arith hcap1 (by nlinarith only [hd] : 2 ≤ d * (n + 2))
    refine ⟨hsym_spec.1, hsym_vars, hsym_spec.2.2.2.1 (by omega) hbit_prod hz₀_bits, ?_, ?_, hsym_spec.2.2.2.2⟩
    · have hlen_g : ((symmetrizeSLPP f a M z₀ ts_UK ts_GU).run O).gates.length =
          2 + ts_UK.length * (z₀.gates.length + 2) := hsym_spec.2.1
      calc ((symmetrizeSLPP f a M z₀ ts_UK ts_GU).run O).gates.length
          = 2 + ts_UK.length * (z₀.gates.length + 2) := hlen_g
        _ ≤ 2 + 4 ^ d * (8 * d * (n + 2) + 2) :=
            Nat.add_le_add_left (Nat.mul_le_mul hlen_UK (Nat.add_le_add_right hz0_g 2)) 2
        _ ≤ 40 * (4 ^ d) * d * (n + 2) := by simpa only [mul_assoc] using h40.1
    · have hdeg_g : ((symmetrizeSLPP f a M z₀ ts_UK ts_GU).run O).deg ≤
          1 + ts_UK.length * (max z₀.deg 1 + 1) := hsym_spec.2.2.1
      have h1 : 1 ≤ 8 * d * (n + 2) := by nlinarith only [hd]
      calc ((symmetrizeSLPP f a M z₀ ts_UK ts_GU).run O).deg
          ≤ 1 + ts_UK.length * (max z₀.deg 1 + 1) := hdeg_g
        _ ≤ 1 + 4 ^ d * (8 * d * (n + 2) + 1) :=
            Nat.add_le_add_left (Nat.mul_le_mul hlen_UK (Nat.add_le_add_right (max_le hz0_d h1) 1)) 1
        _ ≤ 40 * (4 ^ d) * d * (n + 2) := by simpa only [mul_assoc] using h40.2

/-- Shared Horner-compose `findSepIntP` cost lemma used by both Giant-`⊥` and Non-giant branches. -/
private lemma cost_hornerComposeSepP {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (B : List (List (Fin f.natDegree)))
      (c₀ : ℤ) (gNonId : List (Perm (Fin f.natDegree))) (M_hor cap X : ℕ),
      2 ≤ X → f.natDegree ≤ X → inSize f a ≤ X →
      0 ≤ c₀ → c₀ ≤ f.natDegree ^ 3 →
      B.length ≤ f.natDegree → (∀ b ∈ B, b.length ≤ f.natDegree) →
      1 ≤ cap → Nat.size cap ≤ 3 * X → gNonId.length ≤ cap → M_hor ≤ cap * X →
      (findSepIntP 0 (B.length * gNonId.length) fun c =>
        sepFromOneP f a M_hor
          (composeSLPs (B.map (blockProdAtSLP f.natDegree c₀))
            (hornerPtsSLP B.length (List.finRange B.length) c)) gNonId).cost O ≤
        K * cap ^ K * X ^ K := by
  obtain ⟨Ksp, hKsp⟩ := cost_sepPairsRelabelP hO hA
  let C : ℕ := 2 * Ksp * 44 ^ Ksp + 4 * Ksp + 4
  refine ⟨C, fun f a B c₀ gNonId M_hor cap X hX2 hnX haX hc0_lo hc0_hi hd_n hBlen hcap1
      hcap_sz hgLen hM_le => ?_⟩
  let n := f.natDegree
  let d := B.length
  let ys := B.map (blockProdAtSLP n c₀)
  have hX1 : 1 ≤ X := by omega
  have hd_X : d ≤ X := hd_n.trans hnX
  let test : ℤ → GProg Bool := fun c =>
    sepFromOneP f a M_hor (composeSLPs ys (hornerPtsSLP d (List.finRange d) c)) gNonId
  have hper : ∀ k ≤ d * gNonId.length, (test (k : ℤ)).cost O ≤ Ksp * 44 ^ Ksp * cap ^ Ksp * X ^ (2 * Ksp) := by
    intro k hk
    have hk_bit : bitLen (k : ℤ) ≤ 5 * X := by
      have hk_le : k ≤ X * cap := hk.trans (Nat.mul_le_mul hd_X hgLen)
      have hX_pow : X < 2 ^ X := Nat.lt_pow_self (a := 2) (by omega)
      have hcap_pow : cap < 2 ^ Nat.size cap := Nat.size_le.1 le_rfl
      have hlt : k < 2 ^ (4 * X) := by
        calc k ≤ X * cap := hk_le
          _ < 2 ^ X * 2 ^ Nat.size cap := Nat.mul_lt_mul'' hX_pow hcap_pow
          _ = 2 ^ (X + Nat.size cap) := (pow_add 2 X _).symm
          _ ≤ 2 ^ (4 * X) := Nat.pow_le_pow_right (by omega) (by omega)
      unfold bitLen; rw [Int.natAbs_natCast]; have := Nat.size_le.2 hlt; omega
    let H := hornerPtsSLP d (List.finRange d) (k : ℤ)
    have hz_meas : slpMeasure (composeSLPs ys H) ≤ 40 * X ^ 2 := by
      unfold slpMeasure
      exact hornerCompose_measure_le B c₀ (k : ℤ) hX2 hnX hc0_lo hc0_hi hd_n hBlen hk_bit
    have harg : M_hor + slpMeasure (composeSLPs ys H) + (gNonId.map fun g => ((1 : Perm (Fin f.natDegree)), g)).length + inSize f a + 2 ≤
        44 * cap * X ^ 2 := by
      have hm_len : (gNonId.map fun g => ((1 : Perm (Fin f.natDegree)), g)).length = gNonId.length := List.length_map _
      have hcapX : cap ≤ cap * X := Nat.le_mul_of_pos_right cap hX1
      have hX_c : X ≤ cap * X := Nat.le_mul_of_pos_left X hcap1
      have hXX : X ^ 2 ≤ cap * X ^ 2 := Nat.le_mul_of_pos_left _ hcap1
      have hM_sq : M_hor ≤ cap * X ^ 2 := hM_le.trans (by
        have h1 : X ≤ X ^ 2 := by nlinarith
        exact Nat.mul_le_mul_left cap h1)
      have hcapX_sq : cap * X ≤ cap * X ^ 2 := Nat.mul_le_mul_left cap (by nlinarith)
      have h40 : slpMeasure (composeSLPs ys H) ≤ 40 * (cap * X ^ 2) := by
        calc slpMeasure (composeSLPs ys H) ≤ 40 * X ^ 2 := hz_meas
          _ ≤ 40 * (cap * X ^ 2) := Nat.mul_le_mul_left 40 hXX
      have hin_sq : inSize f a + 2 ≤ cap * X ^ 2 := by nlinarith
      have h44 : 44 * cap * X ^ 2 = 44 * (cap * X ^ 2) := by ring
      omega
    dsimp only [test, sepFromOneP]
    calc (sepPairsRelabelP f a M_hor (composeSLPs ys H) (gNonId.map fun g => (1, g))).cost O
        ≤ Ksp * (M_hor + slpMeasure (composeSLPs ys H) + (gNonId.map fun g => (1, g)).length + inSize f a + 2) ^ Ksp :=
          hKsp f a M_hor (composeSLPs ys H) _
      _ ≤ Ksp * (44 * cap * X ^ 2) ^ Ksp := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg Ksp)
      _ = Ksp * 44 ^ Ksp * cap ^ Ksp * X ^ (2 * Ksp) := by
          rw [mul_assoc 44 cap, mul_pow, mul_pow, ← pow_mul]; ring
  have hc := cost_findSepIntP_le O 0 (d * gNonId.length)
    (Ksp * 44 ^ Ksp * cap ^ Ksp * X ^ (2 * Ksp)) test (fun k hk => by simpa using hper k hk)
  have hlen_bound : d * gNonId.length + 1 ≤ 2 * cap * X := by
    have h1 : d * gNonId.length ≤ cap * X := (Nat.mul_le_mul hd_X hgLen).trans_eq (mul_comm _ _)
    have h2 : 1 ≤ cap * X := Nat.mul_le_mul hcap1 hX1
    have hbc : 2 * cap * X = 2 * (cap * X) := by ring
    omega
  have hC1 : 2 * (Ksp * 44 ^ Ksp) ≤ C := by dsimp only [C]; rw [← Nat.mul_assoc]; omega
  have hCK : Ksp + 1 ≤ C := by dsimp only [C]; omega
  have hCK2 : 2 * Ksp + 1 ≤ C := by dsimp only [C]; omega
  calc (findSepIntP 0 (d * gNonId.length) test).cost O
      ≤ (d * gNonId.length + 1) * (Ksp * 44 ^ Ksp * cap ^ Ksp * X ^ (2 * Ksp)) := hc
    _ ≤ (2 * cap * X) * (Ksp * 44 ^ Ksp * cap ^ Ksp * X ^ (2 * Ksp)) := Nat.mul_le_mul_right _ hlen_bound
    _ = (2 * (Ksp * 44 ^ Ksp)) * cap ^ (Ksp + 1) * X ^ (2 * Ksp + 1) := by ring
    _ ≤ C * cap ^ C * X ^ C := by
        refine Nat.mul_le_mul (Nat.mul_le_mul hC1 (Nat.pow_le_pow_right hcap1 hCK))
          (Nat.pow_le_pow_right hX1 hCK2)

private lemma leaf_bucket_le (C0 : ℕ) {d X m K k_b k_d k_x b : ℕ}
    (hX : 1 ≤ X) (_hm : 1 ≤ m) (hK : K ≤ m * C0) (hb : b ≤ 100) (hkb : k_b ≤ C0)
    (hkd : k_d ≤ 4 * C0) (hkx : k_x ≤ 4 * C0) :
    K * b ^ k_b * 2 ^ (k_d * d) * X ^ k_x ≤
      (m * C0 * 100 ^ C0) * 2 ^ ((20 * C0 * 100 ^ C0) * d) * X ^ (20 * C0 * 100 ^ C0) := by
  have h100 : 1 ≤ 100 ^ C0 := Nat.one_le_pow C0 100 (by omega)
  have h4C : ∀ k, k ≤ 4 * C0 → k ≤ 20 * C0 * 100 ^ C0 := fun k hk => by nlinarith
  have h_coef : K * b ^ k_b ≤ m * C0 * 100 ^ C0 :=
    (Nat.mul_le_mul hK ((Nat.pow_le_pow_left hb k_b).trans
      (Nat.pow_le_pow_right (by omega) hkb))).trans_eq (by ring)
  have h_d : 2 ^ (k_d * d) ≤ 2 ^ ((20 * C0 * 100 ^ C0) * d) :=
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right d (h4C k_d hkd))
  have h_X : X ^ k_x ≤ X ^ (20 * C0 * 100 ^ C0) := Nat.pow_le_pow_right hX (h4C k_x hkx)
  exact Nat.mul_le_mul (Nat.mul_le_mul h_coef h_d) h_X

private lemma leaf_sym_cost_arith {M zs zd uk gu aSz cap X d Ksym C0 T : ℕ}
    (hX1 : 1 ≤ X) (h4d_pos : 1 ≤ cap) (h4d_eq : cap = 2 ^ (2 * d))
    (hT4 : 4 * T = (4 * C0 * 100 ^ C0) * 2 ^ ((20 * C0 * 100 ^ C0) * d) * X ^ (20 * C0 * 100 ^ C0))
    (hKsym_C : Ksym ≤ C0) (_hC0_pos : 10 ≤ C0)
    (hM_X : M ≤ X) (ha_X : aSz + 2 ≤ X) (hz_le : zs + zd ≤ 40 * X ^ 2)
    (huk : uk ≤ cap) (hgu : gu ≤ cap) :
    Ksym * (M + zs + zd + uk + gu + aSz + 2) ^ Ksym ≤ 4 * T := by
  have hXX : X ^ 2 ≤ cap * X ^ 2 := Nat.le_mul_of_pos_left _ h4d_pos
  have hX_le_XX : X ≤ X ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right X hX1
  have hca : cap ≤ cap * X ^ 2 := Nat.le_mul_of_pos_right cap (Nat.one_le_pow 2 X hX1)
  have hcX : M + zs + zd + uk + gu + aSz + 2 ≤ 44 * (cap * X ^ 2) := by
    have h1 := hM_X.trans (hX_le_XX.trans hXX)
    have h2 := hz_le.trans (Nat.mul_le_mul_left 40 hXX)
    have h5 := ha_X.trans (hX_le_XX.trans hXX)
    have h34 := Nat.add_le_add (huk.trans hca) (hgu.trans hca)
    omega
  calc Ksym * (M + zs + zd + uk + gu + aSz + 2) ^ Ksym
      ≤ Ksym * (44 * cap * X ^ 2) ^ Ksym :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hcX.trans_eq (by ring)) Ksym)
    _ = Ksym * 44 ^ Ksym * 2 ^ (2 * Ksym * d) * X ^ (2 * Ksym) := by
        rw [mul_assoc 44 cap (X ^ 2), mul_pow, mul_pow, h4d_eq, ← pow_mul, ← pow_mul]; ring
    _ ≤ 4 * T := by rw [hT4]; refine leaf_bucket_le C0 hX1 ?_ ?_ ?_ ?_ ?_ ?_ <;> omega

private theorem cost_primInvOnPtsP_else {O : GOracle}
    (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
    (B : List (List (Fin f.natDegree))) (gGens : List (Perm (Fin f.natDegree)))
    (gBGens uBGens : List (Perm (Fin B.length))) (c₀ : ℤ)
    (hBlen : ∀ b ∈ B, b.length ≤ f.natDegree) (hdn : B.length ≤ f.natDegree)
    (hc₀_lo : 0 ≤ c₀) (hc₀_hi : c₀ ≤ (f.natDegree ^ 3 : ℤ))
    {C0 Korb Kell Kr Kmem Khc Ksym T X : ℕ} (hC0_pos : 10 ≤ C0)
    (hK_C : Korb ≤ C0 ∧ Kell ≤ C0 ∧ Kr ≤ C0 ∧ Kmem ≤ C0 ∧ Khc ≤ C0 ∧ Ksym ≤ C0)
    (hX_eq : M + gGens.length + gBGens.length + uBGens.length + inSize f a + 2 = X)
    (hT_eq : ∀ m, m * T = (m * C0 * 100 ^ C0) * 2 ^ ((20 * C0 * 100 ^ C0) * B.length) * X ^ (20 * C0 * 100 ^ C0))
    (hOrb : (actionOrbitBFSP (fun p σ => normPerm (sndPerm f.natDegree B.length p * σ))
        (gGens.map fun g => pairPerm g (blockPermOf B g)) (1 : Perm (Fin B.length)) (4 ^ B.length)).cost O ≤
        Korb * (4 ^ B.length + (f.natDegree + B.length) + gGens.length + 2) ^ Korb)
    (hEll : (allGroupEltsP B.length uBGens (4 ^ B.length)).cost O ≤
        Kell * (4 ^ B.length + B.length + uBGens.length + 2) ^ Kell)
    (hKr : ∀ m (gs : List (Perm (Fin m))), (simsReduceP gs).cost O ≤ Kr * (m + gs.length + 2) ^ Kr)
    (hKmem : ∀ σ : Perm (Fin B.length),
        (memGenP B.length uBGens σ).cost O ≤ Kmem * (B.length + uBGens.length + 2) ^ Kmem)
    (hKhc : ∀ (gNonId : List (Perm (Fin f.natDegree))) (M' : ℕ),
        1 ≤ 4 ^ B.length → Nat.size (4 ^ B.length) ≤ 3 * X → gNonId.length ≤ 4 ^ B.length →
        M' ≤ 4 ^ B.length * X →
        (findSepIntP 0 (B.length * gNonId.length) fun c => sepFromOneP f a M'
          (composeSLPs (B.map (blockProdAtSLP f.natDegree c₀)) (hornerPtsSLP B.length (List.finRange B.length) c))
          gNonId).cost O ≤ Khc * (4 ^ B.length) ^ Khc * X ^ Khc)
    (hKsym : ∀ (z : SLP f.natDegree), z.WellFormed → ∀ ts_UK ts_GU,
        (symmetrizeSLPP f a M z ts_UK ts_GU).cost O ≤
          Ksym * (M + z.size + z.deg + ts_UK.length + ts_GU.length + inSize f a + 2) ^ Ksym) :
    (primInvElseP f a M B gGens gBGens uBGens c₀).cost O ≤ 16 * T := by
  dsimp only [primInvElseP]
  let n := f.natDegree
  let d := B.length
  let cap := 4 ^ d
  have hn_in : n ≤ inSize f a := natDegree_le_inSize f a
  have hd_in : d ≤ inSize f a := hdn.trans hn_in
  have hX2 : 2 ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have hn_X : n ≤ X := by omega
  have hd_X : d ≤ X := by omega
  have hM_X : M ≤ X := by omega
  have ha_X : inSize f a + 2 ≤ X := by omega
  have h4d_pos : 1 ≤ cap := Nat.one_le_pow d 4 (by omega)
  have h4d_eq : cap = 2 ^ (2 * d) := by dsimp only [cap]; rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have ⟨hKorb_C, hKell_C, hKr_C, hKmem_C, hKhc_C, hKsym_C⟩ := hK_C
  let liftGens := gGens.map fun g => pairPerm g (blockPermOf B g)
  let act : Perm (Fin (n + d)) → Perm (Fin d) → Perm (Fin d) := fun p σ => normPerm (sndPerm n d p * σ)
  let ys := B.map (blockProdAtSLP n c₀)
  let orbRaw := (actionOrbitBFSP act liftGens (1 : Perm (Fin d)) cap).run O
  let orb := orbRaw.take cap
  let uEltsRaw := (allGroupEltsP d uBGens cap).run O
  let uElts := uEltsRaw.take cap
  let tsGBRaw := (cosetSubgroupBFSP d gBGens (memGenP d uBGens) cap).run O
  let tsGB := tsGBRaw.2.take cap
  let ts_UK := uElts.map (liftLookup n d orb)
  let ts_GU := tsGB.map (liftLookup n d orb)
  let gNonId := (orb.filter fun p => p.1 != 1).map fun p => fstPerm n d p.2
  have hcap_sz : Nat.size cap ≤ 3 * X := by
    have hlt : cap < 2 ^ (2 * d + 1) := by rw [h4d_eq]; exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
    have hsz := Nat.size_le.2 hlt; omega
  have hc_orb : (actionOrbitBFSP act liftGens (1 : Perm (Fin d)) cap).cost O ≤ 2 * T := by
    have harg : cap + (n + d) + gGens.length + 2 ≤ 4 * cap * X := by
      have h1 : n + d + gGens.length + 2 ≤ 3 * (cap * X) :=
        (by omega : n + d + gGens.length + 2 ≤ 3 * X).trans (Nat.mul_le_mul_left 3 (Nat.le_mul_of_pos_left X h4d_pos))
      have h3 : cap ≤ cap * X := Nat.le_mul_of_pos_right cap hX1
      rw [mul_assoc]; omega
    calc (actionOrbitBFSP act liftGens (1 : Perm (Fin d)) cap).cost O
        ≤ Korb * (cap + (n + d) + gGens.length + 2) ^ Korb := by simpa only [liftGens, List.length_map] using hOrb
      _ ≤ Korb * (4 * cap * X) ^ Korb := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg Korb)
      _ = Korb * 4 ^ Korb * 2 ^ (2 * Korb * d) * X ^ Korb := by
          rw [mul_assoc 4 cap X, mul_pow, mul_pow, h4d_eq, ← pow_mul]; ring
      _ ≤ 2 * T := by rw [hT_eq 2]; refine leaf_bucket_le C0 hX1 ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith only [hKorb_C, hC0_pos]
  have hc_ell : (allGroupEltsP d uBGens cap).cost O ≤ 2 * T := by
    have harg : cap + d + uBGens.length + 2 ≤ 2 * cap * X := by
      have h1 : d + uBGens.length + 2 ≤ cap * X :=
        (by omega : d + uBGens.length + 2 ≤ X).trans (Nat.le_mul_of_pos_left X h4d_pos)
      have h3 : cap ≤ cap * X := Nat.le_mul_of_pos_right cap hX1
      rw [mul_assoc]; omega
    calc (allGroupEltsP d uBGens cap).cost O
        ≤ Kell * (cap + d + uBGens.length + 2) ^ Kell := hEll
      _ ≤ Kell * (2 * cap * X) ^ Kell := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg Kell)
      _ = Kell * 2 ^ Kell * 2 ^ (2 * Kell * d) * X ^ Kell := by
          rw [mul_assoc 2 cap X, mul_pow, mul_pow, h4d_eq, ← pow_mul]; ring
      _ ≤ 2 * T := by rw [hT_eq 2]; refine leaf_bucket_le C0 hX1 ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith only [hKell_C, hC0_pos]
  have hc_coset : (cosetSubgroupBFSP d gBGens (memGenP d uBGens) cap).cost O ≤ 4 * T := by
    have hmem_c : ∀ σ, (memGenP d uBGens σ).cost O ≤ Kmem * X ^ Kmem := fun σ =>
      (hKmem σ).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) Kmem))
    have hcos := cosetSubgroupBFSP_cost_le O gBGens (memGenP d uBGens) cap (Kmem * X ^ Kmem) Kr hKr hmem_c
    rw [max_eq_left h4d_pos] at hcos
    have hXX : X ^ 2 ≤ cap * X ^ 2 := Nat.le_mul_of_pos_left _ h4d_pos
    have hNsch : d + cap * (d * d) + 2 ≤ 3 * cap * X ^ 2 := by
      have hdd : cap * (d * d) ≤ cap * X ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left cap (Nat.mul_le_mul hd_X hd_X)
      have h1 : d + 2 ≤ cap * X ^ 2 :=
        (by omega : d + 2 ≤ X).trans ((Nat.le_mul_of_pos_right X hX1).trans (by rw [← sq]; exact hXX))
      rw [mul_assoc]; omega
    have ht1 : Kr * (d + gBGens.length + 2) ^ Kr ≤ T := by
      calc Kr * (d + gBGens.length + 2) ^ Kr ≤ Kr * X ^ Kr :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) Kr)
        _ = Kr * 1 ^ 0 * 2 ^ (0 * d) * X ^ Kr := by simp
        _ ≤ 1 * T := by rw [hT_eq 1]; refine leaf_bucket_le C0 hX1 ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith only [hKr_C, hC0_pos]
        _ = T := one_mul T
    have ht2 : Kr * (d + cap * (d * d) + 2) ^ Kr ≤ T := by
      calc Kr * (d + cap * (d * d) + 2) ^ Kr
          ≤ Kr * (3 * cap * X ^ 2) ^ Kr := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hNsch Kr)
        _ = Kr * 3 ^ Kr * 2 ^ (2 * Kr * d) * X ^ (2 * Kr) := by
            rw [mul_assoc 3 cap (X ^ 2), mul_pow, mul_pow, h4d_eq, ← pow_mul, ← pow_mul]; ring
        _ ≤ 1 * T := by rw [hT_eq 1]; refine leaf_bucket_le C0 hX1 ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith only [hKr_C, hC0_pos]
        _ = T := one_mul T
    have ht3 : cap * (2 * (d * d) * (cap * (Kmem * X ^ Kmem))) +
        cap * (d * d) * (cap * (Kmem * X ^ Kmem)) ≤ 2 * T := by
      have hddX : d * d ≤ X ^ 2 := by rw [sq]; exact Nat.mul_le_mul hd_X hd_X
      have hcap2 : cap * cap = 2 ^ (4 * d) :=
        calc cap * cap = 2 ^ (2 * d) * 2 ^ (2 * d) := by rw [h4d_eq]
          _ = 2 ^ (4 * d) := by rw [← pow_add]; ring_nf
      have hsum_eq : cap * (2 * (d * d) * (cap * (Kmem * X ^ Kmem))) +
          cap * (d * d) * (cap * (Kmem * X ^ Kmem)) = 3 * Kmem * (cap * cap) * ((d * d) * X ^ Kmem) := by ring
      rw [hsum_eq, hcap2]
      calc 3 * Kmem * 2 ^ (4 * d) * ((d * d) * X ^ Kmem)
          = (Kmem * 3 ^ 1) * 2 ^ (4 * d) * ((d * d) * X ^ Kmem) := by ring
        _ ≤ (Kmem * 3 ^ 1) * 2 ^ (4 * d) * (X ^ 2 * X ^ Kmem) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hddX)
        _ = (Kmem * 3 ^ 1) * 2 ^ (4 * d) * X ^ (2 + Kmem) := by rw [pow_add]
        _ ≤ 2 * T := by rw [hT_eq 2]; refine leaf_bucket_le C0 hX1 ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith only [hKmem_C, hC0_pos]
    calc (cosetSubgroupBFSP d gBGens (memGenP d uBGens) cap).cost O
        ≤ Kr * (d + gBGens.length + 2) ^ Kr + Kr * (d + cap * (d * d) + 2) ^ Kr +
            (cap * (2 * (d * d) * (cap * (Kmem * X ^ Kmem))) + cap * (d * d) * (cap * (Kmem * X ^ Kmem))) := hcos
      _ ≤ T + T + 2 * T := Nat.add_le_add (Nat.add_le_add ht1 ht2) ht3
      _ = 4 * T := by ring
  have hg_len : gNonId.length ≤ cap :=
    (List.length_map _).trans_le ((List.length_filter_le _ _).trans (List.length_take_le _ _))
  have hM_hor : cap * M + 1 ≤ cap * X := by
    have h2 : M + 1 ≤ X := by omega
    calc cap * M + 1 ≤ cap * M + cap := by omega
      _ = cap * (M + 1) := by ring
      _ ≤ cap * X := Nat.mul_le_mul_left cap h2
  let testSep : ℤ → GProg Bool := fun c =>
    sepFromOneP f a (cap * M + 1) (composeSLPs ys (hornerPtsSLP d (List.finRange d) c)) gNonId
  have hc_sep : (findSepIntP 0 (d * gNonId.length) testSep).cost O ≤ 4 * T := by
    calc _ ≤ Khc * cap ^ Khc * X ^ Khc := hKhc gNonId (cap * M + 1) h4d_pos hcap_sz hg_len hM_hor
      _ = Khc * 1 ^ 0 * 2 ^ (2 * Khc * d) * X ^ Khc := by rw [h4d_eq, ← pow_mul]; simp only [pow_zero, mul_one]; ring
      _ ≤ 4 * T := by rw [hT_eq 4]; refine leaf_bucket_le C0 hX1 ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith only [hKhc_C, hC0_pos]
  let c₁ := Prog.run O (findSepIntP 0 (d * gNonId.length) testSep)
  let H := hornerPtsSLP d (List.finRange d) c₁
  let z₀ := composeSLPs ys H
  have hz₀_wf : z₀.WellFormed := composeSLPs_wellFormed (fun y hy => by
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hy; exact (blockProdAtSLP_spec.{0} n c₀ b).1) (hornerPtsSLP_spec.{0} _ _).1
  have hc1_bnds := findSepIntP_run_bounds O 0 (d * gNonId.length) testSep
  have hc1_bit : bitLen c₁ ≤ 5 * X := by
    have hc1_le_nat : c₁.natAbs ≤ d * gNonId.length := by
      rw [← Int.ofNat_le, Int.natAbs_of_nonneg hc1_bnds.1]; simpa using hc1_bnds.2
    have hc1_nat : c₁.natAbs ≤ X * cap := hc1_le_nat.trans (Nat.mul_le_mul hd_X hg_len)
    have hX_pow : X < 2 ^ X := Nat.lt_pow_self (a := 2) (by omega)
    have hcap_pow : cap < 2 ^ Nat.size cap := Nat.size_le.1 le_rfl
    have hlt : c₁.natAbs < 2 ^ (4 * X) := by
      calc c₁.natAbs ≤ X * cap := hc1_nat
        _ < 2 ^ X * 2 ^ Nat.size cap :=
          Nat.mul_lt_mul_of_lt_of_le hX_pow hcap_pow.le (Nat.one_le_pow _ 2 (by decide))
        _ = 2 ^ (X + Nat.size cap) := (pow_add 2 X _).symm
        _ ≤ 2 ^ (4 * X) := Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hcap_sz X |>.trans (by linarith only))
    unfold bitLen
    exact Nat.add_le_add_right (Nat.size_le.2 hlt) 1 |>.trans (by linarith only [hX2])
  have hz₀_meas : z₀.size + z₀.deg ≤ 40 * X ^ 2 :=
    hornerCompose_measure_le B c₀ c₁ hX2 hn_X hc₀_lo hc₀_hi hdn hBlen hc1_bit
  have hlen_UK : ts_UK.length ≤ cap := by dsimp only [ts_UK, uElts]; rw [List.length_map]; exact List.length_take_le _ _
  have hlen_GU : ts_GU.length ≤ cap := by dsimp only [ts_GU, tsGB]; rw [List.length_map]; exact List.length_take_le _ _
  have hc_sym : (symmetrizeSLPP f a M z₀ ts_UK ts_GU).cost O ≤ 4 * T :=
    (hKsym z₀ hz₀_wf ts_UK ts_GU).trans
      (leaf_sym_cost_arith hX1 h4d_pos h4d_eq (hT_eq 4) hKsym_C hC0_pos hM_X ha_X hz₀_meas hlen_UK hlen_GU)
  rw [Prog.cost_bind, Prog.cost_bind, Prog.cost_bind, Prog.cost_bind]
  calc (actionOrbitBFSP act liftGens (1 : Perm (Fin d)) cap).cost O +
        ((allGroupEltsP d uBGens cap).cost O +
          ((cosetSubgroupBFSP d gBGens (memGenP d uBGens) cap).cost O +
            ((findSepIntP 0 (d * gNonId.length) testSep).cost O +
              (symmetrizeSLPP f a M z₀ ts_UK ts_GU).cost O)))
      ≤ 2 * T + (2 * T + (4 * T + (4 * T + 4 * T))) :=
        Nat.add_le_add hc_orb (Nat.add_le_add hc_ell (Nat.add_le_add hc_coset (Nat.add_le_add hc_sep hc_sym)))
    _ = 16 * T := by ring

theorem cost_primInvOnPtsP {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
      (B : List (List (Fin f.natDegree)))
      (gGens : List (Perm (Fin f.natDegree)))
      (gBGens uBGens : List (Perm (Fin B.length))),
      (∀ b ∈ B, b.length ≤ f.natDegree) →
      B.length ≤ f.natDegree →
      (primInvOnPtsP f a M B gGens gBGens uBGens).cost O ≤
        K * 2 ^ (K * B.length) *
          (M + gGens.length + gBGens.length + uBGens.length + inSize f a + 2) ^ K := by
  obtain ⟨KsepB, hKsepB⟩ := cost_sepBlockProdsP hO hA
  obtain ⟨Kord, hKord⟩ := cost_groupOrderP hO
  obtain ⟨Korb, hKorb⟩ := cost_actionOrbitBFSP hO
  obtain ⟨Kell, hKell⟩ := cost_allGroupEltsP hO
  obtain ⟨Kr, hKr⟩ := cost_simsReduceP hO
  obtain ⟨Kmem, hKmem⟩ := cost_memGenP hO
  obtain ⟨Khc, hKhc⟩ := cost_hornerComposeSepP hO hA
  obtain ⟨Ksym, hKsym⟩ := cost_symmetrizeSLPP hO hA
  let C0 := KsepB + Kord + Korb + Kell + Kr + Kmem + Khc + Ksym + 10
  let C : ℕ := 20 * C0 * 100 ^ C0
  have hC0_pos : 10 ≤ C0 := by dsimp only [C0]; omega
  have hKsep : KsepB ≤ C0 := by dsimp only [C0]; omega
  have hKord_C : Kord ≤ C0 := by dsimp only [C0]; omega
  have hKorb_C : Korb ≤ C0 := by dsimp only [C0]; omega
  have hKhc_C : Khc ≤ C0 := by dsimp only [C0]; omega
  have hK_C : Korb ≤ C0 ∧ Kell ≤ C0 ∧ Kr ≤ C0 ∧ Kmem ≤ C0 ∧ Khc ≤ C0 ∧ Ksym ≤ C0 := by
    dsimp only [C0]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨C, fun f a M B gGens gBGens uBGens hBlen hdn => ?_⟩
  let n := f.natDegree
  let d := B.length
  let X := M + gGens.length + gBGens.length + uBGens.length + inSize f a + 2
  have hX2 : 2 ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have hn_X : n ≤ X := (natDegree_le_inSize f a).trans (by omega)
  have hd_in : d ≤ inSize f a := hdn.trans (natDegree_le_inSize f a)
  have hd_X : d ≤ X := hdn.trans hn_X
  have ha_X : inSize f a ≤ X := by omega
  have hc0_bnds := findSepIntP_run_bounds O 0 (n ^ 3)
    (fun c => sepDistinctSLPsP f a (d * d * M + d) (B.map (blockProdAtSLP n c)))
  set c₀ := (sepBlockProdsP f a (d * d * M + d) B).run O
  have hc₀_lo : 0 ≤ c₀ := by simpa [c₀, sepBlockProdsP] using hc0_bnds.1
  have hc₀_hi : c₀ ≤ (n ^ 3 : ℤ) := by simpa [c₀, sepBlockProdsP] using hc0_bnds.2
  let T : ℕ := C0 * 100 ^ C0 * 2 ^ (C * d) * X ^ C
  have hT_eq : ∀ m, m * T = (m * C0 * 100 ^ C0) * 2 ^ ((20 * C0 * 100 ^ C0) * d) * X ^ (20 * C0 * 100 ^ C0) := by
    intro m; dsimp only [T, C]; ring
  have h_c1 : (sepBlockProdsP f a (d * d * M + d) B).cost O ≤ KsepB * 4 ^ KsepB * X ^ (3 * KsepB) := by
    have harg : d * d * M + d + d + inSize f a + 2 ≤ 4 * X ^ 3 := by
      have h1 : d * d * M ≤ X * X * X := Nat.mul_le_mul (Nat.mul_le_mul hd_X hd_X) (by omega)
      have h2 : X ≤ X ^ 3 := le_self_pow₀ hX1 (by omega)
      have : X * X * X = X ^ 3 := by ring
      omega
    calc (sepBlockProdsP f a (d * d * M + d) B).cost O
        ≤ KsepB * (d * d * M + d + d + inSize f a + 2) ^ KsepB := hKsepB f a _ B hBlen
      _ ≤ KsepB * (4 * X ^ 3) ^ KsepB := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg KsepB)
      _ = KsepB * 4 ^ KsepB * X ^ (3 * KsepB) := by rw [mul_pow, ← pow_mul]; ring
  have h_c2 : (groupOrderP d gBGens).cost O ≤ Kord * X ^ Kord :=
    (hKord d gBGens).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) Kord))
  dsimp only [primInvOnPtsP]
  rw [Prog.cost_bind, Prog.cost_bind]
  set ys := B.map (blockProdAtSLP n c₀)
  set liftGens := gGens.map fun g => pairPerm g (blockPermOf B g)
  have h_c12 : (sepBlockProdsP f a (d * d * M + d) B).cost O + (groupOrderP d gBGens).cost O ≤ 2 * T := by
    have h_a : KsepB * 4 ^ KsepB * 2 ^ (0 * d) * X ^ (3 * KsepB) ≤ 1 * T := by
      rw [hT_eq 1]; refine leaf_bucket_le C0 hX1 ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith only [hKsep, hC0_pos]
    have h_b : Kord * 1 ^ 0 * 2 ^ (0 * d) * X ^ Kord ≤ 1 * T := by
      rw [hT_eq 1]; refine leaf_bucket_le C0 hX1 ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith only [hKord_C, hC0_pos]
    simp only [zero_mul, pow_zero, mul_one, one_mul] at h_a h_b
    linarith only [h_c1, h_c2, h_a, h_b]
  rw [← add_assoc]
  refine Nat.le_trans (Nat.add_le_add h_c12 (?_ : Prog.cost O _ ≤ 16 * T)) ?_
  · split_ifs with hgiant htriv
    · rw [Prog.cost_bind, Prog.cost_bind, Prog.cost_pure', add_zero]
      set orbRaw := (actionOrbitBFSP (fun p σ => normPerm (sndPerm n d p * σ)) liftGens (1 : Perm (Fin d)) (max M 1)).run O
      set orb := orbRaw.take (max M 1)
      set gNonId := (orb.filter fun p => p.1 != 1).map fun p => fstPerm n d p.2
      have hc_orb : (actionOrbitBFSP (fun p σ => normPerm (sndPerm n d p * σ)) liftGens (1 : Perm (Fin d)) (max M 1)).cost O ≤ 4 * T := by
        have harg : max M 1 + (n + d) + liftGens.length + 2 ≤ 4 * X := by
          simp only [liftGens, List.length_map]; omega
        calc (actionOrbitBFSP (fun p σ => normPerm (sndPerm n d p * σ)) liftGens (1 : Perm (Fin d)) (max M 1)).cost O
            ≤ Korb * (max M 1 + (n + d) + liftGens.length + 2) ^ Korb := hKorb _ _ _ _ _
          _ ≤ Korb * (4 * X) ^ Korb := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg Korb)
          _ = Korb * 4 ^ Korb * 2 ^ (0 * d) * X ^ Korb := by rw [mul_pow]; simp [mul_assoc]
          _ ≤ 4 * T := by
              rw [hT_eq 4]; refine leaf_bucket_le C0 hX1 ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith only [hKorb_C, hC0_pos]
      have hcap_sz : Nat.size (max M 1) ≤ 3 * X := (nat_size_le_self (max M 1)).trans (by omega)
      have hg_len : gNonId.length ≤ max M 1 :=
        (List.length_map _).trans_le ((List.length_filter_le _ _).trans (by dsimp only [orb]; exact List.length_take_le _ _))
      have hM_hor : max M 1 ≤ max M 1 * X := Nat.le_mul_of_pos_right _ hX1
      have hc_sep : (findSepIntP 0 (d * gNonId.length) fun c =>
            sepFromOneP f a (max M 1) (composeSLPs ys (hornerPtsSLP d (List.finRange d) c)) gNonId).cost O ≤ 4 * T := by
        have hbase := hKhc f a B c₀ gNonId (max M 1) (max M 1) X hX2 hn_X ha_X hc₀_lo hc₀_hi
          hdn hBlen (le_max_right M 1) hcap_sz hg_len hM_hor
        have hpow_c : (max M 1) ^ Khc ≤ X ^ Khc := Nat.pow_le_pow_left (by omega) Khc
        calc _ ≤ Khc * (max M 1) ^ Khc * X ^ Khc := hbase
          _ ≤ Khc * X ^ Khc * X ^ Khc := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left Khc hpow_c)
          _ = Khc * 1 ^ 0 * 2 ^ (0 * d) * X ^ (Khc + Khc) := by rw [mul_assoc, pow_add]; simp
          _ ≤ 4 * T := by
              rw [hT_eq 4]; refine leaf_bucket_le C0 hX1 ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith only [hKhc_C, hC0_pos]
      exact (Nat.add_le_add hc_orb hc_sep).trans (by omega)
    · rw [Prog.cost_pure']; exact Nat.zero_le _
    · exact cost_primInvOnPtsP_else f a M B gGens gBGens uBGens c₀ hBlen hdn hc₀_lo hc₀_hi
        hC0_pos hK_C rfl hT_eq
        (by simpa only [liftGens, List.length_map] using
          hKorb (n + d) (fun p σ => normPerm (sndPerm n d p * σ)) liftGens (1 : Perm (Fin d)) (4 ^ d))
        (hKell d uBGens (4 ^ d)) hKr (fun σ => hKmem d uBGens σ)
        (fun gs M' h1 h2 h3 h4 => hKhc f a B c₀ gs M' (4 ^ d) X hX2 hn_X ha_X hc₀_lo hc₀_hi hdn hBlen h1 h2 h3 h4)
        (fun z hzw ts1 ts2 => hKsym f a M z hzw ts1 ts2)
  · calc 2 * T + 16 * T = 18 * T := by ring
      _ ≤ 20 * T := Nat.mul_le_mul_right T (by decide)
      _ = C * 2 ^ (C * d) * X ^ C := by dsimp only [T, C]; ring

end PrimInvOnPts

end GaloisGroups.E2E.Primitive
