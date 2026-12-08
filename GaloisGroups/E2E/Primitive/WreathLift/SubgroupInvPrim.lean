import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.SubgroupInvBase
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreSpec
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotients
import GaloisGroups.E2E.Primitive.OuterShared.TschirnhausBase

/-!
# Primitive Base, Solvable-Quotient, and SLP-Composition Helpers for `SubgroupInv`

This module builds the leaf engines and composition primitives used by `SubgroupInvRec`
(`NormalSubgroupInv`, `Full_B_Algorithm.md` Theorem 3.1) and `SubgroupInvSLP`
(`ConstructInv`, `Full_B_Algorithm.md` Theorem 2.2):

1. `hornerPtsSLP` and `vdmPtsSLP`: shared-DAG Horner and Vandermonde SLPs on an arbitrary
   duplicate-free subset `pts : List (Fin n)`, preserving `VarsIn pts`.
2. `hornerSepOnPtsP`: deterministic `findSepIntP` search finding a Horner form whose stabilizer
   in `G` (stabilizing `pts` setwise) equals `G ∩ fixKer (.star pts)`.
3. `combineSLPsAddP`: linear combination `z₁ + μ * z₂` combining subgroup stabilizers across an
   arbitrary transversal (`tsTail.length ≤ M`) without any `8^n` index restriction.
4. `filterTransversalP`: filters a left transversal `ts` (`G / P₀`) by `memChainP uChain` to yield
   a left transversal `ts_UP₀` (`U / P₀`).
5. `solvableQuotInvP`: handles any solvable quotient `G / U` with `G ∩ fixKer (.star pts) ≤ U`
   via `giantCoreRecP` on `.star pts` followed by `symmetrizeSLPP`.
6. `primInvOnPtsP`: handles primitive preprimitive actions `G` on `pts` (`|pts| ≥ 2`) with
   `U ◁ G`, `U < G`, and `G ∩ fixKer (.star pts) ≤ U`.
7. `composeSLPs_wellFormed` and `composeSLPs_varsIn`: structural preservation for
   `OuterShared.composeSLPs`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Polynomial Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Subset Horner and Vandermonde SLPs (`hornerPtsSLP`, `vdmPtsSLP`) -/

section SubsetSLPs

/-- Horner SLP `∑_{j=0}^{r-1} c^j * X_{pts[j]}` on a subset `pts : List (Fin n)`. -/
def hornerPtsSLP (n : ℕ) (pts : List (Fin n)) (c : ℤ) : SLP n :=
  hornerFromIdxs n c (pts.map SLPGate.var) (List.range pts.length)

/-- Vandermonde SLP `∏_{0 ≤ i < j < r} (X_{pts[j]} - X_{pts[i]})` on `pts : List (Fin n)`. -/
def vdmPtsSLP (n : ℕ) (pts : List (Fin n)) : SLP n :=
  vdmFromIdxs n (pts.map SLPGate.var) (List.range pts.length)

lemma vars_prefix_refsLt {n : ℕ} (pts : List (Fin n)) :
    ∀ (m : ℕ) (hm : m < (pts.map SLPGate.var).length),
      (pts.map SLPGate.var)[m].refsLt m := fun m hm => by
  simp only [List.getElem_map, SLPGate.refsLt]

lemma vars_prefix_varsIn {n : ℕ} (pts : List (Fin n)) :
    ∀ g ∈ pts.map SLPGate.var, g.varsIn pts := fun g hg => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg
  exact hx

lemma vars_prefix_constBits {n : ℕ} (pts : List (Fin n)) :
    ((pts.map SLPGate.var).map SLPGate.constBits).sum = 0 := by
  induction pts with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.map_cons, List.sum_cons, SLPGate.constBits]
    omega

lemma slpScan_getD_prefix {n : ℕ} {α : Type*} (step : List α → SLPGate n → α) (d : α) :
    ∀ (gs : List (SLPGate n)) (ws : List α) (i : ℕ), i < ws.length →
      (slpScan step gs ws).getD i d = ws.getD i d
  | [], _, _, _ => rfl
  | g :: gs, ws, i, hi => by
    simp only [slpScan]
    rw [slpScan_getD_prefix step d gs (ws ++ [step ws g]) i (by simp; omega)]
    exact List.getD_append _ _ _ _ hi

lemma vars_prefix_deg {n : ℕ} (pts : List (Fin n)) :
    (slpScan (fun es g => g.deg es) (pts.map SLPGate.var) []).foldr max 0 ≤ 1 := by
  have haux : ∀ (l : List (SLPGate n)) (es : List ℕ),
      (∀ g ∈ l, ∃ v, g = SLPGate.var v) →
      es.foldr max 0 ≤ 1 →
      (slpScan (fun es g => g.deg es) l es).foldr max 0 ≤ 1 := by
    intro l
    induction l with
    | nil => intro es _ hes; simpa [slpScan] using hes
    | cons g tl ih =>
      intro es hl hes
      obtain ⟨v, rfl⟩ := hl g (by simp)
      simp only [slpScan, SLPGate.deg]
      refine ih _ (fun g' hg' => hl g' (by simp [hg'])) ?_
      rw [foldr_max_append, List.foldr_cons, List.foldr_nil]
      omega
  exact haux (pts.map SLPGate.var) []
    (fun g hg => by obtain ⟨v, _, rfl⟩ := List.mem_map.1 hg; exact ⟨v, rfl⟩) (by simp)

lemma vars_prefix_scan_eval {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R)
    (pts : List (Fin n)) :
    ∀ (j : ℕ) (hj : j < pts.length),
      (slpScan (fun ws g => g.eval x ws) (pts.map SLPGate.var) []).getD j 0 =
        x (pts[j]'hj) := by
  have haux : ∀ (l : List (Fin n)) (ws : List R) (k : ℕ) (hk : k < l.length),
      (slpScan (fun ws g => g.eval x ws) (l.map SLPGate.var) ws).getD (ws.length + k) 0 =
        x (l[k]'hk) := by
    intro l
    induction l with
    | nil => intro _ k hk; simp at hk
    | cons v tl ih =>
      intro ws k hk
      simp only [List.map_cons, slpScan, SLPGate.eval]
      cases k with
      | zero =>
        have hpref := slpScan_getD_prefix (fun ws g => g.eval x ws) (0 : R)
          (tl.map SLPGate.var) (ws ++ [x v]) ws.length (by simp)
        change (slpScan (fun ws g => g.eval x ws) (tl.map SLPGate.var) (ws ++ [x v])).getD ws.length 0 = x v
        rw [hpref, List.getD_append_right _ _ _ _ le_rfl,
          Nat.sub_self, List.getD_cons_zero]
      | succ k' =>
        have hk' : k' < tl.length := by simpa using hk
        have ih' := ih (ws ++ [x v]) k' hk'
        have hidx : (ws ++ [x v]).length + k' = ws.length + (k' + 1) := by simp; omega
        rw [hidx] at ih'
        exact ih'
  intro j hj
  simpa using haux pts [] j hj

theorem hornerPtsSLP_spec {n : ℕ} (pts : List (Fin n)) (c : ℤ) :
    (hornerPtsSLP n pts c).WellFormed ∧
    (hornerPtsSLP n pts c).VarsIn pts ∧
    (hornerPtsSLP n pts c).gates.length = 3 * pts.length + 2 ∧
    (hornerPtsSLP n pts c).deg ≤ 2 * pts.length + 1 ∧
    (hornerPtsSLP n pts c).size = 3 * pts.length + 2 + bitLen c + bitLen 0 ∧
    (∀ {B : ℕ}, 1 ≤ B → bitLen c ≤ B → (hornerPtsSLP n pts c).ConstBitsLe B) ∧
    (∀ {R : Type*} [CommRing R] (x : Fin n → R),
      (hornerPtsSLP n pts c).eval x = ∑ j : Fin pts.length, (c : R) ^ j.1 * x pts[j.1]) := by
  have hlt : ∀ idx ∈ List.range pts.length, idx < (pts.map SLPGate.var).length := fun idx h => by
    rw [List.length_map]; exact List.mem_range.1 h
  have hb := hornerFromIdxs_bounds n c (pts.map SLPGate.var) (List.range pts.length)
    (vars_prefix_refsLt pts) hlt
  have hvars : (hornerPtsSLP n pts c).VarsIn pts :=
    hornerFromIdxs_varsIn c (pts.map SLPGate.var) (List.range pts.length) pts (vars_prefix_varsIn pts)
  have hdeg0 := vars_prefix_deg pts
  have hlen : (pts.map SLPGate.var).length = pts.length := List.length_map _
  have hrlen : (List.range pts.length).length = pts.length := List.length_range
  have hcb0 := vars_prefix_constBits pts
  refine ⟨hb.1, hvars, ?_, ?_, ?_, ?_, ?_⟩
  · unfold hornerPtsSLP; rw [hb.2.1, hlen, hrlen]; omega
  · unfold hornerPtsSLP; refine hb.2.2.1.trans ?_; rw [hrlen]; omega
  · unfold hornerPtsSLP; rw [hb.2.2.2, hlen, hrlen, hcb0]; omega
  · intro B hB hcB
    exact hornerFromIdxs_constBitsLe hcB hB _ _ fun g hg => by
      obtain ⟨v, _, rfl⟩ := List.mem_map.1 hg; trivial
  · intro R _ x
    unfold hornerPtsSLP
    rw [hornerFromIdxs_eval x c _ _ hlt]
    refine Fintype.sum_equiv (finCongr hrlen) _ _ fun j => ?_
    have hj : (finCongr hrlen j).1 < pts.length := (finCongr hrlen j).isLt
    simp only [Fin.getElem_fin, finCongr_apply, Fin.val_cast, List.getElem_range]
    rw [vars_prefix_scan_eval x pts j.1 hj]
    rfl

theorem vdmPtsSLP_spec {n : ℕ} (pts : List (Fin n)) :
    (vdmPtsSLP n pts).WellFormed ∧
    (vdmPtsSLP n pts).VarsIn pts ∧
    (∀ {B : ℕ}, 2 ≤ B → (vdmPtsSLP n pts).ConstBitsLe B) ∧
    (vdmPtsSLP n pts).gates.length = pts.length + 1 + pts.length * (pts.length - 1) ∧
    (vdmPtsSLP n pts).deg ≤ 1 + pts.length * pts.length ∧
    (vdmPtsSLP n pts).size ≤ 3 * pts.length ^ 2 + 6 ∧
    (∀ {R : Type*} [CommRing R] (x : Fin n → R),
      (vdmPtsSLP n pts).eval x = (Matrix.vandermonde fun j : Fin pts.length => x pts[j.1]).det) := by
  have hlt : ∀ idx ∈ List.range pts.length, idx < (pts.map SLPGate.var).length := fun idx h => by
    rw [List.length_map]; exact List.mem_range.1 h
  have hb := vdmFromIdxs_bounds n (pts.map SLPGate.var) (List.range pts.length)
    (vars_prefix_refsLt pts) hlt
  have hvars : (vdmPtsSLP n pts).VarsIn pts :=
    vdmFromIdxs_varsIn (pts.map SLPGate.var) (List.range pts.length) pts (vars_prefix_varsIn pts)
  have hdeg0 := vars_prefix_deg pts
  have hlen : (pts.map SLPGate.var).length = pts.length := List.length_map _
  have hrlen : (List.range pts.length).length = pts.length := List.length_range
  have hcb0 := vars_prefix_constBits pts
  have hpairs : 2 * (orderedIndexPairs (List.range pts.length)).length = pts.length * (pts.length - 1) := by
    simpa [hrlen] using length_orderedIndexPairs (List.range pts.length)
  refine ⟨hb.1, hvars, ?_, ?_, ?_, ?_, ?_⟩
  · intro B hB
    exact vdmFromIdxs_constBitsLe hB _ _ fun g hg => by
      obtain ⟨v, _, rfl⟩ := List.mem_map.1 hg; trivial
  · unfold vdmPtsSLP; rw [hb.2.1, hlen, hrlen]
  · unfold vdmPtsSLP; refine hb.2.2.1.trans ?_
    have hmax1 : max ((slpScan (fun es g => g.deg es) (pts.map SLPGate.var) []).foldr max 0) 1 ≤ 1 :=
      max_le hdeg0 le_rfl
    calc max _ 1 + (orderedIndexPairs (List.range pts.length)).length * (max _ 1 + 1)
        ≤ 1 + (orderedIndexPairs (List.range pts.length)).length * 2 := by nlinarith
      _ = 1 + pts.length * (pts.length - 1) := by rw [Nat.mul_comm _ 2, hpairs]
      _ ≤ 1 + pts.length * pts.length := by gcongr; exact Nat.sub_le _ _
  · unfold vdmPtsSLP; rw [hb.2.2.2, hlen, hrlen, hcb0]
    have h1 : bitLen (1 : ℤ) = 2 := by decide
    have hmul : pts.length * (pts.length - 1) ≤ pts.length ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hlin : pts.length ≤ pts.length ^ 2 + 1 := by
      cases pts.length with
      | zero => simp
      | succ k => nlinarith
    rw [h1]
    omega
  · intro R _ x
    unfold vdmPtsSLP
    rw [vdmFromIdxs_eval x _ _ hlt]
    let w : ℕ → R := fun idx => (slpScan (fun ws g => g.eval x ws) (pts.map SLPGate.var) []).getD idx 0
    change ((orderedIndexPairs (List.range pts.length)).map fun p => w p.2 - w p.1).prod = _
    rw [orderedIndexPairs_vdm_eq_det]
    let e : Fin (List.range pts.length).length ≃ Fin pts.length := finCongr hrlen
    have hdet :
        (Matrix.vandermonde fun i : Fin (List.range pts.length).length =>
          w (List.range pts.length)[i]) =
        Matrix.reindexAlgEquiv R R e.symm
          (Matrix.vandermonde fun j : Fin pts.length => x pts[j.1]) := by
      ext i j
      rw [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply]
      simp only [w, Matrix.vandermonde_apply, Matrix.submatrix_apply, Equiv.symm_symm, e,
        finCongr_apply, Fin.val_cast, Fin.getElem_fin, List.getElem_range]
      rw [vars_prefix_scan_eval x pts i.1 (e i).isLt]
      rfl
    rw [hdet, Matrix.det_reindexAlgEquiv]

theorem hornerPtsSLP_relabel_val {f : ℤ[X]} (ℓ : Labelling f)
    {pts : List (Fin f.natDegree)} (hnd : pts.Nodup)
    (c : ℤ) {g : Perm (Fin f.natDegree)} (hinv : ∀ x ∈ pts, g x ∈ pts ∧ g⁻¹ x ∈ pts) :
    slpVal ℓ ((hornerPtsSLP f.natDegree pts c).relabel g) =
      ∑ j : Fin pts.length, (c : ℂ) ^ j.1 * (ℓ (pts[(SimpleQuotients.restrictPerm pts g j).1]) : ℂ) := by
  change ((hornerPtsSLP f.natDegree pts c).relabel g).eval (fun i => (ℓ i : ℂ)) = _
  rw [eval_relabel_eq, (hornerPtsSLP_spec pts c).2.2.2.2.2.2]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (c : ℂ) ^ j.1 * (ℓ (g pts[j]) : ℂ) = _
  rw [← SimpleQuotients.restrictPerm_apply hnd hinv j]

theorem vdmPtsSLP_relabel_val {f : ℤ[X]} (ℓ : Labelling f)
    {pts : List (Fin f.natDegree)} (hnd : pts.Nodup)
    {g : Perm (Fin f.natDegree)} (hinv : ∀ x ∈ pts, g x ∈ pts ∧ g⁻¹ x ∈ pts) :
    slpVal ℓ ((vdmPtsSLP f.natDegree pts).relabel g) =
      ((SimpleQuotients.restrictPerm pts g).sign : ℂ) * slpVal ℓ (vdmPtsSLP f.natDegree pts) := by
  change ((vdmPtsSLP f.natDegree pts).relabel g).eval (fun i => (ℓ i : ℂ)) =
    ((SimpleQuotients.restrictPerm pts g).sign : ℂ) * (vdmPtsSLP f.natDegree pts).eval (fun i => (ℓ i : ℂ))
  rw [eval_relabel_eq, (vdmPtsSLP_spec pts).2.2.2.2.2.2, (vdmPtsSLP_spec pts).2.2.2.2.2.2]
  have hcomp : (fun j : Fin pts.length => (ℓ (g (pts[j.1])) : ℂ)) =
      (fun j : Fin pts.length => (ℓ (pts[j.1]) : ℂ)) ∘ SimpleQuotients.restrictPerm pts g := by
    funext j
    simp only [Function.comp_apply]
    change (ℓ (g pts[j]) : ℂ) = _
    rw [← SimpleQuotients.restrictPerm_apply hnd hinv j]
  rw [hcomp, vdm_det_comp_perm]

theorem vdmPtsSLP_val_ne_zero {f : ℤ[X]} (ℓ : Labelling f)
    {pts : List (Fin f.natDegree)} (hnd : pts.Nodup) :
    slpVal ℓ (vdmPtsSLP f.natDegree pts) ≠ 0 := by
  change (vdmPtsSLP f.natDegree pts).eval (fun i => (ℓ i : ℂ)) ≠ 0
  rw [(vdmPtsSLP_spec pts).2.2.2.2.2.2]
  refine vdm_det_ne_zero_of_injective fun i j hij => ?_
  have h1 : (ℓ (pts[i.1]) : ℂ) = (ℓ (pts[j.1]) : ℂ) := hij
  have h2 : pts[i.1] = pts[j.1] := ℓ.injective (Subtype.ext h1)
  exact List.nodup_iff_injective_getElem.1 hnd h2

end SubsetSLPs

/-! ## 2. Separating Horner form on `pts` (`hornerSepOnPtsP`) -/

section HornerSep

/-- Find an integer `0 ≤ c ≤ pts.length * ts_GK.tail.length` so that `hornerPtsSLP n pts c`
separates `1` from every element of `ts_GK.tail`.

Uncharged local steps: evaluating `hornerPtsSLP` and `pts.length * ts_GK.length` arithmetic
(charged by `stepsLinP`), plus `findSepIntP` / `sepFromOneP`. -/
def hornerSepOnPtsP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
    (pts : List (Fin f.natDegree)) (ts_GK : List (Perm (Fin f.natDegree))) :
    GProg (SLP f.natDegree) := do
  stepsLinP (pts.length * ts_GK.length + 1)
  let c ← findSepIntP 0 (pts.length * ts_GK.tail.length) fun c =>
    sepFromOneP f a M (hornerPtsSLP f.natDegree pts c) ts_GK.tail
  pure (hornerPtsSLP f.natDegree pts c)

/-- info: GaloisGroups.E2E.Primitive.hornerSepOnPtsP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.hornerSepOnPtsP

private lemma hornerSep_exists {f : ℤ[X]} {ℓ : Labelling f}
    {pts : List (Fin f.natDegree)} (hpts_ne : pts ≠ []) (hnd : pts.Nodup)
    {G : Subgroup (Perm (Fin f.natDegree))}
    (hinv : ∀ g ∈ G, ∀ x ∈ pts, g x ∈ pts)
    (tsTail : List (Perm (Fin f.natDegree)))
    (hG_mem : ∀ g ∈ tsTail, g ∈ G)
    (hNotFix : ∀ g ∈ tsTail, ∃ x ∈ pts, g x ≠ x) :
    ∃ k : ℕ, k ≤ pts.length * tsTail.length ∧
      ∀ g ∈ tsTail,
        slpVal ℓ ((hornerPtsSLP f.natDegree pts (k : ℤ)).relabel g) ≠
          slpVal ℓ (hornerPtsSLP f.natDegree pts (k : ℤ)) := by
  have hpos : 0 < pts.length := List.length_pos_iff.2 hpts_ne
  have hinv_both : ∀ g ∈ G, ∀ x ∈ pts, g x ∈ pts ∧ g⁻¹ x ∈ pts := fun g hg x hx =>
    ⟨hinv g hg x hx, hinv g⁻¹ (G.inv_mem hg) x hx⟩
  let badFin : Perm (Fin f.natDegree) → Finset ℕ := fun g =>
    (Finset.range (pts.length * tsTail.length + 1)).filter fun k =>
      slpVal ℓ ((hornerPtsSLP f.natDegree pts (k : ℤ)).relabel g) =
        slpVal ℓ (hornerPtsSLP f.natDegree pts (k : ℤ))
  have hbad_card : ∀ g ∈ tsTail, (badFin g).card ≤ pts.length - 1 := by
    intro g hg
    have hgG := hG_mem g hg
    have hinvg := hinv_both g hgG
    let P : ℂ[X] := ∑ j : Fin pts.length,
      Polynomial.C ((ℓ (pts[(SimpleQuotients.restrictPerm pts g j).1]) : ℂ) -
        (ℓ (pts[j.1]) : ℂ)) * Polynomial.X ^ j.1
    have hP_eval : ∀ k : ℕ,
        P.eval ((k : ℤ) : ℂ) =
          slpVal ℓ ((hornerPtsSLP f.natDegree pts (k : ℤ)).relabel g) -
            slpVal ℓ (hornerPtsSLP f.natDegree pts (k : ℤ)) := by
      intro k
      rw [hornerPtsSLP_relabel_val ℓ hnd (k : ℤ) hinvg]
      have hbase : slpVal ℓ (hornerPtsSLP f.natDegree pts (k : ℤ)) =
          ∑ j : Fin pts.length, ((k : ℤ) : ℂ) ^ j.1 * (ℓ (pts[j.1]) : ℂ) :=
        (hornerPtsSLP_spec pts (k : ℤ)).2.2.2.2.2.2 (fun i => (ℓ i : ℂ))
      rw [hbase, ← Finset.sum_sub_distrib]
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      refine Finset.sum_congr rfl fun j _ => ?_
      change _ = ((k : ℤ) : ℂ) ^ j.1 * _ - ((k : ℤ) : ℂ) ^ j.1 * _
      ring
    have hP_ne : P ≠ 0 := by
      obtain ⟨x, hx, hgx⟩ := hNotFix g hg
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
      let j : Fin pts.length := ⟨i, hi⟩
      intro hP0
      have hc := congrArg (fun q : ℂ[X] => q.coeff j.1) hP0
      have hcP : P.coeff j.1 =
          (ℓ (pts[(SimpleQuotients.restrictPerm pts g j).1]) : ℂ) - (ℓ (pts[j.1]) : ℂ) := by
        change (Polynomial.lcoeff ℂ j.1) _ = _
        rw [map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hbj
          have : j.1 ≠ b.1 := fun h => hbj (Fin.ext h.symm)
          simp [this]
        · intro hj_mem; exact False.elim (hj_mem (Finset.mem_univ j))
      rw [hcP, Polynomial.coeff_zero, sub_eq_zero] at hc
      have hpt_eq := ℓ.injective (Subtype.ext hc)
      rw [SimpleQuotients.restrictPerm_apply hnd hinvg j] at hpt_eq
      exact hgx hpt_eq
    have hP_deg : P.natDegree ≤ pts.length - 1 := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      refine Finset.sup_le fun j _ => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt j.isLt)
    have hsub : (badFin g).image (fun k : ℕ => ((k : ℤ) : ℂ)) ⊆ P.roots.toFinset := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨k, hk, rfl⟩ := hz
      rw [Finset.mem_filter] at hk
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot, hP_eval, hk.2, sub_self]
    have hinj : Set.InjOn (fun k : ℕ => ((k : ℤ) : ℂ)) (badFin g : Set ℕ) :=
      fun a _ b _ h => by simpa using h
    calc (badFin g).card
        = ((badFin g).image (fun k : ℕ => ((k : ℤ) : ℂ))).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ pts.length - 1 := hP_deg
  let allBad := tsTail.toFinset.biUnion badFin
  have hall_le : allBad.card ≤ (pts.length - 1) * tsTail.length := by
    calc allBad.card
        ≤ ∑ g ∈ tsTail.toFinset, (badFin g).card := Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ tsTail.toFinset, (pts.length - 1) :=
          Finset.sum_le_sum fun g hg => hbad_card g (List.mem_toFinset.1 hg)
      _ = tsTail.toFinset.card * (pts.length - 1) := by simp
      _ ≤ tsTail.length * (pts.length - 1) := Nat.mul_le_mul_right _ (List.toFinset_card_le tsTail)
      _ = (pts.length - 1) * tsTail.length := Nat.mul_comm _ _
  have hlt_total : allBad.card < (Finset.range (pts.length * tsTail.length + 1)).card := by
    rw [Finset.card_range]
    by_cases htl : tsTail.length = 0
    · rw [htl] at hall_le ⊢; omega
    · have : (pts.length - 1) * tsTail.length + tsTail.length = pts.length * tsTail.length := by
        calc (pts.length - 1) * tsTail.length + tsTail.length
            = (pts.length - 1 + 1) * tsTail.length := by ring
          _ = pts.length * tsTail.length := by rw [Nat.sub_add_cancel hpos]
      have h1 : 1 ≤ tsTail.length := Nat.pos_of_ne_zero htl
      omega
  obtain ⟨k, hk_range, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_total
  refine ⟨k, Nat.le_of_lt_succ (Finset.mem_range.1 hk_range), fun g hg heq => ?_⟩
  apply hk_not
  exact Finset.mem_biUnion.2 ⟨g, List.mem_toFinset.2 hg,
    Finset.mem_filter.2 ⟨hk_range, heq⟩⟩

theorem hornerSepOnPtsP_spec {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {M : ℕ} {pts : List (Fin f.natDegree)} (hpts_ne : pts ≠ []) (hnd : pts.Nodup)
    {G K : Subgroup (Perm (Fin f.natDegree))}
    (hAG : G ≤ GalLab f ℓ) (hKG : K ≤ G)
    (hK_def : K = G ⊓ fixKer (.star pts))
    (hinv : ∀ g ∈ G, ∀ x ∈ pts, g x ∈ pts)
    (hK_idx : K.relIndex (GalLab f ℓ) ≤ M)
    {ts_GK : List (Perm (Fin f.natDegree))}
    (htr : IsLeftTransversal G K ts_GK) (hh : ts_GK.head? = some 1) :
    let z := (hornerSepOnPtsP f a M pts ts_GK).run O
    z.WellFormed ∧
    z.VarsIn pts ∧
    z.gates.length = 3 * pts.length + 2 ∧
    z.deg ≤ 2 * pts.length + 1 ∧
    z.ConstBitsLe (max 2 (bitLen ((pts.length * ts_GK.tail.length : ℕ) : ℤ))) ∧
    (∀ g ∈ G, slpVal ℓ (z.relabel g) = slpVal ℓ z ↔ g ∈ K) := by
  intro z
  set test : ℤ → GProg Bool := fun c => sepFromOneP f a M (hornerPtsSLP f.natDegree pts c) ts_GK.tail
  set c0 := (findSepIntP 0 (pts.length * ts_GK.tail.length) test).run O
  have hz_eq : z = hornerPtsSLP f.natDegree pts c0 := by
    simp [z, hornerSepOnPtsP, Prog.run_bind, c0, test]
  have hinv_both : ∀ g ∈ G, ∀ x ∈ pts, g x ∈ pts ∧ g⁻¹ x ∈ pts := fun g hg x hx =>
    ⟨hinv g hg x hx, hinv g⁻¹ (G.inv_mem hg) x hx⟩
  have hfix_z : ∀ c (u : Perm (Fin f.natDegree)), u ∈ K →
      slpVal ℓ ((hornerPtsSLP f.natDegree pts c).relabel u) =
        slpVal ℓ (hornerPtsSLP f.natDegree pts c) := by
    intro c u hu
    have hfk : u ∈ fixKer (.star pts) := (hK_def ▸ hu).2
    change ((hornerPtsSLP f.natDegree pts c).relabel u).eval (fun i => (ℓ i : ℂ)) =
      (hornerPtsSLP f.natDegree pts c).eval (fun i => (ℓ i : ℂ))
    rw [eval_relabel_eq]
    refine SLP.eval_congr_of_varsIn (hornerPtsSLP_spec.{0} pts c).2.1 fun x hx => ?_
    have hu_eq : u x = x := hfk x (by simpa [RootTree.leaves_star] using hx)
    change (ℓ (u x) : ℂ) = (ℓ x : ℂ)
    rw [hu_eq]
  have htail_mem : ∀ g ∈ ts_GK.tail, g ∈ G := fun g hg =>
    htr.1 g (List.mem_of_mem_tail hg)
  have htail_not : ∀ g ∈ ts_GK.tail, ∃ x ∈ pts, g x ≠ x := by
    intro g hg
    have hg_ne_K : g ∉ K := (isLeftTransversal_tail_spec htr hh).1 g hg |>.2
    by_contra hfix_all
    push Not at hfix_all
    apply hg_ne_K
    rw [hK_def]
    refine ⟨htail_mem g hg, fun x hx => hfix_all x (by simpa [RootTree.leaves_star] using hx)⟩
  have hOrbit : ∀ c : ℤ, ∃ Eset : Finset ℂ,
      Eset.card ≤ M + 1 ∧
      (∀ e ∈ Eset, ∃ π : Perm (Fin f.natDegree), e = slpVal ℓ ((hornerPtsSLP f.natDegree pts c).relabel π)) ∧
      (∀ π ∈ GalLab f ℓ, ∀ e ∈ Eset, ∀ σ : Perm (Fin f.natDegree),
        e = slpVal ℓ ((hornerPtsSLP f.natDegree pts c).relabel σ) →
        slpVal ℓ ((hornerPtsSLP f.natDegree pts c).relabel ⇑(π * σ)) ∈ Eset) ∧
      (∀ p ∈ ts_GK.tail.map fun g => ((1 : Perm (Fin f.natDegree)), g),
        slpVal ℓ ((hornerPtsSLP f.natDegree pts c).relabel p.1) ∈ Eset ∧
          slpVal ℓ ((hornerPtsSLP f.natDegree pts c).relabel p.2) ∈ Eset) := by
    intro c
    exact galOrbit_finset_of_stab (hKG.trans hAG) hK_idx (fun k hk => hfix_z c k hk) fun p hp => by
      rw [List.mem_map] at hp
      obtain ⟨g, hg_tl, rfl⟩ := hp
      exact ⟨(GalLab f ℓ).one_mem, hAG (htail_mem g hg_tl)⟩
  have hex : ∃ k : ℕ, k ≤ pts.length * ts_GK.tail.length ∧ (test ((0 + k : ℕ) : ℤ)).run O = true := by
    obtain ⟨k, hk, hsep⟩ := @hornerSep_exists f ℓ pts hpts_ne hnd G hinv ts_GK.tail htail_mem htail_not
    refine ⟨k, hk, ?_⟩
    dsimp only [test, sepFromOneP]
    rw [Nat.zero_add, sepPairsRelabelP_spec hO hg (hOrbit (k : ℤ))]
    intro p hp
    rw [List.mem_map] at hp
    obtain ⟨g, hg_tl, rfl⟩ := hp
    dsimp only
    rw [slp_relabel_one]
    exact (hsep g hg_tl).symm
  have hfc := findSepIntP_spec O 0 (pts.length * ts_GK.tail.length) test hex
  have hc0_lo : (0 : ℤ) ≤ c0 := hfc.1
  have hc0_hi : c0 ≤ ((pts.length * ts_GK.tail.length : ℕ) : ℤ) := by
    simpa [c0, Nat.zero_add, Nat.cast_mul] using hfc.2.1
  have hc0_test : (test c0).run O = true := hfc.2.2
  have hc0_sep : ∀ g ∈ ts_GK.tail,
      slpVal ℓ ((hornerPtsSLP f.natDegree pts c0).relabel g) ≠
        slpVal ℓ (hornerPtsSLP f.natDegree pts c0) := by
    dsimp only [test, sepFromOneP] at hc0_test
    rw [sepPairsRelabelP_spec hO hg (hOrbit c0)] at hc0_test
    intro g hg_tl
    have h1 := hc0_test ((1 : Perm (Fin f.natDegree)), g) (List.mem_map.2 ⟨g, hg_tl, rfl⟩)
    dsimp only at h1
    rw [slp_relabel_one] at h1
    exact h1.symm
  have hsp := hornerPtsSLP_spec.{0} pts c0
  have hcb_c0 : bitLen c0 ≤ max 2 (bitLen ((pts.length * ts_GK.tail.length : ℕ) : ℤ)) := by
    have hm : bitLen c0 ≤ bitLen ((pts.length * ts_GK.tail.length : ℕ) : ℤ) := by
      set c' : ℕ := c0.toNat
      have hc' : (c' : ℤ) = c0 := Int.toNat_of_nonneg hc0_lo
      have hle : c' ≤ pts.length * ts_GK.tail.length := Int.ofNat_le.1 (hc'.symm ▸ hc0_hi)
      rw [← hc']
      unfold bitLen
      simp only [Int.natAbs_natCast]
      have hB_lt : pts.length * ts_GK.tail.length < 2 ^ (pts.length * ts_GK.tail.length).size :=
        Nat.size_le.1 le_rfl
      have hsz : Nat.size c' ≤ Nat.size (pts.length * ts_GK.tail.length) :=
        Nat.size_le.2 (hle.trans_lt hB_lt)
      omega
    exact hm.trans (le_max_right _ _)
  rw [hz_eq]
  refine ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1,
    hsp.2.2.2.2.2.1 (le_trans (by decide : 1 ≤ 2) (le_max_left _ _)) hcb_c0, ?_⟩
  exact stab_eq_of_tail_ne hAG hKG htr hh (hfix_z c0) hc0_sep

theorem cost_hornerSepOnPtsP {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
      (pts : List (Fin f.natDegree)) (ts_GK : List (Perm (Fin f.natDegree))),
      (hornerSepOnPtsP f a M pts ts_GK).cost O ≤
        K * (M + pts.length + ts_GK.length + inSize f a + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨Ksp, hKsp⟩ := cost_sepPairsRelabelP hO hA
  obtain ⟨C, hK0C, hKspC, hPowC, hC2⟩ :
      ∃ C : ℕ, K₀ * 3 ^ K₀ ≤ C ∧ Ksp * 16 ^ Ksp ≤ C ∧ 2 * Ksp + 4 ≤ C ∧ 2 ≤ C :=
    ⟨K₀ * 3 ^ K₀ + Ksp * 16 ^ Ksp + 2 * Ksp + 4, by omega, by omega, by omega, by omega⟩
  refine ⟨2 * C ^ 2, fun f a M pts ts_GK => ?_⟩
  set X := M + pts.length + ts_GK.length + inSize f a + 2
  have hX1 : 1 ≤ X := by omega
  have hstep : O.cost (.prim .step) ≤ C := (hK₀ (.prim .step)).trans hK0C
  have htl : ts_GK.tail.length ≤ ts_GK.length := by cases ts_GK <;> simp
  have hx2 : 1 ≤ X ^ 2 := Nat.one_le_pow 2 X hX1
  have h1 : (stepsLinP (pts.length * ts_GK.length + 1)).cost O ≤ C ^ 2 * X ^ 2 := by
    refine (cost_stepsLinP_le O _).trans ?_
    have hmul : pts.length * ts_GK.length ≤ X ^ 2 :=
      (Nat.mul_le_mul (by omega) (by omega)).trans_eq (sq X).symm
    have hlen : pts.length * ts_GK.length + 1 ≤ 2 * X ^ 2 := by omega
    calc (pts.length * ts_GK.length + 1) * O.cost (.prim .step)
        ≤ (2 * X ^ 2) * C := Nat.mul_le_mul hlen hstep
      _ = (2 * C) * X ^ 2 := by ring
      _ ≤ (C * C) * X ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = C ^ 2 * X ^ 2 := by ring
  have hstep_cost : ∀ k : ℕ, k ≤ pts.length * ts_GK.tail.length →
      (sepFromOneP f a M (hornerPtsSLP f.natDegree pts ((0 + k : ℕ) : ℤ)) ts_GK.tail).cost O ≤
        Ksp * (16 * X ^ 2) ^ Ksp := by
    intro k hk
    unfold sepFromOneP
    refine (hKsp f a M _ _).trans (Nat.mul_le_mul_left Ksp (Nat.pow_le_pow_left ?_ Ksp))
    have hsp := hornerPtsSLP_spec.{0} pts ((0 + k : ℕ) : ℤ)
    have hk_le : k ≤ X ^ 2 :=
      (hk.trans (Nat.mul_le_mul_left _ htl)).trans
        ((Nat.mul_le_mul (by omega) (by omega)).trans_eq (sq X).symm)
    have hcb : bitLen ((0 + k : ℕ) : ℤ) ≤ X ^ 2 + 1 :=
      (bitLen_le_natAbs_add_one _).trans (by
        rw [Nat.zero_add, Int.natAbs_natCast]; omega)
    have h0 : bitLen (0 : ℤ) = 1 := by decide
    have hX2 : 2 ≤ X := by omega
    have hX2_4 : 4 ≤ X ^ 2 := by nlinarith
    have hpts_x2 : pts.length ≤ X ^ 2 :=
      (by omega : pts.length ≤ X).trans (Nat.le_self_pow (by decide) X)
    have hsz : (hornerPtsSLP f.natDegree pts ((0 + k : ℕ) : ℤ)).size ≤ 6 * X ^ 2 := by
      have hsz_eq := hsp.2.2.2.2.1
      rw [h0] at hsz_eq
      omega
    have hdeg : (hornerPtsSLP f.natDegree pts ((0 + k : ℕ) : ℤ)).deg ≤ 3 * X ^ 2 := by
      have := hsp.2.2.2.1
      omega
    have hmeas : slpMeasure (hornerPtsSLP f.natDegree pts ((0 + k : ℕ) : ℤ)) ≤ 9 * X ^ 2 := by
      change (hornerPtsSLP f.natDegree pts ((0 + k : ℕ) : ℤ)).size +
        (hornerPtsSLP f.natDegree pts ((0 + k : ℕ) : ℤ)).deg ≤ 9 * X ^ 2
      omega
    have hpr_len : (ts_GK.tail.map fun g => ((1 : Perm (Fin f.natDegree)), g)).length ≤ X ^ 2 := by
      rw [List.length_map]
      exact (htl.trans (by omega : ts_GK.length ≤ X)).trans (Nat.le_self_pow (by decide) X)
    have hm_x2 : M ≤ X ^ 2 := (by omega : M ≤ X).trans (Nat.le_self_pow (by decide) X)
    have hin_x2 : inSize f a + 2 ≤ X ^ 2 := by
      have : inSize f a + 2 ≤ X := by omega
      exact this.trans (Nat.le_self_pow (by decide) X)
    change M + slpMeasure (hornerPtsSLP f.natDegree pts ((0 + k : ℕ) : ℤ)) +
      (ts_GK.tail.map fun g => ((1 : Perm (Fin f.natDegree)), g)).length + inSize f a + 2 ≤ 16 * X ^ 2
    omega
  have h2 : (findSepIntP 0 (pts.length * ts_GK.tail.length) fun c =>
      sepFromOneP f a M (hornerPtsSLP f.natDegree pts c) ts_GK.tail).cost O ≤
      C ^ 2 * X ^ (2 * Ksp + 2) := by
    refine (cost_findSepIntP_le O 0 (pts.length * ts_GK.tail.length) _ _ hstep_cost).trans ?_
    have hbd : pts.length * ts_GK.tail.length + 1 ≤ 2 * X ^ 2 := by
      have hmul : pts.length * ts_GK.tail.length ≤ X ^ 2 :=
        (Nat.mul_le_mul (by omega) (htl.trans (by omega))).trans_eq (sq X).symm
      omega
    have h2C : 2 * C ≤ C ^ 2 := by nlinarith
    calc (pts.length * ts_GK.tail.length + 1) * (Ksp * (16 * X ^ 2) ^ Ksp)
        ≤ (2 * X ^ 2) * (Ksp * (16 ^ Ksp * (X ^ 2) ^ Ksp)) := by
            rw [mul_pow]; exact Nat.mul_le_mul_right _ hbd
      _ = 2 * (Ksp * 16 ^ Ksp) * (X ^ 2 * X ^ (2 * Ksp)) := by rw [← pow_mul]; ring
      _ = 2 * (Ksp * 16 ^ Ksp) * X ^ (2 * Ksp + 2) := by rw [← pow_add]; ring_nf
      _ ≤ (2 * C) * X ^ (2 * Ksp + 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hKspC)
      _ ≤ C ^ 2 * X ^ (2 * Ksp + 2) := Nat.mul_le_mul_right _ h2C
  simp only [hornerSepOnPtsP, Prog.cost_bind, Prog.cost_pure', add_zero]
  have h2C2 : 2 ≤ 2 * C ^ 2 := by nlinarith
  have hpow2 : X ^ 2 ≤ X ^ (2 * C ^ 2) := Nat.pow_le_pow_right hX1 (by nlinarith)
  have hpowK : X ^ (2 * Ksp + 2) ≤ X ^ (2 * C ^ 2) := Nat.pow_le_pow_right hX1 (by nlinarith)
  calc (stepsLinP (pts.length * ts_GK.length + 1)).cost O +
        (findSepIntP 0 (pts.length * ts_GK.tail.length) fun c =>
          sepFromOneP f a M (hornerPtsSLP f.natDegree pts c) ts_GK.tail).cost O
      ≤ C ^ 2 * X ^ 2 + C ^ 2 * X ^ (2 * Ksp + 2) := Nat.add_le_add h1 h2
    _ ≤ C ^ 2 * X ^ (2 * C ^ 2) + C ^ 2 * X ^ (2 * C ^ 2) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hpow2) (Nat.mul_le_mul_left _ hpowK)
    _ = 2 * C ^ 2 * X ^ (2 * C ^ 2) := by ring

end HornerSep

/-! ## 3. General linear combination (`combineSLPsAddP`) -/

section CombineSLPsAdd

/-- Linearly combine `z₁` and `z₂` as `z₁ + μ * z₂` for `1 ≤ μ ≤ tsTail.length + 1` separating
`tsTail` without any `8^n` cap restriction.

Uncharged local steps: evaluating `slpAddConstMul` (charged by `stepsLinP`), plus
`findSepIntP` / `sepFromOneP`. -/
def combineSLPsAddP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
    (z₁ z₂ : SLP f.natDegree) (tsTail : List (Perm (Fin f.natDegree))) :
    GProg (SLP f.natDegree) := do
  stepsLinP (z₁.size + z₂.size + tsTail.length + 2)
  let t ← findSepIntP 1 tsTail.length fun t =>
    sepFromOneP f a M (slpAddConstMul z₁ z₂ t) tsTail
  pure (slpAddConstMul z₁ z₂ t)

/-- info: GaloisGroups.E2E.Primitive.combineSLPsAddP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.combineSLPsAddP

theorem combineSLPsAddP_spec {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {M : ℕ} {A U : Subgroup (Perm (Fin f.natDegree))}
    (hAG : A ≤ GalLab f ℓ) (hUA : U ≤ A) (hUidx : U.relIndex (GalLab f ℓ) ≤ M)
    {ts : List (Perm (Fin f.natDegree))} (htr : IsLeftTransversal A U ts)
    (hh : ts.head? = some 1) {S : List (Fin f.natDegree)} {z₁ z₂ : SLP f.natDegree}
    (hW₁ : z₁.WellFormed) (hW₂ : z₂.WellFormed)
    (hV₁ : z₁.VarsIn S) (hV₂ : z₂.VarsIn S)
    {B₁ B₂ : ℕ} (hC₁ : z₁.ConstBitsLe B₁) (hC₂ : z₂.ConstBitsLe B₂)
    (hFixU : ∀ u ∈ U, slpVal ℓ (z₁.relabel u) = slpVal ℓ z₁ ∧ slpVal ℓ (z₂.relabel u) = slpVal ℓ z₂)
    (hMove : ∀ g ∈ A, g ∉ U →
      slpVal ℓ (z₁.relabel g) ≠ slpVal ℓ z₁ ∨ slpVal ℓ (z₂.relabel g) ≠ slpVal ℓ z₂) :
    let zC := (combineSLPsAddP f a M z₁ z₂ ts.tail).run O
    zC.WellFormed ∧
    zC.VarsIn S ∧
    zC.ConstBitsLe (max B₁ (max B₂ (bitLen ((1 + ts.tail.length : ℕ) : ℤ)))) ∧
    zC.gates.length = z₁.gates.length + z₂.gates.length + 3 ∧
    zC.deg ≤ max z₁.deg z₂.deg + 2 ∧
    (∀ g ∈ A, slpVal ℓ (zC.relabel g) = slpVal ℓ zC ↔ g ∈ U) := by
  intro zC
  set test : ℤ → GProg Bool := fun t => sepFromOneP f a M (slpAddConstMul z₁ z₂ t) ts.tail
  set t0 := (findSepIntP 1 ts.tail.length test).run O
  have hzC_eq : zC = slpAddConstMul z₁ z₂ t0 := by
    simp [zC, combineSLPsAddP, Prog.run_bind, t0, test]
  have heval_lin : ∀ (t : ℤ) (g : Perm (Fin f.natDegree)),
      slpVal ℓ ((slpAddConstMul z₁ z₂ t).relabel g) =
        slpVal ℓ (z₁.relabel g) + (t : ℂ) * slpVal ℓ (z₂.relabel g) := by
    intro t g
    unfold slpVal
    rw [eval_relabel_eq, (slpAddConstMul_spec hW₁ hW₂ t).2.1, eval_relabel_eq, eval_relabel_eq]
  have heval_base : ∀ t : ℤ,
      slpVal ℓ (slpAddConstMul z₁ z₂ t) = slpVal ℓ z₁ + (t : ℂ) * slpVal ℓ z₂ := fun t =>
    (slpAddConstMul_spec hW₁ hW₂ t).2.1 (fun i => (ℓ i : ℂ))
  have hfix : ∀ t : ℤ, ∀ u ∈ U,
      slpVal ℓ ((slpAddConstMul z₁ z₂ t).relabel u) = slpVal ℓ (slpAddConstMul z₁ z₂ t) := by
    intro t u hu
    rw [heval_lin, heval_base, (hFixU u hu).1, (hFixU u hu).2]
  have hU_gal : U ≤ GalLab f ℓ := hUA.trans hAG
  have hOrbit : ∀ t : ℤ, ∃ Eset : Finset ℂ,
      Eset.card ≤ M + 1 ∧
      (∀ e ∈ Eset, ∃ π : Perm (Fin f.natDegree), e = slpVal ℓ ((slpAddConstMul z₁ z₂ t).relabel π)) ∧
      (∀ π ∈ GalLab f ℓ, ∀ e ∈ Eset, ∀ σ : Perm (Fin f.natDegree),
        e = slpVal ℓ ((slpAddConstMul z₁ z₂ t).relabel σ) →
        slpVal ℓ ((slpAddConstMul z₁ z₂ t).relabel ⇑(π * σ)) ∈ Eset) ∧
      (∀ p ∈ ts.tail.map fun g => ((1 : Perm (Fin f.natDegree)), g),
        slpVal ℓ ((slpAddConstMul z₁ z₂ t).relabel p.1) ∈ Eset ∧
          slpVal ℓ ((slpAddConstMul z₁ z₂ t).relabel p.2) ∈ Eset) := by
    intro t
    exact galOrbit_finset_of_stab hU_gal hUidx (hfix t) fun p hp => by
      rw [List.mem_map] at hp
      obtain ⟨g, hg_tl, rfl⟩ := hp
      exact ⟨(GalLab f ℓ).one_mem, hAG ((isLeftTransversal_tail_spec htr hh).1 g hg_tl |>.1)⟩
  have hsep_ex : ∃ k : ℕ, k ≤ ts.tail.length ∧
      ∀ g ∈ ts.tail,
        slpVal ℓ ((slpAddConstMul z₁ z₂ ((1 + k : ℕ) : ℤ)).relabel g) ≠
          slpVal ℓ (slpAddConstMul z₁ z₂ ((1 + k : ℕ) : ℤ)) := by
    let badFin : Perm (Fin f.natDegree) → Finset ℕ := fun g =>
      (Finset.range (ts.tail.length + 1)).filter fun k =>
        slpVal ℓ ((slpAddConstMul z₁ z₂ ((1 + k : ℕ) : ℤ)).relabel g) =
          slpVal ℓ (slpAddConstMul z₁ z₂ ((1 + k : ℕ) : ℤ))
    have hbad_card : ∀ g ∈ ts.tail, (badFin g).card ≤ 1 := by
      intro g hg
      have hgSpec := (isLeftTransversal_tail_spec htr hh).1 g hg
      set Δ₁ : ℂ := slpVal ℓ (z₁.relabel g) - slpVal ℓ z₁
      set Δ₂ : ℂ := slpVal ℓ (z₂.relabel g) - slpVal ℓ z₂
      have hnz : Δ₁ ≠ 0 ∨ Δ₂ ≠ 0 := by
        rcases hMove g hgSpec.1 hgSpec.2 with h1 | h2
        · exact Or.inl (sub_ne_zero.2 h1)
        · exact Or.inr (sub_ne_zero.2 h2)
      by_cases hΔ₂ : Δ₂ = 0
      · have hΔ₁ : Δ₁ ≠ 0 := hnz.resolve_right (not_not.2 hΔ₂)
        have hempty : badFin g = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro k hk
          rw [Finset.mem_filter] at hk
          have heq := hk.2
          rw [heval_lin, heval_base] at heq
          have hsub : Δ₁ + ((1 + k : ℕ) : ℂ) * Δ₂ = 0 := by
            dsimp only [Δ₁, Δ₂]
            linear_combination heq
          rw [hΔ₂, mul_zero, add_zero] at hsub
          exact hΔ₁ hsub
        simp [hempty]
      · refine Finset.card_le_one.2 fun k₁ hk₁ k₂ hk₂ => ?_
        rw [Finset.mem_filter] at hk₁ hk₂
        have h1 := hk₁.2
        have h2 := hk₂.2
        rw [heval_lin, heval_base] at h1 h2
        have hd1 : Δ₁ + (((1 + k₁ : ℕ) : ℤ) : ℂ) * Δ₂ = 0 := by
          dsimp only [Δ₁, Δ₂]; linear_combination h1
        have hd2 : Δ₁ + (((1 + k₂ : ℕ) : ℤ) : ℂ) * Δ₂ = 0 := by
          dsimp only [Δ₁, Δ₂]; linear_combination h2
        have hdiff : ((((1 + k₁ : ℕ) : ℤ) : ℂ) - (((1 + k₂ : ℕ) : ℤ) : ℂ)) * Δ₂ = 0 := by
          linear_combination hd1 - hd2
        rcases mul_eq_zero.1 hdiff with hzero | hΔ
        · have hk_eq : (1 + k₁ : ℤ) = (1 + k₂ : ℤ) := by
            have := sub_eq_zero.1 hzero
            exact_mod_cast this
          omega
        · exact False.elim (hΔ₂ hΔ)
    let allBad := ts.tail.toFinset.biUnion badFin
    have hall_le : allBad.card ≤ ts.tail.length := by
      calc allBad.card
          ≤ ∑ g ∈ ts.tail.toFinset, (badFin g).card := Finset.card_biUnion_le
        _ ≤ ∑ _g ∈ ts.tail.toFinset, 1 := Finset.sum_le_sum fun g hg => hbad_card g (List.mem_toFinset.1 hg)
        _ = ts.tail.toFinset.card := by simp
        _ ≤ ts.tail.length := List.toFinset_card_le _
    have hlt : allBad.card < (Finset.range (ts.tail.length + 1)).card := by
      rw [Finset.card_range]; omega
    obtain ⟨k, hk_range, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨k, Nat.le_of_lt_succ (Finset.mem_range.1 hk_range), fun g hg heq => ?_⟩
    exact hk_not (Finset.mem_biUnion.2 ⟨g, List.mem_toFinset.2 hg,
      Finset.mem_filter.2 ⟨hk_range, heq⟩⟩)
  have hex : ∃ k : ℕ, k ≤ ts.tail.length ∧ (test ((1 + k : ℕ) : ℤ)).run O = true := by
    obtain ⟨k, hk, hsep⟩ := hsep_ex
    refine ⟨k, hk, ?_⟩
    dsimp only [test, sepFromOneP]
    rw [sepPairsRelabelP_spec hO hg (hOrbit ((1 + k : ℕ) : ℤ))]
    intro p hp
    rw [List.mem_map] at hp
    obtain ⟨g, hg_tl, rfl⟩ := hp
    dsimp only
    rw [slp_relabel_one]
    exact (hsep g hg_tl).symm
  have hfc := findSepIntP_spec O 1 ts.tail.length test hex
  have ht0_lo : (1 : ℤ) ≤ t0 := hfc.1
  have ht0_hi : t0 ≤ ((1 + ts.tail.length : ℕ) : ℤ) := hfc.2.1
  have ht0_test : (test t0).run O = true := hfc.2.2
  have ht0_sep : ∀ g ∈ ts.tail,
      slpVal ℓ ((slpAddConstMul z₁ z₂ t0).relabel g) ≠
        slpVal ℓ (slpAddConstMul z₁ z₂ t0) := by
    dsimp only [test, sepFromOneP] at ht0_test
    rw [sepPairsRelabelP_spec hO hg (hOrbit t0)] at ht0_test
    intro g hg_tl
    have h1 := ht0_test ((1 : Perm (Fin f.natDegree)), g) (List.mem_map.2 ⟨g, hg_tl, rfl⟩)
    dsimp only at h1
    rw [slp_relabel_one] at h1
    exact h1.symm
  set Bmax := max B₁ (max B₂ (bitLen ((1 + ts.tail.length : ℕ) : ℤ)))
  have hcb_t0 : bitLen t0 ≤ Bmax := by
    have hm : bitLen t0 ≤ bitLen ((1 + ts.tail.length : ℕ) : ℤ) := by
      have h0 : 0 ≤ t0 := le_trans (by decide) ht0_lo
      set t' : ℕ := t0.toNat
      have ht' : (t' : ℤ) = t0 := Int.toNat_of_nonneg h0
      have hle : t' ≤ 1 + ts.tail.length := Int.ofNat_le.1 (ht'.symm ▸ ht0_hi)
      rw [← ht']
      unfold bitLen; simp only [Int.natAbs_natCast]
      have hB_lt : 1 + ts.tail.length < 2 ^ (1 + ts.tail.length).size :=
        Nat.size_le.1 le_rfl
      have hsz : Nat.size t' ≤ Nat.size (1 + ts.tail.length) :=
        Nat.size_le.2 (hle.trans_lt hB_lt)
      omega
    exact hm.trans ((le_max_right B₂ _).trans (le_max_right B₁ _))
  have hsp := slpAddConstMul_spec.{0} hW₁ hW₂ t0
  have hCB : (slpAddConstMul z₁ z₂ t0).ConstBitsLe Bmax :=
    slpAddConstMul_constBitsLe
      (SLP.constBitsLe_mono (le_max_left _ _) hC₁)
      (SLP.constBitsLe_mono ((le_max_left B₂ _).trans (le_max_right B₁ _)) hC₂)
      hcb_t0
  rw [hzC_eq]
  refine ⟨hsp.1, slpAddConstMul_varsIn t0 hV₁ hV₂, hCB, hsp.2.2.1, hsp.2.2.2.1, ?_⟩
  exact stab_eq_of_tail_ne hAG hUA htr hh (hfix t0) ht0_sep

end CombineSLPsAdd

/-! ## 4. Transversal filtering (`filterTransversalP`) -/

section FilterTransversal

theorem isLeftTransversal_filter_mem {n : ℕ} {G U P : Subgroup (Perm (Fin n))}
    (hPU : P ≤ U) (_hUG : U ≤ G) {ts : List (Perm (Fin n))} (ht : IsLeftTransversal G P ts)
    (pred : Perm (Fin n) → Bool) (hpred : ∀ t ∈ ts, pred t = true ↔ t ∈ U) :
    IsLeftTransversal U P (ts.filter pred) := by
  refine ⟨fun t ht_mem => ?_, ht.2.1.filter _, ?_, ?_⟩
  · obtain ⟨ht_ts, ht_p⟩ := List.mem_filter.1 ht_mem
    exact (hpred t ht_ts).1 ht_p
  · intro t₁ ht₁ t₂ ht₂ hmem
    exact ht.2.2.1 t₁ (List.mem_filter.1 ht₁).1 t₂ (List.mem_filter.1 ht₂).1 hmem
  · intro u hu
    obtain ⟨t, ht_ts, htu⟩ := ht.2.2.2 u (_hUG hu)
    have htU : t ∈ U := by
      have h1 : u * (t⁻¹ * u)⁻¹ ∈ U := U.mul_mem hu (U.inv_mem (hPU htu))
      simpa [mul_assoc] using h1
    exact ⟨t, List.mem_filter.2 ⟨ht_ts, (hpred t ht_ts).2 htU⟩, htu⟩

/-- Helper filtering `ts` by `memChainP uChain`, preserving list order. -/
def filterMemChainAuxP {n : ℕ} (uChain : StabChain n) :
    List (Perm (Fin n)) → GProg (List (Perm (Fin n)))
  | [] => pure []
  | c :: tl => do
    let b ← memChainP uChain c
    let rest ← filterMemChainAuxP uChain tl
    pure (if b then c :: rest else rest)

/-- Filter a left transversal `ts` (`G / P`) to elements belonging to `U = genGroup uGens`.

Uncharged local steps: `stabChainP` and `memChainP` on each element of `ts`. -/
def filterTransversalP (n : ℕ) (uGens ts : List (Perm (Fin n))) : GProg (List (Perm (Fin n))) := do
  let uChain ← stabChainP n uGens
  filterMemChainAuxP uChain ts

/-- info: GaloisGroups.E2E.Primitive.filterMemChainAuxP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.filterMemChainAuxP

/-- info: GaloisGroups.E2E.Primitive.filterTransversalP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.filterTransversalP

lemma run_filterMemChainAuxP (O : GOracle) {n : ℕ} {U : Subgroup (Perm (Fin n))}
    {uChain : StabChain n} (hch : ChainInv U (List.finRange n) uChain) :
    ∀ ts : List (Perm (Fin n)),
      (filterMemChainAuxP uChain ts).run O = ts.filter fun c => memChain uChain c
  | [] => rfl
  | c :: tl => by
    simp only [filterMemChainAuxP, Prog.run_bind, run_memChainP,
      run_filterMemChainAuxP O hch tl, Prog.run_pure']
    cases h : memChain uChain c <;> simp [h]

lemma cost_filterMemChainAuxP (O : GOracle) {n : ℕ} (uChain : StabChain n)
    (hL : ∀ p ∈ uChain, p.2.length ≤ n) :
    ∀ ts : List (Perm (Fin n)),
      (filterMemChainAuxP uChain ts).cost O ≤
        ts.length * ((uChain.length * n + 1) * O.cost (.prim .step))
  | [] => by simp [filterMemChainAuxP]
  | c :: tl => by
    rw [filterMemChainAuxP, Prog.cost_bind, Prog.cost_bind, Prog.cost_pure']
    have h1 := cost_memChainP_le O uChain c hL
    have h2 := cost_filterMemChainAuxP O uChain hL tl
    simp only [add_zero, List.length_cons, Nat.succ_mul] at h1 h2 ⊢
    omega

theorem filterTransversalP_spec (O : GOracle) {n : ℕ}
    {G U P : Subgroup (Perm (Fin n))} (hPU : P ≤ U) (hUG : U ≤ G)
    {uGens : List (Perm (Fin n))} (hu : genGroup uGens = U)
    {ts : List (Perm (Fin n))} (ht : IsLeftTransversal G P ts) (hh : ts.head? = some 1) :
    let res := (filterTransversalP n uGens ts).run O
    IsLeftTransversal U P res ∧ res.head? = some 1 ∧ res.length ≤ ts.length := by
  intro res
  have hst : ChainInv U (List.finRange n) (stabChain n uGens) := hu ▸ stabChain_spec n uGens
  have hres : res = ts.filter fun c => memChain (stabChain n uGens) c := by
    simp only [res, filterTransversalP, Prog.run_bind, run_stabChainP]
    exact run_filterMemChainAuxP O hst ts
  have hpred : ∀ t ∈ ts, memChain (stabChain n uGens) t = true ↔ t ∈ U := fun t _ =>
    memChain_iff hst t
  rw [hres]
  refine ⟨isLeftTransversal_filter_mem hPU hUG ht _ hpred, ?_, List.length_filter_le _ _⟩
  cases ts with
  | nil => simp at hh
  | cons t₀ tl =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    have h1 : memChain (stabChain n uGens) 1 = true := (memChain_iff hst 1).2 U.one_mem
    simp [h1]

theorem cost_filterTransversalP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n : ℕ) (uGens ts : List (Perm (Fin n))),
      (filterTransversalP n uGens ts).cost O ≤
        K * (n + uGens.length + ts.length + 2) ^ K := by
  obtain ⟨Ks, hKs⟩ := cost_stabChainP hO
  obtain ⟨K₀, hK₀⟩ := hO.cost
  let C : ℕ := Ks + 2 * (K₀ * 3 ^ K₀) + 4
  refine ⟨2 * C, fun n uGens ts => ?_⟩
  set X := n + uGens.length + ts.length + 2
  have hX1 : 1 ≤ X := by omega
  have hstep : O.cost (.prim .step) ≤ K₀ * 3 ^ K₀ := hK₀ (.prim .step)
  obtain ⟨hlen, hL⟩ := chainInv_length_le (stabChain_spec n uGens)
  rw [List.length_finRange] at hlen
  have h1 : (stabChainP n uGens).cost O ≤ C * X ^ C := by
    refine (hKs n uGens).trans ?_
    exact Nat.mul_le_mul (by dsimp only [C]; omega)
      ((Nat.pow_le_pow_left (by omega) Ks).trans (Nat.pow_le_pow_right hX1 (by dsimp only [C]; omega)))
  have h2 : (filterMemChainAuxP (stabChain n uGens) ts).cost O ≤ C * X ^ 4 := by
    refine (cost_filterMemChainAuxP O _ hL ts).trans ?_
    have hn : n ≤ X := by omega
    have hts : ts.length ≤ X := by omega
    have hmul : (stabChain n uGens).length * n ≤ n * n := Nat.mul_le_mul_right n hlen.le
    have hu : (stabChain n uGens).length * n + 1 ≤ 2 * X ^ 2 := by nlinarith
    calc ts.length * (((stabChain n uGens).length * n + 1) * O.cost (.prim .step))
        ≤ X * ((2 * X ^ 2) * (K₀ * 3 ^ K₀)) :=
          Nat.mul_le_mul hts (Nat.mul_le_mul hu hstep)
      _ = (2 * (K₀ * 3 ^ K₀)) * X ^ 3 := by ring
      _ ≤ C * X ^ 4 := by
          have hpow34 : X ^ 3 ≤ X ^ 4 := Nat.pow_le_pow_right hX1 (by omega)
          have hc : 2 * (K₀ * 3 ^ K₀) ≤ C := by dsimp only [C]; omega
          exact Nat.mul_le_mul hc hpow34
  have h4C : X ^ 4 ≤ X ^ C := Nat.pow_le_pow_right hX1 (by dsimp only [C]; omega)
  simp only [filterTransversalP, Prog.cost_bind, run_stabChainP]
  calc (stabChainP n uGens).cost O +
        (filterMemChainAuxP (stabChain n uGens) ts).cost O
      ≤ C * X ^ C + C * X ^ 4 := Nat.add_le_add h1 h2
    _ ≤ C * X ^ C + C * X ^ C := Nat.add_le_add_left (Nat.mul_le_mul_left C h4C) _
    _ = 2 * C * X ^ C := by ring
    _ ≤ 2 * C * X ^ (2 * C) := Nat.mul_le_mul_left (2 * C)
        (Nat.pow_le_pow_right hX1 (by dsimp only [C]; omega))

end FilterTransversal

/-! ## 5. Solvable-quotient invariant engine (`solvableQuotInvP`) -/

section SolvableQuotInv

/-- Construct an invariant SLP `z` for `U ◁ G` (`U < G`, `G ∩ fixKer (.star pts) ≤ U`) when
`G ⧸ U` is solvable (`Subgroup.derivedSeries (G ⧸ U.subgroupOf G) k = ⊥`), via `giantCoreRecP`
on `.star pts` followed by `symmetrizeSLPP`.

Uncharged local steps: evaluating `out.cosets` / `out.zSLP` and arithmetic on `pts.length`,
`M` (all heavy work is inside `simsReduceP`, `giantCoreRecP`, `filterTransversalP`,
`cosetSubgroupBFSP`, and `symmetrizeSLPP`). -/
def solvableQuotInvP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
    (gGens uGens : List (Perm (Fin f.natDegree))) (pts : List (Fin f.natDegree)) :
    GProg (SLP f.natDegree) := do
  let n := f.natDegree
  let gReds ← simsReduceP gGens
  let mGC := (M + 1) * 8 ^ pts.length
  let out ← giantCoreRecP (4 * pts.length + 1) f a mGC gReds (.star pts)
  let tsUP0 ← filterTransversalP n uGens out.cosets
  let uChain ← stabChainP n uGens
  let (_, tsGU) ← cosetSubgroupBFSP n gGens (fun g => memChainP uChain g) (8 ^ pts.length)
  symmetrizeSLPP f a M (out.zSLP.getD (hornerPtsSLP n pts 0)) tsUP0 tsGU

/-- info: GaloisGroups.E2E.Primitive.solvableQuotInvP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.solvableQuotInvP

lemma nat_cube_le_eight_two_pow : ∀ r : ℕ, r ^ 3 ≤ 8 * 2 ^ r
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | 4 => by decide
  | 5 => by decide
  | 6 => by decide
  | 7 => by decide
  | 8 => by decide
  | k + 9 => by
    have ih := nat_cube_le_eight_two_pow (k + 8)
    have h2 : (k + 9) ^ 3 ≤ 2 * (k + 8) ^ 3 := by
      have hk8 : 8 ≤ k + 8 := by omega
      have hmul : 8 * (k + 8) ^ 2 ≤ (k + 8) * (k + 8) ^ 2 := Nat.mul_le_mul_right _ hk8
      calc (k + 9) ^ 3
          = (k + 8) ^ 3 + (3 * (k + 8) ^ 2 + 3 * (k + 8) + 1) := by ring
        _ ≤ (k + 8) ^ 3 + 8 * (k + 8) ^ 2 := by nlinarith
        _ ≤ (k + 8) ^ 3 + (k + 8) * (k + 8) ^ 2 := Nat.add_le_add_left hmul _
        _ = 2 * (k + 8) ^ 3 := by ring
    calc (k + 9) ^ 3 ≤ 2 * (k + 8) ^ 3 := h2
      _ ≤ 2 * (8 * 2 ^ (k + 8)) := Nat.mul_le_mul_left 2 ih
      _ = 8 * 2 ^ (k + 9) := by rw [pow_succ]; ring

lemma nat_sq_le_four_two_pow : ∀ r : ℕ, r ^ 2 ≤ 4 * 2 ^ r
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | 4 => by decide
  | 5 => by decide
  | k + 6 => by
    have ih := nat_sq_le_four_two_pow (k + 5)
    have h2 : (k + 6) ^ 2 ≤ 2 * (k + 5) ^ 2 := by
      have : 5 ≤ k + 5 := by omega
      nlinarith
    calc (k + 6) ^ 2 ≤ 2 * (k + 5) ^ 2 := h2
      _ ≤ 2 * (4 * 2 ^ (k + 5)) := Nat.mul_le_mul_left 2 ih
      _ = 4 * 2 ^ (k + 6) := by rw [pow_succ]; ring

private lemma inAutTree_star {n : ℕ} {G : Subgroup (Perm (Fin n))} {pts : List (Fin n)}
    (hpts_ne : pts ≠ []) (hnd : pts.Nodup) (hinv : ∀ g ∈ G, ∀ x ∈ pts, g x ∈ pts) :
    InAutTree G (.star pts) := by
  intro g hg
  have hinv_g : ∀ x ∈ pts, g x ∈ pts ∧ g⁻¹ x ∈ pts := fun x hx =>
    ⟨hinv g hg x hx, hinv g⁻¹ (G.inv_mem hg) x hx⟩
  change TreeMapsTo g (RootTree.star pts) (RootTree.star pts)
  rcases pts with _ | ⟨x, _ | ⟨y, tl⟩⟩
  · exact False.elim (hpts_ne rfl)
  · simpa [RootTree.star] using TreeMapsTo.leaf (by simpa using hinv g hg x (by simp) : g x = x)
  · set ps := x :: y :: tl
    let e := finCongr (List.length_map (RootTree.leaf (n := n)) : (ps.map RootTree.leaf).length = ps.length).symm
    dsimp only [RootTree.star]
    refine TreeMapsTo.node rfl (e.permCongr (SimpleQuotients.restrictPerm ps g)) fun j => ?_
    simp only [Fin.getElem_fin, List.getElem_map, Equiv.permCongr_apply, finCongr_apply, Fin.val_cast]
    exact TreeMapsTo.leaf (by simpa [e, Fin.getElem_fin] using (SimpleQuotients.restrictPerm_apply hnd hinv_g (e.symm j)).symm)

theorem solvableQuotInvP_spec {O : GOracle} (hO : Level0Spec O) (hPS : PraegerSaxl1980)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hn : 0 < f.natDegree) {M : ℕ}
    {gGens uGens : List (Perm (Fin f.natDegree))}
    {pts : List (Fin f.natDegree)} (hpts_ne : pts ≠ []) (hnd : pts.Nodup)
    (hAG : genGroup gGens ≤ GalLab f ℓ)
    (hUG : genGroup uGens ≤ genGroup gGens)
    (hU_ne : genGroup uGens ≠ genGroup gGens)
    (_hNorm : (genGroup uGens |>.subgroupOf (genGroup gGens)).Normal)
    (hSolv : ∃ k : ℕ, Subgroup.derivedSeries (genGroup gGens ⧸ (genGroup uGens).subgroupOf (genGroup gGens)) k = ⊥)
    (hinv : ∀ g ∈ genGroup gGens, ∀ x ∈ pts, g x ∈ pts)
    (hfixKer : genGroup gGens ⊓ fixKer (.star pts) ≤ genGroup uGens)
    (hU_idx : (genGroup uGens).relIndex (GalLab f ℓ) ≤ M) :
    let z := (solvableQuotInvP f a M gGens uGens pts).run O
    let r := pts.length
    z.WellFormed ∧
    z.VarsIn pts ∧
    z.gates.length ≤ 200 * 16 ^ r ∧
    z.deg ≤ 200 * 16 ^ r ∧
    z.ConstBitsLe (8 * f.natDegree + 6) ∧
    (∀ g ∈ genGroup gGens, slpVal ℓ (z.relabel g) = slpVal ℓ z ↔ g ∈ genGroup uGens) := by
  intro z r
  set G := genGroup gGens
  set U := genGroup uGens
  let n := f.natDegree
  set gReds := (simsReduceP gGens).run O
  have hgReds_eq : genGroup gReds = G := by simpa [gReds, G] using (simsReduceP_spec O gGens).1
  set T := RootTree.star pts
  have hV : T.Valid := RootTree.valid_star hpts_ne hnd
  have hT_leaves : T.leaves = pts := RootTree.leaves_star pts
  have hAut : InAutTree G T := inAutTree_star hpts_ne hnd hinv
  have hpot_le : treePotential G T ≤ 8 ^ r := by
    have h1 : treePotential G T ≤ 8 ^ (T.leaves.length - 1) := (treePotential_pos_and_le G hV).2
    rw [hT_leaves] at h1
    exact h1.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ 1))
  have hG_idx : G.relIndex (GalLab f ℓ) ≤ M := by
    have hmul := Subgroup.relIndex_mul_relIndex U G (GalLab f ℓ) hUG hAG
    have h1 : G.relIndex (GalLab f ℓ) ≤ U.relIndex (GalLab f ℓ) := by
      rw [← hmul]
      exact Nat.le_mul_of_pos_left _ (relIndex_pos' U G)
    exact h1.trans hU_idx
  set mGC := (M + 1) * 8 ^ r
  have hM_gc : G.relIndex (GalLab f ℓ) * treePotential G T ≤ mGC :=
    Nat.mul_le_mul (hG_idx.trans (Nat.le_succ M)) hpot_le
  have hfuel : fuelMeasure G T ≤ 4 * r + 1 := by
    have hfl := fuelMeasure_le_four_mul G hV
    rw [hT_leaves] at hfl
    exact hfl.trans (Nat.le_succ _)
  have hout := giantCoreRecP_spec hO hPS hg hn (4 * r + 1) gReds T
    (hgReds_eq ▸ hAG) hV (hgReds_eq ▸ hAut) (hgReds_eq ▸ hM_gc) (hgReds_eq ▸ hfuel)
  set out := (giantCoreRecP (4 * r + 1) f a mGC gReds T).run O
  have hout' : GiantCoreRecSpec f ℓ G T out := hgReds_eq ▸ hout
  set P₀ := genGroup out.uGens
  have hP0_le_G : P₀ ≤ G := hout'.u_le
  have hP0_le_U : P₀ ≤ U := by
    let φ : P₀ →* (G ⧸ U.subgroupOf G) :=
      (QuotientGroup.mk' (U.subgroupOf G)).comp (Subgroup.inclusion hP0_le_G)
    have hker_le : (P₀ ⊓ fixKer T).subgroupOf P₀ ≤ φ.ker := by
      intro x hx
      rw [MonoidHom.mem_ker]
      dsimp only [φ, MonoidHom.comp_apply, Subgroup.coe_inclusion]
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact hfixKer ⟨hP0_le_G x.2, hx.2⟩
    have hNormT : ((P₀ ⊓ fixKer T).subgroupOf P₀).Normal :=
      fixKer_subgroupOf_normal (hP0_le_G.trans hAut)
    have hinP₀ : InPStar (P₀ ⧸ (P₀ ⊓ fixKer T).subgroupOf P₀) :=
      inPStar_quot_group_congr rfl rfl hout'.inPStar_quot
    have hinP_img : InPStar φ.range := by
      let ψ : (P₀ ⧸ (P₀ ⊓ fixKer T).subgroupOf P₀) →* φ.range :=
        QuotientGroup.lift ((P₀ ⊓ fixKer T).subgroupOf P₀) φ.rangeRestrict fun x hx =>
          MonoidHom.mem_ker.2 (Subtype.ext (MonoidHom.mem_ker.1 (hker_le hx)))
      have hψ_surj : Function.Surjective ψ := fun y => by
        obtain ⟨x, hx⟩ := φ.rangeRestrict_surjective y
        exact ⟨QuotientGroup.mk x, by simp [ψ, hx]⟩
      exact inPStar_of_surjective ψ hψ_surj hinP₀
    obtain ⟨k, hk⟩ := hSolv
    have hle_bot := inPStar_le_derivedSeries φ.range hinP_img k
    rw [hk] at hle_bot
    intro p hp
    have hmem : φ ⟨p, hp⟩ ∈ (⊥ : Subgroup (G ⧸ U.subgroupOf G)) :=
      hle_bot ⟨⟨p, hp⟩, rfl⟩
    rw [Subgroup.mem_bot] at hmem
    dsimp only [φ, MonoidHom.comp_apply, Subgroup.coe_inclusion] at hmem
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hmem
    exact hmem
  have hP0_ne_G : P₀ ≠ G := fun hEq => by
    have hG_U : G ≤ U := hEq ▸ hP0_le_U
    exact hU_ne (le_antisymm hUG hG_U)
  obtain ⟨zP, hzP_eq⟩ : ∃ zP, out.zSLP = some zP := by
    cases h : out.zSLP with
    | none => exact False.elim (hP0_ne_G (hout'.zSLP_none_iff.1 h))
    | some zP => exact ⟨zP, rfl⟩
  have hD_le : potLog G T - potLog P₀ out.tree ≤ 3 * r := by
    have h1 := potLog_le_three_mul G hV
    rw [hT_leaves] at h1
    omega
  obtain ⟨hzP_W, hzP_vars, hzP_cb, hzP_g, hzP_deg, hzP_stab⟩ := hout'.zSLP_some zP hzP_eq
  rw [hT_leaves] at hzP_vars hzP_g hzP_deg
  have hzP_g' : zP.gates.length + 2 ≤ 30 * r ^ 3 := by
    change zP.gates.length + 3 ≤ 10 * r ^ 2 * (potLog G T - potLog P₀ out.tree) at hzP_g
    have hm : 10 * r ^ 2 * (potLog G T - potLog P₀ out.tree) ≤ 10 * r ^ 2 * (3 * r) :=
      Nat.mul_le_mul_left _ hD_le
    have h3 : zP.gates.length + 3 ≤ 30 * r ^ 3 := hzP_g.trans (hm.trans (by ring_nf; exact le_rfl))
    omega
  have hzP_deg' : zP.deg ≤ 14 * r ^ 2 := by
    change zP.deg ≤ 2 * r ^ 2 + 4 * r * (potLog G T - potLog P₀ out.tree) at hzP_deg
    have hm : 2 * r ^ 2 + 4 * r * (potLog G T - potLog P₀ out.tree) ≤ 2 * r ^ 2 + 4 * r * (3 * r) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hD_le) (2 * r ^ 2)
    exact hzP_deg.trans (hm.trans (by ring_nf; exact le_rfl))
  have hcos_len : out.cosets.length ≤ 8 ^ r := by
    rw [isLeftTransversal_length_eq_relIndex hP0_le_G hout'.cosets_trans]
    have h1 := (Nat.le_mul_of_pos_right _ (treePotential_pos_and_le P₀ hout'.tree_valid).1).trans
      hout'.pot_conserve
    exact h1.trans hpot_le
  have hft := filterTransversalP_spec O hP0_le_U hUG rfl hout'.cosets_trans hout'.cosets_head
  set tsUP0 := (filterTransversalP n uGens out.cosets).run O
  have hUP0_len : tsUP0.length ≤ 8 ^ r / 2 := by
    have heq_len : tsUP0.length = P₀.relIndex U :=
      isLeftTransversal_length_eq_relIndex hP0_le_U hft.1
    have hmul := Subgroup.relIndex_mul_relIndex P₀ U G hP0_le_U hUG
    have hU2 : 2 ≤ U.relIndex G := by
      by_contra hlt; push Not at hlt
      have hpos : 0 < U.relIndex G := by rw [Subgroup.relIndex, Subgroup.index]; exact Nat.card_pos
      have h1 : U.relIndex G = 1 := by omega
      have hsub : U.subgroupOf G = ⊤ := (Subgroup.index_eq_one (H := U.subgroupOf G)).1 h1
      exact hU_ne (le_antisymm hUG fun g hg => (hsub.symm ▸ Subgroup.mem_top _ : (⟨g, hg⟩ : G) ∈ U.subgroupOf G))
    have hprod : tsUP0.length * 2 ≤ out.cosets.length := by
      rw [heq_len, isLeftTransversal_length_eq_relIndex hP0_le_G hout'.cosets_trans, ← hmul]
      exact Nat.mul_le_mul_left _ hU2
    have := hprod.trans hcos_len
    omega
  have hU_idx_G : U.relIndex G ≤ 8 ^ r := by
    have hmul := Subgroup.relIndex_mul_relIndex P₀ U G hP0_le_U hUG
    have hpos : 0 < P₀.relIndex U := by rw [Subgroup.relIndex, Subgroup.index]; exact Nat.card_pos
    have h1 : U.relIndex G ≤ P₀.relIndex G := by
      rw [← hmul]
      exact Nat.le_mul_of_pos_left _ hpos
    rw [← isLeftTransversal_length_eq_relIndex hP0_le_G hout'.cosets_trans] at h1
    exact h1.trans hcos_len
  have hcbfs := cosetSubgroupBFSP_spec O gGens (fun g => memChainP (stabChain n uGens) g)
    (8 ^ r) U hUG (fun g _ => by rw [run_memChainP]; exact memChain_iff (stabChain_spec n uGens) g)
    hU_idx_G
  set tsGU := (cosetSubgroupBFSP n gGens (fun g => memChainP (stabChain n uGens) g) (8 ^ r)).run O |>.2
  have hGU_len : tsGU.length ≤ 8 ^ r := by
    have h1 : 1 ≤ 8 ^ r := Nat.one_le_pow r 8 (by decide)
    have := hcbfs.2.2.2.2
    rwa [max_eq_left h1] at this
  have hsym := symmetrizeSLPP_spec hO hg hAG hUG hP0_le_U hU_idx hft.1 hcbfs.2.2.1 hcbfs.2.2.2.1
    hzP_W hzP_stab
  have hz_eq : z = (symmetrizeSLPP f a M zP tsUP0 tsGU).run O := by
    simp only [z, solvableQuotInvP, Prog.run_bind, run_stabChainP]
    change (symmetrizeSLPP f a M (out.zSLP.getD (hornerPtsSLP n pts 0)) tsUP0 tsGU).run O = _
    rw [hzP_eq, Option.getD_some]
  have hts_vars : ∀ c ∈ tsUP0, ∀ x ∈ pts, c x ∈ pts := fun c hc => hinv c (hUG (hft.1.1 c hc))
  have hvars_sym := symmetrizeSLPP_varsIn O (a := a) (M := M) (ts_KW := tsUP0) (ts_AK := tsGU)
    (S := pts) hzP_vars hts_vars
  have hr_pos : 1 ≤ r := List.length_pos_iff.2 hpts_ne
  have hr_n : r ≤ n := by have := hnd.length_le_card; simpa [Fintype.card_fin] using this
  have h16_pos : 1 ≤ 16 ^ r := Nat.one_le_pow r 16 (by decide)
  have hmul8 : 8 ^ r / 2 * (30 * r ^ 3) ≤ 120 * 16 ^ r := by
    have hc := nat_cube_le_eight_two_pow r
    have h1 : 30 * r ^ 3 ≤ 240 * 2 ^ r := by omega
    calc 8 ^ r / 2 * (30 * r ^ 3)
        ≤ (8 ^ r / 2) * (240 * 2 ^ r) := Nat.mul_le_mul_left _ h1
      _ = (8 ^ r / 2 * 2) * (120 * 2 ^ r) := by ring
      _ ≤ 8 ^ r * (120 * 2 ^ r) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ 2)
      _ = 120 * (8 ^ r * 2 ^ r) := by ring
      _ = 120 * 16 ^ r := by rw [← mul_pow]; norm_num
  have hdeg8 : 8 ^ r / 2 * (max zP.deg 1 + 1) ≤ 120 * 16 ^ r := by
    have hsq := nat_sq_le_four_two_pow r
    have h2 : max zP.deg 1 + 1 ≤ 58 * 2 ^ r := by
      have h2r : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
      omega
    calc 8 ^ r / 2 * (max zP.deg 1 + 1)
        ≤ (8 ^ r / 2) * (58 * 2 ^ r) := Nat.mul_le_mul_left _ h2
      _ = (8 ^ r / 2 * 2) * (29 * 2 ^ r) := by ring
      _ ≤ 8 ^ r * (29 * 2 ^ r) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ 2)
      _ = 29 * (8 ^ r * 2 ^ r) := by ring
      _ = 29 * 16 ^ r := by rw [← mul_pow]; norm_num
      _ ≤ 120 * 16 ^ r := by omega
  have hprod_lt : tsUP0.length * tsGU.tail.length < 2 ^ (8 * n + 5) := by
    have htl : tsGU.tail.length ≤ 8 ^ r := (by cases tsGU <;> simp : tsGU.tail.length ≤ tsGU.length).trans hGU_len
    have hup : tsUP0.length ≤ 8 ^ r := hUP0_len.trans (Nat.div_le_self _ _)
    calc tsUP0.length * tsGU.tail.length
        ≤ 8 ^ r * 8 ^ r := Nat.mul_le_mul hup htl
      _ = (2 ^ 3) ^ r * (2 ^ 3) ^ r := by norm_num
      _ = 2 ^ (6 * r) := by rw [← pow_mul, ← pow_add]; ring_nf
      _ < 2 ^ (8 * n + 5) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hcb_le : bitLen ((tsUP0.length * tsGU.tail.length : ℕ) : ℤ) ≤ 8 * n + 6 :=
    bitLen_le_of_lt_pow hprod_lt
  rw [hz_eq]
  refine ⟨hsym.1, ?_, ?_, ?_, ?_, hsym.2.2.2.2⟩
  · exact hvars_sym
  · rw [hsym.2.1]
    have htmp := (Nat.mul_le_mul hUP0_len hzP_g').trans hmul8
    omega
  · refine hsym.2.2.1.trans ?_
    have htmp := (Nat.mul_le_mul_right _ hUP0_len).trans hdeg8
    omega
  · exact hsym.2.2.2.1 (by omega) hcb_le hzP_cb

/-- Single-exponential-in-`|pts|` cost bound for `solvableQuotInvP`:
`cost ≤ 2 ^ (K * pts.length) * (K * (M + gGens.length + uGens.length + inSize f a + 2) ^ K)`,
with **no** `2 ^ O(f.natDegree)` dependence on ambient degree. -/
theorem cost_solvableQuotInvP {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) (hPS : PraegerSaxl1980) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f) (M : ℕ)
      (gGens uGens : List (Perm (Fin f.natDegree))) (pts : List (Fin f.natDegree)),
      GoodInput f a ℓ → 0 < f.natDegree → pts ≠ [] → pts.Nodup →
      genGroup gGens ≤ GalLab f ℓ → genGroup uGens ≤ genGroup gGens → genGroup uGens ≠ genGroup gGens →
      ∀ (_hNorm : ((genGroup uGens).subgroupOf (genGroup gGens)).Normal),
      (∃ k : ℕ, Subgroup.derivedSeries (genGroup gGens ⧸ (genGroup uGens).subgroupOf (genGroup gGens)) k = ⊥) →
      (∀ g ∈ genGroup gGens, ∀ x ∈ pts, g x ∈ pts) →
      genGroup gGens ⊓ fixKer (.star pts) ≤ genGroup uGens →
      (genGroup uGens).relIndex (GalLab f ℓ) ≤ M →
      (solvableQuotInvP f a M gGens uGens pts).cost O ≤
        2 ^ (K * pts.length) * (K * (M + gGens.length + uGens.length + inSize f a + 2) ^ K) := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨Ks, hKs⟩ := cost_simsReduceP hO
  obtain ⟨Ksc, hKsc⟩ := cost_stabChainP hO
  obtain ⟨Kft, hKft⟩ := cost_filterTransversalP hO
  obtain ⟨Ksym, hKsym⟩ := cost_symmetrizeSLPP hO hA
  obtain ⟨Kgc, hKgc⟩ := giantCoreRecP_cost_on (O := O) hO hA hPS
  obtain ⟨C₀, hC0_k0, hC0_ks, hC0_ksc, hC0_kft, hC0_ksym, hC0_kgc, hC0_pos⟩ :
      ∃ C₀ : ℕ, K₀ * 3 ^ K₀ ≤ C₀ ∧ Ks ≤ C₀ ∧ Ksc ≤ C₀ ∧ Kft ≤ C₀ ∧ Ksym ≤ C₀ ∧ Kgc ≤ C₀ ∧ 2 ≤ C₀ :=
    ⟨K₀ * 3 ^ K₀ + Ks + Ksc + Kft + Ksym + Kgc + 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨K, hK_exp, hK_sum⟩ :
      ∃ K : ℕ,
        6 * C₀ + 8 ≤ K ∧
        6 * (C₀ * 2 ^ C₀) + 3 * C₀ + C₀ * 400 ^ C₀ ≤ K :=
    ⟨6 * (C₀ * 2 ^ C₀) + 3 * C₀ + C₀ * 400 ^ C₀ + 6 * C₀ + 8, by omega, by omega⟩
  refine ⟨K, fun f a ℓ M gGens uGens pts hg hn hpts_ne hnd hAG hUG hU_ne _hNorm hSolv hinv hfixKer hU_idx => ?_⟩
  let n := f.natDegree
  let r := pts.length
  let G := genGroup gGens
  let U := genGroup uGens
  let X := M + gGens.length + uGens.length + inSize f a + 2
  have hr_pos : 1 ≤ r := List.length_pos_iff.2 hpts_ne
  have hr_n : r ≤ n := by have := hnd.length_le_card; simpa [Fintype.card_fin] using this
  have hn_in : n ≤ inSize f a := (natDegree_lt_polySize f).le.trans (by unfold inSize; omega)
  have hX2 : 2 ≤ X := by dsimp only [X]; omega
  have hX1 : 1 ≤ X := by omega
  have hnX : n ≤ X := hn_in.trans (by dsimp only [X]; omega)
  have hrX : r ≤ X := hr_n.trans hnX
  let gReds := (simsReduceP gGens).run O
  have hgReds_eq : genGroup gReds = G := by simpa [gReds, G] using (simsReduceP_spec O gGens).1
  have hgReds_len : gReds.length ≤ n * n := by simpa [gReds] using (simsReduceP_spec O gGens).2
  let T := RootTree.star pts
  have hV : T.Valid := RootTree.valid_star hpts_ne hnd
  have hT_leaves : T.leaves = pts := RootTree.leaves_star pts
  have hAut : InAutTree G T := inAutTree_star hpts_ne hnd hinv
  have hpot_le : treePotential G T ≤ 8 ^ r := by
    have h1 := (treePotential_pos_and_le G hV).2; rw [hT_leaves] at h1
    exact h1.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ 1))
  have hG_idx : G.relIndex (GalLab f ℓ) ≤ M := by
    have hmul := Subgroup.relIndex_mul_relIndex U G (GalLab f ℓ) hUG hAG
    exact (by rw [← hmul]; exact Nat.le_mul_of_pos_left _ (relIndex_pos' U G) : G.relIndex (GalLab f ℓ) ≤ U.relIndex (GalLab f ℓ)).trans hU_idx
  let mGC := (M + 1) * 8 ^ r
  have hM_gc : G.relIndex (GalLab f ℓ) * treePotential G T ≤ mGC := Nat.mul_le_mul (hG_idx.trans (Nat.le_succ M)) hpot_le
  have hfuel : fuelMeasure G T ≤ 4 * r + 1 := by
    have hfl := fuelMeasure_le_four_mul G hV; rw [hT_leaves] at hfl; exact hfl.trans (Nat.le_succ _)
  have hout := giantCoreRecP_spec hO hPS hg hn (4 * r + 1) gReds T
    (hgReds_eq ▸ hAG) hV (hgReds_eq ▸ hAut) (hgReds_eq ▸ hM_gc) (hgReds_eq ▸ hfuel)
  let out := (giantCoreRecP (4 * r + 1) f a mGC gReds T).run O
  have hout' : GiantCoreRecSpec f ℓ G T out := hgReds_eq ▸ hout
  let P₀ := genGroup out.uGens
  have hP0_le_G : P₀ ≤ G := hout'.u_le
  have hP0_le_U : P₀ ≤ U := by
    let φ : P₀ →* (G ⧸ U.subgroupOf G) := (QuotientGroup.mk' (U.subgroupOf G)).comp (Subgroup.inclusion hP0_le_G)
    have hker_le : (P₀ ⊓ fixKer T).subgroupOf P₀ ≤ φ.ker := fun x hx => by
      rw [MonoidHom.mem_ker]; dsimp only [φ, MonoidHom.comp_apply, Subgroup.coe_inclusion]
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hfixKer ⟨hP0_le_G x.2, hx.2⟩
    have hNormT : ((P₀ ⊓ fixKer T).subgroupOf P₀).Normal := fixKer_subgroupOf_normal (hP0_le_G.trans hAut)
    have hinP₀ : InPStar (P₀ ⧸ (P₀ ⊓ fixKer T).subgroupOf P₀) := inPStar_quot_group_congr rfl rfl hout'.inPStar_quot
    have hinP_img : InPStar φ.range := by
      let ψ : (P₀ ⧸ (P₀ ⊓ fixKer T).subgroupOf P₀) →* φ.range :=
        QuotientGroup.lift ((P₀ ⊓ fixKer T).subgroupOf P₀) φ.rangeRestrict fun x hx =>
          MonoidHom.mem_ker.2 (Subtype.ext (MonoidHom.mem_ker.1 (hker_le hx)))
      exact inPStar_of_surjective ψ (fun y => by obtain ⟨x, hx⟩ := φ.rangeRestrict_surjective y; exact ⟨QuotientGroup.mk x, by simp [ψ, hx]⟩) hinP₀
    obtain ⟨k, hk⟩ := hSolv
    have hle_bot := inPStar_le_derivedSeries φ.range hinP_img k; rw [hk] at hle_bot
    intro p hp
    have hmem : φ ⟨p, hp⟩ ∈ (⊥ : Subgroup (G ⧸ U.subgroupOf G)) := hle_bot ⟨⟨p, hp⟩, rfl⟩
    rw [Subgroup.mem_bot] at hmem; dsimp only [φ, MonoidHom.comp_apply, Subgroup.coe_inclusion] at hmem
    rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hmem
  have hP0_ne_G : P₀ ≠ G := fun hEq => by
    have hG_U : G ≤ U := hEq ▸ hP0_le_U
    exact hU_ne (le_antisymm hUG hG_U)
  obtain ⟨zP, hzP_eq⟩ : ∃ zP, out.zSLP = some zP := by
    cases h : out.zSLP with
    | none => exact False.elim (hP0_ne_G (hout'.zSLP_none_iff.1 h))
    | some zP => exact ⟨zP, rfl⟩
  have hD_le : potLog G T - potLog P₀ out.tree ≤ 3 * r := by
    have h1 := potLog_le_three_mul G hV; rw [hT_leaves] at h1; omega
  obtain ⟨hzP_W, hzP_vars, hzP_cb, hzP_g, hzP_deg, _⟩ := hout'.zSLP_some zP hzP_eq
  rw [hT_leaves] at hzP_vars hzP_g hzP_deg
  have hzP_g' : zP.gates.length ≤ 30 * r ^ 3 := by
    change zP.gates.length + 3 ≤ 10 * r ^ 2 * (potLog G T - potLog P₀ out.tree) at hzP_g
    have h3 : zP.gates.length + 3 ≤ 30 * r ^ 3 := hzP_g.trans ((Nat.mul_le_mul_left (10 * r ^ 2) hD_le).trans (by ring_nf; exact le_rfl))
    omega
  have hzP_deg' : zP.deg ≤ 14 * r ^ 2 := by
    change zP.deg ≤ 2 * r ^ 2 + 4 * r * (potLog G T - potLog P₀ out.tree) at hzP_deg
    exact hzP_deg.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left (4 * r) hD_le) (2 * r ^ 2)).trans (by ring_nf; exact le_rfl))
  have hzP_sz' : zP.size ≤ 300 * X ^ 4 := by
    have hsz1 := SLP.size_le_of_constBitsLe hzP_cb
    have hgl : zP.gates.length ≤ 30 * X ^ 3 := hzP_g'.trans (Nat.mul_le_mul_left 30 (Nat.pow_le_pow_left hrX 3))
    have hcb8 : 8 * n + 6 + 1 ≤ 9 * X := by omega
    calc zP.size ≤ zP.gates.length * (8 * n + 6 + 1) := hsz1
      _ ≤ (30 * X ^ 3) * (9 * X) := Nat.mul_le_mul hgl hcb8
      _ = 270 * X ^ 4 := by ring
      _ ≤ 300 * X ^ 4 := by omega
  have hzP_dg_X : zP.deg ≤ 14 * X ^ 2 := hzP_deg'.trans (Nat.mul_le_mul_left 14 (Nat.pow_le_pow_left hrX 2))
  have hcos_len : out.cosets.length ≤ 8 ^ r := by
    rw [isLeftTransversal_length_eq_relIndex hP0_le_G hout'.cosets_trans]
    exact ((Nat.le_mul_of_pos_right _ (treePotential_pos_and_le P₀ hout'.tree_valid).1).trans hout'.pot_conserve).trans hpot_le
  have hft := filterTransversalP_spec O hP0_le_U hUG rfl hout'.cosets_trans hout'.cosets_head
  let tsUP0 := (filterTransversalP n uGens out.cosets).run O
  have hUP0_len : tsUP0.length ≤ 8 ^ r := hft.2.2.trans hcos_len
  have hU_idx_G : U.relIndex G ≤ 8 ^ r := by
    have hmul := Subgroup.relIndex_mul_relIndex P₀ U G hP0_le_U hUG
    have h1 : U.relIndex G ≤ P₀.relIndex G := by rw [← hmul]; exact Nat.le_mul_of_pos_left _ (relIndex_pos' P₀ U)
    rw [← isLeftTransversal_length_eq_relIndex hP0_le_G hout'.cosets_trans] at h1; exact h1.trans hcos_len
  have hcbfs := cosetSubgroupBFSP_spec O gGens (fun g => memChainP (stabChain n uGens) g)
    (8 ^ r) U hUG (fun g _ => by rw [run_memChainP]; exact memChain_iff (stabChain_spec n uGens) g) hU_idx_G
  let tsGU := (cosetSubgroupBFSP n gGens (fun g => memChainP (stabChain n uGens) g) (8 ^ r)).run O |>.2
  have hGU_len : tsGU.length ≤ 8 ^ r := by
    have h1 : 1 ≤ 8 ^ r := Nat.one_le_pow r 8 (by decide)
    have := hcbfs.2.2.2.2; rwa [max_eq_left h1] at this
  have hpow_mono : ∀ e1 e2 : ℕ, e1 ≤ e2 → X ^ e1 ≤ X ^ e2 := fun e1 e2 he => Nat.pow_le_pow_right hX1 he
  have htwo_mono : ∀ e1 e2 : ℕ, e1 ≤ e2 → 2 ^ e1 ≤ 2 ^ e2 := fun e1 e2 he => Nat.pow_le_pow_right (by decide) he
  let coeff1 := C₀ * 2 ^ C₀
  have hc1_ge : C₀ ≤ coeff1 := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by decide))
  have h8_eq : 8 ^ r = 2 ^ (3 * r) := by
    calc 8 ^ r = (2 ^ 3) ^ r := by norm_num
      _ = 2 ^ (3 * r) := by rw [← pow_mul]
  have h23r : 1 ≤ 2 ^ (3 * r) := Nat.one_le_pow _ _ (by decide)
  have hc_sims : (simsReduceP gGens).cost O ≤ 2 ^ (K * r) * (coeff1 * X ^ K) := by
    refine (hKs n gGens).trans ?_
    have h1 : Ks * (n + gGens.length + 2) ^ Ks ≤ C₀ * X ^ K :=
      Nat.mul_le_mul hC0_ks ((Nat.pow_le_pow_left (by dsimp only [X]; omega) Ks).trans (hpow_mono Ks K (by omega)))
    exact (h1.trans (Nat.mul_le_mul_right _ hc1_ge)).trans (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by decide)))
  have hc_gc : (giantCoreRecP (4 * r + 1) f a mGC gReds T).cost O ≤ 2 ^ (K * r) * (coeff1 * X ^ K) := by
    have hgc := hKgc f a ℓ mGC r (4 * r + 1) gReds T hg hn hr_pos hr_n
      (hgReds_eq ▸ hAG) hV (hgReds_eq ▸ hAut) hgReds_len (hgReds_eq ▸ hM_gc) (hgReds_eq ▸ hfuel) (by rw [hT_leaves])
    have hpot3 : potLog (genGroup gReds) T ≤ 3 * r := by
      rw [hgReds_eq]; have h1 := potLog_le_three_mul G hV; rw [hT_leaves] at h1
      exact h1.trans (Nat.mul_le_mul_left 3 (Nat.sub_le _ 1))
    have h2pot : 2 ^ (2 * T.leaves.length + potLog (genGroup gReds) T) ≤ 2 ^ (5 * r) := by
      rw [hT_leaves]; exact htwo_mono _ _ (by omega)
    have hsc_le : giantCoreScaleOn f a mGC r + 2 ≤ 2 ^ (6 * r) * (2 * X) := by
      have h8_le : 8 ^ r ≤ 2 ^ (6 * r) := by rw [h8_eq]; exact htwo_mono _ _ (by omega)
      have h26r : 1 ≤ 2 ^ (6 * r) := Nat.one_le_pow _ _ (by decide)
      have hsc1 : giantCoreScaleOn f a mGC r + 2 ≤ (M + inSize f a + 4) * 2 ^ (6 * r) := by
        unfold giantCoreScaleOn; dsimp only [mGC]
        have hmul1 := Nat.mul_le_mul_left (M + 1) h8_le
        have hin1 := Nat.le_mul_of_pos_right (inSize f a + 2) h26r
        calc (M + 1) * 8 ^ r + 2 ^ (6 * r) + inSize f a + 2
            ≤ (M + 1) * 2 ^ (6 * r) + 1 * 2 ^ (6 * r) + (inSize f a + 2) * 2 ^ (6 * r) := by omega
          _ = (M + inSize f a + 4) * 2 ^ (6 * r) := by ring
      calc giantCoreScaleOn f a mGC r + 2 ≤ (M + inSize f a + 4) * 2 ^ (6 * r) := hsc1
        _ ≤ (2 * X) * 2 ^ (6 * r) := Nat.mul_le_mul_right _ (by dsimp only [X]; omega)
        _ = 2 ^ (6 * r) * (2 * X) := by ring
    have hpow_sc : Kgc * (giantCoreScaleOn f a mGC r + 2) ^ Kgc ≤ 2 ^ (6 * C₀ * r) * (coeff1 * X ^ K) := by
      calc Kgc * (giantCoreScaleOn f a mGC r + 2) ^ Kgc
          ≤ Kgc * (2 ^ (6 * r) * (2 * X)) ^ Kgc := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsc_le Kgc)
        _ = 2 ^ (6 * Kgc * r) * ((Kgc * 2 ^ Kgc) * X ^ Kgc) := by rw [mul_pow, mul_pow, ← pow_mul]; ring_nf
        _ ≤ 2 ^ (6 * C₀ * r) * (coeff1 * X ^ K) :=
            Nat.mul_le_mul (htwo_mono _ _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 hC0_kgc)))
              (Nat.mul_le_mul (Nat.mul_le_mul hC0_kgc (htwo_mono _ _ hC0_kgc)) (hpow_mono Kgc K (by omega)))
    calc (giantCoreRecP (4 * r + 1) f a mGC gReds T).cost O
        ≤ 2 ^ (5 * r) * (2 ^ (6 * C₀ * r) * (coeff1 * X ^ K)) := hgc.trans (Nat.mul_le_mul h2pot hpow_sc)
      _ = 2 ^ ((6 * C₀ + 5) * r) * (coeff1 * X ^ K) := by rw [← mul_assoc, ← pow_add]; ring_nf
      _ ≤ 2 ^ (K * r) * (coeff1 * X ^ K) := Nat.mul_le_mul_right _ (htwo_mono _ _ (Nat.mul_le_mul_right r (by omega)))
  have hc_ft : (filterTransversalP n uGens out.cosets).cost O ≤ 2 ^ (K * r) * (coeff1 * X ^ K) := by
    refine (hKft n uGens out.cosets).trans ?_
    have hbase : n + uGens.length + out.cosets.length + 2 ≤ 2 ^ (3 * r) * (2 * X) := by
      have h1 : n + uGens.length + 2 ≤ X := by dsimp only [X]; omega
      calc n + uGens.length + out.cosets.length + 2 ≤ X + 2 ^ (3 * r) := by rw [← h8_eq]; omega
        _ ≤ X * 2 ^ (3 * r) + X * 2 ^ (3 * r) := by
            have := Nat.le_mul_of_pos_right X h23r; have := Nat.le_mul_of_pos_left (2 ^ (3 * r)) hX1; omega
        _ = 2 ^ (3 * r) * (2 * X) := by ring
    calc Kft * (n + uGens.length + out.cosets.length + 2) ^ Kft
        ≤ Kft * (2 ^ (3 * r) * (2 * X)) ^ Kft := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase Kft)
      _ = 2 ^ (3 * Kft * r) * ((Kft * 2 ^ Kft) * X ^ Kft) := by rw [mul_pow, mul_pow, ← pow_mul]; ring_nf
      _ ≤ 2 ^ (K * r) * (coeff1 * X ^ K) :=
          Nat.mul_le_mul (htwo_mono _ _ (Nat.mul_le_mul_right r (by have := Nat.mul_le_mul_left 3 hC0_kft; omega)))
            (Nat.mul_le_mul (Nat.mul_le_mul hC0_kft (htwo_mono _ _ hC0_kft)) (hpow_mono Kft K (by omega)))
  have hc_sc : (stabChainP n uGens).cost O ≤ 2 ^ (K * r) * (coeff1 * X ^ K) := by
    refine (hKsc n uGens).trans ?_
    have h1 : Ksc * (n + uGens.length + 2) ^ Ksc ≤ coeff1 * X ^ K :=
      Nat.mul_le_mul (hC0_ksc.trans hc1_ge) ((Nat.pow_le_pow_left (by dsimp only [X]; omega) Ksc).trans (hpow_mono Ksc K (by omega)))
    exact h1.trans (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by decide)))
  have hc_bfs : (cosetSubgroupBFSP n gGens (fun g => memChainP (stabChain n uGens) g) (8 ^ r)).cost O ≤
      2 ^ (K * r) * ((2 * coeff1 + 3 * C₀) * X ^ K) := by
    obtain ⟨hlen_ch, hL_ch⟩ := chainInv_length_le (stabChain_spec n uGens)
    rw [List.length_finRange] at hlen_ch
    have hstep_le : O.cost (.prim .step) ≤ C₀ := (hK₀ (.prim .step)).trans hC0_k0
    have hn2X : n + 2 ≤ X := by dsimp only [X]; omega
    have hnnX : n * n ≤ X ^ 2 := (Nat.mul_le_mul hnX hnX).trans_eq (sq X).symm
    have hmem_cost : ∀ g : Perm (Fin n), (memChainP (stabChain n uGens) g).cost O ≤ C₀ * X ^ 2 := fun g => by
      refine (cost_memChainP_le O _ g hL_ch).trans ?_
      have hch_n : (stabChain n uGens).length * n + 1 ≤ X ^ 2 := by
        have h1 : (stabChain n uGens).length * n ≤ n * n := Nat.mul_le_mul_right n hlen_ch.le
        have h2 : n * n + 1 ≤ (n + 2) * (n + 2) := by
          have : (n + 2) * (n + 2) = n * n + 4 * n + 4 := by ring
          omega
        have h3 : (n + 2) * (n + 2) ≤ X * X := Nat.mul_le_mul hn2X hn2X
        calc (stabChain n uGens).length * n + 1 ≤ n * n + 1 := Nat.add_le_add_right h1 1
          _ ≤ (n + 2) * (n + 2) := h2
          _ ≤ X * X := h3
          _ = X ^ 2 := (sq X).symm
      exact (Nat.mul_le_mul hch_n hstep_le).trans_eq (mul_comm _ _)
    have hbfs := cosetSubgroupBFSP_cost_le O gGens (fun g => memChainP (stabChain n uGens) g)
      (8 ^ r) (C₀ * X ^ 2) Ks hKs hmem_cost
    have hcap : max (8 ^ r) 1 = 8 ^ r := max_eq_left (Nat.one_le_pow r 8 (by decide))
    have h82_eq : 8 ^ r * 8 ^ r = 2 ^ (6 * r) := by rw [h8_eq, ← pow_add]; ring_nf
    have hNsch : n + max (8 ^ r) 1 * (n * n) + 2 ≤ 2 ^ (3 * r) * (2 * X ^ 2) := by
      rw [hcap, h8_eq]
      have hn1 : n + 2 ≤ X ^ 2 := hn2X.trans (by rw [sq]; exact Nat.le_mul_of_pos_left _ hX1)
      have h_a : n + 2 ≤ 2 ^ (3 * r) * X ^ 2 :=
        (hn1.trans (Nat.le_mul_of_pos_left (X ^ 2) h23r))
      have h_b : 2 ^ (3 * r) * (n * n) ≤ 2 ^ (3 * r) * X ^ 2 :=
        Nat.mul_le_mul_left (2 ^ (3 * r)) hnnX
      calc n + 2 ^ (3 * r) * (n * n) + 2 = (n + 2) + 2 ^ (3 * r) * (n * n) := by ring
        _ ≤ 2 ^ (3 * r) * X ^ 2 + 2 ^ (3 * r) * X ^ 2 := Nat.add_le_add h_a h_b
        _ = 2 ^ (3 * r) * (2 * X ^ 2) := by ring
    have ht1 : Ks * (n + gGens.length + 2) ^ Ks ≤ 2 ^ (K * r) * (coeff1 * X ^ K) := by
      have h1 : Ks * (n + gGens.length + 2) ^ Ks ≤ coeff1 * X ^ K :=
        Nat.mul_le_mul (hC0_ks.trans hc1_ge) ((Nat.pow_le_pow_left (by dsimp only [X]; omega) Ks).trans (hpow_mono Ks K (by omega)))
      exact h1.trans (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by decide)))
    have ht2 : Ks * (n + max (8 ^ r) 1 * (n * n) + 2) ^ Ks ≤ 2 ^ (K * r) * (coeff1 * X ^ K) := by
      calc Ks * (n + max (8 ^ r) 1 * (n * n) + 2) ^ Ks
          ≤ Ks * (2 ^ (3 * r) * (2 * X ^ 2)) ^ Ks := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hNsch Ks)
        _ = 2 ^ (3 * Ks * r) * ((Ks * 2 ^ Ks) * X ^ (2 * Ks)) := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring_nf
        _ ≤ 2 ^ (K * r) * (coeff1 * X ^ K) :=
            Nat.mul_le_mul (htwo_mono _ _ (Nat.mul_le_mul_right r (by have := Nat.mul_le_mul_left 3 hC0_ks; omega)))
              (Nat.mul_le_mul (Nat.mul_le_mul hC0_ks (htwo_mono _ _ hC0_ks)) (hpow_mono (2 * Ks) K (by omega)))
    have ht3 : max (8 ^ r) 1 * (2 * (n * n) * (max (8 ^ r) 1 * (C₀ * X ^ 2))) +
        max (8 ^ r) 1 * (n * n) * (max (8 ^ r) 1 * (C₀ * X ^ 2)) ≤ 2 ^ (K * r) * (3 * C₀ * X ^ K) := by
      rw [hcap]
      calc 8 ^ r * (2 * (n * n) * (8 ^ r * (C₀ * X ^ 2))) + 8 ^ r * (n * n) * (8 ^ r * (C₀ * X ^ 2))
          = (8 ^ r * 8 ^ r) * (3 * C₀ * ((n * n) * X ^ 2)) := by ring
        _ ≤ 2 ^ (6 * r) * (3 * C₀ * (X ^ 2 * X ^ 2)) := by
            rw [h82_eq]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hnnX))
        _ = 2 ^ (6 * r) * (3 * C₀ * X ^ 4) := by ring_nf
        _ ≤ 2 ^ (K * r) * (3 * C₀ * X ^ K) :=
            Nat.mul_le_mul (htwo_mono _ _ (Nat.mul_le_mul_right r (by omega)))
              (Nat.mul_le_mul_left _ (hpow_mono 4 K (by omega)))
    calc (cosetSubgroupBFSP n gGens (fun g => memChainP (stabChain n uGens) g) (8 ^ r)).cost O ≤ _ := hbfs
      _ ≤ 2 ^ (K * r) * (coeff1 * X ^ K) + 2 ^ (K * r) * (coeff1 * X ^ K) + 2 ^ (K * r) * (3 * C₀ * X ^ K) :=
          Nat.add_le_add (Nat.add_le_add ht1 ht2) ht3
      _ = 2 ^ (K * r) * ((2 * coeff1 + 3 * C₀) * X ^ K) := by ring
  have hc_sym : (symmetrizeSLPP f a M zP tsUP0 tsGU).cost O ≤ 2 ^ (K * r) * (C₀ * 400 ^ C₀ * X ^ K) := by
    refine (hKsym f a M zP hzP_W tsUP0 tsGU).trans ?_
    have hbase : M + zP.size + zP.deg + tsUP0.length + tsGU.length + inSize f a + 2 ≤
        2 ^ (3 * r) * (400 * X ^ 4) := by
      have hm_le : M + inSize f a + 2 ≤ X := by dsimp only [X]; omega
      have h1_x4 : X ≤ X ^ 4 := Nat.le_self_pow (by decide) X
      have h2_x4 : X ^ 2 ≤ X ^ 4 := hpow_mono 2 4 (by omega)
      have hpoly : (M + zP.size + zP.deg + inSize f a + 2) ≤ (320 * X ^ 4) * 2 ^ (3 * r) :=
        (by omega : M + zP.size + zP.deg + inSize f a + 2 ≤ 320 * X ^ 4).trans (Nat.le_mul_of_pos_right _ h23r)
      have hts_le : tsUP0.length + tsGU.length ≤ (80 * X ^ 4) * 2 ^ (3 * r) := by
        have h1x4 : 1 ≤ X ^ 4 := Nat.one_le_pow 4 X hX1
        have h2le : 2 ≤ 80 * X ^ 4 := by omega
        calc tsUP0.length + tsGU.length ≤ 2 ^ (3 * r) + 2 ^ (3 * r) := by rw [← h8_eq]; omega
          _ = 2 * 2 ^ (3 * r) := by ring
          _ ≤ (80 * X ^ 4) * 2 ^ (3 * r) := Nat.mul_le_mul_right _ h2le
      calc M + zP.size + zP.deg + tsUP0.length + tsGU.length + inSize f a + 2
          = (M + zP.size + zP.deg + inSize f a + 2) + (tsUP0.length + tsGU.length) := by ring
        _ ≤ (320 * X ^ 4) * 2 ^ (3 * r) + (80 * X ^ 4) * 2 ^ (3 * r) := Nat.add_le_add hpoly hts_le
        _ = 2 ^ (3 * r) * (400 * X ^ 4) := by ring
    calc Ksym * (M + zP.size + zP.deg + tsUP0.length + tsGU.length + inSize f a + 2) ^ Ksym
        ≤ Ksym * (2 ^ (3 * r) * (400 * X ^ 4)) ^ Ksym := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase Ksym)
      _ = 2 ^ (3 * Ksym * r) * ((Ksym * 400 ^ Ksym) * X ^ (4 * Ksym)) := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring_nf
      _ ≤ 2 ^ (K * r) * (C₀ * 400 ^ C₀ * X ^ K) :=
          Nat.mul_le_mul (htwo_mono _ _ (Nat.mul_le_mul_right r (by have := Nat.mul_le_mul_left 3 hC0_ksym; omega)))
            (Nat.mul_le_mul (Nat.mul_le_mul hC0_ksym (Nat.pow_le_pow_right (by decide) hC0_ksym))
              (hpow_mono (4 * Ksym) K (by omega)))
  simp only [solvableQuotInvP, Prog.cost_bind, run_stabChainP]
  change (simsReduceP gGens).cost O +
      ((giantCoreRecP (4 * r + 1) f a mGC gReds T).cost O +
        ((filterTransversalP n uGens out.cosets).cost O +
          ((stabChainP n uGens).cost O +
            ((cosetSubgroupBFSP n gGens (fun g => memChainP (stabChain n uGens) g) (8 ^ r)).cost O +
              (symmetrizeSLPP f a M (out.zSLP.getD (hornerPtsSLP n pts 0)) tsUP0 tsGU).cost O)))) ≤ _
  rw [hzP_eq, Option.getD_some]
  calc (simsReduceP gGens).cost O +
      ((giantCoreRecP (4 * r + 1) f a mGC gReds T).cost O +
        ((filterTransversalP n uGens out.cosets).cost O +
          ((stabChainP n uGens).cost O +
            ((cosetSubgroupBFSP n gGens (fun g => memChainP (stabChain n uGens) g) (8 ^ r)).cost O +
              (symmetrizeSLPP f a M zP tsUP0 tsGU).cost O))))
      ≤ 2 ^ (K * r) * (coeff1 * X ^ K) + (2 ^ (K * r) * (coeff1 * X ^ K) +
          (2 ^ (K * r) * (coeff1 * X ^ K) + (2 ^ (K * r) * (coeff1 * X ^ K) +
            (2 ^ (K * r) * ((2 * coeff1 + 3 * C₀) * X ^ K) + 2 ^ (K * r) * (C₀ * 400 ^ C₀ * X ^ K))))) :=
        Nat.add_le_add hc_sims (Nat.add_le_add hc_gc (Nat.add_le_add hc_ft (Nat.add_le_add hc_sc (Nat.add_le_add hc_bfs hc_sym))))
    _ = 2 ^ (K * r) * ((6 * coeff1 + 3 * C₀ + C₀ * 400 ^ C₀) * X ^ K) := by ring
    _ ≤ 2 ^ (K * r) * (K * X ^ K) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK_sum)

end SolvableQuotInv

end GaloisGroups.E2E.Primitive

