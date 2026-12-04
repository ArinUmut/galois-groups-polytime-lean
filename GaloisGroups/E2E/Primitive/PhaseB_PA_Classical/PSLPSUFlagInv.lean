import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.SetupCore
import GaloisGroups.E2E.Primitive.Omega2fSLP.RyserPSL
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.P1Vandermonde

set_option autoImplicit false

/-!
# Product-Action Projective `PSL` / `PSU` Flag and `M₂` Invariants
(`PhaseB_PA_Classical.PSLPSUFlagInv`)

Two outer-quotient invariant engines for `PA` components with socle a projective classical group
`PSL_d(q) ≤ H ≤ PΓL_d(q)` or `PSU_d(q) ≤ H ≤ PΓU_d(q)` (acting on `PG(d-1, q)` respectively on the
isotropic points `S`):

1. `paFlagKReduceP`: the `FlagK_Reduce` common-neighbour classifier on the bipartite
   point/hyperplane incidence data of `PG(k-1, q)`. Incident flags have `[k-1]_q` common
   neighbours and antiflags `[k-2]_q`; the two values are separated and the antiflag class occupies
   at most a third of the points (`paFlagK_dichotomy`, from
   `Omega2fSLP.flagK_flag_common_nbr_and_third_bound`).
2. `paPSLPSUM2VandermondeInvP`: the two-block (`M₂`) Vandermonde separator
   `∑_j (u^j + t) · (yBase ++ zBase)_j` over a coset transversal of the diagonal/inner subgroup,
   scanned on the `(u, t)` box with the certified resolvent check `pairCheckResP`
   (`ComplexA4Bridge.vdmBoxScanP`). The separation theorem `m2CurveAt_sep_exists` shows that a
   box of side `|base| · |cosets|²` always contains a separating pair `(u, t)`.

The `M₂` name records the two parameters `(u, t)` and the two base blocks `(yBase, zBase)`; the
single-parameter curve `vdmCurveAt` of `ComplexA4Bridge.P1Vandermonde` is the special case
`zBase = []`.
-/

namespace GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

open Polynomial Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CartProdCore
open GaloisGroups.E2E.Primitive.ComplexA4Bridge

open scoped LinearAlgebra.Projectivization Pointwise commutatorElement

/-! ## Section 1: Computable Definitions -/
section ComputableDefs

/-- **`FlagK_Reduce` incident/antiflag classifier (`paFlagKReduceP`)**.

Given the adjacency lists `adjU` (neighbours of a flag-point) and `adjV` (neighbours of a
hyperplane) in the bipartite point/hyperplane incidence graph of `PG(k-1, q)`, count the common
neighbours and classify by the threshold `threshold` (`true` = incident flag, `false` = antiflag).

Uncharged local steps: the scan over `adjU` with membership tests in `adjV`
(charged by `Omega2fSLP.flagKCommonNbrP`). -/
def paFlagKReduceP (adjU adjV : List ℕ) (threshold : ℕ) : GProg (ℕ × Bool) :=
  Omega2fSLP.flagKCommonNbrP adjU adjV threshold

/-- Two-block (`M₂`) Vandermonde curve: `∑_j (u^j + t) · (yBase ++ zBase)_j`, realised through the
three-parameter `vdmCurveAt` at `w = 1`. -/
def m2CurveAt {n : ℕ} (yBase zBase : List (SLP n)) (u t : ℤ) : SLP n :=
  vdmCurveAt (yBase ++ zBase) u 1 t

/-- **`M₂` Vandermonde outer separator (`paPSLPSUM2VandermondeInvP`)**.

Scans the `(u, t)` box `[0, Bu] × [0, Bt]` (the `w`-slot of the underlying three-parameter scan is
fixed at `0`) and returns the first two-block Vandermonde combination whose evaluations on the
coset transversal `cosets` are certified pairwise distinct by the resolvent check
`ComplexA4Bridge.pairCheckResP`.

Uncharged local steps: `vdmBoxScanP` scanning and SLP construction. -/
def paPSLPSUM2VandermondeInvP (f : ℤ[X]) (a : List (ℚ × ℚ))
    (yBase zBase : List (SLP f.natDegree)) (cosets : List (Perm (Fin f.natDegree)))
    (Bu Bt : ℕ) : GProg (Option (SLP f.natDegree)) :=
  vdmBoxScanP f a cosets (fun u _ t => m2CurveAt yBase zBase u t) Bu 0 Bt

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paFlagKReduceP
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.m2CurveAt
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPSLPSUM2VandermondeInvP

end ComputableDefs

noncomputable section Proofs

/-- Running `stepsP` performs the bookkeeping and returns `()`. -/
private theorem run_stepsP_eq {O : GOracle} (_hO : Level0Spec O) (k : ℕ) :
    (stepsP k).run O = () := by
  induction k with
  | zero => rfl
  | succ k ih => rw [stepsP, Prog.run_bind, ih]

/-! ## Section 2: The `FlagK_Reduce` incidence dichotomy -/
section FlagKReduce

variable {O : GOracle}

/-- Exact run of `paFlagKReduceP`: the count of common neighbours and its comparison with the
threshold. -/
theorem paFlagKReduceP_run (_hO : Level0Spec O) (adjU adjV : List ℕ) (threshold : ℕ) :
    ∃ cnt b, (paFlagKReduceP adjU adjV threshold).run O = (cnt, b) ∧
      cnt = (adjU.filter fun w => adjV.contains w).length ∧
      (b = true ↔ threshold ≤ cnt) := by
  refine ⟨(adjU.filter fun w => adjV.contains w).length,
    decide (threshold ≤ (adjU.filter fun w => adjV.contains w).length), ?_, rfl, ?_⟩
  · unfold paFlagKReduceP Omega2fSLP.flagKCommonNbrP
    rw [Prog.run_bind]
    dsimp only
    rfl
  · simp only [decide_eq_true_eq]

/-- Exact local step count and oracle cost of `paFlagKReduceP`. -/
theorem paFlagKReduceP_cost (_hO : Level0Spec O) {K₀ : ℕ}
    (hK₀ : ∀ q : Query, O.cost q ≤ K₀ * (q.size + 2) ^ K₀)
    (adjU adjV : List ℕ) (threshold : ℕ) :
    (paFlagKReduceP adjU adjV threshold).queries O = adjU.length * (adjV.length + 1) + 1 ∧
    (paFlagKReduceP adjU adjV threshold).cost O ≤
      (adjU.length * (adjV.length + 1) + 1) * (K₀ * 3 ^ K₀) :=
  Omega2fSLP.flagKCommonNbrP_cost O hK₀ adjU adjV threshold

/-- **`FlagK_Reduce` incidence dichotomy and third bound** (`M3_GlobalInvariants_and_Flags.md`
Theorems 1 and 2, transported to the `PA` layer): in `PG(k-1, q)` with `k ≥ 3`, `q ≥ 2`,

* the number `[k-2]_q` of hyperplanes through a non-incident point and a hyperplane is strictly
  smaller than the number `[k-1]_q` through an incident flag;
* `3 · [k-2]_q ≤ [k]_q`, so a class of antiflags occupies at most a third of the points;
* consequently, for any common-neighbour count `c` that takes one of the two admissible values, the
  threshold `[k-2]_q + 1` separates incident flags (`c = [k-1]_q`) from antiflags (`c = [k-2]_q`). -/
theorem paFlagK_dichotomy (k q : ℕ) (hk : 3 ≤ k) (hq : 2 ≤ q) :
    Omega2fSLP.pgCount (k - 2) q < Omega2fSLP.pgCount (k - 1) q ∧
    3 * Omega2fSLP.pgCount (k - 2) q ≤ Omega2fSLP.pgCount k q ∧
    ∀ c : ℤ, (c = Omega2fSLP.pgCount (k - 2) q ∨ c = Omega2fSLP.pgCount (k - 1) q) →
      (Omega2fSLP.pgCount (k - 2) q < c ↔ c = Omega2fSLP.pgCount (k - 1) q) := by
  obtain ⟨hlt, hthird⟩ := Omega2fSLP.flagK_flag_common_nbr_and_third_bound k q hk hq
  refine ⟨hlt, hthird, fun c hc => ?_⟩
  rcases hc with rfl | rfl
  · exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (ne_of_lt hlt)⟩
  · exact ⟨fun _ => rfl, fun _ => hlt⟩

/-- The antiflag class has at most a third of the points: restatement of the third bound in the
"`|Part_i| ≤ n / 3`" form used by the `PA` flag reduction. -/
theorem paFlagK_third_part (k q : ℕ) (hk : 3 ≤ k) (hq : 2 ≤ q) :
    3 * Omega2fSLP.pgCount (k - 2) q ≤ Omega2fSLP.pgCount k q :=
  (paFlagK_dichotomy k q hk hq).2.1

/-- The threshold `[k-2]_q + 1` classifies the admissible counts of `paFlagKReduceP` on the
incidence graph: for a `ℕ`-valued count `c` with `(c : ℤ)` equal to `[k-2]_q` or `[k-1]_q`, the
Boolean output is `true` exactly for incident flags. -/
theorem paFlagKReduceP_classifies (_hO : Level0Spec O) (k q : ℕ) (hk : 3 ≤ k) (hq : 2 ≤ q)
    (adjU adjV : List ℕ) (thr : ℕ)
    (hthr : (thr : ℤ) = Omega2fSLP.pgCount (k - 2) q + 1)
    (hcnt : ((adjU.filter fun w => adjV.contains w).length : ℤ) = Omega2fSLP.pgCount (k - 2) q ∨
      ((adjU.filter fun w => adjV.contains w).length : ℤ) = Omega2fSLP.pgCount (k - 1) q) :
    ((adjU.filter fun w => adjV.contains w).length ≥ thr) ↔
      ((adjU.filter fun w => adjV.contains w).length : ℤ) = Omega2fSLP.pgCount (k - 1) q := by
  have hd := paFlagK_dichotomy k q hk hq
  set c : ℤ := ((adjU.filter fun w => adjV.contains w).length : ℤ) with hc
  have h2 : (thr ≤ (adjU.filter fun w => adjV.contains w).length) ↔
      Omega2fSLP.pgCount (k - 2) q < c := by
    rw [← Int.ofNat_le, hthr]
    constructor <;> intro h <;> omega
  refine h2.trans (hd.2.2 c ?_)
  rw [hc]
  exact hcnt

end FlagKReduce

/-! ## Section 3: The `M₂` Vandermonde curve: evaluation and size bounds -/
section M2Curve

/-- Evaluation of the two-block Vandermonde curve: `∑_j (u^j + t) · z_j` over the concatenated base
blocks (the `w = 1` specialization of `eval_vdmCurveAt`). -/
theorem m2CurveAt_eval {n : ℕ} (yBase zBase : List (SLP n)) (u t : ℤ) (x : Fin n → ℂ) :
    (m2CurveAt yBase zBase u t).eval x =
      ∑ j : Fin (yBase ++ zBase).length,
        (((u : ℂ) ^ (j : ℕ)) + (t : ℂ)) * ((yBase ++ zBase).get j).eval x := by
  unfold m2CurveAt
  rw [eval_vdmCurveAt]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hone : (((1 : ℤ) : ℂ) ^ (j : ℕ)) = 1 := by simp
  rw [hone, mul_one]

/-- A two-block Vandermonde curve over `S`-invariant base blocks is `S`-invariant. -/
theorem m2CurveAt_invariant {n : ℕ} (yBase zBase : List (SLP n))
    (S : Subgroup (Perm (Fin n)))
    (hy : ∀ P ∈ yBase, ∀ s ∈ S, ∀ x : Fin n → ℂ, (P.relabel s).eval x = P.eval x)
    (hz : ∀ P ∈ zBase, ∀ s ∈ S, ∀ x : Fin n → ℂ, (P.relabel s).eval x = P.eval x)
    (u t : ℤ) :
    ∀ s ∈ S, ∀ x : Fin n → ℂ,
      ((m2CurveAt yBase zBase u t).relabel s).eval x = (m2CurveAt yBase zBase u t).eval x := by
  intro s hs x
  rw [SLP.eval_relabel, m2CurveAt_eval, m2CurveAt_eval]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [← SLP.eval_relabel]
  rcases List.mem_append.1 (List.get_mem (yBase ++ zBase) j) with h | h
  · exact hy _ h s hs _
  · exact hz _ h s hs _

/-- Size and degree bounds of the two-block Vandermonde curve. -/
theorem m2CurveAt_size_deg_le {n : ℕ} (yBase zBase : List (SLP n)) (u t : ℤ) :
    (m2CurveAt yBase zBase u t).size ≤
        ((yBase ++ zBase).map SLP.size).sum +
          (yBase ++ zBase).length *
            (8 + (yBase ++ zBase).length * (bitLen u + bitLen (1 : ℤ)) + bitLen t) + 6 ∧
      (m2CurveAt yBase zBase u t).deg ≤
        ((yBase ++ zBase).map SLP.deg).foldr max 0 + (yBase ++ zBase).length + 4 :=
  vdmCurveAt_size_deg_le (yBase ++ zBase) u 1 t

/-- `slpMeasure` bound of the two-block Vandermonde curve. -/
theorem slpMeasure_m2CurveAt_le {n : ℕ} (yBase zBase : List (SLP n)) (u t : ℤ) :
    slpMeasure (m2CurveAt yBase zBase u t) ≤
      ((yBase ++ zBase).map SLP.size).sum +
        (yBase ++ zBase).length *
          (8 + (yBase ++ zBase).length * (bitLen u + bitLen (1 : ℤ)) + bitLen t) + 6 +
        (((yBase ++ zBase).map SLP.deg).foldr max 0 + (yBase ++ zBase).length + 4) := by
  unfold slpMeasure
  exact Nat.add_le_add (m2CurveAt_size_deg_le yBase zBase u t).1
    (m2CurveAt_size_deg_le yBase zBase u t).2

end M2Curve

/-! ## Section 4: The two-parameter separation theorem -/
section M2Separation

/-- Decomposition of the `M₂` difference along the two parameters: for a fixed pair of cosets the
difference of the evaluations is affine in `t`, with the `u`-polynomial `∑ u^j a_j` as constant
term and `∑ a_j` as slope. -/
private lemma m2_pair_difference {f : ℤ[X]} (ℓ : Labelling f)
    (yBase zBase : List (SLP f.natDegree)) (cosets : List (Perm (Fin f.natDegree)))
    (u t : ℤ) (i i' : Fin cosets.length) :
    slpVal ℓ ((m2CurveAt yBase zBase u t).relabel (cosets.get i)) -
        slpVal ℓ ((m2CurveAt yBase zBase u t).relabel (cosets.get i')) =
      (∑ j : Fin (yBase ++ zBase).length,
          ((u : ℂ) ^ (j : ℕ)) *
            (slpVal ℓ (((yBase ++ zBase).get j).relabel (cosets.get i)) -
              slpVal ℓ (((yBase ++ zBase).get j).relabel (cosets.get i')))) +
        (t : ℂ) * (∑ j : Fin (yBase ++ zBase).length,
          (slpVal ℓ (((yBase ++ zBase).get j).relabel (cosets.get i)) -
            slpVal ℓ (((yBase ++ zBase).get j).relabel (cosets.get i')))) := by
  have hleft : slpVal ℓ ((m2CurveAt yBase zBase u t).relabel (cosets.get i)) =
      ∑ j : Fin (yBase ++ zBase).length,
        (((u : ℂ) ^ (j : ℕ)) + (t : ℂ)) *
          slpVal ℓ (((yBase ++ zBase).get j).relabel (cosets.get i)) := by
    rw [slpVal, SLP.eval_relabel, m2CurveAt_eval]
    exact Finset.sum_congr rfl fun j _ => by rw [slpVal, SLP.eval_relabel]
  have hright : slpVal ℓ ((m2CurveAt yBase zBase u t).relabel (cosets.get i')) =
      ∑ j : Fin (yBase ++ zBase).length,
        (((u : ℂ) ^ (j : ℕ)) + (t : ℂ)) *
          slpVal ℓ (((yBase ++ zBase).get j).relabel (cosets.get i')) := by
    rw [slpVal, SLP.eval_relabel, m2CurveAt_eval]
    exact Finset.sum_congr rfl fun j _ => by rw [slpVal, SLP.eval_relabel]
  rw [hleft, hright, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Two-parameter (`M₂`) Vandermonde separation theorem.**

Let `yBase ++ zBase` separate every pair of the coset transversal `cosets` (some base element takes
different values at the two cosets). Then there are `u ≤ N · C` and `t ≤ C + 1`, with
`N = |yBase ++ zBase|` and `C = |cosets|²`, such that the two-block combination
`∑_j (u^j + t) · base_j` is injective on the transversal.

The proof chooses `u` first through `linForm_vdm_ne_zero` (simultaneous non-vanishing of the
`u`-polynomials of all pairs, box `N · C`), and then avoids at most `C` forbidden values of `t`
(the roots of the affine constraints); `exists_nat_not_mem_finset` produces `t ≤ C + 1`. -/
theorem m2CurveAt_sep_exists {f : ℤ[X]} {ℓ : Labelling f}
    (yBase zBase : List (SLP f.natDegree)) (cosets : List (Perm (Fin f.natDegree)))
    (hsep : ∀ i i' : Fin cosets.length, i ≠ i' →
      ∃ k : Fin (yBase ++ zBase).length,
        slpVal ℓ (((yBase ++ zBase).get k).relabel (cosets.get i)) ≠
          slpVal ℓ (((yBase ++ zBase).get k).relabel (cosets.get i'))) :
    ∃ u t : ℕ,
      u ≤ (yBase ++ zBase).length * (cosets.length * cosets.length) ∧
      t ≤ cosets.length * cosets.length + 1 ∧
      Function.Injective (fun j : Fin cosets.length =>
        slpVal ℓ ((m2CurveAt yBase zBase ((u : ℕ) : ℤ) ((t : ℕ) : ℤ)).relabel (cosets.get j))) := by
  classical
  set N := (yBase ++ zBase).length with hN
  set C := cosets.length * cosets.length with hC
  by_cases hN0 : N = 0
  · -- degenerate case: both base blocks are empty, so the transversal has at most one point
    have hinj : Function.Injective (fun j : Fin cosets.length =>
        slpVal ℓ ((m2CurveAt yBase zBase 0 0).relabel (cosets.get j))) := by
      intro i i' _
      by_contra hii
      obtain ⟨k, -⟩ := hsep i i' hii
      exact absurd k.2 (by omega)
    exact ⟨0, 0, Nat.zero_le _, Nat.zero_le _, hinj⟩
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
  have hcard : C = Fintype.card (Fin cosets.length × Fin cosets.length) := by
    simp only [Fintype.card_prod, Fintype.card_fin, hC]
  -- indexing of the pairs by `Fin C`
  let e : Fin C ≃ Fin cosets.length × Fin cosets.length :=
    (finCongr hcard).trans (Fintype.equivFin (Fin cosets.length × Fin cosets.length)).symm
  set pair : Fin C → Fin cosets.length × Fin cosets.length := fun idx => e idx with hpair
  set α : Fin C → Fin N → ℂ := fun idx j =>
    if h : (pair idx).1 = (pair idx).2 then 1
    else slpVal ℓ (((yBase ++ zBase).get j).relabel (cosets.get (pair idx).1)) -
      slpVal ℓ (((yBase ++ zBase).get j).relabel (cosets.get (pair idx).2)) with hα
  have hαne : ∀ idx : Fin C, ∃ j : Fin N, α idx j ≠ 0 := by
    intro idx
    by_cases hpp : (pair idx).1 = (pair idx).2
    · exact ⟨⟨0, hNpos⟩, by simp only [hα]; rw [dif_pos hpp]; exact one_ne_zero⟩
    · obtain ⟨j, hj⟩ := hsep _ _ hpp
      refine ⟨j, ?_⟩
      simp only [hα]
      rw [dif_neg hpp]
      exact sub_ne_zero.2 hj
  obtain ⟨u, hu, hgood⟩ := linForm_vdm_ne_zero C N α hαne
  set B : Fin C → ℂ := fun idx => ∑ j : Fin N, (u : ℂ) ^ (j : ℕ) * α idx j with hB
  set A : Fin C → ℂ := fun idx => ∑ j : Fin N, α idx j with hA
  -- the forbidden values of `t`
  set badIdx : Finset (Fin C) := Finset.univ.filter fun idx =>
    (pair idx).1 ≠ (pair idx).2 ∧ A idx ≠ 0 with hbadIdx
  set badT : Finset ℂ := badIdx.image fun idx => -(B idx) / (A idx) with hbadT
  have hbadCard : badT.card ≤ C := Finset.card_image_le.trans (by
    rw [hbadIdx]
    exact (Finset.card_filter_le _ _).trans (le_of_eq (by simp)))
  obtain ⟨t, htMem, htBad⟩ := exists_nat_not_mem_finset C badT hbadCard
  have htBounds : t ≤ C + 1 := by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 htMem
    rw [List.mem_range] at hk
    omega
  refine ⟨u, t, ?_, htBounds, ?_⟩
  · rw [Nat.mul_comm]; exact hu
  · intro i i' hEqv
    by_contra hii
    set idx : Fin C := e.symm (i, i') with hidx
    have hpairIdx : pair idx = (i, i') := by simp [pair, hidx]
    have hαIdx : ∀ j : Fin N, α idx j =
        slpVal ℓ (((yBase ++ zBase).get j).relabel (cosets.get i)) -
          slpVal ℓ (((yBase ++ zBase).get j).relabel (cosets.get i')) := by
      intro j
      have hne' : ¬ ((pair idx).1 = (pair idx).2) := by rw [hpairIdx]; exact hii
      simp only [hα]
      rw [dif_neg hne', hpairIdx]
    have hBidx : B idx = ∑ j : Fin N, (u : ℂ) ^ (j : ℕ) *
        (slpVal ℓ (((yBase ++ zBase).get j).relabel (cosets.get i)) -
          slpVal ℓ (((yBase ++ zBase).get j).relabel (cosets.get i'))) := by
      simp only [hB]; exact Finset.sum_congr rfl fun j _ => by rw [hαIdx j]
    have hAidx : A idx = ∑ j : Fin N,
        (slpVal ℓ (((yBase ++ zBase).get j).relabel (cosets.get i)) -
          slpVal ℓ (((yBase ++ zBase).get j).relabel (cosets.get i'))) := by
      simp only [hA]; exact Finset.sum_congr rfl fun j _ => by rw [hαIdx j]
    have hne : B idx + (t : ℂ) * A idx ≠ 0 := by
      by_cases hA0 : A idx = 0
      · rw [hA0, mul_zero, add_zero]; exact hgood idx
      · intro h0
        have h1 : (t : ℂ) * A idx = -(B idx) := by
          rw [eq_neg_iff_add_eq_zero, add_comm]; exact h0
        have ht_eq : (t : ℂ) = -(B idx) / (A idx) := by
          rw [eq_div_iff hA0]; exact h1
        apply htBad
        refine Finset.mem_image.2 ⟨idx, ?_, ht_eq.symm⟩
        simp only [hbadIdx, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by rw [hpairIdx]; exact hii, hA0⟩
    have hEqD := m2_pair_difference ℓ yBase zBase cosets ((u : ℕ) : ℤ) ((t : ℕ) : ℤ) i i'
    have hzero : slpVal ℓ ((m2CurveAt yBase zBase ((u : ℕ) : ℤ) ((t : ℕ) : ℤ)).relabel
          (cosets.get i)) -
        slpVal ℓ ((m2CurveAt yBase zBase ((u : ℕ) : ℤ) ((t : ℕ) : ℤ)).relabel (cosets.get i')) =
        0 :=
      sub_eq_zero.2 hEqv
    rw [hzero] at hEqD
    push_cast at hEqD
    rw [hBidx, hAidx] at hne
    exact hne hEqD.symm

end M2Separation

/-! ## Section 5: Specification, completeness, and cost of `paPSLPSUM2VandermondeInvP` -/
section M2Specs

variable {O : GOracle}

/-- Soundness of `paPSLPSUM2VandermondeInvP`: a returned `θ` is a two-block Vandermonde curve
`∑_j (u^j + t) · base_j` with `u ≤ Bu`, `t ≤ Bt` that is injective on the coset transversal. -/
theorem paPSLPSUM2VandermondeInvP_sound (hO : Level0Spec O) {f : ℤ[X]}
    {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (S A : Subgroup (Perm (Fin f.natDegree))) (hGA : GalLab f ℓ ≤ A)
    (cosets : List (Perm (Fin f.natDegree)))
    (hcos : ∀ a ∈ A, ∀ j : Fin cosets.length,
      ∃ j' : Fin cosets.length, ∃ s ∈ S, a * cosets.get j = cosets.get j' * s)
    (hcos_uniq : ∀ j₁ j₂ : Fin cosets.length, ∀ s ∈ S,
      cosets.get j₁ = cosets.get j₂ * s → j₁ = j₂)
    (yBase zBase : List (SLP f.natDegree))
    (hy : ∀ P ∈ yBase, ∀ s ∈ S, ∀ x : Fin f.natDegree → ℂ, (P.relabel s).eval x = P.eval x)
    (hz : ∀ P ∈ zBase, ∀ s ∈ S, ∀ x : Fin f.natDegree → ℂ, (P.relabel s).eval x = P.eval x)
    (Bu Bt : ℕ) (theta : SLP f.natDegree)
    (hrun : (paPSLPSUM2VandermondeInvP f a yBase zBase cosets Bu Bt).run O = some theta) :
    ∃ u t : ℕ, u ≤ Bu ∧ t ≤ Bt ∧ theta = m2CurveAt yBase zBase (u : ℤ) (t : ℤ) ∧
      Function.Injective (fun j => slpVal ℓ (theta.relabel (cosets.get j))) := by
  have hinv : ∀ tr : ℤ × ℤ × ℤ, ∀ s ∈ S, ∀ x : Fin f.natDegree → ℂ,
      (((fun u _ t => m2CurveAt yBase zBase u t) tr.1 tr.2.1 tr.2.2).relabel s).eval x =
        ((fun u _ t => m2CurveAt yBase zBase u t) tr.1 tr.2.1 tr.2.2).eval x :=
    fun tr => m2CurveAt_invariant yBase zBase S hy hz tr.1 tr.2.2
  obtain ⟨u, w, t, hu, hw, ht, hθ, hinj⟩ :=
    vdmBoxScanP_sound (O := O) hO hg S A hGA cosets hcos hcos_uniq
      (fun u _ t => m2CurveAt yBase zBase u t) hinv Bu 0 Bt theta hrun
  exact ⟨u, t, hu, ht, hθ, hinj⟩

/-- Completeness of `paPSLPSUM2VandermondeInvP`: if some pair in the box separates, the certified
scan returns a separator. -/
theorem paPSLPSUM2VandermondeInvP_complete (hO : Level0Spec O) {f : ℤ[X]}
    {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (S A : Subgroup (Perm (Fin f.natDegree))) (hGA : GalLab f ℓ ≤ A)
    (cosets : List (Perm (Fin f.natDegree)))
    (hcos : ∀ a ∈ A, ∀ j : Fin cosets.length,
      ∃ j' : Fin cosets.length, ∃ s ∈ S, a * cosets.get j = cosets.get j' * s)
    (hcos_uniq : ∀ j₁ j₂ : Fin cosets.length, ∀ s ∈ S,
      cosets.get j₁ = cosets.get j₂ * s → j₁ = j₂)
    (yBase zBase : List (SLP f.natDegree))
    (hy : ∀ P ∈ yBase, ∀ s ∈ S, ∀ x : Fin f.natDegree → ℂ, (P.relabel s).eval x = P.eval x)
    (hz : ∀ P ∈ zBase, ∀ s ∈ S, ∀ x : Fin f.natDegree → ℂ, (P.relabel s).eval x = P.eval x)
    {Bu Bt : ℕ}
    (hex : ∃ u t : ℕ, u ≤ Bu ∧ t ≤ Bt ∧
      Function.Injective (fun j =>
        slpVal ℓ ((m2CurveAt yBase zBase (u : ℤ) (t : ℤ)).relabel (cosets.get j)))) :
    ∃ theta, (paPSLPSUM2VandermondeInvP f a yBase zBase cosets Bu Bt).run O = some theta := by
  have hinv : ∀ tr : ℤ × ℤ × ℤ, ∀ s ∈ S, ∀ x : Fin f.natDegree → ℂ,
      (((fun u _ t => m2CurveAt yBase zBase u t) tr.1 tr.2.1 tr.2.2).relabel s).eval x =
        ((fun u _ t => m2CurveAt yBase zBase u t) tr.1 tr.2.1 tr.2.2).eval x :=
    fun tr => m2CurveAt_invariant yBase zBase S hy hz tr.1 tr.2.2
  obtain ⟨u, t, hu, ht, hinj⟩ := hex
  refine vdmBoxScanP_complete (O := O) hO hg S A hGA cosets hcos hcos_uniq
    (fun u _ t => m2CurveAt yBase zBase u t) hinv Bu 0 Bt ⟨u, 0, t, hu, le_rfl, ht, ?_⟩
  simpa using hinj

/-- Uniform cost bound for `paPSLPSUM2VandermondeInvP` in terms of a `slpMeasure` bound `M` on the
scanned two-block curves (the `M`-parameterised form of `vdmBoxScanP_cost`). -/
theorem paPSLPSUM2VandermondeInvP_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (yBase zBase : List (SLP f.natDegree))
      (cosets : List (Perm (Fin f.natDegree))) (Bu Bt M : ℕ),
      (∀ tr ∈ vdmBoxTriples Bu 0 Bt, slpMeasure (m2CurveAt yBase zBase tr.1 tr.2.2) ≤ M) →
      (paPSLPSUM2VandermondeInvP f a yBase zBase cosets Bu Bt).cost O ≤
        K * ((Bu + 1) * (0 + 1) * (Bt + 1) + f.natDegree + inSize f a + cosets.length + M + 2) ^ K := by
  obtain ⟨K, hK⟩ := vdmBoxScanP_cost (O := O) hO hA
  exact ⟨K, fun f a yBase zBase cosets Bu Bt M hM =>
    hK f a cosets (fun u _ t => m2CurveAt yBase zBase u t) Bu 0 Bt M hM⟩

/-- **Explicit uniform `PolyB` cost bound** for `paPSLPSUM2VandermondeInvP`, with the uniform
`slpMeasure` bound of the scanned curves supplied by `slpMeasure_m2CurveAt_le`. -/
theorem paPSLPSUM2VandermondeInvP_cost_le (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (yBase zBase : List (SLP f.natDegree))
      (cosets : List (Perm (Fin f.natDegree))) (Bu Bt : ℕ),
      (paPSLPSUM2VandermondeInvP f a yBase zBase cosets Bu Bt).cost O ≤
        K * ((Bu + 1) * (Bt + 1) + f.natDegree + inSize f a + cosets.length +
          (((yBase ++ zBase).map SLP.size).sum +
            (yBase ++ zBase).length * (8 + (yBase ++ zBase).length * (Bu + 4) + (Bt + 2)) + 6 +
            (((yBase ++ zBase).map SLP.deg).foldr max 0 + (yBase ++ zBase).length + 4)) + 2) ^ K := by
  obtain ⟨K, hK⟩ := paPSLPSUM2VandermondeInvP_cost (O := O) hO hA
  refine ⟨K, fun f a yBase zBase cosets Bu Bt => ?_⟩
  have hM : ∀ tr ∈ vdmBoxTriples Bu 0 Bt,
      slpMeasure (m2CurveAt yBase zBase tr.1 tr.2.2) ≤
        ((yBase ++ zBase).map SLP.size).sum +
          (yBase ++ zBase).length * (8 + (yBase ++ zBase).length * (Bu + 4) + (Bt + 2)) + 6 +
          (((yBase ++ zBase).map SLP.deg).foldr max 0 + (yBase ++ zBase).length + 4) := by
    intro tr htr
    obtain ⟨⟨hu0, huB⟩, -, ⟨ht0, htB⟩⟩ := mem_vdmBoxTriples.1 htr
    have hb1 : bitLen tr.1 + bitLen (1 : ℤ) ≤ Bu + 4 := by
      have h1 : bitLen tr.1 ≤ tr.1.natAbs + 2 := bitLen_le_natAbs_add_two _
      have h2 : tr.1.natAbs ≤ Bu := by
        have h3 : (tr.1.natAbs : ℤ) ≤ (Bu : ℤ) := by
          rw [Int.natAbs_of_nonneg hu0]; exact huB
        exact_mod_cast h3
      have h4 : bitLen (1 : ℤ) ≤ 2 := by decide
      calc bitLen tr.1 + bitLen (1 : ℤ) ≤ (tr.1.natAbs + 2) + 2 := Nat.add_le_add h1 h4
        _ ≤ Bu + 4 := by omega
    have hb2 : bitLen tr.2.2 ≤ Bt + 2 := by
      have h1 : bitLen tr.2.2 ≤ tr.2.2.natAbs + 2 := bitLen_le_natAbs_add_two _
      have h2 : tr.2.2.natAbs ≤ Bt := by
        have h3 : (tr.2.2.natAbs : ℤ) ≤ (Bt : ℤ) := by
          rw [Int.natAbs_of_nonneg ht0]; exact htB
        exact_mod_cast h3
      omega
    have hbitsum : (yBase ++ zBase).length *
        (8 + (yBase ++ zBase).length * (bitLen tr.1 + bitLen (1 : ℤ)) + bitLen tr.2.2) ≤
        (yBase ++ zBase).length * (8 + (yBase ++ zBase).length * (Bu + 4) + (Bt + 2)) := by
      refine Nat.mul_le_mul_left _ ?_
      have h1 : (yBase ++ zBase).length * (bitLen tr.1 + bitLen (1 : ℤ)) ≤
          (yBase ++ zBase).length * (Bu + 4) := Nat.mul_le_mul_left _ hb1
      omega
    have hmb := slpMeasure_m2CurveAt_le yBase zBase tr.1 tr.2.2
    refine hmb.trans ?_
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl hbitsum) le_rfl) le_rfl
  have hmain := hK f a yBase zBase cosets Bu Bt _ hM
  have harg : (Bu + 1) * (0 + 1) * (Bt + 1) + f.natDegree + inSize f a + cosets.length +
      (((yBase ++ zBase).map SLP.size).sum +
        (yBase ++ zBase).length * (8 + (yBase ++ zBase).length * (Bu + 4) + (Bt + 2)) + 6 +
        (((yBase ++ zBase).map SLP.deg).foldr max 0 + (yBase ++ zBase).length + 4)) + 2 ≤
      (Bu + 1) * (Bt + 1) + f.natDegree + inSize f a + cosets.length +
        (((yBase ++ zBase).map SLP.size).sum +
          (yBase ++ zBase).length * (8 + (yBase ++ zBase).length * (Bu + 4) + (Bt + 2)) + 6 +
          (((yBase ++ zBase).map SLP.deg).foldr max 0 + (yBase ++ zBase).length + 4)) + 2 := by
    have h1 : (Bu + 1) * (0 + 1) * (Bt + 1) = (Bu + 1) * (Bt + 1) := by ring
    rw [h1]
  exact hmain.trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_left harg K))

/-! ## Section 5: The `M₂` box bounds in closed form -/
section M2ClosedBox

/-- **Closed-box completeness of `paPSLPSUM2VandermondeInvP`**: with the cutoffs
`Bu = N·C` and `Bt = C+1` (`N = |yBase ++ zBase|`, `C = |cosets|²`) of
`m2CurveAt_sep_exists`, the scan always returns a separator, with no separate non-vanishing
hypothesis. -/
theorem paPSLPSUM2VandermondeInvP_complete_box (hO : Level0Spec O) {f : ℤ[X]}
    {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (S A : Subgroup (Perm (Fin f.natDegree))) (hGA : GalLab f ℓ ≤ A)
    (cosets : List (Perm (Fin f.natDegree)))
    (hcos : ∀ a ∈ A, ∀ j : Fin cosets.length,
      ∃ j' : Fin cosets.length, ∃ s ∈ S, a * cosets.get j = cosets.get j' * s)
    (hcos_uniq : ∀ j₁ j₂ : Fin cosets.length, ∀ s ∈ S,
      cosets.get j₁ = cosets.get j₂ * s → j₁ = j₂)
    (yBase zBase : List (SLP f.natDegree))
    (hy : ∀ P ∈ yBase, ∀ s ∈ S, ∀ x : Fin f.natDegree → ℂ, (P.relabel s).eval x = P.eval x)
    (hz : ∀ P ∈ zBase, ∀ s ∈ S, ∀ x : Fin f.natDegree → ℂ, (P.relabel s).eval x = P.eval x)
    (hsep : ∀ i i' : Fin cosets.length, i ≠ i' →
      ∃ k : Fin (yBase ++ zBase).length,
        slpVal ℓ (((yBase ++ zBase).get k).relabel (cosets.get i)) ≠
          slpVal ℓ (((yBase ++ zBase).get k).relabel (cosets.get i'))) :
    ∃ theta, (paPSLPSUM2VandermondeInvP f a yBase zBase cosets
      ((yBase ++ zBase).length * (cosets.length * cosets.length))
      (cosets.length * cosets.length + 1)).run O = some theta := by
  obtain ⟨u, t, hu, ht, hinj⟩ := m2CurveAt_sep_exists yBase zBase cosets hsep
  exact paPSLPSUM2VandermondeInvP_complete hO hg S A hGA cosets hcos hcos_uniq yBase zBase
    hy hz ⟨u, t, hu, ht, hinj⟩

end M2ClosedBox

end M2Specs

end Proofs

end GaloisGroups.E2E.Primitive.PhaseB_PA_Classical
