import Mathlib
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.PhaseD_AS.CoreHelpers
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogDefs

/-!
# Family `G3` QRH-Free Outer SLP Builders & Complexity Bounds (`PhaseD_AS.G3Flag.OuterQRHFreeSLPs`)

Computable builders and evaluation / size / degree bounds for the QRH-free Vandermonde outer solver:
1. `findSubsetC0LoopP`, `findSubsetC0P`: locates `c₀ < (2*M)^2 * n + 1` separating the `2*M`
   subset-product values `y_j = ∏_{r ∈ B_all j} (c₀ - x_r)`.
2. `g3Cosets`: explicit `2 * e * gcd(d, q - 1)` coset transversal `γ^b * frob^j * diag^i`.
3. Three `T`-invariant `SExpr` / `SLP` families (`g3BaseSLPs`):
   * `dualityPowerDiffE`: `∑_P y_{inl P}^r - ∑_Q y_{inr Q}^r` (`r < 2*M`) separating `γ`;
   * `crossRatioE`: `∑_{(A,B,C,D) ∈ S_{gPrim}} ∏_t y_{inl u_t}^{e_t}` (`e : Fin 4 → Fin M`)
     separating Frobenius powers (`2 ≤ e`);
   * `vandermondePGE`: `∏_{P < Q} (y_{inl P} - y_{inl Q})` separating `diagGen` (`gcd(d, q - 1) = 2`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E
open GaloisGroups.E2E.Core
open GaloisGroups.E2E.Geometry (FrameC baseList addP mulP zeroP oneP cvec)

/-! ## 1. Computable Builders (outside `noncomputable section`) -/

/-- Scan `c = k - 1, …, 0` for a value where `Core.labResP` on `subsetProdSLP c (B idx)` succeeds.
Uncharged local steps: constructing `subsetProdSLP` and branching on `Option`. -/
def findSubsetC0LoopP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
    (B : Fin M → List (Fin f.natDegree)) : ℕ → GProg (Option ℕ)
  | 0 => pure none
  | k + 1 => do
    let res ← Core.labResP f a M (fun idx => subsetProdSLP (k : ℤ) (B idx))
    match res with
    | some _ => pure (some k)
    | none => findSubsetC0LoopP f a M B k

/-- Find `c₀ < M * M * f.natDegree + 1` making `idx ↦ slpVal ℓ (subsetProdSLP c₀ (B idx))` injective.
Uncharged local steps: arithmetic on `M * M * f.natDegree + 1`. -/
def findSubsetC0P (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
    (B : Fin M → List (Fin f.natDegree)) : GProg (Option ℕ) :=
  findSubsetC0LoopP f a M B (M * M * f.natDegree + 1)

/-- Explicit coset transversal `γ^b * frob^j * diag^i` (`b ∈ {0, 1}`, `j < e`, `i < gcd(d, q - 1)`)
for `T = PSL_d(q)` inside `A = PΓL_d(q).⟨γ⟩`. -/
def g3Cosets {n : ℕ} (m : G3Model n) : List (Perm (Fin n)) :=
  let g := Nat.gcd (m.kd + 3) (m.q - 1)
  (List.finRange g).flatMap fun i =>
    (List.finRange m.e).flatMap fun j =>
      [m.frobGen ^ j.1 * m.diagGen ^ i.1, m.γPerm * m.frobGen ^ j.1 * m.diagGen ^ i.1]

/-- `2 × 2` Plücker determinant `u_r * w_s - u_s * w_r` on the computed base-line field. -/
def det2Base {M kd : ℕ} [NeZero M] (Lb : Fin M → Fin M → Fin M → Bool) (F : FrameC M kd)
    (r s : Fin (kd + 3)) (u w : Fin (kd + 3) → Fin M) : Fin M :=
  addP Lb F (mulP Lb F (u r) (w s)) (negBase Lb F (mulP Lb F (u s) (w r)))

/-- Computable cross-ratio test `(A, B; C, D) = gPrim` on distinct collinear points of `PG(d - 1, q)`. -/
def isCrossRatioB {n : ℕ} (m : G3Model n) (A B C D : Fin m.M) : Bool :=
  haveI : NeZero m.M := ⟨Nat.ne_of_gt m.hM⟩
  if A == B || A == C || A == D || B == C || B == D || C == D then false
  else if !(m.linePG A B C && m.linePG A B D) then false
  else
    let vA := cvec m.linePG m.F A
    let vB := cvec m.linePG m.F B
    let vC := cvec m.linePG m.F C
    let vD := cvec m.linePG m.F D
    (List.finRange (m.kd + 3)).all fun r =>
      (List.finRange (m.kd + 3)).all fun s =>
        let lhs := mulP m.linePG m.F (det2Base m.linePG m.F r s vA vC) (det2Base m.linePG m.F r s vB vD)
        let rhs := mulP m.linePG m.F m.gPrim
          (mulP m.linePG m.F (det2Base m.linePG m.F r s vB vC) (det2Base m.linePG m.F r s vA vD))
        lhs == rhs

/-- Computable nodup list of all collinear 4-tuples `(A, B, C, D)` of cross-ratio `m.gPrim`. -/
def crossRatio4Tuples {n : ℕ} (m : G3Model n) : List (Fin 4 → Fin m.M) :=
  (List.finRange m.M).flatMap fun A =>
    (List.finRange m.M).flatMap fun B =>
      if A == B then []
      else
        let lineAB := (List.finRange m.M).filter fun X => m.linePG A B X
        lineAB.flatMap fun C =>
          lineAB.filterMap fun D =>
            if isCrossRatioB m A B C D then some ![A, B, C, D] else none

/-- Exhaustive list of all exponent 4-tuples `e : Fin 4 → Fin M`. -/
def all4Exps (M : ℕ) : List (Fin 4 → Fin M) :=
  (List.finRange M).flatMap fun e0 =>
    (List.finRange M).flatMap fun e1 =>
      (List.finRange M).flatMap fun e2 =>
        (List.finRange M).map fun e3 => ![e0, e1, e2, e3]

/-- Duality-separating power-sum difference `∑_P y_{inl P}^r - ∑_Q y_{inr Q}^r`. -/
def dualityPowerDiffE {n : ℕ} (m : G3Model n) (c₀ : ℤ) (r : Fin (2 * m.M)) : SExpr n :=
  SExpr.sub
    (SExpr.sumE ((List.finRange m.M).map fun P =>
      SExpr.powE (subsetProdE c₀ (m.B_all (inl2M m.M P))) r.1))
    (SExpr.sumE ((List.finRange m.M).map fun Q =>
      SExpr.powE (subsetProdE c₀ (m.B_all (inr2M m.M Q))) r.1))

/-- Frobenius-separating cross-ratio multilinear sum `∑_{u ∈ S} ∏_{t < 4} y_{inl (u t)}^{e t}`. -/
def crossRatioE {n : ℕ} (m : G3Model n) (c₀ : ℤ) (S : List (Fin 4 → Fin m.M))
    (e : Fin 4 → Fin m.M) : SExpr n :=
  SExpr.sumE (S.map fun u =>
    SExpr.prodE ((List.finRange 4).map fun t =>
      SExpr.powE (subsetProdE c₀ (m.B_all (inl2M m.M (u t)))) (e t).1))

/-- Diagonal-sign-separating Vandermonde product `∏_{P < Q} (y_{inl P} - y_{inl Q})` on `PG`. -/
def vandermondePGE {n : ℕ} (m : G3Model n) (c₀ : ℤ) : SExpr n :=
  let pairs := (List.finRange m.M).flatMap fun P =>
    (List.finRange m.M).filterMap fun Q => if P.1 < Q.1 then some (P, Q) else none
  SExpr.prodE (pairs.map fun pq =>
    SExpr.sub (subsetProdE c₀ (m.B_all (inl2M m.M pq.1)))
      (subsetProdE c₀ (m.B_all (inl2M m.M pq.2))))

/-- Complete `T`-invariant separating SLP basis for `A / T` (`gcd(d, q - 1) ≤ 2`). -/
def g3BaseSLPs {n : ℕ} (m : G3Model n) (c₀ : ℤ) : List (SLP n) :=
  let dualSLPs := (List.finRange (2 * m.M)).map fun r => (dualityPowerDiffE m c₀ r).toSLP
  let frobSLPs :=
    if 2 ≤ m.e then
      let S := crossRatio4Tuples m
      (all4Exps m.M).map fun e => (crossRatioE m c₀ S e).toSLP
    else []
  let diagSLPs :=
    if Nat.gcd (m.kd + 3) (m.q - 1) == 2 then [(vandermondePGE m c₀).toSLP] else []
  dualSLPs ++ frobSLPs ++ diagSLPs

/-! ## 2. Specifications, Evaluation Identities, and Size/Degree Bounds -/

noncomputable section OuterQRHFreeSLPsProofs

/-! ### `findSubsetC0P` specification and cost -/

private theorem run_findSubsetC0LoopP_eq_some {O : GOracle} (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
    (B : Fin M → List (Fin f.natDegree)) :
    ∀ k c, (findSubsetC0LoopP f a M B k).run O = some c →
      c < k ∧ ∃ H b, (Core.labResP f a M (fun idx => subsetProdSLP (c : ℤ) (B idx))).run O = some (H, b)
  | 0, _, h => by simp [findSubsetC0LoopP] at h
  | k + 1, c, h => by
    simp only [findSubsetC0LoopP, Prog.run_bind] at h
    rcases hr : (Core.labResP f a M (fun idx => subsetProdSLP (k : ℤ) (B idx))).run O with _ | ⟨H₀, b₀⟩
    · rw [hr] at h
      obtain ⟨hc, H, b, hres⟩ := run_findSubsetC0LoopP_eq_some f a M B k c h
      exact ⟨Nat.lt_trans hc (Nat.lt_succ_self k), H, b, hres⟩
    · rw [hr] at h; simp only [Prog.run_pure', Option.some.injEq] at h
      subst h; exact ⟨Nat.lt_succ_self k, H₀, b₀, hr⟩

private theorem run_findSubsetC0LoopP_isSome {O : GOracle} (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
    (B : Fin M → List (Fin f.natDegree)) :
    ∀ k : ℕ, (∃ c : ℕ, c < k ∧ ∃ H b,
        (Core.labResP f a M (fun idx => subsetProdSLP (c : ℤ) (B idx))).run O = some (H, b)) →
      ∃ c, (findSubsetC0LoopP f a M B k).run O = some c
  | 0, ⟨_, hc, _⟩ => by omega
  | k + 1, ⟨c, hc, H₀, b₀, hres⟩ => by
    simp only [findSubsetC0LoopP, Prog.run_bind]
    rcases hr : (Core.labResP f a M (fun idx => subsetProdSLP (k : ℤ) (B idx))).run O with _ | ⟨H₁, b₁⟩
    · dsimp only
      have hck : c < k := by
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hc) with hlt | rfl
        · exact hlt
        · rw [hr] at hres; cases hres
      exact run_findSubsetC0LoopP_isSome f a M B k ⟨c, hck, H₀, b₀, hres⟩
    · exact ⟨k, by simp [Prog.run_pure']⟩

theorem findSubsetC0P_lt {O : GOracle} (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
    (B : Fin M → List (Fin f.natDegree)) {c₀ : ℕ}
    (hrun : (findSubsetC0P f a M B).run O = some c₀) :
    c₀ < M * M * f.natDegree + 1 :=
  (run_findSubsetC0LoopP_eq_some f a M B _ c₀ hrun).1

theorem findSubsetC0P_sound {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (M : ℕ) (B : Fin M → List (Fin f.natDegree)) (hB : IsSubsetFamily (GalLab f ℓ) B)
    {c₀ : ℕ} (hrun : (findSubsetC0P f a M B).run O = some c₀) :
    c₀ < M * M * f.natDegree + 1 ∧
      Function.Injective (fun idx : Fin M => slpVal ℓ (subsetProdSLP (c₀ : ℤ) (B idx))) := by
  obtain ⟨hc, H, b, hres⟩ := run_findSubsetC0LoopP_eq_some f a M B _ c₀ hrun
  refine ⟨hc, ?_⟩
  have hspec := Core.labRes_spec hO hg M (fun idx => subsetProdSLP (c₀ : ℤ) (B idx))
    (subsetProd_stable ℓ hB (c₀ : ℤ))
  by_contra hnot
  have hnone := hspec.1.2 hnot
  rw [hnone] at hres; cases hres

theorem findSubsetC0P_complete {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (M : ℕ) (B : Fin M → List (Fin f.natDegree)) (hB : IsSubsetFamily (GalLab f ℓ) B) :
    ∃ c₀, (findSubsetC0P f a M B).run O = some c₀ := by
  obtain ⟨c, hc, hinj⟩ := exists_subsetProd_injective ℓ B hB.1
  have hspec := Core.labRes_spec hO hg M (fun idx => subsetProdSLP (c : ℤ) (B idx))
    (subsetProd_stable ℓ hB (c : ℤ))
  have hne : (Core.labResP f a M (fun idx => subsetProdSLP (c : ℤ) (B idx))).run O ≠ none :=
    fun h0 => hspec.1.1 h0 hinj
  obtain ⟨⟨H, b⟩, hres⟩ := Option.ne_none_iff_exists'.1 hne
  exact run_findSubsetC0LoopP_isSome f a M B _ ⟨c, hc, H, b, hres⟩

theorem findSubsetC0P_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ) (B : Fin M → List (Fin f.natDegree)),
      (findSubsetC0P f a M B).cost O ≤ K * (f.natDegree + inSize f a + M + 2) ^ K := by
  obtain ⟨Kl, hKl⟩ := Core.labRes_cost hO hA
  let Cfn : ℕ → ℕ := fun X => X * X * X + 1
  let Bfn : ℕ → ℕ := fun X => Cfn X * (Kl * (X + X + X + X * ((X + 1) * (Cfn X + 8)) + 2) ^ Kl)
  have hC : PolyB Cfn := polyB_add (polyB_mul (polyB_mul polyB_id polyB_id) polyB_id) (polyB_const 1)
  have hB : PolyB Bfn := polyB_mul hC (polyB_mul (polyB_const Kl) (polyB_pow
    (polyB_add (polyB_add (polyB_add (polyB_add polyB_id polyB_id) polyB_id)
      (polyB_mul polyB_id (polyB_mul (polyB_add polyB_id (polyB_const 1)) (polyB_add hC (polyB_const 8)))))
      (polyB_const 2)) Kl))
  obtain ⟨K, hK⟩ := hB
  refine ⟨K, fun f a M B => ?_⟩
  set X := f.natDegree + inSize f a + M
  refine le_trans ?_ (hK X)
  have hKmax : M * M * f.natDegree + 1 ≤ Cfn X := by
    have h1 : M * M ≤ X * X := Nat.mul_le_mul (by omega) (by omega)
    have h2 : M * M * f.natDegree ≤ X * X * X := Nat.mul_le_mul h1 (by omega)
    dsimp only [Cfn]; omega
  have hloop : ∀ k, k ≤ Cfn X →
      (findSubsetC0LoopP f a M B k).cost O ≤ k * (Kl * (X + X + X + X * ((X + 1) * (Cfn X + 8)) + 2) ^ Kl) := by
    intro k hk; induction k with
    | zero => simp [findSubsetC0LoopP]
    | succ k ih =>
      simp only [findSubsetC0LoopP, Prog.cost_bind]
      have hbit : bitLen (k : ℤ) ≤ Cfn X + 1 := by
        have := bitLen_le_natAbs_add_one (k : ℤ); simp at this; omega
      have hsum : ∑ idx : Fin M, slpMeasure (subsetProdSLP (k : ℤ) (B idx)) ≤ X * ((X + 1) * (Cfn X + 8)) := by
        calc ∑ idx : Fin M, slpMeasure (subsetProdSLP (k : ℤ) (B idx))
            ≤ ∑ _idx : Fin M, (f.natDegree + 1) * (bitLen (k : ℤ) + 7) :=
                Finset.sum_le_sum fun idx _ => slpMeasure_subsetProdSLP_le (k : ℤ) (B idx)
          _ = M * ((f.natDegree + 1) * (bitLen (k : ℤ) + 7)) := by simp
          _ ≤ X * ((X + 1) * (Cfn X + 8)) :=
              Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      have hc1 : (Core.labResP f a M (fun idx => subsetProdSLP (k : ℤ) (B idx))).cost O ≤
          Kl * (X + X + X + X * ((X + 1) * (Cfn X + 8)) + 2) ^ Kl :=
        (hKl f a M _).2.trans (Nat.mul_le_mul_left Kl (Nat.pow_le_pow_left (by omega) Kl))
      cases (Core.labResP f a M (fun idx => subsetProdSLP (k : ℤ) (B idx))).run O with
      | some _ =>
        simp only [Prog.cost_pure', add_zero]
        exact hc1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))
      | none =>
        have hc2 := ih (by omega)
        calc _ ≤ Kl * (X + X + X + X * ((X + 1) * (Cfn X + 8)) + 2) ^ Kl +
              k * (Kl * (X + X + X + X * ((X + 1) * (Cfn X + 8)) + 2) ^ Kl) := Nat.add_le_add hc1 hc2
          _ = (k + 1) * (Kl * (X + X + X + X * ((X + 1) * (Cfn X + 8)) + 2) ^ Kl) := by ring
  exact (hloop _ hKmax).trans (Nat.mul_le_mul_right _ hKmax)

/-! ### List lengths, membership, and `Nodup` -/

theorem length_g3Cosets {n : ℕ} (m : G3Model n) :
    (g3Cosets m).length = 2 * m.e * Nat.gcd (m.kd + 3) (m.q - 1) := by
  unfold g3Cosets
  simp only [List.length_flatMap, List.length_cons, List.length_nil, Nat.zero_add,
    List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
  ring

theorem length_all4Exps (M : ℕ) : (all4Exps M).length = M ^ 4 := by
  unfold all4Exps
  simp only [List.length_flatMap, List.length_map, List.map_const', List.sum_replicate,
    List.length_finRange, smul_eq_mul]
  ring

theorem mem_all4Exps {M : ℕ} (e : Fin 4 → Fin M) : e ∈ all4Exps M := by
  unfold all4Exps
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  refine ⟨e 0, e 1, e 2, e 3, ?_⟩
  ext t; fin_cases t <;> rfl

theorem mem_crossRatio4Tuples {n : ℕ} (m : G3Model n) (u : Fin 4 → Fin m.M) :
    u ∈ crossRatio4Tuples m ↔ isCrossRatioB m (u 0) (u 1) (u 2) (u 3) = true := by
  unfold crossRatio4Tuples
  simp only [List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨A, B, hAB⟩
    split_ifs at hAB with hEq
    · cases hAB
    · simp only [List.mem_flatMap, List.mem_filterMap, List.mem_filter, List.mem_finRange, true_and] at hAB
      obtain ⟨C, -, D, -, hCD⟩ := hAB
      split_ifs at hCD with hcr
      obtain ⟨rfl⟩ := Option.some.inj hCD
      simpa using hcr
  · intro hcr
    have hABne : u 0 ≠ u 1 := by
      unfold isCrossRatioB at hcr; dsimp only at hcr
      intro h; simp [h] at hcr
    have hlines : m.linePG (u 0) (u 1) (u 2) = true ∧ m.linePG (u 0) (u 1) (u 3) = true := by
      unfold isCrossRatioB at hcr; dsimp only at hcr
      split_ifs at hcr with h1 h2
      simp only [Bool.not_eq_true', Bool.eq_false_iff, not_not, Bool.and_eq_true] at h2
      exact h2
    refine ⟨u 0, u 1, ?_⟩
    rw [ite_eq_right (by simpa [beq_iff_eq] using hABne)]
    simp only [List.mem_flatMap, List.mem_filterMap, List.mem_filter, List.mem_finRange, true_and]
    refine ⟨u 2, hlines.1, u 3, hlines.2, ?_⟩
    rw [ite_eq_left hcr]; congr 1; ext t; fin_cases t <;> rfl

theorem nodup_crossRatio4Tuples {n : ℕ} (m : G3Model n) : (crossRatio4Tuples m).Nodup := by
  unfold crossRatio4Tuples
  refine List.nodup_flatMap.2 ⟨fun A _ => ?_, ?_⟩
  · refine List.nodup_flatMap.2 ⟨fun B _ => ?_, ?_⟩
    · split_ifs with hAB
      · exact List.nodup_nil
      · refine List.nodup_flatMap.2 ⟨fun C _ => ?_, ?_⟩
        · refine List.Nodup.filterMap (fun D₁ D₂ u hu1 hu2 => ?_)
            ((List.nodup_finRange m.M).filter _)
          simp only [Option.mem_def] at hu1 hu2
          split_ifs at hu1; split_ifs at hu2
          have := congrFun (Option.some.inj (hu1.trans hu2.symm)) 3
          simpa using this
        · refine ((List.nodup_finRange m.M).filter _).pairwise_of_forall_ne fun C₁ _ C₂ _ hne => ?_
          intro u hu1 hu2
          simp only [List.mem_filterMap] at hu1 hu2
          obtain ⟨D₁, -, h1⟩ := hu1; obtain ⟨D₂, -, h2⟩ := hu2
          split_ifs at h1; split_ifs at h2
          have := congrFun (Option.some.inj (h1.trans h2.symm)) 2
          exact hne (by simpa using this)
    · refine (List.nodup_finRange m.M).pairwise_of_forall_ne fun B₁ _ B₂ _ hne => ?_
      intro u hu1 hu2
      dsimp only at hu1 hu2
      split_ifs at hu1
      · cases hu1
      · split_ifs at hu2
        · cases hu2
        · simp only [List.mem_flatMap, List.mem_filterMap] at hu1 hu2
          obtain ⟨C₁, -, D₁, -, h1⟩ := hu1; obtain ⟨C₂, -, D₂, -, h2⟩ := hu2
          split_ifs at h1; split_ifs at h2
          have := congrFun (Option.some.inj (h1.trans h2.symm)) 1
          exact hne (by simpa using this)
  · refine (List.nodup_finRange m.M).pairwise_of_forall_ne fun A₁ _ A₂ _ hne => ?_
    intro u hu1 hu2
    simp only [List.mem_flatMap] at hu1 hu2
    obtain ⟨B₁, -, h1⟩ := hu1; obtain ⟨B₂, -, h2⟩ := hu2
    split_ifs at h1
    · cases h1
    · split_ifs at h2
      · cases h2
      · simp only [List.mem_flatMap, List.mem_filterMap] at h1 h2
        obtain ⟨C₁, -, D₁, -, h1'⟩ := h1; obtain ⟨C₂, -, D₂, -, h2'⟩ := h2
        split_ifs at h1'; split_ifs at h2'
        have := congrFun (Option.some.inj (h1'.trans h2'.symm)) 0
        exact hne (by simpa using this)

theorem length_crossRatio4Tuples_le {n : ℕ} (m : G3Model n) :
    (crossRatio4Tuples m).length ≤ m.M ^ 4 := by
  have hlen := (nodup_crossRatio4Tuples m).length_le_card
  have hcard : Fintype.card (Fin 4 → Fin m.M) = m.M ^ 4 := by simp
  omega

/-! ### Evaluation identities (valid for ALL `x : Fin n → ℂ`) -/

/-- Relabeling `subsetProdSLP c (B k)` by `π ∈ G` evaluates identically to `subsetProdSLP c (B (σ k))`
at EVERY vector `x : Fin n → ℂ`. -/
theorem eval_relabel_subsetProdSLP_all {n M : ℕ} {G : Subgroup (Perm (Fin n))}
    {B : Fin M → List (Fin n)} (hB : IsSubsetFamily G B) {π : Perm (Fin n)} (hπ : π ∈ G)
    (c : ℤ) (k : Fin M) (x : Fin n → ℂ) :
    ((subsetProdSLP c (B k)).relabel π).eval x =
      (subsetProdSLP c (B (permOnSubsetFamily B π k))).eval x := by
  rw [eval_relabel_eq, eval_subsetProdSLP, eval_subsetProdSLP, ← permOnSubsetFamily_apply hB hπ k,
    Finset.prod_map]
  rfl

theorem eval_dualityPowerDiffE {n : ℕ} (m : G3Model n) (c₀ : ℤ) (r : Fin (2 * m.M))
    (x : Fin n → ℂ) :
    (dualityPowerDiffE m c₀ r).toSLP.eval x =
      (∑ P : Fin m.M, ((subsetProdSLP c₀ (m.B_all (inl2M m.M P))).eval x) ^ r.1) -
      (∑ Q : Fin m.M, ((subsetProdSLP c₀ (m.B_all (inr2M m.M Q))).eval x) ^ r.1) := by
  unfold dualityPowerDiffE
  rw [SExpr.eval_toSLP]
  simp only [SExpr.eval, SExpr.eval_sumE, List.map_map]
  congr 1
  · rw [← List.ofFn_eq_map, List.sum_ofFn]
    refine Finset.sum_congr rfl fun P _ => ?_
    dsimp only [Function.comp_def]; rw [SExpr.eval_powE, ← SExpr.eval_toSLP]; rfl
  · rw [← List.ofFn_eq_map, List.sum_ofFn]
    refine Finset.sum_congr rfl fun Q _ => ?_
    dsimp only [Function.comp_def]; rw [SExpr.eval_powE, ← SExpr.eval_toSLP]; rfl

theorem eval_crossRatioE {n : ℕ} (m : G3Model n) (c₀ : ℤ) {S : List (Fin 4 → Fin m.M)}
    (hnd : S.Nodup) (e : Fin 4 → Fin m.M) (x : Fin n → ℂ) :
    (crossRatioE m c₀ S e).toSLP.eval x =
      ∑ u ∈ S.toFinset, ∏ t : Fin 4,
        ((subsetProdSLP c₀ (m.B_all (inl2M m.M (u t)))).eval x) ^ (e t).1 := by
  unfold crossRatioE
  rw [SExpr.eval_toSLP, SExpr.eval_sumE, List.map_map, ← List.sum_toFinset _ hnd]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Function.comp_def, SExpr.eval_prodE, List.map_map]
  rw [← List.ofFn_eq_map, List.prod_ofFn]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [SExpr.eval_powE, ← SExpr.eval_toSLP]; rfl

theorem eval_vandermondePGE {n : ℕ} (m : G3Model n) (c₀ : ℤ) (x : Fin n → ℂ) :
    (vandermondePGE m c₀).toSLP.eval x =
      ∏ P : Fin m.M, ∏ Q ∈ Finset.Ioi P,
        ((subsetProdSLP c₀ (m.B_all (inl2M m.M P))).eval x -
         (subsetProdSLP c₀ (m.B_all (inl2M m.M Q))).eval x) := by
  unfold vandermondePGE
  rw [SExpr.eval_toSLP, SExpr.eval_prodE, List.map_map]
  set f : Fin m.M × Fin m.M → ℂ := fun pq =>
    (subsetProdSLP c₀ (m.B_all (inl2M m.M pq.1))).eval x -
    (subsetProdSLP c₀ (m.B_all (inl2M m.M pq.2))).eval x
  have hmap : ∀ l : List (Fin m.M × Fin m.M),
      (l.map ((SExpr.eval x) ∘ fun pq => SExpr.sub (subsetProdE c₀ (m.B_all (inl2M m.M pq.1)))
        (subsetProdE c₀ (m.B_all (inl2M m.M pq.2))))).prod = (l.map f).prod := fun l => by
    congr 1; refine List.map_congr_left fun pq _ => ?_
    simp only [Function.comp_def, SExpr.eval, f, ← SExpr.eval_toSLP]; rfl
  rw [hmap, List.map_flatMap, List.flatMap, List.prod_flatten, List.map_map, ← List.ofFn_eq_map, List.prod_ofFn]
  refine Finset.prod_congr rfl fun P _ => ?_
  simp only [Function.comp_def]
  have hfilt : ((List.finRange m.M).filterMap fun Q => if P.1 < Q.1 then some (P, Q) else none) =
      ((List.finRange m.M).filter fun Q => decide (P.1 < Q.1)).map (Prod.mk P) := by
    induction List.finRange m.M with
    | nil => rfl
    | cons Q rest ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      by_cases h : P.1 < Q.1
      · simp only [h, ↓reduceIte, decide_true, List.map_cons, ih]
      · simp only [h, ↓reduceIte, decide_false, Bool.false_eq_true, ih]
  rw [hfilt, List.map_map]
  have hnd : ((List.finRange m.M).filter fun Q => decide (P.1 < Q.1)).Nodup :=
    (List.nodup_finRange m.M).filter _
  rw [← List.prod_toFinset _ hnd]
  have hset : ((List.finRange m.M).filter fun Q => decide (P.1 < Q.1)).toFinset = Finset.Ioi P := by
    ext Q; simp [Finset.mem_Ioi]
  rw [hset]; rfl

/-! ### Polynomial size & degree bounds for `g3BaseSLPs` -/

private theorem subsetProdE_bounds {n : ℕ} (c : ℤ) (S : List (Fin n)) :
    (subsetProdE c S).nodes ≤ 4 * n + 1 ∧
    (subsetProdE c S).cbits ≤ n * bitLen c + 2 ∧
    (subsetProdE c S).tdeg ≤ 2 * n + 1 := by
  have hlen : (normSubset S).length ≤ n := length_normSubset_le S
  set L := (normSubset S).map fun i => SExpr.sub (SExpr.const c) (SExpr.var i)
  have hLlen : L.length = (normSubset S).length := List.length_map _
  refine ⟨?_, ?_, ?_⟩
  · rw [subsetProdE, SExpr.nodes_prodE]
    have hsum := SExpr.sum_map_le L (fun e => e.nodes + 1) 4 fun e he => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 he; simp [SExpr.nodes]
    rw [hLlen] at hsum; nlinarith
  · rw [subsetProdE, SExpr.cbits_prodE]
    have hsum := SExpr.sum_map_le L SExpr.cbits (bitLen c) fun e he => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 he; simp [SExpr.cbits]
    rw [hLlen] at hsum; nlinarith
  · rw [subsetProdE, SExpr.tdeg_prodE]
    have hsum := SExpr.sum_map_le L SExpr.tdeg 2 fun e he => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 he; simp [SExpr.tdeg]
    rw [hLlen] at hsum; nlinarith

theorem g3BaseSLPs_bounds {n : ℕ} (m : G3Model n) (c₀ : ℤ) (h3M : 3 * m.M ≤ n) :
    (g3BaseSLPs m c₀).length ≤ n ^ 4 + 2 * n + 1 ∧
    ∀ P ∈ g3BaseSLPs m c₀,
      P.size ≤ 100 * (n + 2) ^ 7 * (bitLen c₀ + 2) ∧
      P.deg ≤ 100 * (n + 2) ^ 5 := by
  have hMn : m.M ≤ n := by omega
  have hlen : (g3BaseSLPs m c₀).length ≤ n ^ 4 + 2 * n + 1 := by
    unfold g3BaseSLPs
    simp only [List.length_append, List.length_map, List.length_finRange]
    have h1 : (if 2 ≤ m.e then ((all4Exps m.M).map fun e => (crossRatioE m c₀ (crossRatio4Tuples m) e).toSLP) else []).length ≤ n ^ 4 := by
      split_ifs
      · rw [List.length_map, length_all4Exps]; exact Nat.pow_le_pow_left hMn 4
      · simp
    have h2 : (if (Nat.gcd (m.kd + 3) (m.q - 1) == 2) = true then [(vandermondePGE m c₀).toSLP] else []).length ≤ 1 := by
      split_ifs <;> simp
    omega
  refine ⟨hlen, fun P hP => ?_⟩
  unfold g3BaseSLPs at hP
  simp only [List.mem_append] at hP
  have hpow_b : ∀ (S : List (Fin n)) (r : ℕ), r ≤ n →
      (SExpr.powE (subsetProdE c₀ S) r).nodes ≤ 5 * (n + 1) ^ 2 ∧
      (SExpr.powE (subsetProdE c₀ S) r).cbits ≤ (n + 1) ^ 2 * (bitLen c₀ + 2) + 2 ∧
      (SExpr.powE (subsetProdE c₀ S) r).tdeg ≤ 3 * (n + 1) ^ 2 := fun S r hr => by
    obtain ⟨hn, hc, hd⟩ := subsetProdE_bounds c₀ S
    rw [SExpr.nodes_powE, SExpr.cbits_powE, SExpr.tdeg_powE]
    have h1 : bitLen 1 ≤ 2 := by decide
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  rcases hP with (hDual | hFrob) | hDiag
  · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hDual
    have hr : r.1 ≤ n := by omega
    have hsum_b : ∀ (f : Fin m.M → Fin (2 * m.M)),
        let E := SExpr.sumE ((List.finRange m.M).map fun P => SExpr.powE (subsetProdE c₀ (m.B_all (f P))) r.1)
        E.nodes ≤ 6 * (n + 1) ^ 3 ∧
        E.cbits ≤ (n + 1) ^ 3 * (bitLen c₀ + 2) + 2 * (n + 1) + 1 ∧
        E.tdeg ≤ 3 * (n + 1) ^ 2 + n + 1 := fun f => by
      dsimp only
      set L := (List.finRange m.M).map fun P => SExpr.powE (subsetProdE c₀ (m.B_all (f P))) r.1
      have hLlen : L.length = m.M := by simp [L]
      refine ⟨?_, ?_, ?_⟩
      · rw [SExpr.nodes_sumE]
        have hs := SExpr.sum_map_le L (fun e : SExpr n => e.nodes + 1) (5 * (n + 1) ^ 2 + 1) fun e he => by
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 he; have := (hpow_b (m.B_all (f j)) r.1 hr).1; omega
        rw [hLlen] at hs; nlinarith
      · rw [SExpr.cbits_sumE]
        have hs := SExpr.sum_map_le L SExpr.cbits ((n + 1) ^ 2 * (bitLen c₀ + 2) + 2) fun e he => by
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 he; exact (hpow_b (m.B_all (f j)) r.1 hr).2.1
        rw [hLlen] at hs
        have hmul : m.M * ((n + 1) ^ 2 * (bitLen c₀ + 2) + 2) ≤
            (n + 1) * ((n + 1) ^ 2 * (bitLen c₀ + 2) + 2) := Nat.mul_le_mul_right _ (by omega)
        have hring : (n + 1) * ((n + 1) ^ 2 * (bitLen c₀ + 2) + 2) =
            (n + 1) ^ 3 * (bitLen c₀ + 2) + 2 * (n + 1) := by ring
        omega
      · have hs := SExpr.tdeg_sumE_le L (3 * (n + 1) ^ 2) fun e he => by
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 he; exact (hpow_b (m.B_all (f j)) r.1 hr).2.2
        rw [hLlen] at hs; omega
    obtain ⟨hn1, hc1, hd1⟩ := hsum_b (inl2M m.M)
    obtain ⟨hn2, hc2, hd2⟩ := hsum_b (inr2M m.M)
    refine ⟨?_, ?_⟩
    · rw [SExpr.size_toSLP]; unfold dualityPowerDiffE; simp only [SExpr.nodes, SExpr.cbits]
      have hp3 : (n + 1) ^ 3 ≤ (n + 2) ^ 7 :=
        (Nat.pow_le_pow_left (by omega : n + 1 ≤ n + 2) 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have h1_7 : 1 ≤ (n + 2) ^ 7 := Nat.one_le_pow _ _ (by omega)
      have hn7 : n + 1 ≤ (n + 2) ^ 7 :=
        (by omega : n + 1 ≤ n + 2).trans (Nat.le_self_pow (by norm_num) (n + 2))
      nlinarith
    · refine (SExpr.deg_toSLP_le _).trans ?_
      unfold dualityPowerDiffE; simp only [SExpr.tdeg]
      have hp2 : (n + 1) ^ 2 ≤ (n + 2) ^ 5 :=
        (Nat.pow_le_pow_left (by omega : n + 1 ≤ n + 2) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have hn5 : n ≤ (n + 2) ^ 5 :=
        (by omega : n ≤ n + 2).trans (Nat.le_self_pow (by norm_num) (n + 2))
      have h1_5 : 1 ≤ (n + 2) ^ 5 := Nat.one_le_pow _ _ (by omega)
      omega
  · split_ifs at hFrob with he2
    · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hFrob
      set S := crossRatio4Tuples m
      have hSlen : S.length ≤ n ^ 4 := (length_crossRatio4Tuples_le m).trans (Nat.pow_le_pow_left hMn 4)
      have hterm : ∀ u ∈ S,
          let T := SExpr.prodE ((List.finRange 4).map fun t => SExpr.powE (subsetProdE c₀ (m.B_all (inl2M m.M (u t)))) (e t).1)
          T.nodes ≤ 25 * (n + 1) ^ 2 ∧
          T.cbits ≤ 5 * (n + 1) ^ 2 * (bitLen c₀ + 2) + 10 ∧
          T.tdeg ≤ 13 * (n + 1) ^ 2 := fun u _ => by
        dsimp only
        set L4 := (List.finRange 4).map fun t => SExpr.powE (subsetProdE c₀ (m.B_all (inl2M m.M (u t)))) (e t).1
        have hL4len : L4.length = 4 := by simp [L4]
        refine ⟨?_, ?_, ?_⟩
        · rw [SExpr.nodes_prodE]
          have hs := SExpr.sum_map_le L4 (fun x : SExpr n => x.nodes + 1) (5 * (n + 1) ^ 2 + 1) fun x hx => by
            obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
            have het : (e t).1 ≤ n := by have := (e t).2; omega
            have := (hpow_b (m.B_all (inl2M m.M (u t))) (e t).1 het).1; omega
          rw [hL4len] at hs; nlinarith
        · rw [SExpr.cbits_prodE]
          have hs := SExpr.sum_map_le L4 SExpr.cbits ((n + 1) ^ 2 * (bitLen c₀ + 2) + 2) fun x hx => by
            obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
            have het : (e t).1 ≤ n := by have := (e t).2; omega
            exact (hpow_b (m.B_all (inl2M m.M (u t))) (e t).1 het).2.1
          rw [hL4len] at hs; nlinarith
        · rw [SExpr.tdeg_prodE]
          have hs := SExpr.sum_map_le L4 SExpr.tdeg (3 * (n + 1) ^ 2) fun x hx => by
            obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
            have het : (e t).1 ≤ n := by have := (e t).2; omega
            exact (hpow_b (m.B_all (inl2M m.M (u t))) (e t).1 het).2.2
          rw [hL4len] at hs; nlinarith
      refine ⟨?_, ?_⟩
      · rw [SExpr.size_toSLP]; unfold crossRatioE
        rw [SExpr.nodes_sumE, SExpr.cbits_sumE]
        set LS := S.map fun u => SExpr.prodE ((List.finRange 4).map fun t =>
          SExpr.powE (subsetProdE c₀ (m.B_all (inl2M m.M (u t)))) (e t).1)
        have hn := SExpr.sum_map_le LS (fun x : SExpr n => x.nodes + 1) (25 * (n + 1) ^ 2 + 1) fun x hx => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx; have := (hterm u hu).1; omega
        have hc := SExpr.sum_map_le LS SExpr.cbits (5 * (n + 1) ^ 2 * (bitLen c₀ + 2) + 10) fun x hx => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx; exact (hterm u hu).2.1
        have hLS : LS.length = S.length := List.length_map _
        rw [hLS] at hn hc
        have hS1 : S.length ≤ (n + 2) ^ 4 := hSlen.trans (Nat.pow_le_pow_left (by omega) 4)
        have h12 : (n + 1) ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have h6 : (n + 2) ^ 4 * (n + 2) ^ 2 ≤ (n + 2) ^ 7 := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
        have h47 : (n + 2) ^ 4 ≤ (n + 2) ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
        have hS2 : S.length * (n + 1) ^ 2 ≤ (n + 2) ^ 7 := (Nat.mul_le_mul hS1 h12).trans h6
        have h1_7 : 1 ≤ (n + 2) ^ 7 := Nat.one_le_pow _ _ (by omega)
        have hbc1 : 1 ≤ bitLen c₀ + 2 := by omega
        nlinarith
      · refine (SExpr.deg_toSLP_le _).trans ?_
        unfold crossRatioE
        set LS := S.map fun u => SExpr.prodE ((List.finRange 4).map fun t =>
          SExpr.powE (subsetProdE c₀ (m.B_all (inl2M m.M (u t)))) (e t).1)
        have hd := SExpr.tdeg_sumE_le LS (13 * (n + 1) ^ 2) fun x hx => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx; exact (hterm u hu).2.2
        have hLS : LS.length = S.length := List.length_map _
        rw [hLS] at hd
        have h45 : n ^ 4 ≤ (n + 2) ^ 5 :=
          (Nat.pow_le_pow_left (by omega : n ≤ n + 2) 4).trans (Nat.pow_le_pow_right (by omega) (by omega))
        have h25 : (n + 1) ^ 2 ≤ (n + 2) ^ 5 :=
          (Nat.pow_le_pow_left (by omega : n + 1 ≤ n + 2) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
        have h1_5 : 1 ≤ (n + 2) ^ 5 := Nat.one_le_pow _ _ (by omega)
        omega
    · simp at hFrob
  · split_ifs at hDiag with hg2
    · obtain rfl := List.mem_singleton.1 hDiag
      set pairs : List (Fin m.M × Fin m.M) := (List.finRange m.M).flatMap fun P =>
        (List.finRange m.M).filterMap fun Q => if P.1 < Q.1 then some (P, Q) else none
      have hplen : pairs.length ≤ n ^ 2 := by
        have h1 : pairs.length ≤ m.M * m.M := by
          dsimp only [pairs]; rw [List.length_flatMap]
          have hle : ∀ P ∈ List.finRange m.M,
              ((List.finRange m.M).filterMap fun Q => if P.1 < Q.1 then some (P, Q) else none).length ≤ m.M :=
            fun P _ => (List.length_filterMap_le _ _).trans (by simp)
          have hsum := SExpr.sum_map_le (List.finRange m.M)
            (fun P => ((List.finRange m.M).filterMap fun Q => if P.1 < Q.1 then some (P, Q) else none).length) m.M hle
          simpa using hsum
        exact h1.trans (by rw [sq]; exact Nat.mul_le_mul hMn hMn)
      set LP : List (SExpr n) := pairs.map fun pq =>
        SExpr.sub (subsetProdE c₀ (m.B_all (inl2M m.M pq.1))) (subsetProdE c₀ (m.B_all (inl2M m.M pq.2)))
      have hLP : LP.length = pairs.length := List.length_map _
      refine ⟨?_, ?_⟩
      · rw [SExpr.size_toSLP]; unfold vandermondePGE; rw [SExpr.nodes_prodE, SExpr.cbits_prodE]
        have hn := SExpr.sum_map_le LP (fun e : SExpr n => e.nodes + 1) (8 * n + 4) fun e he => by
          obtain ⟨pq, -, rfl⟩ := List.mem_map.1 he
          have h1 := (subsetProdE_bounds c₀ (m.B_all (inl2M m.M pq.1))).1
          have h2 := (subsetProdE_bounds c₀ (m.B_all (inl2M m.M pq.2))).1
          simp only [SExpr.nodes]; omega
        have hc := SExpr.sum_map_le LP SExpr.cbits (2 * n * bitLen c₀ + 4) fun e he => by
          obtain ⟨pq, -, rfl⟩ := List.mem_map.1 he
          have h1 := (subsetProdE_bounds c₀ (m.B_all (inl2M m.M pq.1))).2.1
          have h2 := (subsetProdE_bounds c₀ (m.B_all (inl2M m.M pq.2))).2.1
          simp only [SExpr.cbits]; linarith
        rw [hLP] at hn hc
        have h37 : n ^ 2 * (n + 2) ≤ (n + 2) ^ 7 := by
          have h22 : n ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          calc n ^ 2 * (n + 2) ≤ (n + 2) ^ 2 * (n + 2) := Nat.mul_le_mul_right _ h22
            _ = (n + 2) ^ 3 := by ring
            _ ≤ (n + 2) ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
        have h27 : n ^ 2 ≤ (n + 2) ^ 7 :=
          (Nat.pow_le_pow_left (by omega : n ≤ n + 2) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
        have h1_7 : 1 ≤ (n + 2) ^ 7 := Nat.one_le_pow _ _ (by omega)
        have hbc1 : 1 ≤ bitLen c₀ + 2 := by omega
        have hn_le : pairs.length * (8 * n + 4) ≤ 8 * (n + 2) ^ 7 := by
          have h8 : pairs.length * (8 * n + 4) ≤ n ^ 2 * (8 * (n + 2)) :=
            Nat.mul_le_mul hplen (by omega)
          have : n ^ 2 * (8 * (n + 2)) = 8 * (n ^ 2 * (n + 2)) := by ring
          omega
        have hc_le : pairs.length * (2 * n * bitLen c₀ + 4) ≤ 4 * (n + 2) ^ 7 * (bitLen c₀ + 2) := by
          have h1 : pairs.length * (2 * n * bitLen c₀ + 4) ≤ n ^ 2 * (2 * (n + 2) * (bitLen c₀ + 2)) := by
            refine Nat.mul_le_mul hplen ?_
            have : 2 * (n + 2) * (bitLen c₀ + 2) = 2 * n * bitLen c₀ + 4 * n + 4 * bitLen c₀ + 8 := by ring
            omega
          have h2 : n ^ 2 * (2 * (n + 2) * (bitLen c₀ + 2)) = 2 * (n ^ 2 * (n + 2)) * (bitLen c₀ + 2) := by ring
          nlinarith
        change (LP.map fun e => e.nodes + 1).sum + 1 + ((LP.map SExpr.cbits).sum + 2) ≤ _
        nlinarith
      · refine (SExpr.deg_toSLP_le _).trans ?_
        unfold vandermondePGE; rw [SExpr.tdeg_prodE]
        have hd := SExpr.sum_map_le LP SExpr.tdeg (2 * n + 2) fun e he => by
          obtain ⟨pq, -, rfl⟩ := List.mem_map.1 he
          have h1 := (subsetProdE_bounds c₀ (m.B_all (inl2M m.M pq.1))).2.2
          have h2 := (subsetProdE_bounds c₀ (m.B_all (inl2M m.M pq.2))).2.2
          simp only [SExpr.tdeg]; omega
        rw [hLP] at hd
        have h35 : n ^ 2 * (2 * n + 2) ≤ 2 * (n + 2) ^ 5 := by
          have h22 : n ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          calc n ^ 2 * (2 * n + 2) ≤ (n + 2) ^ 2 * (2 * (n + 2)) := Nat.mul_le_mul h22 (by omega)
            _ = 2 * (n + 2) ^ 3 := by ring
            _ ≤ 2 * (n + 2) ^ 5 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by omega))
        have h1_5 : 1 ≤ (n + 2) ^ 5 := Nat.one_le_pow _ _ (by omega)
        change (LP.map SExpr.tdeg).sum + 1 ≤ _
        nlinarith
    · simp at hDiag

end OuterQRHFreeSLPsProofs

end GaloisGroups.E2E.Primitive
