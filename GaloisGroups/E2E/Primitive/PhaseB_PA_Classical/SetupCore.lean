import GaloisGroups.Subdirect
import GaloisGroups.E2E.Primitive.Spec
import GaloisGroups.E2E.Primitive.LiteratureExt
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.ClassicalCert
import GaloisGroups.E2E.Primitive.ClassicalCertPart4
import GaloisGroups.E2E.Primitive.CartProdCore
import GaloisGroups.E2E.Primitive.CartProdCore.CoordTower
import GaloisGroups.E2E.Primitive.OuterShared.TschirnhausBase

set_option autoImplicit false

/-!
# Shared Product-Action Classical Setup (`PhaseB_PA_Classical.SetupCore`)

Tier 0 algebraic and algorithmic foundation for `PhaseB_PA_Classical`:
1. Computable Landau fiber cutoff `paThmB1CutP` at `cand.m ^ 10` (`(m ^ 10) ^ l = n ^ 10`),
   1-point-stabilizer pairwise linking partition `paLinkingIrredTestP`, and ordered asymmetric
   collinear 4-tuple cross-ratio invariant builder `paCrossRatioInvP`.
2. Quantitative dimension bound `d_ge_nine_of_card_gt_pow10`: across `PSL`, `PSp`, `PSU`, `PΩ`,
   `|H| > m ^ 10` forces `9 ≤ d` (and `5 ≤ m₀` for even `d = 2 * m₀`).
3. Soundness, completeness, and uniform `PolyB` cost bounds for all Tier 0 routines.
4. `pa_socle_of_classical_comp`: certifies `baseGroup T l = soc(G')` from
   `BaddeleyPraegerSchneider2004`, `LiebeckPraegerSaxl1990`, `KohlOutBound`, and `9 ≤ d`.
-/

namespace GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

open Polynomial Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CartProdCore

open scoped LinearAlgebra.Projectivization Pointwise commutatorElement

/-! ## Section 1: Computable Definitions -/
section ComputableDefs

/-- Landau fiber cutoff at `cand.m ^ 10` on coordinate `c₀ = 0` of a coordinate-tower base `td`.
Uncharged local steps: relabelling returned permutations via `finCongr` (charged via `stepsLinP`). -/
def paThmB1CutP (f : ℤ[X]) (_a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree)
    (td : CoordTowerData f.natDegree cand) : GProg (Option (List (Perm (Fin cand.m)))) := do
  let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
  if hlen : (td.sliceApprox c₀).length = cand.m then
    match ← landauLabRelP (td.baseNF c₀) (td.slicePoly c₀) (td.sliceApprox c₀) (cand.m ^ 10) with
    | none => pure none
    | some gens => do
      let gens' := gens.take (cand.m ^ 10)
      stepsLinP (cand.m ^ 10 * (cand.m + 1) + 1)
      pure (some (gens'.map (finCongr hlen).permCongr))
  else pure none

/-- Enumeration of pairs of coordinate-block points `(Fin l × Fin m) × (Fin l × Fin m)`. -/
def coordPairEnum {n : ℕ} (cand : CartProdCand n) :
    Fin ((cand.l * cand.m) * (cand.l * cand.m)) ≃ (Fin cand.l × Fin cand.m) × (Fin cand.l × Fin cand.m) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (coordBlockEnum cand) (coordBlockEnum cand))

/-- Separating linear combination `θ_{c₁, x₁} + λ · θ_{c₂, x₂}` on pairs of fiber points. -/
def coordPairE {n : ℕ} (cand : CartProdCand n) (c₀ : ℤ) (lam : ℕ)
    (pq : (Fin cand.l × Fin cand.m) × (Fin cand.l × Fin cand.m)) : SExpr n :=
  SExpr.add (coordFiberE cand c₀ pq.1.1 pq.1.2) (SExpr.mul (.const (lam : ℤ)) (coordFiberE cand c₀ pq.2.1 pq.2.2))

/-- Compiled `SLP n` for `coordPairE`. -/
def coordPairSLP {n : ℕ} (cand : CartProdCand n) (c₀ : ℤ) (lam : ℕ)
    (pq : (Fin cand.l × Fin cand.m) × (Fin cand.l × Fin cand.m)) : SLP n := (coordPairE cand c₀ lam pq).toSLP

/-- Boolean check whether filtered 1-point-stabilizer orbits on `Fin m` are intransitive. -/
def pairFiberIntrans {m : ℕ} (x₀ : Fin m) (orbs : List (List (Fin m))) : Bool :=
  !((List.finRange m).all fun y => orbs.any fun o => decide (x₀ ∈ o ∧ y ∈ o))

/-- Adjacency matrix data for the 1-point-stabilizer linking graph on `Fin cand.l`. -/
def paLinkGraphData {n : ℕ} (cand : CartProdCand n) (x₀ : Fin cand.m)
    (rawOrbs : List (List (Fin ((cand.l * cand.m) * (cand.l * cand.m))))) : GraphData :=
  ⟨cand.l, fun c₁ c₂ => pairFiberIntrans x₀ (filterFinOrbs (coordPairEnum cand)
    (fun pq => decide (pq.1 = (c₁, x₀) ∧ pq.2.1 = c₂)) (fun pq => pq.2.2) rawOrbs)⟩

/-- Typed wrapper invoking `PolyTools.graphComponentsP` on `paLinkGraphData`. -/
def paLinkCompsP {n : ℕ} (cand : CartProdCand n) (x₀ : Fin cand.m)
    (rawOrbs : List (List (Fin ((cand.l * cand.m) * (cand.l * cand.m))))) : GProg (List (List (Fin cand.l))) :=
  graphComponentsP (paLinkGraphData cand x₀ rawOrbs)

/-- **1-point-stabilizer linking partition on `Fin cand.l` (`paLinkingIrredTestP`)**:
tests intransitivity of `(G_{(c₁, x₀)} ∩ G_{B_{c₂}})|_{Fin m}` across all `(c₁, c₂)` via `CoordTower`'s
orbit engine and extracts components via `PolyTools.graphComponentsP`.
Uncharged local steps: orbit filtering across `l²` pairs (charged via `stepsLinP`). -/
def paLinkingIrredTestP (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree)
    (td : CoordTowerData f.natDegree cand) : GProg (List (List (Fin cand.l))) := do
  let x₀ : Fin cand.m := ⟨0, by have := cand.hm; omega⟩
  let N := (cand.l * cand.m) * (cand.l * cand.m)
  let cands := (List.range (N ^ 2 * 2 + 1)).map fun r : ℕ => r + 1
  match ← firstSomeLabResP f a N (N * (f.natDegree + 1) + 1) cands
      (fun lam idx => coordPairSLP cand td.c₀ lam (coordPairEnum cand idx)) with
  | none => stepsLinP (cand.l + 1); pure ((List.finRange cand.l).map fun c => [c])
  | some (_, R, b) => do
    let rawOrbs ← resFactorOrbitsP R b N
    let rawSum := (rawOrbs.map List.length).sum + rawOrbs.length + 1
    stepsLinP (cand.l * cand.l * (cand.m + 1) * rawSum + 1)
    paLinkCompsP cand x₀ rawOrbs

/-- Decidable check whether two lists represent distinct finite sets. -/
def listSetNe {α : Type*} [DecidableEq α] (l₁ l₂ : List α) : Bool :=
  l₁.any (fun x => !(decide (x ∈ l₂))) || l₂.any (fun x => !(decide (x ∈ l₁)))

/-- Computable enumeration of all 24 permutations in `Perm (Fin 4)` via coset swaps `c * b * a`. -/
def allPerms4 : List (Perm (Fin 4)) :=
  ([1, Equiv.swap 0 3, Equiv.swap 1 3, Equiv.swap 2 3] : List (Perm (Fin 4))).flatMap fun c =>
    ([1, Equiv.swap 0 2, Equiv.swap 1 2] : List (Perm (Fin 4))).flatMap fun b =>
      ([1, Equiv.swap 0 1] : List (Perm (Fin 4))).map fun a => c * b * a

/-- Computable list of the 23 non-identity permutations in `Perm (Fin 4)`. -/
def nonIdPerms4 : List (Perm (Fin 4)) := allPerms4.filter fun σ => decide (σ ≠ 1)

/-- Convert raw 4-tuples `col4 : List (Fin 4 → ℕ)` into deduplicated tuples on `Fin n`. -/
def col4ToFinTuples (n : ℕ) (col4 : List (Fin 4 → ℕ)) : List (Fin 4 → Fin n) :=
  dedupFirst <| col4.filterMap fun u => if h : ∀ j : Fin 4, u j < n then some (fun j => ⟨u j, h j⟩) else none

/-- Separation pairs `(S, [])` plus `(S, S ∘ σ)` for every asymmetric `σ ∈ S_4 \ {1}`. -/
def crossRatioSepPairs {n : ℕ} (S : List (Fin 4 → Fin n)) :
    List (List (Fin 4 → Fin n) × List (Fin 4 → Fin n)) :=
  (if S.isEmpty then [] else [(S, [])]) ++
    nonIdPerms4.filterMap fun σ => let Sσ := S.map fun u j => u (σ j); if listSetNe S Sσ then some (S, Sσ) else none

/-- Assemble the weighted ordered-4-tuple cross-ratio sum via `PolyTools.ordered4LinearSumSLP`
and `OuterShared.composeSLPs`. -/
def buildCrossRatioSLP {n : ℕ} (pts : List (SLP n)) (ws : List (ℤ × (Fin 4 → Fin n)))
    (S : List (Fin 4 → Fin n)) : SLP n :=
  let quads := S.map fun u => (u 0, u 1, u 2, u 3)
  let terms := ws.map fun p => ordered4LinearSumSLP n (p.2 0, p.2 1, p.2 2, p.2 3) quads
  let linExpr : SExpr ws.length := SExpr.sumE ((List.finRange ws.length).map fun i =>
    SExpr.mul (.const ((ws.map Prod.fst).getD i.1 0)) (.var i))
  OuterShared.composeSLPs pts (OuterShared.composeSLPs terms linExpr.toSLP)

/-- **Ordered asymmetric collinear 4-tuple cross-ratio invariant `J_c` (`paCrossRatioInvP`)**:
deduplicates `col4`, forms `(S, [])` and asymmetric `S_4`-permutation separation pairs, invokes
`PolyTools.multilinearSepP`, and compiles the weighted `PolyTools.ordered4LinearSumSLP` composed
with `pts`. Uncharged local steps: tuple filtering, deduplication, and DAG assembly (`stepsLinP`). -/
def paCrossRatioInvP (f : ℤ[X]) (a : List (ℚ × ℚ)) (pts : List (SLP f.natDegree))
    (col4 : List (Fin 4 → ℕ)) : GProg (Option (SLP f.natDegree)) := do
  let S := col4ToFinTuples f.natDegree col4
  let ptsSz := (pts.map SLP.size).sum
  stepsLinP (col4.length * (col4.length + 1) + S.length * 30 + ptsSz + 1)
  if S.isEmpty then pure none
  else
    let pairs := crossRatioSepPairs S
    match ← multilinearSepP f a 4 pairs with
    | none => pure none
    | some ws => do
      let ws' := ws.take pairs.length
      stepsLinP (ws'.length * (S.length + 1) + ptsSz + 1)
      pure (some (buildCrossRatioSLP pts ws' S))

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paThmB1CutP
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paLinkingIrredTestP
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paCrossRatioInvP
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.buildCrossRatioSLP
end ComputableDefs

/-! ## Section 2: Quantitative Classical Dimension Bounds (`d ≥ 9` from `|H| > m ^ 10`) -/
noncomputable section Proofs

local macro "polyB_auto" : tactic =>
  `(tactic| repeat first | assumption | exact polyB_id | exact polyB_const _ | apply polyB_add | apply polyB_mul | apply polyB_pow | apply polyB_cbd)

section DimensionBounds

private lemma projImage_le_PGammaL {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Nontrivial V] {M : Subgroup (Perm V)} (hM : M ≤ GammaL K V) :
    projImage K V M (fun _ hg => GammaL_map_zero K V (hM hg)) ≤ PGammaL K V := fun _ hπ => by
  rw [projImage_eq_map M hM] at hπ; obtain ⟨g, -, rfl⟩ := hπ; rw [PGammaL_eq_range]; exact ⟨g, rfl⟩

private lemma lift_le_of_projImage_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Nontrivial V] (hd2 : 2 ≤ Module.finrank K V) {M : Subgroup (Perm V)} (hM : M ≤ GammaL K V)
    (hSc : ∀ c : Kˣ, ((scalarHom K V c : GammaL K V) : Perm V) ∈ M)
    {H : Subgroup (Perm (ℙ K V))} (hH : H ≤ projImage K V M (fun _ hg => GammaL_map_zero K V (hM hg))) :
    (H.comap (projHom K V)).map (GammaL K V).subtype ≤ M := by
  rintro g ⟨⟨g, hg⟩, hgH, rfl⟩
  have hg_img := hH hgH; rw [projImage_eq_map M hM] at hg_img; obtain ⟨⟨g', hg'⟩, hg'M, heq⟩ := hg_img
  have hker : (⟨g', hg'⟩ : GammaL K V)⁻¹ * ⟨g, hg⟩ ∈ (projHom K V).ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, heq, inv_mul_cancel]
  rw [gammaL_ker_projHom_eq_scalars hd2] at hker; obtain ⟨c, hc⟩ := hker
  have hmul : (g'⁻¹ * g : Perm V) = ((scalarHom K V c : GammaL K V) : Perm V) := by
    simpa [Subgroup.coe_mul, Subgroup.coe_inv] using (congrArg (fun z : GammaL K V => (z : Perm V)) hc).symm
  have hg_eq : g = g' * ((scalarHom K V c : GammaL K V) : Perm V) := by rw [← hmul]; group
  exact hg_eq ▸ M.mul_mem hg'M (hSc c)

private lemma six_mul_le_pow_cube {p e : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e) : 6 * e ≤ (p ^ e) ^ 3 := by
  by_cases he1 : e = 1
  · subst he1; have : 2 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp 3; simp at this ⊢; omega
  · have h1 : e ≤ p ^ e - 1 := le_prime_pow_sub_one hp he
    have h4 : 4 ≤ p ^ e := le_trans (by decide : 4 ≤ 2 ^ 2) ((Nat.pow_le_pow_left hp 2).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    have h6 : 6 ≤ (p ^ e) ^ 2 := by nlinarith
    calc 6 * e ≤ 6 * (p ^ e) := Nat.mul_le_mul_left 6 (by omega)
      _ ≤ (p ^ e) ^ 2 * (p ^ e) := Nat.mul_le_mul_right _ h6
      _ = (p ^ e) ^ 3 := by ring

private def polarBilinEval {K : Type*} [Field K] {d k : ℕ}
    (Q : QuadraticForm K (Fin d → K)) (g : Fin k → (Fin d → K)) : (Fin d → K) →ₗ[K] (Fin k → K) where
  toFun v j := QuadraticMap.polarBilin Q (g j) v
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => by simp [smul_eq_mul]

private lemma polarBilin_ker_finrank {K : Type*} [Field K] {d k : ℕ}
    (Q : QuadraticForm K (Fin d → K)) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (g : Fin k → (Fin d → K)) (hg : LinearIndependent K g) :
    Module.finrank K (LinearMap.ker (polarBilinEval Q g)) = d - k := by
  let B := QuadraticMap.polarBilin Q
  let e : Fin d → (Fin d → K) := fun i => Pi.single i 1
  let M : Matrix (Fin d) (Fin d) K := fun i j => B (e i) (e j)
  have hB_mat : ∀ v w : Fin d → K, B v w = dotProduct v (M.mulVec w) := fun v w => by
    have hv : v = ∑ i, v i • e i := by simpa [e, Pi.basisFun_repr, Pi.basisFun_apply] using ((Pi.basisFun K (Fin d)).sum_repr v).symm
    have hw : w = ∑ j, w j • e j := by simpa [e, Pi.basisFun_repr, Pi.basisFun_apply] using ((Pi.basisFun K (Fin d)).sum_repr w).symm
    conv_lhs => rw [hv, hw]
    simp only [M, map_sum, LinearMap.sum_apply, map_smul, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [LinearMap.smul_apply, smul_eq_mul]; ring
  let G : Matrix (Fin k) (Fin d) K := fun j i => g j i
  have hG_eq : polarBilinEval Q g = G.mulVecLin.comp M.mulVecLin := LinearMap.ext fun w => funext fun j => by
    change B (g j) w = G.mulVec (M.mulVec w) j; rw [hB_mat]; rfl
  have hM_inj : Function.Injective M.mulVecLin := fun w₁ w₂ h => sub_eq_zero.1 <| hQ.2 (w₁ - w₂) fun v => by
    rw [hB_mat]; change dotProduct v (M.mulVecLin (w₁ - w₂)) = 0; rw [map_sub, h, sub_self, dotProduct_zero]
  have hM_surj : Function.Surjective M.mulVecLin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).1 hM_inj
  have hGt_inj : Function.Injective G.transpose.mulVecLin := LinearMap.ker_eq_bot.1 <| eq_bot_iff.2 fun c hc => by
    rw [Submodule.mem_bot K]
    exact funext fun j => linearIndependent_iff'.1 hg Finset.univ c (funext fun i => by
      have hi : ∑ x, g x i * c x = 0 := congrFun hc i
      rw [Finset.sum_apply]; convert hi using 2 with x; simp [smul_eq_mul, mul_comm]) j (Finset.mem_univ j)
  have hGrk : Module.finrank K (LinearMap.range G.mulVecLin) = k := by
    change G.rank = k; rw [← Matrix.rank_transpose]
    change Module.finrank K (LinearMap.range G.transpose.mulVecLin) = k
    rw [LinearMap.finrank_range_of_inj hGt_inj, Module.finrank_fin_fun]
  have hrk_eq : LinearMap.range (polarBilinEval Q g) = LinearMap.range G.mulVecLin := by
    rw [hG_eq, LinearMap.range_comp, LinearMap.range_eq_top.2 hM_surj, Submodule.map_top]
  have htot := LinearMap.finrank_range_add_finrank_ker (polarBilinEval Q g)
  rw [hrk_eq, hGrk, Module.finrank_fin_fun] at htot; omega

/-- Triangular-exponent upper bound for orthogonal isometries `|GO(K^d, Q)| ≤ |K|^{d(d+1)/2}`. -/
private theorem card_GOV_le_pow_tri {K : Type*} [Field K] [Fintype K] {d : ℕ}
    (Q : QuadraticForm K (Fin d → K)) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) :
    Nat.card (GOV K (Fin d → K) Q) ≤ (Fintype.card K) ^ (d * (d + 1) / 2) := by
  classical
  let V := Fin d → K
  let B := QuadraticMap.polarBilin Q; let b := Pi.basisFun K (Fin d)
  have hstep : ∀ k (hk : k ≤ d),
      Nat.card {f : Fin k → V // LinearIndependent K f ∧ ∀ i j : Fin k, B (f i) (f j) = B (b ⟨i.1, lt_of_lt_of_le i.2 hk⟩) (b ⟨j.1, lt_of_lt_of_le j.2 hk⟩)} ≤
        (Fintype.card K) ^ (k * d - k * (k - 1) / 2) := fun k => by
    induction k with
    | zero =>
      intro _; simp only [zero_mul]
      exact (Nat.card_le_card_of_injective (fun _ => ()) fun _ _ _ => Subtype.ext (funext fun i : Fin 0 => i.elim0)).trans
        (by rw [Nat.card_eq_fintype_card, Fintype.card_unit]; exact Nat.one_le_pow _ _ Fintype.card_pos)
    | succ k ih =>
      intro hk; have hk' : k ≤ d := by omega
      let Sk := {f : Fin k → V // LinearIndependent K f ∧ ∀ i j : Fin k, B (f i) (f j) = B (b ⟨i.1, lt_of_lt_of_le i.2 hk'⟩) (b ⟨j.1, lt_of_lt_of_le j.2 hk'⟩)}
      let Sk1 := {f : Fin (k + 1) → V // LinearIndependent K f ∧ ∀ i j : Fin (k + 1), B (f i) (f j) = B (b ⟨i.1, lt_of_lt_of_le i.2 hk⟩) (b ⟨j.1, lt_of_lt_of_le j.2 hk⟩)}
      let proj : Sk1 → Sk := fun f => ⟨fun i => f.1 i.castSucc, f.2.1.comp Fin.castSucc (Fin.castSucc_injective k), fun i j => f.2.2 i.castSucc j.castSucc⟩
      have hfib : ∀ g : Sk, Nat.card {f : Sk1 // proj f = g} ≤ (Fintype.card K) ^ (d - k) := fun g => by
        by_cases hempty : IsEmpty {f : Sk1 // proj f = g}
        · rw [Nat.card_eq_zero.2 (Or.inl hempty)]; exact Nat.zero_le _
        · rw [not_isEmpty_iff] at hempty; obtain ⟨f₀⟩ := hempty
          let φ : {f : Sk1 // proj f = g} → LinearMap.ker (polarBilinEval Q g.1) := fun f =>
            ⟨f.1.1 (Fin.last k) - f₀.1.1 (Fin.last k), funext fun j => by
              change B (g.1 j) (f.1.1 (Fin.last k) - f₀.1.1 (Fin.last k)) = 0; rw [map_sub]
              have h1 := congrFun (congrArg Subtype.val f.2) j; have h2 := congrFun (congrArg Subtype.val f₀.2) j
              rw [show B (g.1 j) (f.1.1 (Fin.last k)) = B (b ⟨j.castSucc.1, lt_of_lt_of_le j.castSucc.2 hk⟩) (b ⟨(Fin.last k).1, lt_of_lt_of_le (Fin.last k).2 hk⟩) by rw [← h1]; exact f.1.2.2 j.castSucc (Fin.last k),
                show B (g.1 j) (f₀.1.1 (Fin.last k)) = B (b ⟨j.castSucc.1, lt_of_lt_of_le j.castSucc.2 hk⟩) (b ⟨(Fin.last k).1, lt_of_lt_of_le (Fin.last k).2 hk⟩) by rw [← h2]; exact f₀.1.2.2 j.castSucc (Fin.last k), sub_self]⟩
          have hinj : Function.Injective φ := fun f₁ f₂ h => Subtype.ext <| Subtype.ext <| funext <|
            Fin.lastCases (sub_left_inj.1 (congrArg Subtype.val h)) fun j => (congrFun (congrArg Subtype.val f₁.2) j).trans (congrFun (congrArg Subtype.val f₂.2) j).symm
          exact (Nat.card_le_card_of_injective φ hinj).trans_eq (by rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card, polarBilin_ker_finrank Q hQ g.1 g.2.1])
      have hsum : Nat.card Sk1 ≤ Nat.card Sk * (Fintype.card K) ^ (d - k) := by
        let _ : Fintype Sk := Fintype.ofFinite Sk
        have heq : Nat.card Sk1 = ∑ g : Sk, Nat.card {f : Sk1 // proj f = g} := by
          rw [← Nat.card_sigma]; exact Nat.card_congr ⟨fun f => ⟨proj f, ⟨f, rfl⟩⟩, fun p => p.2.1, fun _ => rfl, fun ⟨_, ⟨_, hf⟩⟩ => by subst hf; rfl⟩
        rw [heq]; exact (Finset.sum_le_sum fun g _ => hfib g).trans_eq (by simp [Nat.card_eq_fintype_card])
      have hexp : (k * d - k * (k - 1) / 2) + (d - k) = (k + 1) * d - (k + 1) * (k + 1 - 1) / 2 := by
        have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
          cases k with | zero => rfl | succ m => rw [show (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) by ring, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]; simp
        have hle1 : k * (k - 1) / 2 ≤ k * d := (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left k (by omega))
        have hd1 : (k + 1) * d = k * d + d := by ring
        rw [Nat.add_sub_cancel]; omega
      exact (hsum.trans (Nat.mul_le_mul_right _ (ih hk'))).trans_eq (by rw [← pow_add, hexp])
  have hd_eq : d * d - d * (d - 1) / 2 = d * (d + 1) / 2 := by
    have h2 : d * (d - 1) + d * (d + 1) = 2 * (d * d) := by cases d with | zero => simp | succ m => simp; ring
    have he1 : 2 ∣ d * (d - 1) := by rcases Nat.even_or_odd d with ⟨r, hr⟩ | ⟨r, hr⟩; exact ⟨r * (r + r - 1), by rw [hr]; ring⟩; exact ⟨(2 * r + 1) * r, by rw [hr]; simp; ring⟩
    have he2 : 2 ∣ d * (d + 1) := by rcases Nat.even_or_odd d with ⟨r, hr⟩ | ⟨r, hr⟩; exact ⟨r * (r + r + 1), by rw [hr]; ring⟩; exact ⟨(2 * r + 1) * (r + 1), by rw [hr]; ring⟩
    omega
  let emb : GOV K V Q → {f : Fin d → V // LinearIndependent K f ∧ ∀ i j : Fin d, B (f i) (f j) = B (b ⟨i.1, i.2⟩) (b ⟨j.1, j.2⟩)} := fun g =>
    ⟨fun i => g.1 (b i), let ⟨L, hL, hLQ⟩ := g.2; ⟨by rw [hL]; exact b.linearIndependent.map' L.toLinearMap L.ker,
      fun i j => by simp [hL, B, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← map_add, hLQ]⟩⟩
  have hinj : Function.Injective emb := fun g₁ g₂ h => by
    obtain ⟨L₁, hL₁, -⟩ := g₁.2; obtain ⟨L₂, hL₂, -⟩ := g₂.2
    have hLeq : L₁ = L₂ := LinearEquiv.toLinearMap_injective (b.ext fun i => by simpa [emb, hL₁, hL₂] using congrFun (congrArg Subtype.val h) i)
    exact Subtype.ext (by rw [hL₁, hL₂, hLeq])
  exact (Nat.card_le_card_of_injective emb hinj).trans (by rw [← hd_eq]; exact hstep d le_rfl)

/-- Upper bound `|PΓO(V, Q)| ≤ e * (p^e)^{d(d+1)/2}` for nondegenerate `Q` (`1 ≤ e, 2 ≤ d`). -/
theorem card_PGammaO_le {p e d : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hd : 2 ≤ d)
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e)) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) :
    Nat.card (PGammaO (GaloisField p e) (Fin d → GaloisField p e) Q) ≤ e * (p ^ e) ^ (d * (d + 1) / 2) := by
  classical
  let K := GaloisField p e; let V := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  let _ : Finite (K ≃+* K) := Finite.of_injective _ DFunLike.coe_injective
  have hq : Fintype.card K = p ^ e := by rw [Fintype.card_eq_nat_card, GaloisField.card p e (by omega)]
  have hq2 : 2 ≤ p ^ e := le_trans (Fact.out (p := Nat.Prime p)).two_le (Nat.le_self_pow (by omega) p)
  have hPO_le : PGammaO K V Q ≤ PGammaL K V := projImage_le_PGammaL (M := GammaOV K V Q) fun _ h => h.1
  let G_lift := ((PGammaO K V Q).comap (projHom K V)).map (GammaL K V).subtype
  have hlift := (lift_PGammaL_card_and_proj (K := K) (V := V) (by rw [Module.finrank_fin_fun]; omega) hPO_le).1
  have hG_le_O : G_lift ≤ GammaOV K V Q :=
    lift_le_of_projImage_le (by rw [Module.finrank_fin_fun]; omega) (M := GammaOV K V Q) (fun _ h => h.1)
      (fun c => ⟨(scalarHom K V c).2, RingEquiv.refl K, (c : K) * (c : K), mul_ne_zero c.ne_zero c.ne_zero,
        fun a x => smul_comm (c : K) a x, fun x => by change Q ((c : K) • x) = _; rw [QuadraticMap.map_smul, smul_eq_mul]; rfl⟩) le_rfl
  let fiberMap : GammaOV K V Q → (K ≃+* K) × Kˣ := fun g =>
    (Classical.choose g.2.2, Units.mk0 (Classical.choose (Classical.choose_spec g.2.2)) (Classical.choose_spec (Classical.choose_spec g.2.2)).1)
  have hfib_card : ∀ p0, Nat.card {g : GammaOV K V Q // fiberMap g = p0} ≤ Nat.card (GOV K V Q) := fun p0 => by
    by_cases hempty : IsEmpty {g : GammaOV K V Q // fiberMap g = p0}
    · rw [Nat.card_eq_zero.2 (Or.inl hempty)]; exact Nat.zero_le _
    · rw [not_isEmpty_iff] at hempty; obtain ⟨g₀⟩ := hempty
      let toGO : {g : GammaOV K V Q // fiberMap g = p0} → GOV K V Q := fun g =>
        ⟨g₀.1.1⁻¹ * g.1.1, by
          obtain ⟨_, hadd0, -⟩ := g₀.1.2.1; obtain ⟨_, hadd1, -⟩ := g.1.2.1
          obtain ⟨hc0, hs0, hq0⟩ := Classical.choose_spec (Classical.choose_spec g₀.1.2.2)
          obtain ⟨hc1, hs1, hq1⟩ := Classical.choose_spec (Classical.choose_spec g.1.2.2)
          have hτ : Classical.choose g.1.2.2 = Classical.choose g₀.1.2.2 := congrArg Prod.fst (g.2.trans g₀.2.symm)
          have hc : Classical.choose (Classical.choose_spec g.1.2.2) = Classical.choose (Classical.choose_spec g₀.1.2.2) :=
            congrArg Units.val (congrArg Prod.snd (g.2.trans g₀.2.symm))
          have hgi : ∀ z : V, g₀.1.1 (g₀.1.1⁻¹ z) = z := fun z => perm_apply_inv_self g₀.1.1 z
          let L : V ≃ₗ[K] V :=
            { toEquiv := g₀.1.1⁻¹ * g.1.1,
              map_add' := fun x y => g₀.1.1.injective (by change g₀.1.1 (g₀.1.1⁻¹ (g.1.1 (x + y))) = g₀.1.1 (g₀.1.1⁻¹ (g.1.1 x) + g₀.1.1⁻¹ (g.1.1 y)); rw [hadd0, hadd1, hgi, hgi, hgi]),
              map_smul' := fun a x => g₀.1.1.injective (by change g₀.1.1 (g₀.1.1⁻¹ (g.1.1 (a • x))) = g₀.1.1 (a • g₀.1.1⁻¹ (g.1.1 x)); rw [hgi, hs1, hs0, hgi, hτ]) }
          refine ⟨L, rfl, fun x => ?_⟩
          have h1 : Q (g₀.1.1 ((g₀.1.1⁻¹ * g.1.1) x)) = Q (g.1.1 x) := by simp only [Perm.mul_apply, hgi]
          have hτq : (Classical.choose g.1.2.2) (Q x) = (Classical.choose g₀.1.2.2) (Q x) := congrArg (fun τ : K ≃+* K => τ (Q x)) hτ
          rw [hq0, hq1, hc, hτq] at h1; exact (Classical.choose g₀.1.2.2).injective (mul_left_cancel₀ hc0 h1)⟩
      exact Nat.card_le_card_of_injective toGO fun _ _ h => Subtype.ext (Subtype.ext (mul_left_cancel (congrArg Subtype.val h)))
  have hGamO_le : Nat.card (GammaOV K V Q) ≤ e * (p ^ e - 1) * Nat.card (GOV K V Q) := by
    let _ : Fintype ((K ≃+* K) × Kˣ) := Fintype.ofFinite _
    have hsplit : Nat.card (GammaOV K V Q) = ∑ p0 : (K ≃+* K) × Kˣ, Nat.card {g : GammaOV K V Q // fiberMap g = p0} := by
      rw [← Nat.card_sigma]; exact Nat.card_congr ⟨fun g => ⟨fiberMap g, ⟨g, rfl⟩⟩, fun p => p.2.1, fun _ => rfl, fun ⟨_, ⟨_, hg⟩⟩ => by subst hg; rfl⟩
    rw [hsplit]
    calc ∑ p0 : (K ≃+* K) × Kˣ, Nat.card {g : GammaOV K V Q // fiberMap g = p0}
        ≤ ∑ _ : (K ≃+* K) × Kˣ, Nat.card (GOV K V Q) := Finset.sum_le_sum fun p0 _ => hfib_card p0
      _ = Nat.card ((K ≃+* K) × Kˣ) * Nat.card (GOV K V Q) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
      _ = e * (p ^ e - 1) * Nat.card (GOV K V Q) := by rw [Nat.card_prod, card_ringAut_galoisField p (by omega : e ≠ 0), card_units_galoisField_eq p e he]
  have hGO := card_GOV_le_pow_tri Q hQ; rw [hq] at hGO
  have hmul : (p ^ e - 1) * Nat.card (PGammaO K V Q) ≤ (p ^ e - 1) * (e * (p ^ e) ^ (d * (d + 1) / 2)) :=
    calc (p ^ e - 1) * Nat.card (PGammaO K V Q) = (Fintype.card K - 1) * Nat.card (PGammaO K V Q) := by rw [hq]
      _ = Nat.card G_lift := hlift.symm
      _ ≤ Nat.card (GammaOV K V Q) := Subgroup.card_le_of_le hG_le_O
      _ ≤ e * (p ^ e - 1) * (p ^ e) ^ (d * (d + 1) / 2) := hGamO_le.trans (Nat.mul_le_mul_left _ hGO)
      _ = (p ^ e - 1) * (e * (p ^ e) ^ (d * (d + 1) / 2)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- **`PSL` / `PSp` dimension bound**: `|ℙ(𝔽_{p^e}^d)|^10 < |H|` with `H ≤ PΓL` forces `9 ≤ d`. -/
theorem d_ge_nine_of_card_PG_gt_pow10 {p e d : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hd : 2 ≤ d)
    (H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e))))
    (hH : H ≤ PGammaL (GaloisField p e) (Fin d → GaloisField p e))
    (hcard : Nat.card (ℙ (GaloisField p e) (Fin d → GaloisField p e)) ^ 10 < Nat.card H) : 9 ≤ d := by
  by_contra hlt; push Not at hlt; let _ : Fintype (GaloisField p e) := Fintype.ofFinite _
  have hPG : (p ^ e) ^ (d - 1) ≤ Nat.card (ℙ (GaloisField p e) (Fin d → GaloisField p e)) := by
    rw [← Fintype.card_eq_nat_card.trans (GaloisField.card p e (by omega))]; exact card_PG_ge (by omega)
  have hexp : d * d ≤ 10 * (d - 1) := by
    have : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hltH : Nat.card H < Nat.card (ℙ (GaloisField p e) (Fin d → GaloisField p e)) ^ 10 :=
    calc Nat.card H ≤ Nat.card (PGammaL (GaloisField p e) (Fin d → GaloisField p e)) := Subgroup.card_le_of_le hH
      _ < (p ^ e) ^ (d * d) := card_PGammaL_lt_pow he hd
      _ ≤ (p ^ e) ^ (10 * (d - 1)) := Nat.pow_le_pow_right (Nat.pow_pos (Fact.out (p := Nat.Prime p)).pos) hexp
      _ = ((p ^ e) ^ (d - 1)) ^ 10 := by rw [mul_comm 10, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left hPG 10
  omega

/-- **`PSU` dimension bound**: `|S_pts|^10 < |H|` with `H ≤ PΓU` forces `9 ≤ d`. -/
theorem d_ge_nine_of_card_unitary_gt_pow10 {p f d : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd : 2 ≤ d)
    (σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f)) (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl _)
    (B : (Fin d → GaloisField p (2 * f)) → (Fin d → GaloisField p (2 * f)) → GaloisField p (2 * f)) (hB : IsHermitianForm σ B)
    (H : Subgroup (Perm (ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)))))
    (hH : H ≤ PGammaU (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B)
    (hcard : Nat.card {P : ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) // B P.rep P.rep = 0} ^ 10 < Nat.card H) : 9 ≤ d := by
  by_contra hlt; push Not at hlt
  let _ : Nontrivial (Fin d → GaloisField p (2 * f)) := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  have hS := card_S_unitary_ge (p := p) (f := f) (d := d) hf hd σ hσ hne B hB
  have hH_PG := hH.trans (projImage_le_PGammaL (M := GammaUV _ _ B) fun _ h => h.1)
  have hexp : 2 * d * d ≤ 10 * (2 * d - 3) := by
    have : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hltH : Nat.card H < Nat.card {P : ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) // B P.rep P.rep = 0} ^ 10 :=
    calc Nat.card H ≤ Nat.card (PGammaL (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f))) := Subgroup.card_le_of_le hH_PG
      _ < (p ^ (2 * f)) ^ (d * d) := card_PGammaL_lt_pow (by omega) hd
      _ = (p ^ f) ^ (2 * d * d) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ (p ^ f) ^ (10 * (2 * d - 3)) := Nat.pow_le_pow_right (Nat.pow_pos (Fact.out (p := Nat.Prime p)).pos) hexp
      _ = ((p ^ f) ^ (2 * d - 3)) ^ 10 := by rw [mul_comm 10, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left hS 10
  omega

/-- **`PΩ` dimension bound** (allowing outer triality multiplier `k ≤ 6`, discharging `PΩ_8^+(q)`). -/
theorem d_ge_nine_of_card_orth_gt_pow10 {p e d : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hd : 3 ≤ d)
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e)) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e))))
    (hH : H ≤ PGammaO (GaloisField p e) (Fin d → GaloisField p e) Q) {k : ℕ} (hk : k ≤ 6)
    (hcard : Nat.card {P : ℙ (GaloisField p e) (Fin d → GaloisField p e) // Q P.rep = 0} ^ 10 < k * Nat.card H) : 9 ≤ d := by
  by_contra hlt; push Not at hlt
  have hS := card_S_orth_ge (p := p) (e := e) (d := d) he hd Q hQ
  have hPO := (Subgroup.card_le_of_le hH).trans (card_PGammaO_le he (by omega) Q hQ)
  have h6e := (Nat.mul_le_mul_right e hk).trans (six_mul_le_pow_cube (Fact.out (p := Nat.Prime p)).two_le he)
  have hexp : 3 + d * (d + 1) / 2 ≤ 10 * (d - 2) := by
    have : d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hle : k * Nat.card H ≤ Nat.card {P : ℙ (GaloisField p e) (Fin d → GaloisField p e) // Q P.rep = 0} ^ 10 :=
    calc k * Nat.card H ≤ (k * e) * (p ^ e) ^ (d * (d + 1) / 2) := by rw [mul_assoc]; exact Nat.mul_le_mul_left k hPO
      _ ≤ (p ^ e) ^ (3 + d * (d + 1) / 2) := by rw [pow_add]; exact Nat.mul_le_mul_right _ h6e
      _ ≤ (p ^ e) ^ (10 * (d - 2)) := Nat.pow_le_pow_right (Nat.pow_pos (Fact.out (p := Nat.Prime p)).pos) hexp
      _ = ((p ^ e) ^ (d - 2)) ^ 10 := by rw [mul_comm 10, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left hS 10
  omega

/-- Unified classical dimension bound across `PSL`, `PSp`, `PSU`, and `PΩ`. -/
theorem d_ge_nine_of_card_gt_pow10 {p e d : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hd : 2 ≤ d)
    (H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e))))
    (hcase :
      (H ≤ PGammaL (GaloisField p e) (Fin d → GaloisField p e) ∧ Nat.card (ℙ (GaloisField p e) (Fin d → GaloisField p e)) ^ 10 < Nat.card H) ∨
      (∃ B : LinearMap.BilinForm (GaloisField p e) (Fin d → GaloisField p e), B.IsAlt ∧ B.Nondegenerate ∧
        H ≤ PGammaSp (GaloisField p e) (Fin d → GaloisField p e) B ∧ Nat.card (ℙ (GaloisField p e) (Fin d → GaloisField p e)) ^ 10 < Nat.card H) ∨
      (∃ (f : ℕ) (h2f : e = 2 * f) (σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f))
          (B : (Fin d → GaloisField p (2 * f)) → (Fin d → GaloisField p (2 * f)) → GaloisField p (2 * f)),
        σ.symm = σ ∧ σ ≠ RingEquiv.refl _ ∧ IsHermitianForm σ B ∧ let H' := h2f ▸ H
        H' ≤ PGammaU (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B ∧
        Nat.card {P : ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) // B P.rep P.rep = 0} ^ 10 < Nat.card H') ∨
      (3 ≤ d ∧ ∃ Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e), (QuadraticMap.polarBilin Q).Nondegenerate ∧
        H ≤ PGammaO (GaloisField p e) (Fin d → GaloisField p e) Q ∧
        Nat.card {P : ℙ (GaloisField p e) (Fin d → GaloisField p e) // Q P.rep = 0} ^ 10 < Nat.card H)) : 9 ≤ d := by
  let _ : Nontrivial (Fin d → GaloisField p e) := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  rcases hcase with ⟨hL, hcard⟩ | ⟨B, -, -, hSp, hcard⟩ | ⟨f, rfl, σ, B, hσ, hne, hB, hU, hcard⟩ | ⟨hd3, Q, hQ, hO, hcard⟩
  · exact d_ge_nine_of_card_PG_gt_pow10 he hd H hL hcard
  · exact d_ge_nine_of_card_PG_gt_pow10 he hd H (hSp.trans (projImage_le_PGammaL (GammaSp_le_GammaL B))) hcard
  · exact d_ge_nine_of_card_unitary_gt_pow10 (by omega) hd σ hσ hne B hB H hU hcard
  · exact d_ge_nine_of_card_orth_gt_pow10 he hd3 Q hQ H hO (k := 1) (by omega) (by simpa using hcard)

/-- Even orthogonal corollary (`d = 2 * m₀`): `|S_pts|^10 < k * |H|` (`k ≤ 6`) forces `5 ≤ m₀`. -/
theorem m0_ge_five_of_card_orth_gt_pow10 {p e m₀ : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hm : 2 ≤ m₀)
    (Q : QuadraticForm (GaloisField p e) (Fin (2 * m₀) → GaloisField p e)) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (H : Subgroup (Perm (ℙ (GaloisField p e) (Fin (2 * m₀) → GaloisField p e))))
    (hH : H ≤ PGammaO (GaloisField p e) (Fin (2 * m₀) → GaloisField p e) Q) {k : ℕ} (hk : k ≤ 6)
    (hcard : Nat.card {P : ℙ (GaloisField p e) (Fin (2 * m₀) → GaloisField p e) // Q P.rep = 0} ^ 10 < k * Nat.card H) : 5 ≤ m₀ := by
  have hd9 := d_ge_nine_of_card_orth_gt_pow10 he (by omega) Q hQ H hH hk hcard; omega

end DimensionBounds

/-! ## Section 3: Specifications & `PolyB` Cost Bounds for Tier 0 Routines -/
section Tier0Specs

variable {O : GOracle}

/-- Soundness of `paThmB1CutP`. -/
theorem paThmB1CutP_sound (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {cand : CartProdCand f.natDegree} {td : CoordTowerData f.natDegree cand} (htd : CoordTowerSpec ℓ td) :
    let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
    (∀ gens, (paThmB1CutP f a cand td).run O = some gens →
      Nat.card (coordCompGroup cand (GalLab f ℓ) c₀) ≤ cand.m ^ 10 ∧ genGroup gens = coordCompGroup cand (GalLab f ℓ) c₀) ∧
    ((paThmB1CutP f a cand td).run O = none → cand.m ^ 10 < Nat.card (coordCompGroup cand (GalLab f ℓ) c₀)) := by
  classical
  intro c₀
  obtain ⟨-, -, -, -, -, -, -, hKval, -, -, -, -, hsep, -, -, hlen, e_c, -, hlab, hgal⟩ := htd.coord_spec c₀
  have hspec := landauLabRel_spec hO (e := (finCongr hlen).trans e_c) hKval hsep hlab (Nat.one_le_pow 10 cand.m (by have := cand.hm; omega))
  have hcard_eq : Nat.card ((td.slicePoly c₀).toK (td.baseNF c₀)).Gal = Nat.card (coordCompGroup cand (GalLab f ℓ) c₀) :=
    hgal ▸ Nat.card_congr (galPermGroupEquiv _ ℂ e_c).toEquiv
  have hmap_gal : (galPermGroup ((td.slicePoly c₀).toK (td.baseNF c₀)) ℂ ((finCongr hlen).trans e_c)).map
      (permCongrHom (finCongr hlen)).toMonoidHom = coordCompGroup cand (GalLab f ℓ) c₀ := by
    rw [← hgal]; ext π; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    have hconj : ∀ φ, (finCongr hlen).permCongr (galPerm ((td.slicePoly c₀).toK (td.baseNF c₀)) ℂ ((finCongr hlen).trans e_c) φ) =
        galPerm ((td.slicePoly c₀).toK (td.baseNF c₀)) ℂ e_c φ := fun φ => Equiv.ext fun x => by simp [Equiv.permCongr_apply, galPerm]
    exact ⟨fun ⟨σ, ⟨φ, hφ⟩, hπ⟩ => ⟨φ, by rw [← hconj φ, hφ]; exact hπ⟩,
      fun ⟨φ, hφ⟩ => ⟨galPerm _ ℂ ((finCongr hlen).trans e_c) φ, ⟨φ, rfl⟩, (hconj φ).trans hφ⟩⟩
  have hrun_eq : (paThmB1CutP f a cand td).run O =
      match (landauLabRelP (td.baseNF c₀) (td.slicePoly c₀) (td.sliceApprox c₀) (cand.m ^ 10)).run O with
      | none => none | some gens => some ((gens.take (cand.m ^ 10)).map (finCongr hlen).permCongr) := by
    unfold paThmB1CutP; dsimp only; rw [dite_eq_left hlen, Prog.run_bind]
    cases (landauLabRelP (td.baseNF c₀) (td.slicePoly c₀) (td.sliceApprox c₀) (cand.m ^ 10)).run O <;> simp
  have htake_eq : ∀ gens, (landauLabRelP (td.baseNF c₀) (td.slicePoly c₀) (td.sliceApprox c₀) (cand.m ^ 10)).run O = some gens →
      gens.take (cand.m ^ 10) = gens := fun gens hgens => List.take_of_length_le <| by
    cases hL : ansLandau O (td.baseNF c₀) (td.slicePoly c₀) (cand.m ^ 10) with
    | none => rw [run_landauLabRelP_none hL] at hgens; cases hgens
    | some out => rw [run_landauLabRelP_some hL] at hgens; dsimp only at hgens; unfold assembleRel at hgens; split_ifs at hgens; cases hgens; rw [List.length_map]; exact List.length_take_le _ _
  refine ⟨fun gens hgens => ?_, fun hnone => ?_⟩
  · rw [hrun_eq] at hgens
    cases hL : (landauLabRelP (td.baseNF c₀) (td.slicePoly c₀) (td.sliceApprox c₀) (cand.m ^ 10)).run O with
    | none => rw [hL] at hgens; cases hgens
    | some raw =>
      rw [hL] at hgens; simp only [Option.some.injEq] at hgens
      have hle : Nat.card (coordCompGroup cand (GalLab f ℓ) c₀) ≤ cand.m ^ 10 := by
        by_contra hgt; push Not at hgt; have := hspec.2 (hcard_eq.symm ▸ hgt); rw [hL] at this; cases this
      obtain ⟨raw', hraw', hgen_raw'⟩ := hspec.1 (hcard_eq.symm ▸ hle)
      rw [← hgens, htake_eq raw hL, Option.some.inj (hL.symm.trans hraw')]
      refine ⟨hle, ?_⟩
      have hgen_map : genGroup (raw'.map (finCongr hlen).permCongr) = (genGroup raw').map (permCongrHom (finCongr hlen)).toMonoidHom := by
        simp only [genGroup, MonoidHom.map_closure]; congr 1; ext x; simp only [Set.mem_image, List.mem_map, MulEquiv.coe_toMonoidHom]; rfl
      rw [hgen_map, hgen_raw', hmap_gal]
  · by_contra hle; push Not at hle; obtain ⟨raw, hraw, -⟩ := hspec.1 (hcard_eq.symm ▸ hle); rw [hrun_eq, hraw] at hnone; cases hnone

/-- Completeness of `paThmB1CutP`. -/
theorem paThmB1CutP_complete (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {cand : CartProdCand f.natDegree} {td : CoordTowerData f.natDegree cand} (htd : CoordTowerSpec ℓ td) :
    let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
    (Nat.card (coordCompGroup cand (GalLab f ℓ) c₀) ≤ cand.m ^ 10 →
      ∃ gens, (paThmB1CutP f a cand td).run O = some gens ∧ genGroup gens = coordCompGroup cand (GalLab f ℓ) c₀) ∧
    (cand.m ^ 10 < Nat.card (coordCompGroup cand (GalLab f ℓ) c₀) → (paThmB1CutP f a cand td).run O = none) := by
  intro c₀; obtain ⟨hs1, hs2⟩ := paThmB1CutP_sound hO htd
  refine ⟨fun hle => ?_, fun hgt => ?_⟩
  · cases hrun : (paThmB1CutP f a cand td).run O with | none => exact absurd hle (not_le_of_gt (hs2 hrun)) | some gens => exact ⟨gens, rfl, (hs1 gens hrun).2⟩
  · cases hrun : (paThmB1CutP f a cand td).run O with | none => rfl | some gens => exact absurd hgt (not_lt_of_ge (hs1 gens hrun).1)

/-- Uniform `PolyB` cost bound for `paThmB1CutP`. -/
theorem paThmB1CutP_cost (hO : Level0Spec O) (hA : AnsSizeBound O) {B_td : ℕ → ℕ} (hB_td : PolyB B_td) :
    ∃ K : ℕ, ∀ f a (cand : CartProdCand f.natDegree) (td : CoordTowerData f.natDegree cand),
      let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
      (td.baseNF c₀).size + (td.slicePoly c₀).size + approxListSize (td.sliceApprox c₀) ≤ B_td (inSize f a) →
      (paThmB1CutP f a cand td).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨CL, hCL⟩ := landauLabRel_cost hO hA; obtain ⟨K₀, hK₀⟩ := hO.cost
  let G : ℕ → ℕ := fun X => CL * (X ^ 10 + B_td X + 2) ^ CL + (X ^ 10 * (X + 1) + 1) * (K₀ * 3 ^ K₀)
  obtain ⟨K, hK⟩ : PolyB G := by dsimp only [G]; polyB_auto
  refine ⟨K, fun f a cand td htd_sz => ?_⟩
  set X := inSize f a; let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
  have hm : cand.m ≤ X := (cartProdCand_mul_le cand).2.2.trans ((natDegree_le_polySize f).trans (by simp [X, inSize]))
  have hsz : (td.baseNF c₀).size + (td.slicePoly c₀).size + approxListSize (td.sliceApprox c₀) ≤ B_td X := htd_sz
  have hm10 : cand.m ^ 10 ≤ X ^ 10 := Nat.pow_le_pow_left hm 10
  unfold paThmB1CutP; dsimp only; split_ifs with hlen
  · rw [Prog.cost_bind]
    have hc1 : (landauLabRelP (td.baseNF c₀) (td.slicePoly c₀) (td.sliceApprox c₀) (cand.m ^ 10)).cost O ≤
        CL * (X ^ 10 + B_td X + 2) ^ CL :=
      (hCL (td.baseNF c₀) (td.slicePoly c₀) (td.sliceApprox c₀) (cand.m ^ 10)).trans
        (Nat.mul_le_mul_left CL (Nat.pow_le_pow_left (by omega : cand.m ^ 10 + (td.baseNF c₀).size + (td.slicePoly c₀).size + approxListSize (td.sliceApprox c₀) + 2 ≤ X ^ 10 + B_td X + 2) CL))
    cases (landauLabRelP (td.baseNF c₀) (td.slicePoly c₀) (td.sliceApprox c₀) (cand.m ^ 10)).run O with
    | none => simp only [Prog.cost_pure', add_zero]; exact hc1.trans ((by dsimp only [G]; omega : _ ≤ G X).trans (hK X))
    | some _ =>
      simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
      have hmul : cand.m ^ 10 * (cand.m + 1) + 1 ≤ X ^ 10 * (X + 1) + 1 := by have := Nat.mul_le_mul hm10 (show cand.m + 1 ≤ X + 1 by omega); omega
      have hc2 : (stepsLinP (cand.m ^ 10 * (cand.m + 1) + 1)).cost O ≤ (X ^ 10 * (X + 1) + 1) * (K₀ * 3 ^ K₀) :=
        (cost_stepsLinP hK₀ (cand.m ^ 10 * (cand.m + 1) + 1)).trans (Nat.mul_le_mul_right _ hmul)
      exact (Nat.add_le_add hc1 hc2).trans (hK X)
  · simp only [Prog.cost_pure']; exact Nat.zero_le _

/-- Pairwise 1-point-stabilizer action on coordinate `c₂` fixing `(c₁, x₀)`. -/
def coordPairStabGroup {n : ℕ} (cand : CartProdCand n) (G : Subgroup (Perm (Fin n)))
    (c₁ : Fin cand.l) (x₀ : Fin cand.m) (c₂ : Fin cand.l) : Subgroup (Perm (Fin cand.m)) where
  carrier := {σ | ∃ w : Wr cand.m cand.l, cand.wrToPerm w ∈ G ∧ w.right c₁ = c₁ ∧ w.left c₁ x₀ = x₀ ∧ w.right c₂ = c₂ ∧ w.left c₂ = σ}
  one_mem' := ⟨1, by simp [G.one_mem]⟩
  mul_mem' := by
    rintro _ _ ⟨w₁, hG₁, hc1₁, hx₁, hc2₁, rfl⟩ ⟨w₂, hG₂, hc1₂, hx₂, hc2₂, rfl⟩
    have hi1 : w₁.right⁻¹ c₁ = c₁ := Perm.inv_eq_iff_eq.2 hc1₁.symm; have hi2 : w₁.right⁻¹ c₂ = c₂ := Perm.inv_eq_iff_eq.2 hc2₁.symm
    exact ⟨w₁ * w₂, by rw [map_mul]; exact G.mul_mem hG₁ hG₂, by simp [hc1₁, hc1₂], by simp [Wr.mul_left_apply, hi1, hx₂, hx₁], by simp [hc2₁, hc2₂], by ext y; simp [Wr.mul_left_apply, hi2]⟩
  inv_mem' := by
    rintro _ ⟨w, hG, hc1, hx, hc2, rfl⟩
    have hrc1 : w⁻¹.right c₁ = c₁ := by rw [SemidirectProduct.inv_right, Perm.inv_eq_iff_eq]; exact hc1.symm
    have hrc2 : w⁻¹.right c₂ = c₂ := by rw [SemidirectProduct.inv_right, Perm.inv_eq_iff_eq]; exact hc2.symm
    have hm1 : (w⁻¹ * w).left c₁ = 1 := by rw [inv_mul_cancel]; rfl
    rw [Wr.mul_left_apply, SemidirectProduct.inv_right, inv_inv, hc1] at hm1
    have hm2 : (w⁻¹ * w).left c₂ = 1 := by rw [inv_mul_cancel]; rfl
    rw [Wr.mul_left_apply, SemidirectProduct.inv_right, inv_inv, hc2] at hm2
    exact ⟨w⁻¹, by rw [map_inv]; exact G.inv_mem hG, hrc1, by rw [eq_inv_of_mul_eq_one_left hm1, Perm.inv_eq_iff_eq]; exact hx.symm, hrc2, eq_inv_of_mul_eq_one_left hm2⟩

/-- Bridge from `CoordTower.coordAnchoredGroup` to `coordPairStabGroup`. -/
theorem coordAnchoredGroup_le_coordPairStabGroup {n : ℕ} (cand : CartProdCand n) (G : Subgroup (Perm (Fin n)))
    (z₀ : Fin n) (c₁ c₂ : Fin cand.l) (hfix : ∀ w : Wr cand.m cand.l, cand.wrToPerm w ∈ G → cand.wrToPerm w z₀ = z₀ → w.right c₂ = c₂ → w.right c₁ = c₁) :
    coordAnchoredGroup cand G c₂ z₀ ≤ coordPairStabGroup cand G c₁ (cand.coord z₀ c₁) c₂ := by
  rintro σ ⟨w, hG, hz, hc2, rfl⟩
  have hc1 := hfix w hG hz hc2; have hi1 : w.right⁻¹ c₁ = c₁ := Perm.inv_eq_iff_eq.2 hc1.symm
  have hx := congrArg (fun u => cand.coord u c₁) hz; rw [cand.coord_wrToPerm, hi1] at hx; exact ⟨w, hG, hc1, hx, hc2, rfl⟩

/-- Symmetrized pairwise 1-point-stabilizer linking graph on `Fin cand.l`. -/
def paLinkGraph {n : ℕ} (cand : CartProdCand n) (G : Subgroup (Perm (Fin n))) (x₀ : Fin cand.m) : SimpleGraph (Fin cand.l) where
  Adj c₁ c₂ := c₁ ≠ c₂ ∧ (¬ IsPretransitive (coordPairStabGroup cand G c₁ x₀ c₂) (Fin cand.m) ∨ ¬ IsPretransitive (coordPairStabGroup cand G c₂ x₀ c₁) (Fin cand.m))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma slpVal_coordPairSLP {f : ℤ[X]} (ℓ : Labelling f) (cand : CartProdCand f.natDegree) (c₀ : ℤ) (lam : ℕ)
    (pq : (Fin cand.l × Fin cand.m) × (Fin cand.l × Fin cand.m)) :
    slpVal ℓ (coordPairSLP cand c₀ lam pq) = slpVal ℓ (coordFiberSLP cand c₀ pq.1.1 pq.1.2) + (lam : ℂ) * slpVal ℓ (coordFiberSLP cand c₀ pq.2.1 pq.2.2) := by
  unfold coordPairSLP coordPairE coordFiberSLP slpVal; simp [SExpr.eval_toSLP, SExpr.eval]

private lemma slpVal_relabel_coordPairSLP {f : ℤ[X]} (ℓ : Labelling f) (cand : CartProdCand f.natDegree) (c₀ : ℤ) (lam : ℕ)
    (w : Wr cand.m cand.l) (pq : (Fin cand.l × Fin cand.m) × (Fin cand.l × Fin cand.m)) :
    slpVal ℓ ((coordPairSLP cand c₀ lam pq).relabel (cand.wrToPerm w)) = slpVal ℓ (coordPairSLP cand c₀ lam (Wr.blockAct w pq.1, Wr.blockAct w pq.2)) := by
  unfold coordPairSLP coordPairE slpVal; rw [eval_relabel_eq, SExpr.eval_toSLP, SExpr.eval_toSLP]; simp only [SExpr.eval]
  have hf := fun c x => by have h := slpVal_relabel_coordFiberSLP ℓ cand c₀ w c x; unfold coordFiberSLP slpVal at h; rwa [eval_relabel_eq, SExpr.eval_toSLP, SExpr.eval_toSLP] at h
  rw [hf pq.1.1 pq.1.2, hf pq.2.1 pq.2.2]; rfl

private lemma slpMeasure_coordPairSLP_le {n : ℕ} (cand : CartProdCand n) (c₀ : ℤ) (lam : ℕ)
    (pq : (Fin cand.l × Fin cand.m) × (Fin cand.l × Fin cand.m)) :
    slpMeasure (coordPairSLP cand c₀ lam pq) ≤ 2 * (n * (bitLen c₀ + 7) + 5) + bitLen (lam : ℤ) + 12 := by
  unfold slpMeasure coordPairSLP coordPairE
  have h1 := coordFiberE_bounds cand c₀ pq.1.1 pq.1.2; have h2 := coordFiberE_bounds cand c₀ pq.2.1 pq.2.2
  have hsz := SExpr.size_toSLP (SExpr.add (coordFiberE cand c₀ pq.1.1 pq.1.2) (SExpr.mul (.const (lam : ℤ)) (coordFiberE cand c₀ pq.2.1 pq.2.2)))
  have hdg := SExpr.deg_toSLP_le (SExpr.add (coordFiberE cand c₀ pq.1.1 pq.1.2) (SExpr.mul (.const (lam : ℤ)) (coordFiberE cand c₀ pq.2.1 pq.2.2)))
  simp only [SExpr.nodes, SExpr.cbits, SExpr.tdeg] at hsz hdg
  have : n * (bitLen c₀ + 7) = n * bitLen c₀ + n * 7 := by ring
  omega

private lemma graphComponents_list_nodup (Γ : GraphData) : (graphComponents Γ).Nodup := by
  rw [graphComponents_eq]
  refine List.Nodup.map_on (fun i hi j hj hij => Fin.ext (by
    have h1 := (mem_compReps_iff Γ j).1 hj i ((mem_compBlock_iff Γ j i).1 (hij ▸ (mem_compBlock_iff Γ i i).2 (.refl i)))
    have h2 := (mem_compReps_iff Γ i).1 hi j ((mem_compBlock_iff Γ i j).1 (hij.symm ▸ (mem_compBlock_iff Γ j j).2 (.refl j)))
    omega)) ((List.nodup_finRange Γ.N).filter _)

/-- Soundness & exact reachability characterization of `paLinkingIrredTestP`. -/
theorem paLinkingIrredTestP_sound (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {cand : CartProdCand f.natDegree} (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    {td : CoordTowerData f.natDegree cand} (htd : CoordTowerSpec ℓ td) :
    let x₀ : Fin cand.m := ⟨0, by have := cand.hm; omega⟩; let parts := (paLinkingIrredTestP f a cand td).run O
    parts.Nodup ∧ (∀ B ∈ parts, B ≠ [] ∧ B.Nodup) ∧ (∀ c : Fin cand.l, ∃ B ∈ parts, c ∈ B) ∧
    (∀ B₁ ∈ parts, ∀ B₂ ∈ parts, ∀ c : Fin cand.l, c ∈ B₁ → c ∈ B₂ → B₁ = B₂) ∧
    (∀ c₁ c₂ : Fin cand.l, (∃ B ∈ parts, c₁ ∈ B ∧ c₂ ∈ B) ↔ (paLinkGraph cand (GalLab f ℓ) x₀).Reachable c₁ c₂) := by
  classical
  intro x₀
  set N := (cand.l * cand.m) * (cand.l * cand.m)
  set cands := (List.range (N ^ 2 * 2 + 1)).map fun r : ℕ => r + 1
  set E : ℕ → Fin N → SLP f.natDegree := fun lam idx => coordPairSLP cand td.c₀ lam (coordPairEnum cand idx)
  let act : Perm (Fin f.natDegree) → Fin N → Fin N := fun π idx =>
    if hπ : π ∈ GalLab f ℓ then let w := wrOfMem hle hπ; let pq := coordPairEnum cand idx; (coordPairEnum cand).symm (Wr.blockAct w pq.1, Wr.blockAct w pq.2) else idx
  have heq : ∀ lam ∈ cands, Core.Equivariant ℓ act fun idx => (E lam idx).toMvPolynomial := fun lam _ π hπ idx => by
    rw [← slpVal_relabel_eq_exprVal_rename, ← slpVal_eq_exprVal,
      show act π idx = (coordPairEnum cand).symm (Wr.blockAct (wrOfMem hle hπ) (coordPairEnum cand idx).1, Wr.blockAct (wrOfMem hle hπ) (coordPairEnum cand idx).2) from dite_eq_left hπ]
    dsimp only [E]; rw [Equiv.apply_symm_apply]; conv_lhs => rw [← wrToPerm_wrOfMem hle hπ]
    exact slpVal_relabel_coordPairSLP ℓ cand td.c₀ lam (wrOfMem hle hπ) (coordPairEnum cand idx)
  have hstab : ∀ lam ∈ cands, ∀ π ∈ GalLab f ℓ,
      (Finset.univ.val.map fun j => slpVal ℓ ((E lam j).relabel π)) = Finset.univ.val.map fun j => slpVal ℓ (E lam j) := fun lam _ π hπ => by
    let w := wrOfMem hle hπ
    let σ : Perm (Fin N) :=
      ⟨fun idx => (coordPairEnum cand).symm (Wr.blockAct w (coordPairEnum cand idx).1, Wr.blockAct w (coordPairEnum cand idx).2),
       fun idx => (coordPairEnum cand).symm (Wr.blockAct w⁻¹ (coordPairEnum cand idx).1, Wr.blockAct w⁻¹ (coordPairEnum cand idx).2),
       fun idx => by simp [← Wr.blockAct_mul, Wr.blockAct_one], fun idx => by simp [← Wr.blockAct_mul, Wr.blockAct_one]⟩
    have hfun : (fun j : Fin N => slpVal ℓ ((E lam j).relabel π)) = (fun j : Fin N => slpVal ℓ (E lam j)) ∘ σ := funext fun j => by
      dsimp only [E, Function.comp_apply]
      have hσj : coordPairEnum cand (σ j) = (Wr.blockAct w (coordPairEnum cand j).1, Wr.blockAct w (coordPairEnum cand j).2) := (coordPairEnum cand).apply_symm_apply _
      rw [hσj]; conv_lhs => rw [← wrToPerm_wrOfMem hle hπ]; exact slpVal_relabel_coordPairSLP ℓ cand td.c₀ lam w (coordPairEnum cand j)
    rw [hfun, univ_map_eq_finRange_map, univ_map_eq_finRange_map, multiset_map_comp_perm]
  have hex_lam : ∃ lam ∈ cands, Function.Injective fun idx : Fin N => slpVal ℓ (E lam idx) := by
    let v : Fin N → Fin 2 → ℂ := fun idx j =>
      if j = 0 then slpVal ℓ (coordFiberSLP cand td.c₀ (coordPairEnum cand idx).1.1 (coordPairEnum cand idx).1.2)
      else slpVal ℓ (coordFiberSLP cand td.c₀ (coordPairEnum cand idx).2.1 (coordPairEnum cand idx).2.2)
    obtain ⟨lam, hlam, hinj⟩ := lin_sep_exists (List.finRange N) 2 v fun i _ j _ hij => by
      by_contra h; push Not at h; exact hij ((coordPairEnum cand).injective (Prod.ext (htd.theta_inj (h 0)) (htd.theta_inj (h 1))))
    refine ⟨lam, by simpa [cands, List.length_finRange] using hlam, fun i j hij => hinj i (List.mem_finRange i) j (List.mem_finRange j) ?_⟩
    have hval : ∀ idx, (∑ k : Fin 2, (lam : ℂ) ^ k.1 * v idx k) = slpVal ℓ (E lam idx) := fun idx => by simp [Fin.sum_univ_two, v, E, slpVal_coordPairSLP]
    rw [hval i, hval j]; exact hij
  obtain ⟨lam, hlam, hinj_lam⟩ := hex_lam
  obtain ⟨lam', R, b, hres⟩ := firstSomeLabResP_complete hO hg hlam (hstab lam hlam) hinj_lam
  obtain ⟨hlam', hinj', hR, hb⟩ := firstSomeLabResP_sound hO hg hstab hres
  obtain ⟨hNd, hCov, hMem⟩ := resFactorOrbitsP_spec hO (E lam') act (heq lam' hlam') hinj' hR hb
  set rawOrbs := (resFactorOrbitsP R b N).run O; set Γ : GraphData := paLinkGraphData cand x₀ rawOrbs
  have hrun : (paLinkingIrredTestP f a cand td).run O = graphComponents Γ := by
    unfold paLinkingIrredTestP; rw [Prog.run_bind, hres]; dsimp only; rw [Prog.run_bind, Prog.run_bind]; exact run_graphComponentsP O Γ
  have hadj_iff : ∀ c₁ c₂ : Fin cand.l, Γ.adj c₁ c₂ = true ↔ ¬ IsPretransitive (coordPairStabGroup cand (GalLab f ℓ) c₁ x₀ c₂) (Fin cand.m) := fun c₁ c₂ => by
    let Rel := fun p q : (Fin cand.l × Fin cand.m) × (Fin cand.l × Fin cand.m) => ∃ w : Wr cand.m cand.l, cand.wrToPerm w ∈ GalLab f ℓ ∧ Wr.blockAct w p.1 = q.1 ∧ Wr.blockAct w p.2 = q.2
    let Relβ := fun y₁ y₂ : Fin cand.m => ∃ σ ∈ coordPairStabGroup cand (GalLab f ℓ) c₁ x₀ c₂, σ y₁ = y₂
    have hActRel : ∀ i j : Fin N, (∃ π ∈ GalLab f ℓ, act π i = j) ↔ Rel (coordPairEnum cand i) (coordPairEnum cand j) := fun i j =>
      ⟨fun ⟨π, hπ, hact⟩ => by
        rw [show act π i = (coordPairEnum cand).symm (Wr.blockAct (wrOfMem hle hπ) (coordPairEnum cand i).1, Wr.blockAct (wrOfMem hle hπ) (coordPairEnum cand i).2) from dite_eq_left hπ] at hact
        have heq_p := (coordPairEnum cand).symm_apply_eq.1 hact; exact ⟨wrOfMem hle hπ, by rw [wrToPerm_wrOfMem]; exact hπ, congrArg Prod.fst heq_p, congrArg Prod.snd heq_p⟩,
       fun ⟨w, hwG, h1, h2⟩ => ⟨cand.wrToPerm w, hwG, by
        rw [show act (cand.wrToPerm w) i = (coordPairEnum cand).symm (Wr.blockAct (wrOfMem hle hwG) (coordPairEnum cand i).1, Wr.blockAct (wrOfMem hle hwG) (coordPairEnum cand i).2) from dite_eq_left hwG,
          wrOfMem_eq hle hwG, (coordPairEnum cand).symm_apply_eq]; exact Prod.ext h1 h2⟩⟩
    have hfilt := filterFinOrbs_spec (elem := coordPairEnum cand)
      (keep := fun pq => decide (pq.1 = (c₁, x₀) ∧ pq.2.1 = c₂)) (proj := fun pq => pq.2.2) (Rel := Rel) (Relβ := Relβ)
      hNd hCov (fun B hB i hi j => (hMem B hB i hi j).trans (hActRel i j))
      (fun y => ⟨(coordPairEnum cand).symm ((c₁, x₀), (c₂, y)), by simp, by simp⟩)
      (fun i j hi hj hp => (coordPairEnum cand).injective (by simp only [decide_eq_true_eq] at hi hj; exact Prod.ext (hi.1.trans hj.1.symm) (Prod.ext (hi.2.trans hj.2.symm) hp)))
      (fun i j hi hj => by
        simp only [decide_eq_true_eq] at hi hj
        refine ⟨fun ⟨w, hwG, h1, h2⟩ => ?_, fun ⟨σ, ⟨w, hwG, hrc1, hlc1, hrc2, hσw⟩, hσ⟩ =>
          ⟨w, hwG, by rw [hi.1, hj.1]; exact Prod.ext hrc1 (by simp [Wr.blockAct, hrc1, hlc1]),
            Prod.ext (by simp [Wr.blockAct, hi.2, hj.2, hrc2]) (by simp [Wr.blockAct, hi.2, hrc2, hσw, hσ])⟩⟩
        rw [hi.1, hj.1] at h1; have hrc1 : w.right c₁ = c₁ := congrArg Prod.fst h1
        have hrc2 : w.right c₂ = c₂ := by simpa [Wr.blockAct, hi.2, hj.2] using congrArg Prod.fst h2
        exact ⟨w.left c₂, ⟨w, hwG, hrc1, by simpa [Wr.blockAct, hrc1] using congrArg Prod.snd h1, hrc2, rfl⟩, by simpa [Wr.blockAct, hi.2, hrc2] using congrArg Prod.snd h2⟩)
    dsimp only [Γ, paLinkGraphData, pairFiberIntrans]
    simp only [Bool.not_eq_true', List.all_eq_false, List.mem_finRange, true_and, List.any_eq_true, decide_eq_true_eq, not_exists, not_and]
    refine ⟨fun ⟨y, hy⟩ htr => let ⟨⟨σ, hσ⟩, hσy⟩ := htr.exists_smul_eq x₀ y; let ⟨o, ho, hx₀o, hyo⟩ := (hfilt.2.2 x₀ y).2 ⟨σ, hσ, hσy⟩; hy o ho hx₀o hyo,
      fun hnt => by
        by_contra hall; push Not at hall; refine hnt ⟨fun y₁ y₂ => ?_⟩
        obtain ⟨o₁, ho₁, hx1, hy1⟩ := hall y₁; obtain ⟨o₂, ho₂, hx2, hy2⟩ := hall y₂
        obtain ⟨σ₁, hσ₁, h1⟩ := (hfilt.2.2 x₀ y₁).1 ⟨o₁, ho₁, hx1, hy1⟩; obtain ⟨σ₂, hσ₂, h2⟩ := (hfilt.2.2 x₀ y₂).1 ⟨o₂, ho₂, hx2, hy2⟩
        exact ⟨⟨σ₂ * σ₁⁻¹, Subgroup.mul_mem _ hσ₂ (Subgroup.inv_mem _ hσ₁)⟩,
          by change σ₂ (σ₁⁻¹ y₁) = y₂; rw [← h1]; change σ₂ ((σ₁⁻¹ * σ₁) x₀) = y₂; rw [inv_mul_cancel, Perm.one_apply, h2]⟩⟩
  have hgraph_eq : Γ.toGraph = paLinkGraph cand (GalLab f ℓ) x₀ := by
    ext c₁ c₂
    change c₁ ≠ c₂ ∧ (Γ.adj c₁ c₂ = true ∨ Γ.adj c₂ c₁ = true) ↔ _
    simp only [paLinkGraph, hadj_iff c₁ c₂, hadj_iff c₂ c₁]
    exact Iff.rfl
  rw [hrun]
  exact ⟨graphComponents_list_nodup Γ, fun B hB => ⟨graphComponents_nonempty Γ B hB, graphComponents_nodup Γ B hB⟩,
    graphComponents_cover Γ, graphComponents_disjoint Γ, fun c₁ c₂ => hgraph_eq ▸ graphComponents_same_iff Γ c₁ c₂⟩

/-- Completeness of `paLinkingIrredTestP`. -/
theorem paLinkingIrredTestP_complete (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {cand : CartProdCand f.natDegree} (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    {td : CoordTowerData f.natDegree cand} (htd : CoordTowerSpec ℓ td) :
    let x₀ : Fin cand.m := ⟨0, by have := cand.hm; omega⟩; let parts := (paLinkingIrredTestP f a cand td).run O
    ((∃ T : Subgroup (Perm (Fin cand.m)), IsPretransitive T (Fin cand.m) ∧
        baseGroup T cand.l ≤ (GalLab f ℓ).map (permCongrHom cand.coordVecEquiv).toMonoidHom) →
      (∀ B ∈ parts, B.length = 1) ∧ parts.length = cand.l) ∧
    (∀ c₁ c₂ : Fin cand.l, ¬ IsPretransitive (coordPairStabGroup cand (GalLab f ℓ) c₁ x₀ c₂) (Fin cand.m) →
      ∃ B ∈ parts, c₁ ∈ B ∧ c₂ ∈ B) := by
  classical
  intro x₀ parts
  obtain ⟨hPartsNd, hNeNd, hCov, hDisj, hReach⟩ := paLinkingIrredTestP_sound hO hg hle htd
  refine ⟨?_, fun c₁ c₂ hnt => by
    by_cases h : c₁ = c₂
    · subst h; obtain ⟨B, hB, hc⟩ := hCov c₁; exact ⟨B, hB, hc, hc⟩
    · exact (hReach c₁ c₂).2 (SimpleGraph.Adj.reachable ⟨h, Or.inl hnt⟩)⟩
  rintro ⟨T, hTtr, hBase⟩
  have hno_edge : ∀ c₁ c₂ : Fin cand.l, ¬ (paLinkGraph cand (GalLab f ℓ) x₀).Adj c₁ c₂ := fun c₁ c₂ ⟨hne, hnt⟩ => by
    have hpair_tr : ∀ a b : Fin cand.l, a ≠ b → IsPretransitive (coordPairStabGroup cand (GalLab f ℓ) a x₀ b) (Fin cand.m) := fun a b hab =>
      ⟨fun y₁ y₂ => by
        obtain ⟨⟨t, ht⟩, hty⟩ := hTtr.exists_smul_eq y₁ y₂
        let σ : Fin cand.l → Perm (Fin cand.m) := Function.update 1 b t
        obtain ⟨g, hgG, hge⟩ := hBase (mem_baseGroup.2 ⟨σ, fun j => by by_cases hj : j = b; subst hj; simpa [σ] using ht; simp [σ, Function.update_of_ne hj, T.one_mem], rfl⟩)
        let w : Wr cand.m cand.l := SemidirectProduct.inl σ
        have hwr : cand.wrToPerm w = g := (permCongrHom cand.coordVecEquiv).injective <| by
          change permCongrHom cand.coordVecEquiv (cand.wrToPerm w) = (permCongrHom cand.coordVecEquiv).toMonoidHom g
          rw [hge]; ext z j; simp [permCongrHom, Equiv.permCongr_apply, baseHom_apply, CartProdCand.coordVecEquiv, cand.coord_wrToPerm, w, cand.coord_coordInv]
        exact ⟨⟨t, ⟨w, hwr.symm ▸ hgG, rfl, by simp [w, σ, Function.update_of_ne hab], rfl, by simp [w, σ]⟩⟩, hty⟩⟩
    exact hnt.elim (fun h1 => h1 (hpair_tr c₁ c₂ hne)) (fun h2 => h2 (hpair_tr c₂ c₁ hne.symm))
  have hreach_eq : ∀ c₁ c₂ : Fin cand.l, (paLinkGraph cand (GalLab f ℓ) x₀).Reachable c₁ c₂ → c₁ = c₂ := by
    rintro c₁ c₂ ⟨walk⟩; cases walk with | nil => rfl | cons hadj _ => exact absurd hadj (hno_edge _ _)
  have hsing : ∀ B ∈ parts, B.length = 1 := fun B hB => by
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil B (hNeNd B hB).1
    have hsub : ∀ d ∈ B, d = c := fun d hd => (hreach_eq c d ((hReach c d).1 ⟨B, hB, hc, hd⟩)).symm
    cases hBeq : B with
    | nil => exact absurd hBeq (hNeNd B hB).1
    | cons a rest => cases rest with
      | nil => rfl
      | cons b _ => have hnd := (hNeNd B hB).2; rw [hBeq, List.nodup_cons] at hnd; exact absurd (((hsub a (by rw [hBeq]; simp)).trans (hsub b (by rw [hBeq]; simp)).symm) ▸ List.mem_cons_self) hnd.1
  refine ⟨hsing, ?_⟩
  have hnd_fl : parts.flatten.Nodup := List.nodup_flatten.2 ⟨fun B hB => (hNeNd B hB).2, hPartsNd.imp_of_mem fun hB₁ hB₂ hne x hx₁ hx₂ => hne (hDisj _ hB₁ _ hB₂ x hx₁ hx₂)⟩
  have hcard : parts.flatten.length = cand.l := by
    have h := List.toFinset_card_of_nodup hnd_fl
    have hset : parts.flatten.toFinset = Finset.univ := Finset.ext fun c => by simp only [List.mem_toFinset, Finset.mem_univ, iff_true, List.mem_flatten]; exact hCov c
    rw [hset, Finset.card_univ, Fintype.card_fin] at h; exact h.symm
  rw [List.length_flatten, List.map_congr_left (g := fun _ => 1) fun B hB => hsing B hB, List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at hcard; exact hcard

/-- Uniform `PolyB` cost bound for `paLinkingIrredTestP`. -/
theorem paLinkingIrredTestP_cost (hO : Level0Spec O) (hA : AnsSizeBound O) {B_c₀ : ℕ → ℕ} (hB_c₀ : PolyB B_c₀) :
    ∃ K : ℕ, ∀ f a (cand : CartProdCand f.natDegree) (td : CoordTowerData f.natDegree cand),
      bitLen td.c₀ ≤ B_c₀ (inSize f a) → (paLinkingIrredTestP f a cand td).cost O ≤ K * (inSize f a + 2) ^ K := by
  let BN : ℕ → ℕ := fun X => X * X
  let Bc : ℕ → ℕ := fun X => (BN X) ^ 2 * 2 + 1
  let Bs : ℕ → ℕ := fun X => BN X * (X + 1) + 1
  let Bm : ℕ → ℕ := fun X => 2 * (X * (B_c₀ X + 7) + 5) + ((BN X) ^ 2 * 2 + 3) + 12
  have hBN : PolyB BN := by dsimp only [BN]; polyB_auto
  have hBc : PolyB Bc := by dsimp only [Bc, BN]; polyB_auto
  have hBs : PolyB Bs := by dsimp only [Bs, BN]; polyB_auto
  have hBm : PolyB Bm := by dsimp only [Bm, BN]; polyB_auto
  obtain ⟨K1, hK1⟩ := firstSomeLabResP_cost hO hA hBc hBN hBs hBm
  obtain ⟨Kfac, hKfac⟩ := resFactorWithOrbitsP_cost hO hA
  obtain ⟨Kgc, hKgc⟩ := graphComponentsP_cost hO
  obtain ⟨K₀, hK₀⟩ := hO.cost
  let Fb : ℕ → ℕ := fun X => cbd Kfac (cbd K1 X)
  let G : ℕ → ℕ := fun X => cbd K1 X + Fb X + (X * X * (X + 1) * (Fb X + 1) + X + 2) * (K₀ * 3 ^ K₀) + cbd Kgc X
  obtain ⟨K, hK⟩ : PolyB G := by dsimp only [G, Fb]; polyB_auto
  refine ⟨K, fun f a cand td hc₀ => ?_⟩
  set X := inSize f a with hX
  have hdeg : f.natDegree ≤ X := (natDegree_le_polySize f).trans (by simp [X, inSize])
  have hlm : cand.l * cand.m ≤ X := (cartProdCand_mul_le cand).1.trans hdeg
  have hl : cand.l ≤ X := (cartProdCand_mul_le cand).2.1.trans hdeg
  have hm : cand.m ≤ X := (cartProdCand_mul_le cand).2.2.trans hdeg
  set N := (cand.l * cand.m) * (cand.l * cand.m)
  have hN : N ≤ BN X := Nat.mul_le_mul hlm hlm
  have hN2 : N ^ 2 ≤ (BN X) ^ 2 := Nat.pow_le_pow_left hN 2
  obtain ⟨hc1, hout1⟩ := hK1 f a N (N * (f.natDegree + 1) + 1)
    ((List.range (N ^ 2 * 2 + 1)).map fun r : ℕ => r + 1) (fun lam idx => coordPairSLP cand td.c₀ lam (coordPairEnum cand idx))
    (by simp only [List.length_map, List.length_range, Bc, ← hX]; omega) (by rw [← hX]; exact hN)
    (by dsimp only [Bs]; rw [← hX]; have := Nat.mul_le_mul hN (show f.natDegree + 1 ≤ X + 1 by omega); omega)
    (fun lam hlam idx => (slpMeasure_coordPairSLP_le cand td.c₀ lam _).trans <| by
      simp only [List.mem_map, List.mem_range] at hlam; obtain ⟨r, hr, rfl⟩ := hlam
      have hbl : bitLen ((r + 1 : ℕ) : ℤ) ≤ (BN X) ^ 2 * 2 + 3 := (bitLen_le_natAbs_add_two _).trans (by omega)
      have hmul : f.natDegree * (bitLen td.c₀ + 7) ≤ X * (B_c₀ X + 7) := Nat.mul_le_mul hdeg (by omega)
      dsimp only [Bm]; rw [← hX]; omega)
  rw [← hX] at hc1 hout1
  unfold paLinkingIrredTestP; dsimp only; rw [Prog.cost_bind]
  change (firstSomeLabResP f a N (N * (f.natDegree + 1) + 1)
      ((List.range (N ^ 2 * 2 + 1)).map fun r : ℕ => r + 1) (fun lam idx => coordPairSLP cand td.c₀ lam (coordPairEnum cand idx))).cost O + _ ≤ _
  cases hres : (firstSomeLabResP f a N (N * (f.natDegree + 1) + 1)
      ((List.range (N ^ 2 * 2 + 1)).map fun r : ℕ => r + 1) (fun lam idx => coordPairSLP cand td.c₀ lam (coordPairEnum cand idx))).run O with
  | none =>
    simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
    have hst := (cost_stepsLinP hK₀ (cand.l + 1)).trans (Nat.mul_le_mul_right _ (by omega : cand.l + 1 ≤ X * X * (X + 1) * (Fb X + 1) + X + 2))
    exact (by dsimp only [G]; omega : _ ≤ G X).trans (hK X)
  | some triple =>
    rcases triple with ⟨lam, R, b⟩; dsimp only; rw [Prog.cost_bind, Prog.cost_bind]
    have hRsz := hout1 lam R b hres; obtain ⟨hfc0, hfo0⟩ := hKfac R b N
    have hfc : (resFactorOrbitsP R b N).cost O ≤ Fb X := by simp only [resFactorOrbitsP, Prog.cost_bind, Prog.cost_pure', add_zero]; exact hfc0.trans (cbd_mono Kfac hRsz)
    have hfo : (((resFactorOrbitsP R b N).run O).map List.length).sum + ((resFactorOrbitsP R b N).run O).length ≤ Fb X := by
      have h1 := hfo0.trans (cbd_mono Kfac hRsz); simp only [resFactorOrbitsP, Prog.run_bind, Prog.run_pure', List.map_map, List.length_map]; dsimp only [Function.comp_def, Fb] at h1 ⊢; omega
    have hmul : cand.l * cand.l * (cand.m + 1) * ((((resFactorOrbitsP R b N).run O).map List.length).sum + ((resFactorOrbitsP R b N).run O).length + 1) + 1 ≤ X * X * (X + 1) * (Fb X + 1) + X + 2 := by
      have hprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hl hl) (Nat.add_le_add_right hm 1)) (Nat.add_le_add_right hfo 1)
      omega
    have hst := (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ hmul)
    have hgc : (paLinkCompsP cand ⟨0, by have := cand.hm; omega⟩ ((resFactorOrbitsP R b N).run O)).cost O ≤ cbd Kgc X :=
      (hKgc (paLinkGraphData cand ⟨0, by have := cand.hm; omega⟩ ((resFactorOrbitsP R b N).run O))).trans (cbd_mono Kgc hl)
    exact (by dsimp only [G, N] at hc1 hfc hst hgc ⊢; omega : _ ≤ G X).trans (hK X)

/-! ### Semantics, Soundness, Completeness, and `PolyB` Cost of `paCrossRatioInvP` -/

/-- Exact evaluation semantics of `buildCrossRatioSLP` over any commutative ring `R`
(direct corollary of `OuterShared.composeSLPs_eval` and `PolyTools.eval_ordered4LinearSumSLP`). -/
theorem buildCrossRatioSLP_eval {n : ℕ} {R : Type*} [CommRing R] (pts : List (SLP n))
    (ws : List (ℤ × (Fin 4 → Fin n))) (S : List (Fin 4 → Fin n)) (x : Fin n → R) :
    (buildCrossRatioSLP pts ws S).eval x = (comboMultilinearSLP n 4 ws S).eval (fun i : Fin n => (pts.getD i.1 ⟨[]⟩).eval x) := by
  unfold buildCrossRatioSLP
  rw [OuterShared.composeSLPs_eval, OuterShared.composeSLPs_eval, SExpr.eval_toSLP, SExpr.eval_sumE,
    eval_comboMultilinearSLP, List.map_map]
  set y : Fin n → R := fun i => (pts.getD i.1 ⟨[]⟩).eval x
  refine congrArg List.sum (List.ext_getElem (by simp) fun i h1 h2 => ?_)
  simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, SExpr.eval]
  have hi : i < ws.length := by simpa using h2
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi),
    List.getElem_map, List.getElem_map, eval_ordered4LinearSumSLP, List.map_map]
  congr 1; congr 1
  exact List.map_congr_left fun u _ => by simp [y, Fin.prod_univ_four, mul_assoc]

private lemma mem_nonIdPerms4 {σ : Perm (Fin 4)} (hσ : σ ≠ 1) : σ ∈ nonIdPerms4 := by
  refine List.mem_filter.2 ⟨?_, decide_eq_true hσ⟩
  let c : Perm (Fin 4) := if σ 3 = 3 then 1 else Equiv.swap (σ 3) 3
  have hc_mem : c ∈ ([1, Equiv.swap 0 3, Equiv.swap 1 3, Equiv.swap 2 3] : List (Perm (Fin 4))) := by dsimp only [c]; generalize σ 3 = x; fin_cases x <;> simp
  have hc_inv : c * c = 1 := by dsimp only [c]; split_ifs <;> simp
  have hc3 : (c * σ) 3 = 3 := by dsimp only [c, Perm.mul_apply]; split_ifs with h <;> simp [h]
  let σ₁ := c * σ
  have hσ₁2_ne : σ₁ 2 ≠ 3 := fun h => absurd (σ₁.injective (h.trans hc3.symm)) (by decide)
  let b : Perm (Fin 4) := if σ₁ 2 = 2 then 1 else Equiv.swap (σ₁ 2) 2
  have hb_mem : b ∈ ([1, Equiv.swap 0 2, Equiv.swap 1 2] : List (Perm (Fin 4))) := by dsimp only [b]; generalize h2 : σ₁ 2 = x; rw [h2] at hσ₁2_ne; fin_cases x <;> simp_all
  have hb_inv : b * b = 1 := by dsimp only [b]; split_ifs <;> simp
  have hb3 : b 3 = 3 := by dsimp only [b]; split_ifs; rfl; exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hσ₁2_ne) (by decide)
  let σ₂ := b * σ₁
  have hσ₂3 : σ₂ 3 = 3 := by change b ((c * σ) 3) = 3; rw [hc3, hb3]
  have hσ₂2 : σ₂ 2 = 2 := by dsimp only [σ₂, b, Perm.mul_apply]; split_ifs with h <;> simp [h]
  have hσ₂_mem : σ₂ ∈ ([1, Equiv.swap 0 1] : List (Perm (Fin 4))) := by
    have h12 : σ₂ 1 ≠ 2 := fun h => absurd (σ₂.injective (h.trans hσ₂2.symm)) (by decide)
    have h13 : σ₂ 1 ≠ 3 := fun h => absurd (σ₂.injective (h.trans hσ₂3.symm)) (by decide)
    have h02 : σ₂ 0 ≠ 2 := fun h => absurd (σ₂.injective (h.trans hσ₂2.symm)) (by decide)
    have h03 : σ₂ 0 ≠ 3 := fun h => absurd (σ₂.injective (h.trans hσ₂3.symm)) (by decide)
    by_cases h1 : σ₂ 1 = 0
    · have h0 : σ₂ 0 = 1 := by
        have h00 : σ₂ 0 ≠ 0 := fun h => absurd (σ₂.injective (h.trans h1.symm)) (by decide)
        generalize σ₂ 0 = y at h00 h02 h03; fin_cases y <;> simp_all
      simp only [List.mem_cons, List.not_mem_nil, or_false]; right; ext i; fin_cases i
      · change (σ₂ 0).1 = _; rw [h0]; rfl
      · change (σ₂ 1).1 = _; rw [h1]; rfl
      · change (σ₂ 2).1 = _; rw [hσ₂2]; rfl
      · change (σ₂ 3).1 = _; rw [hσ₂3]; rfl
    · have h1' : σ₂ 1 = 1 := by generalize σ₂ 1 = y at h1 h12 h13; fin_cases y <;> simp_all
      have h0' : σ₂ 0 = 0 := by
        have h01 : σ₂ 0 ≠ 1 := fun h => absurd (σ₂.injective (h.trans h1'.symm)) (by decide)
        generalize σ₂ 0 = y at h01 h02 h03; fin_cases y <;> simp_all
      simp only [List.mem_cons, List.not_mem_nil, or_false]; left; ext i; fin_cases i
      · change (σ₂ 0).1 = _; rw [h0']; rfl
      · change (σ₂ 1).1 = _; rw [h1']; rfl
      · change (σ₂ 2).1 = _; rw [hσ₂2]; rfl
      · change (σ₂ 3).1 = _; rw [hσ₂3]; rfl
  have heq : c * b * σ₂ = σ := by
    dsimp only [σ₂, σ₁]; calc c * b * (b * (c * σ)) = c * (b * b) * (c * σ) := by group
      _ = (c * c) * σ := by rw [hb_inv, mul_one]; group
      _ = σ := by rw [hc_inv, one_mul]
  rw [← heq]; unfold allPerms4
  exact List.mem_flatMap.2 ⟨c, hc_mem, List.mem_flatMap.2 ⟨b, hb_mem, List.mem_map.2 ⟨σ₂, hσ₂_mem, rfl⟩⟩⟩

private lemma listSetNe_iff {α : Type*} [DecidableEq α] (l₁ l₂ : List α) : listSetNe l₁ l₂ = true ↔ l₁.toFinset ≠ l₂.toFinset := by
  simp only [listSetNe, Bool.or_eq_true, List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  exact ⟨fun h heq => h.elim (fun ⟨_, hx1, hx2⟩ => hx2 (List.mem_toFinset.1 (heq ▸ List.mem_toFinset.2 hx1))) (fun ⟨_, hx2, hx1⟩ => hx1 (List.mem_toFinset.1 (heq.symm ▸ List.mem_toFinset.2 hx2))),
    fun hne => by by_contra h; push Not at h; exact hne (Finset.ext fun x => by simp only [List.mem_toFinset]; exact ⟨h.1 x, h.2 x⟩)⟩

/-- Soundness of `paCrossRatioInvP`. -/
theorem paCrossRatioInvP_sound (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {pts : List (SLP f.natDegree)} {col4 : List (Fin 4 → ℕ)} {J : SLP f.natDegree} (hrun : (paCrossRatioInvP f a pts col4).run O = some J) :
    let S := col4ToFinTuples f.natDegree col4
    S ≠ [] ∧ S.Nodup ∧ ∃ ws : List (ℤ × (Fin 4 → Fin f.natDegree)),
      (∀ (R : Type*) [CommRing R] (x : Fin f.natDegree → R), J.eval x = (comboMultilinearSLP f.natDegree 4 ws S).eval (fun i => (pts.getD i.1 ⟨[]⟩).eval x)) ∧
      (∀ (R : Type*) [CommRing R] (x : Fin f.natDegree → R) (π πp : Perm (Fin f.natDegree)),
        (∀ i : Fin f.natDegree, (pts.getD i.1 ⟨[]⟩).eval (fun k => x (π k)) = (pts.getD (πp i).1 ⟨[]⟩).eval x) →
        TupleSetStable S πp → J.eval (fun k => x (π k)) = J.eval x) ∧
      slpVal ℓ (comboMultilinearSLP f.natDegree 4 ws S) ≠ 0 ∧
      (∀ σ : Perm (Fin 4), S.toFinset ≠ (S.map fun u j => u (σ j)).toFinset →
        slpVal ℓ (comboMultilinearSLP f.natDegree 4 ws S) ≠ slpVal ℓ (comboMultilinearSLP f.natDegree 4 ws (S.map fun u j => u (σ j)))) := by
  classical
  intro S
  unfold paCrossRatioInvP at hrun; rw [Prog.run_bind] at hrun; dsimp only at hrun
  split_ifs at hrun with hEmp
  · simp at hrun
  · rw [Prog.run_bind] at hrun
    cases hm : (multilinearSepP f a 4 (crossRatioSepPairs S)).run O with
    | none => rw [hm] at hrun; simp at hrun
    | some ws =>
      rw [hm] at hrun; simp only [Prog.run_bind, Prog.run_pure', Option.some.injEq] at hrun; subst hrun
      obtain ⟨hws_len, -, hsep⟩ := multilinearSepP_sound hO hg 4 (crossRatioSepPairs S) ws hm
      have htake : ws.take (crossRatioSepPairs S).length = ws := List.take_of_length_le hws_len.le
      have hEmpF : S.isEmpty = false := Bool.eq_false_iff.2 hEmp
      have hSne : S ≠ [] := fun h => by rw [h] at hEmpF; simp at hEmpF
      have hSnd : S.Nodup := nodup_dedupFirst _
      refine ⟨hSne, hSnd, ws, fun R _ x => by rw [htake]; exact buildCrossRatioSLP_eval pts ws S x, fun R _ x π πp hpts hst => ?_, ?_, ?_⟩
      · rw [htake, buildCrossRatioSLP_eval, buildCrossRatioSLP_eval]
        have harg : (fun i : Fin f.natDegree => (pts.getD i.1 ⟨[]⟩).eval (fun k => x (π k))) = fun i => (pts.getD (πp i).1 ⟨[]⟩).eval x := funext hpts
        rw [harg, eval_comboMultilinearSLP_nodup ws hSnd, eval_comboMultilinearSLP_nodup ws hSnd]
        congr 1; refine List.map_congr_left fun p _ => congrArg ((p.1 : R) * ·) ?_
        let eπ : (Fin 4 → Fin f.natDegree) ≃ (Fin 4 → Fin f.natDegree) := ⟨fun u j => πp (u j), fun u j => πp⁻¹ (u j), fun _ => funext fun _ => by simp, fun _ => funext fun _ => by simp⟩
        exact Finset.sum_bij (fun u _ => eπ u) (fun u hu => List.mem_toFinset.2 ((hst u).1 (List.mem_toFinset.1 hu))) (fun _ _ _ _ h => eπ.injective h)
          (fun v hv => ⟨eπ.symm v, List.mem_toFinset.2 ((hst (eπ.symm v)).2 (by convert List.mem_toFinset.1 hv using 1; ext j; simp [eπ])), eπ.apply_symm_apply v⟩) (fun _ _ => rfl)
      · have hmem : (S, []) ∈ crossRatioSepPairs S := by unfold crossRatioSepPairs; simp [hEmpF]
        simpa [slpVal, eval_comboMultilinearSLP] using hsep (S, []) hmem
      · intro σ hne_set; have hσ1 : σ ≠ 1 := fun h => hne_set (by subst h; simp)
        exact hsep _ (List.mem_append_right _ (List.mem_filterMap.2 ⟨σ, mem_nonIdPerms4 hσ1, by dsimp only; rw [(listSetNe_iff _ _).2 hne_set]; rfl⟩))

/-- Completeness of `paCrossRatioInvP`. -/
theorem paCrossRatioInvP_complete (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (pts : List (SLP f.natDegree)) (col4 : List (Fin 4 → ℕ)) (hne : col4ToFinTuples f.natDegree col4 ≠ [])
    (hgal : ∀ π ∈ GalLab f ℓ, TupleSetStable (col4ToFinTuples f.natDegree col4) π) :
    ∃ J : SLP f.natDegree, (paCrossRatioInvP f a pts col4).run O = some J := by
  set S := col4ToFinTuples f.natDegree col4 with hS_def
  have hSnd : S.Nodup := nodup_dedupFirst _
  have hEmp : S.isEmpty = false := by cases hS : S with | nil => exact absurd hS hne | cons _ _ => rfl
  have hnd : ∀ p ∈ crossRatioSepPairs S, p.1.Nodup ∧ p.2.Nodup := fun p hp => by
    rcases List.mem_append.1 hp with hp | hp
    · simp only [hEmp, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hp; rw [hp]; exact ⟨hSnd, List.nodup_nil⟩
    · obtain ⟨σ, -, hσ⟩ := List.mem_filterMap.1 hp; dsimp only at hσ; split_ifs at hσ; cases hσ
      exact ⟨hSnd, hSnd.map fun u v h => funext fun j => by simpa using congrFun h (σ⁻¹ j)⟩
  have hne_p : ∀ p ∈ crossRatioSepPairs S, p.1.toFinset ≠ p.2.toFinset := fun p hp => by
    rcases List.mem_append.1 hp with hp | hp
    · simp only [hEmp, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hp; rw [hp]
      intro h0; obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil S hne; have := List.mem_toFinset.2 hu; rw [h0] at this; simp at this
    · obtain ⟨σ, -, hσ⟩ := List.mem_filterMap.1 hp; dsimp only at hσ; split_ifs at hσ with hdif; cases hσ; exact (listSetNe_iff _ _).1 hdif
  have hgal_p : ∀ p ∈ crossRatioSepPairs S, ∀ π ∈ GalLab f ℓ, TupleSetStable p.1 π ∧ TupleSetStable p.2 π := fun p hp π hπ => by
    rcases List.mem_append.1 hp with hp | hp
    · simp only [hEmp, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hp; rw [hp]; exact ⟨hgal π hπ, fun _ => by simp⟩
    · obtain ⟨σ, -, hσ⟩ := List.mem_filterMap.1 hp; dsimp only at hσ; split_ifs at hσ; cases hσ
      refine ⟨hgal π hπ, fun u => ?_⟩; simp only [List.mem_map]
      exact ⟨fun ⟨v, hv, h⟩ => ⟨fun j => π (v j), (hgal π hπ v).1 hv, h ▸ rfl⟩,
        fun ⟨w, hw, hwEq⟩ => ⟨fun j => π⁻¹ (w j), (hgal π hπ _).2 (by convert hw using 1; ext j; simp), funext fun j => π.injective (by simpa using congrFun hwEq j)⟩⟩
  obtain ⟨ws, hws, -⟩ := multilinearSepP_complete hO hg 4 (crossRatioSepPairs S) hnd hne_p hgal_p
  unfold paCrossRatioInvP; rw [Prog.run_bind]; dsimp only; rw [← hS_def]
  simp only [hEmp, Bool.false_eq_true, ↓reduceIte, Prog.run_bind, hws, Prog.run_pure']; exact ⟨_, rfl⟩

/-- Uniform `PolyB` cost bound for `paCrossRatioInvP`. -/
theorem paCrossRatioInvP_cost (hO : Level0Spec O) (hA : AnsSizeBound O) {B_col B_pts : ℕ → ℕ} (hB_col : PolyB B_col) (hB_pts : PolyB B_pts) :
    ∃ K : ℕ, ∀ f a (pts : List (SLP f.natDegree)) (col4 : List (Fin 4 → ℕ)),
      col4.length ≤ B_col (inSize f a) → (pts.map SLP.size).sum ≤ B_pts (inSize f a) →
      (paCrossRatioInvP f a pts col4).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Ksep, hKsep⟩ := cost_multilinearSepP hO hA; obtain ⟨K₀, hK₀⟩ := hO.cost
  have hnp_len : nonIdPerms4.length ≤ 24 := (List.length_filter_le _ _).trans (by simp [allPerms4])
  let G : ℕ → ℕ := fun X => (B_col X * (B_col X + 1) + X ^ 4 * 30 + B_pts X + 1) * (K₀ * 3 ^ K₀) +
    Ksep * (X + X ^ 4 + 25 + X ^ 4 + 4 + 2) ^ Ksep + (25 * (X ^ 4 + 1) + B_pts X + 1) * (K₀ * 3 ^ K₀)
  obtain ⟨K, hK⟩ : PolyB G := by dsimp only [G]; polyB_auto
  refine ⟨K, fun f a pts col4 hcol hpts => ?_⟩
  set X := inSize f a with hX; set S := col4ToFinTuples f.natDegree col4 with hS_def
  have hdeg : f.natDegree ≤ X := (natDegree_le_polySize f).trans (by simp [X, inSize])
  have hS_le : S.length ≤ X ^ 4 := by
    have hnd : S.Nodup := nodup_dedupFirst _
    have h1 : S.length ≤ Fintype.card (Fin 4 → Fin f.natDegree) := by rw [← List.toFinset_card_of_nodup hnd]; exact Finset.card_le_univ _
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1; exact h1.trans (Nat.pow_le_pow_left hdeg 4)
  have hpairs_len : (crossRatioSepPairs S).length ≤ 25 := by
    unfold crossRatioSepPairs; rw [List.length_append]
    have h1 : (if S.isEmpty then ([] : List (List (Fin 4 → Fin f.natDegree) × List (Fin 4 → Fin f.natDegree))) else [(S, [])]).length ≤ 1 := by split_ifs <;> simp
    exact Nat.add_le_add h1 ((List.length_filterMap_le _ _).trans hnp_len)
  have hmaxP : maxPairLen (crossRatioSepPairs S) ≤ X ^ 4 := by
    have hgen : ∀ (l : List (List (Fin 4 → Fin f.natDegree) × List (Fin 4 → Fin f.natDegree))) (m₀ : ℕ), m₀ ≤ X ^ 4 →
        (∀ p ∈ l, p.1.length ≤ X ^ 4 ∧ p.2.length ≤ X ^ 4) → l.foldl (fun m p => max m (max p.1.length p.2.length)) m₀ ≤ X ^ 4 := fun l => by
      induction l with
      | nil => intro _ hm₀ _; exact hm₀
      | cons x l ih => intro _ hm₀ hl; rw [List.foldl_cons]; have hx := hl x List.mem_cons_self; exact ih _ (max_le hm₀ (max_le hx.1 hx.2)) fun p hp => hl p (List.mem_cons_of_mem _ hp)
    refine hgen (crossRatioSepPairs S) 0 (Nat.zero_le _) fun p hp => ?_
    rcases List.mem_append.1 hp with hp | hp
    · split_ifs at hp
      · simp at hp
      · simp only [List.mem_singleton] at hp; rw [hp]; exact ⟨hS_le, by simp⟩
    · obtain ⟨σ, -, hσ⟩ := List.mem_filterMap.1 hp; dsimp only at hσ; split_ifs at hσ; cases hσ; exact ⟨hS_le, by simpa using hS_le⟩
  unfold paCrossRatioInvP; dsimp only; rw [← hS_def, Prog.cost_bind]
  have hc1 : (stepsLinP (col4.length * (col4.length + 1) + S.length * 30 + (pts.map SLP.size).sum + 1)).cost O ≤
      (B_col X * (B_col X + 1) + X ^ 4 * 30 + B_pts X + 1) * (K₀ * 3 ^ K₀) :=
    (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ (by have := Nat.mul_le_mul hcol (show col4.length + 1 ≤ B_col X + 1 by omega); omega))
  split_ifs with hEmp
  · simp only [Prog.cost_pure', add_zero]; exact hc1.trans ((by dsimp only [G]; omega : _ ≤ G X).trans (hK X))
  · rw [Prog.cost_bind]
    have hc2 : (multilinearSepP f a 4 (crossRatioSepPairs S)).cost O ≤ Ksep * (X + X ^ 4 + 25 + X ^ 4 + 4 + 2) ^ Ksep :=
      (hKsep f a 4 (crossRatioSepPairs S)).trans (Nat.mul_le_mul_left Ksep (Nat.pow_le_pow_left (by rw [← hX]; have := Nat.pow_le_pow_left hdeg 4; omega) Ksep))
    cases hm : (multilinearSepP f a 4 (crossRatioSepPairs S)).run O with
    | none => simp only [Prog.cost_pure', add_zero]; exact (by dsimp only [G]; omega : _ ≤ G X).trans (hK X)
    | some ws =>
      simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
      have hws_len : (ws.take (crossRatioSepPairs S).length).length ≤ 25 := (List.length_take_le _ _).trans hpairs_len
      have hmul3 : (ws.take (crossRatioSepPairs S).length).length * (S.length + 1) ≤ 25 * (X ^ 4 + 1) := Nat.mul_le_mul hws_len (by omega)
      have hc3 : (stepsLinP ((ws.take (crossRatioSepPairs S).length).length * (S.length + 1) + (pts.map SLP.size).sum + 1)).cost O ≤
          (25 * (X ^ 4 + 1) + B_pts X + 1) * (K₀ * 3 ^ K₀) := (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ (by omega))
      exact (by dsimp only [G]; omega : _ ≤ G X).trans (hK X)

end Tier0Specs

/-! ## Section 4: Classical Product-Action Socle Certification (`T^l = soc(G')`) -/
section ClassicalSocleCert

/-- Component stabilizer projection `H_c = (G'_c)|_Ω` for `G' ≤ Perm (Fin l → Ω)`. -/
def paProdCompGroup {Ω : Type*} {l : ℕ} (G' : Subgroup (Perm (Fin l → Ω))) (c : Fin l) : Subgroup (Perm Ω) where
  carrier := {h | ∃ g ∈ G', ∃ τ : Perm (Fin l), ∃ σ : Fin l → Perm Ω, (∀ z i, g z (τ i) = σ i (z i)) ∧ τ c = c ∧ σ c = h}
  one_mem' := ⟨1, G'.one_mem, 1, 1, fun _ _ => rfl, rfl, rfl⟩
  mul_mem' := by rintro _ _ ⟨g₁, hg₁, τ₁, σ₁, hf₁, hτ₁, rfl⟩ ⟨g₂, hg₂, τ₂, σ₂, hf₂, hτ₂, rfl⟩; exact ⟨g₁ * g₂, G'.mul_mem hg₁ hg₂, τ₁ * τ₂, _, productForm_mul hf₁ hf₂, by simp [Perm.mul_apply, hτ₁, hτ₂], by simp [hτ₂]⟩
  inv_mem' := by rintro _ ⟨g, hg, τ, σ, hf, hτ, rfl⟩; have hi : τ⁻¹ c = c := Perm.inv_eq_iff_eq.2 hτ.symm; exact ⟨g⁻¹, G'.inv_mem hg, τ⁻¹, _, productForm_inv hf, hi, by simp [hi]⟩

private lemma productForm_unique {Ω : Type*} [Nontrivial Ω] {l : ℕ} {g : Perm (Fin l → Ω)}
    {τ₁ τ₂ : Perm (Fin l)} {σ₁ σ₂ : Fin l → Perm Ω}
    (h₁ : ∀ z i, g z (τ₁ i) = σ₁ i (z i)) (h₂ : ∀ z i, g z (τ₂ i) = σ₂ i (z i)) : τ₁ = τ₂ ∧ σ₁ = σ₂ := by
  classical
  have hτ : τ₁ = τ₂ := Equiv.ext fun i => by
    by_contra hne; obtain ⟨a, b, hab⟩ := exists_pair_ne Ω
    let z0 : Fin l → Ω := fun _ => a; let z1 := Function.update z0 i b
    have hne' : τ₂.symm (τ₁ i) ≠ i := fun h => hne (by have := congrArg τ₂ h; rwa [Equiv.apply_symm_apply] at this)
    have p0 := h₂ z0 (τ₂⁻¹ (τ₁ i)); have p1 := h₂ z1 (τ₂⁻¹ (τ₁ i)); rw [perm_apply_inv_self] at p0 p1
    have ha : g z0 (τ₁ i) = g z1 (τ₁ i) := by rw [p0, p1]; congr 1; simp only [z1]; exact (Function.update_of_ne hne' b z0).symm
    rw [h₁ z0 i, h₁ z1 i] at ha; simp only [z1, Function.update_self] at ha; exact hab ((σ₁ i).injective ha)
  subst hτ; exact ⟨rfl, funext fun i => Equiv.ext fun x => (h₁ (fun _ => x) i).symm.trans (h₂ (fun _ => x) i)⟩

private lemma baseHom_injective {Ω : Type*} [Nonempty Ω] {l : ℕ} : Function.Injective (baseHom Ω l) := fun _ _ h =>
  funext fun i => Equiv.ext fun x => by simpa [baseHom_apply] using congrFun (congrArg (fun g : Perm (Fin l → Ω) => g (fun _ => x)) h) i

private lemma baseHom_conj_productForm {Ω : Type*} {l : ℕ} {g : Perm (Fin l → Ω)}
    {τ : Perm (Fin l)} {σ : Fin l → Perm Ω} (hf : ∀ z i, g z (τ i) = σ i (z i)) (ρ : Fin l → Perm Ω) :
    g * baseHom Ω l ρ * g⁻¹ = baseHom Ω l (fun j => σ (τ⁻¹ j) * ρ (τ⁻¹ j) * (σ (τ⁻¹ j))⁻¹) := by
  ext z j; have h1 := hf (baseHom Ω l ρ (g⁻¹ z)) (τ⁻¹ j); have h2 := productForm_inv hf z j
  rw [perm_apply_inv_self] at h1; simp only [Perm.mul_apply, h1, baseHom_apply, h2]

private lemma exists_minimalNormal_of_nontrivial {G : Type*} [Group G] [Finite G] [Nontrivial G] : ∃ M : Subgroup G, IsMinimalNormal M := by
  classical
  have hex : ∃ n : ℕ, ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ Nat.card N = n := ⟨Nat.card (⊤ : Subgroup G), ⊤, inferInstance, top_ne_bot, rfl⟩
  obtain ⟨M, hMn, hMne, hMc⟩ := Nat.find_spec hex
  refine ⟨M, hMn, hMne, fun N hNn hNM => ?_⟩
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  · right; have hcard_eq : Nat.card N = Nat.card M := le_antisymm (Subgroup.card_le_of_le hNM) (hMc ▸ Nat.find_min' hex ⟨N, hNn, hbot, rfl⟩)
    let _ : Fintype M := Fintype.ofFinite M; let _ : Fintype N := Fintype.ofFinite N
    have hbij := (Fintype.bijective_iff_injective_and_card (Subgroup.inclusion hNM)).2 ⟨Subgroup.inclusion_injective hNM, by simpa [Nat.card_eq_fintype_card] using hcard_eq⟩
    exact le_antisymm hNM fun x hx => by obtain ⟨y, hy⟩ := hbij.2 ⟨x, hx⟩; have hEq : (y : G) = x := congrArg Subtype.val hy; exact hEq ▸ y.2

private lemma isPretransitive_of_minimalNormal {Ω : Type*} {G : Subgroup (Perm Ω)} (hprim : IsPreprimitive G Ω) {M : Subgroup G} (hM : IsMinimalNormal M) :
    IsPretransitive (M.map G.subtype) Ω := by
  classical
  have hne_orb : ∃ x : Ω, ¬ (MulAction.orbit (M.map G.subtype) x).Subsingleton := by
    by_contra hall; push Not at hall; apply hM.2.1; rw [eq_bot_iff]; intro g hg; rw [Subgroup.mem_bot]
    exact Subtype.ext <| Equiv.ext fun x => hall x ⟨⟨g.1, ⟨g, hg, rfl⟩⟩, rfl⟩ ⟨1, rfl⟩
  obtain ⟨x, hx⟩ := hne_orb
  have hB : MulAction.IsBlock G (MulAction.orbit (M.map G.subtype) x) := by
    rw [MulAction.isBlock_iff_smul_eq_or_disjoint]; intro g
    by_cases hdisj : Disjoint (g • MulAction.orbit (M.map G.subtype) x) (MulAction.orbit (M.map G.subtype) x)
    · exact Or.inr hdisj
    · left; rw [Set.not_disjoint_iff] at hdisj
      obtain ⟨y, ⟨z, ⟨⟨_, ⟨m₁, hm₁, rfl⟩⟩, rfl⟩, rfl⟩, ⟨⟨_, ⟨m₂, hm₂, rfl⟩⟩, hy2⟩⟩ := hdisj
      ext w; simp only [Set.mem_smul_set, MulAction.mem_orbit_iff]
      refine ⟨fun ⟨u, ⟨⟨_, ⟨m, hm, rfl⟩⟩, hu⟩, hgw⟩ => ?_, fun ⟨⟨_, ⟨m, hm, rfl⟩⟩, hmw⟩ => ?_⟩
      · refine ⟨⟨(g * m * m₁⁻¹ * g⁻¹ * m₂).1, ⟨g * m * m₁⁻¹ * g⁻¹ * m₂, M.mul_mem (hM.1.conj_mem _ (M.mul_mem hm (M.inv_mem hm₁)) g) hm₂, rfl⟩⟩, ?_⟩
        change (g.1 * m.1 * m₁.1⁻¹ * g.1⁻¹ * m₂.1) x = w; have h1 : m₂.1 x = g.1 (m₁.1 x) := hy2; have h2 : g.1 (m.1 x) = w := by rw [← hgw, ← hu]; rfl
        simp [Perm.mul_apply, h1, h2]
      · refine ⟨(g⁻¹ * m * m₂⁻¹ * g * m₁).1 x, ⟨⟨(g⁻¹ * m * m₂⁻¹ * g * m₁).1, ⟨g⁻¹ * m * m₂⁻¹ * g * m₁, M.mul_mem (by simpa [mul_assoc] using hM.1.conj_mem _ (M.mul_mem hm (M.inv_mem hm₂)) g⁻¹) hm₁, rfl⟩⟩, rfl⟩, ?_⟩
        change g.1 ((g.1⁻¹ * m.1 * m₂.1⁻¹ * g.1 * m₁.1) x) = w; have h1 : g.1 (m₁.1 x) = m₂.1 x := hy2.symm; have h2 : m.1 x = w := hmw
        simp [Perm.mul_apply, h1, h2]
  have huniv := (hprim.isTrivialBlock_of_isBlock hB).resolve_left hx
  refine ⟨fun a b => ?_⟩
  obtain ⟨m₁, hm₁⟩ := (show a ∈ MulAction.orbit (M.map G.subtype) x by rw [huniv]; trivial)
  obtain ⟨m₂, hm₂⟩ := (show b ∈ MulAction.orbit (M.map G.subtype) x by rw [huniv]; trivial)
  change m₁ • x = a at hm₁; change m₂ • x = b at hm₂; exact ⟨m₂ * m₁⁻¹, by rw [mul_smul, ← hm₁, inv_smul_smul, hm₂]⟩

private lemma isSolvable_of_inj {A B : Type*} [Group A] [Group B] [Group.IsSolvable B] (f : A →* B) (hf : Function.Injective f) : Group.IsSolvable A := by
  obtain ⟨n, hn⟩ := ‹Group.IsSolvable B›.solvable; refine ⟨⟨n, eq_bot_iff.2 fun a ha => Subgroup.mem_bot.2 (hf ?_)⟩⟩
  have hmap : ∀ k, (Subgroup.derivedSeries A k).map f ≤ Subgroup.derivedSeries B k := fun k => by
    induction k with | zero => simp | succ k ih => rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ, Subgroup.map_commutator]; exact Subgroup.commutator_mono ih ih
  have := hmap n ⟨a, ha, rfl⟩; rw [hn, Subgroup.mem_bot] at this; simpa using this

private lemma isSolvable_pi_fin {A : Type*} [Group A] [Group.IsSolvable A] (l : ℕ) : Group.IsSolvable (Fin l → A) := by
  obtain ⟨n, hn⟩ := ‹Group.IsSolvable A›.solvable; refine ⟨⟨n, eq_bot_iff.2 fun f hf => Subgroup.mem_bot.2 (funext fun i => ?_)⟩⟩
  have hmap : ∀ k, (Subgroup.derivedSeries (Fin l → A) k).map (Pi.evalMonoidHom (fun _ : Fin l => A) i) ≤ Subgroup.derivedSeries A k := fun k => by
    induction k with | zero => simp | succ k ih => rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ, Subgroup.map_commutator]; exact Subgroup.commutator_mono ih ih
  have := hmap n ⟨f, hf, rfl⟩; rwa [hn, Subgroup.mem_bot] at this

/-- **`PA` Classical Socle Certification (`pa_socle_of_classical_comp`)**:
certifies `baseGroup T l ≤ G'` and `T^l = soc(G')` from `BaddeleyPraegerSchneider2004`,
`LiebeckPraegerSaxl1990`, `KohlOutBound`, and `9 ≤ d`, unconditionally (no unproved symplectic generation parameter). -/
theorem pa_socle_of_classical_comp (hPrimLit : PrimitiveLiterature) {Ω : Type} [Fintype Ω] [DecidableEq Ω] (hΩ : 2 ≤ Fintype.card Ω)
    {l : ℕ} (hl : 2 ≤ l) {H T : Subgroup (Perm Ω)} {p : ℕ} [Fact p.Prime] {e d : ℕ} (he : 1 ≤ e) (hd9 : 9 ≤ d)
    (hH_prim : IsPreprimitive H Ω) (hT_le : T ≤ H) (hT_norm : (T.subgroupOf H).Normal) (hSimple : IsSimpleGroup T)
    (hNonab : ∃ x y : T, x * y ≠ y * x) (hCent : Subgroup.centralizer (T : Set (Perm Ω)) ⊓ H = ⊥)
    (hClassAct : IsClassicalSubspaceAction T p e d) {G' : Subgroup (Perm (Fin l → Ω))} (hprim : IsPreprimitive G' (Fin l → Ω))
    (hTop : G' ≤ productGroup H l) (c₀ : Fin l) (hTc₀ : T ≤ paProdCompGroup G' c₀) :
    baseGroup T l ≤ G' ∧ IsMinimalNormal ((baseGroup T l).subgroupOf G') ∧
    ∀ M : Subgroup G', IsMinimalNormal M → M.map G'.subtype = baseGroup T l := by
  classical
  let _ : Nontrivial Ω := Fintype.one_lt_card_iff_nontrivial.1 (by omega); let _ : Nonempty Ω := inferInstance
  have hT_conj : ∀ h ∈ H, ∀ t ∈ T, h * t * h⁻¹ ∈ T := fun h hh t ht => hT_norm.conj_mem ⟨t, hT_le ht⟩ ht ⟨h, hh⟩
  have htop_tr := top_transitive_of_isPreprimitive (G := G') (fun g hg => mem_wreathProd.1 ((hTop.trans (productGroup_mono le_top l)) hg))
  have hTc : ∀ c : Fin l, T ≤ paProdCompGroup G' c := fun c x hx => by
    obtain ⟨g, hgG, τ, σ, hf, hτ⟩ := htop_tr c₀ c; obtain ⟨τ', σ', hσ', hf'⟩ := hTop hgG; obtain ⟨rfl, rfl⟩ := productForm_unique hf hf'
    have hconjT : (σ c₀)⁻¹ * x * σ c₀ ∈ T := by simpa using hT_conj (σ c₀)⁻¹ (H.inv_mem (hσ' c₀)) x hx
    obtain ⟨g₁, hg₁, τ₁, σ₁, hf₁, hτ₁, hσ₁⟩ := hTc₀ hconjT; have hinv : τ⁻¹ c = c₀ := by rw [← hτ]; exact τ.left_inv c₀
    exact ⟨g * g₁ * g⁻¹, G'.mul_mem (G'.mul_mem hgG hg₁) (G'.inv_mem hgG), τ * τ₁ * τ⁻¹, _, productForm_mul (productForm_mul hf hf₁) (productForm_inv hf),
      by simp [Perm.mul_apply, hinv, hτ₁, hτ], by simp [hinv, hτ₁, hσ₁, mul_assoc]⟩
  have hG'_nt : Nontrivial G' := by
    obtain ⟨a, ha⟩ := exists_ne (1 : T); obtain ⟨g, hgG, τ, σ, hf, _, hσc⟩ := hTc c₀ a.2
    refine ⟨⟨⟨g, hgG⟩, 1, fun h => ha (Subtype.ext ?_)⟩⟩
    have hg1 : g = 1 := congrArg Subtype.val h; subst hg1
    have ⟨_, hσ1⟩ := productForm_unique (τ₂ := 1) (σ₂ := 1) hf (fun _ _ => rfl); exact hσc.symm.trans (congrFun hσ1 c₀)
  have hmin_eq : ∀ N₀ : Subgroup G', IsMinimalNormal N₀ → N₀.map G'.subtype = baseGroup T l := by
    intro N₀ hN₀_min
    have hN₀_trans := isPretransitive_of_minimalNormal hprim hN₀_min
    have hN₀_baseH : N₀.map G'.subtype ≤ baseGroup H l := hPrimLit.bpsSocleInBase Ω H l G' hΩ hl hTop N₀ hN₀_min hN₀_trans
    let eBase : baseGroup H l ≃* (Fin l → H) :=
      (MulEquiv.ofBijective (⟨⟨fun f => ⟨baseHom Ω l (fun j => (f j).1), mem_baseGroup.2 ⟨_, fun j => (f j).2, rfl⟩⟩, Subtype.ext (map_one _)⟩, fun _ _ => Subtype.ext (map_mul _ _ _)⟩ : (Fin l → H) →* baseGroup H l)
        ⟨fun _ _ h => funext fun j => Subtype.ext (congrFun (baseHom_injective (congrArg Subtype.val h)) j),
         fun ⟨_, hg⟩ => let ⟨σ, hσ, hσeq⟩ := mem_baseGroup.1 hg; ⟨fun j => ⟨σ j, hσ j⟩, Subtype.ext hσeq⟩⟩).symm
    let toH : N₀ →* (Fin l → H) := eBase.toMonoidHom.comp (MonoidHom.codRestrict (G'.subtype.comp N₀.subtype) (baseGroup H l) fun x => hN₀_baseH ⟨x.1, x.2, rfl⟩)
    have htoH_eval : ∀ x : N₀, baseHom Ω l (fun j => (toH x j).1) = x.1.1 := fun x => congrArg Subtype.val (eBase.symm_apply_apply ⟨x.1.1, hN₀_baseH ⟨x.1, x.2, rfl⟩⟩)
    have hN₀_projT : ∀ c : Fin l, ∀ t ∈ T, ∃ x : N₀, (toH x c).1 = t := fun c => by
      let πc : Subgroup (Perm Ω) := (H.subtype.comp ((Pi.evalMonoidHom (fun _ : Fin l => H) c).comp toH)).range
      have hπc_leH : πc ≤ H := by rintro _ ⟨x, rfl⟩; exact (toH x c).2
      have hπc_normT : ∀ t ∈ T, ∀ y ∈ πc, t * y * t⁻¹ ∈ πc := by
        rintro t htT _ ⟨x, rfl⟩; obtain ⟨g, hgG, τ, ρ, hf, hτc, hρc⟩ := hTc c htT
        have hconj := hN₀_min.1.conj_mem x.1 x.2 ⟨g, hgG⟩; refine ⟨⟨_, hconj⟩, ?_⟩
        have hinv : τ⁻¹ c = c := Perm.inv_eq_iff_eq.2 hτc.symm
        have hval : (⟨⟨g, hgG⟩ * x.1 * ⟨g, hgG⟩⁻¹, hconj⟩ : N₀).1.1 = g * baseHom Ω l (fun j => (toH x j).1) * g⁻¹ := by change g * x.1.1 * g⁻¹ = _; rw [htoH_eval x]
        simpa [hinv, hρc] using congrFun (baseHom_injective ((htoH_eval ⟨_, hconj⟩).trans (hval.trans (baseHom_conj_productForm hf _)))) c
      have hπc_ne : πc ≠ ⊥ := fun hbot => by
        obtain ⟨u, v, huv⟩ := exists_pair_ne Ω; obtain ⟨⟨_, ⟨x, hx, rfl⟩⟩, hguv⟩ := hN₀_trans.exists_smul_eq (fun _ : Fin l => u) (fun _ : Fin l => v)
        have h1 : (toH ⟨x, hx⟩ c).1 = 1 := Subgroup.mem_bot.1 (hbot ▸ (⟨⟨x, hx⟩, rfl⟩ : _ ∈ πc))
        have h2 := congrFun hguv c; change x.1 (fun _ => u) c = v at h2; rw [← htoH_eval ⟨x, hx⟩, baseHom_apply, h1, Perm.one_apply] at h2; exact huv h2
      let J : Subgroup T := (πc ⊓ T).subgroupOf T
      have _ : J.Normal := ⟨fun ⟨n, _⟩ ⟨hnπ, hnT⟩ ⟨t, htT⟩ => ⟨hπc_normT t htT n hnπ, T.mul_mem (T.mul_mem htT hnT) (T.inv_mem htT)⟩⟩
      rcases hSimple.eq_bot_or_eq_top_of_normal J with hbot | htop
      · exfalso; apply hπc_ne; rw [eq_bot_iff]; intro y hy; rw [Subgroup.mem_bot]
        have hyC : y ∈ Subgroup.centralizer (T : Set (Perm Ω)) ⊓ H := ⟨Subgroup.mem_centralizer_iff.2 fun t htT => by
          have hcommT : y * t * y⁻¹ * t⁻¹ ∈ T := T.mul_mem (hT_conj y (hπc_leH hy) t htT) (T.inv_mem htT)
          have hcommπ : y * t * y⁻¹ * t⁻¹ ∈ πc := by rw [show y * t * y⁻¹ * t⁻¹ = y * (t * y⁻¹ * t⁻¹) by group]; exact πc.mul_mem hy (hπc_normT t htT y⁻¹ (πc.inv_mem hy))
          let u : T := ⟨y * t * y⁻¹ * t⁻¹, hcommT⟩; have hu : u ∈ J := ⟨hcommπ, hcommT⟩; rw [hbot, Subgroup.mem_bot] at hu
          have h1 : y * t * y⁻¹ * t⁻¹ = 1 := congrArg Subtype.val hu
          calc t * y = (y * t * y⁻¹ * t⁻¹)⁻¹ * (y * t) := by group
            _ = y * t := by rw [h1, inv_one, one_mul], hπc_leH hy⟩
        rwa [hCent, Subgroup.mem_bot] at hyC
      · intro t htT; exact (htop.symm ▸ Subgroup.mem_top (⟨t, htT⟩ : T) : (⟨t, htT⟩ : T) ∈ J).1
    have hN₀_baseT : N₀.map G'.subtype ≤ baseGroup T l := by
      let K₀ : Subgroup G' := (N₀.map G'.subtype ⊓ baseGroup T l).subgroupOf G'
      have hK₀n : K₀.Normal := ⟨fun n ⟨⟨n₀, hn₀, hneq⟩, hnT⟩ g =>
        ⟨⟨g * n₀ * g⁻¹, hN₀_min.1.conj_mem n₀ hn₀ g, by rw [show n₀ = n from Subtype.ext hneq]⟩, by
          obtain ⟨σ, hσ, hσeq⟩ := mem_baseGroup.1 hnT; obtain ⟨τ, ρ, hρ, hf⟩ := hTop g.2
          exact mem_baseGroup.2 ⟨_, fun j => hT_conj (ρ (τ⁻¹ j)) (hρ _) (σ (τ⁻¹ j)) (hσ _), (baseHom_conj_productForm hf _).symm.trans (by rw [hσeq]; rfl)⟩⟩⟩
      rcases hN₀_min.2.2 K₀ hK₀n (fun _ ⟨⟨_, hy, hyx⟩, _⟩ => by rwa [← Subtype.ext hyx]) with hbot | htop
      · exfalso
        have _ : Group.IsSolvable (MulAut T ⧸ innAut T) := (hPrimLit.kohl T hSimple hNonab).2.1
        let conjH : H →* MulAut T :=
          { toFun := fun h =>
              { toFun := fun t => ⟨h.1 * t.1 * h.1⁻¹, hT_conj h.1 h.2 t.1 t.2⟩
                invFun := fun t => ⟨h.1⁻¹ * t.1 * h.1, by simpa using hT_conj h.1⁻¹ (H.inv_mem h.2) t.1 t.2⟩
                left_inv := fun _ => Subtype.ext (by group)
                right_inv := fun _ => Subtype.ext (by group)
                map_mul' := fun a b => Subtype.ext (by change h.1 * (a.1 * b.1) * h.1⁻¹ = (h.1 * a.1 * h.1⁻¹) * (h.1 * b.1 * h.1⁻¹); group) }
            map_one' := MulEquiv.ext fun _ => Subtype.ext (by simp)
            map_mul' := fun _ _ => MulEquiv.ext fun _ => Subtype.ext (by simp [mul_assoc]) }
        let qOut : H →* (MulAut T ⧸ innAut T) := (QuotientGroup.mk' (innAut T)).comp conjH
        have hker_qOut : qOut.ker = T.subgroupOf H := by
          ext h; simp only [qOut, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
          refine ⟨fun ⟨t, ht⟩ => ?_, fun hhT => ⟨⟨h.1, hhT⟩, MulEquiv.ext fun _ => Subtype.ext rfl⟩⟩
          have hc : t.1⁻¹ * h.1 ∈ Subgroup.centralizer (T : Set (Perm Ω)) ⊓ H :=
            ⟨Subgroup.mem_centralizer_iff.2 fun s hs => by
              have h1 : t.1 * s * t.1⁻¹ = h.1 * s * h.1⁻¹ := congrArg (fun α : MulAut T => (α ⟨s, hs⟩).1) ht
              calc s * (t.1⁻¹ * h.1) = t.1⁻¹ * (t.1 * s * t.1⁻¹) * h.1 := by group
                _ = t.1⁻¹ * (h.1 * s * h.1⁻¹) * h.1 := by rw [h1]
                _ = t.1⁻¹ * h.1 * s := by group, H.mul_mem (H.inv_mem (hT_le t.2)) h.2⟩
          rw [hCent, Subgroup.mem_bot] at hc; exact (eq_of_inv_mul_eq_one hc).symm ▸ t.2
        have _ : Group.IsSolvable (Fin l → (MulAut T ⧸ innAut T)) := isSolvable_pi_fin l
        let ψ : N₀ →* (Fin l → (MulAut T ⧸ innAut T)) := ⟨⟨fun x j => qOut (toH x j), funext fun _ => by simp⟩, fun _ _ => funext fun _ => by simp⟩
        have hψ_inj : Function.Injective ψ := (injective_iff_map_eq_one ψ).2 fun x hx => by
          have hxK : x.1 ∈ K₀ := ⟨⟨x.1, x.2, rfl⟩, mem_baseGroup.2 ⟨fun j => (toH x j).1, fun j => by have hj : toH x j ∈ qOut.ker := congrFun hx j; rw [hker_qOut] at hj; exact hj, htoH_eval x⟩⟩
          rw [hbot, Subgroup.mem_bot] at hxK; exact Subtype.ext hxK
        have _ : Group.IsSolvable N₀ := isSolvable_of_inj ψ hψ_inj
        let proj₀ : N₀ →* Perm Ω := H.subtype.comp ((Pi.evalMonoidHom (fun _ : Fin l => H) c₀).comp toH)
        have _ : Group.IsSolvable proj₀.range := Group.isSolvable_of_surjective proj₀.rangeRestrict_surjective
        let incT : T →* proj₀.range := ⟨⟨fun t => ⟨t.1, hN₀_projT c₀ t.1 t.2⟩, rfl⟩, fun _ _ => rfl⟩
        obtain ⟨n, hn⟩ := (isSolvable_of_inj incT fun _ _ h => Subtype.ext (congrArg (fun u : proj₀.range => (u : Perm Ω)) h)).solvable
        have hder : ∀ k, Subgroup.derivedSeries T k = ⊤ := fun k => by
          induction k with | zero => exact Subgroup.derivedSeries_zero T | succ k ih => rw [Subgroup.derivedSeries_succ, ih, GaloisGroups.commutator_top_eq_top hNonab]
        obtain ⟨a, ha⟩ := exists_ne (1 : T); exact ha (Subgroup.mem_bot.1 ((hder n ▸ hn) ▸ Subgroup.mem_top a))
      · rintro _ ⟨x, hxN, rfl⟩; exact (htop.symm ▸ hxN).2
    let embT : (Fin l → T) →* Perm (Fin l → Ω) := (baseHom Ω l).comp ⟨⟨fun f j => (f j).1, funext fun _ => rfl⟩, fun _ _ => funext fun _ => rfl⟩
    let M : Subgroup (Fin l → T) := (N₀.map G'.subtype).comap embT
    have hM_surj : ∀ c : Fin l, ∀ t : T, ∃ m ∈ M, m c = t := fun c t => by
      obtain ⟨x, hx⟩ := hN₀_projT c t.1 t.2; obtain ⟨ρ, hρ, hρeq⟩ := mem_baseGroup.1 (hN₀_baseT ⟨x.1, x.2, rfl⟩)
      exact ⟨fun j => ⟨ρ j, hρ j⟩, by change embT _ ∈ N₀.map G'.subtype; rw [show embT (fun j => ⟨ρ j, hρ j⟩) = baseHom Ω l ρ from rfl, hρeq]; exact ⟨x.1, x.2, rfl⟩,
        Subtype.ext ((congrFun (baseHom_injective (hρeq.trans (htoH_eval x).symm)) c).trans hx)⟩
    have hM_nolink : ∀ c₁ c₂ : Fin l, c₁ ≠ c₂ → ¬ ∃ φ : T ≃* T, ∀ m ∈ M, m c₂ = φ (m c₁) := by
      rintro c₁ c₂ hne ⟨φ, hφ⟩; obtain ⟨x₀⟩ := ‹Nonempty Ω›
      obtain ⟨t₀, ht₀⟩ := hPrimLit.lpsFactorization Ω H T p e d he hd9 hH_prim hT_le hT_norm hSimple hNonab hCent hClassAct x₀ φ
      let z₁ : Fin l → Ω := fun _ => x₀; let z₂ : Fin l → Ω := Function.update z₁ c₂ ((t₀⁻¹ : T).1 x₀)
      obtain ⟨⟨g, hgN⟩, hgz⟩ := hN₀_trans.exists_smul_eq z₁ z₂; obtain ⟨ρ, hρ, rfl⟩ := mem_baseGroup.1 (hN₀_baseT hgN)
      let m : Fin l → T := fun j => ⟨ρ j, hρ j⟩; have hmM : m ∈ M := by change embT m ∈ N₀.map G'.subtype; exact hgN
      have hm1 : (m c₁ : T) ∈ MulAction.stabilizer T x₀ := by simpa [z₁, z₂, Function.update_of_ne hne, m] using congrFun hgz c₁
      have hm2 : (m c₂ : T).1 x₀ = (t₀⁻¹ : T).1 x₀ := by simpa [z₁, z₂, m] using congrFun hgz c₂
      have hh1 : t₀ * m c₂ ∈ MulAction.stabilizer T x₀ := by change (t₀.1 * (m c₂).1) x₀ = x₀; rw [Perm.mul_apply, hm2]; exact t₀.1.apply_symm_apply x₀
      refine ht₀ ⟨t₀ * m c₂, hh1, (m c₁)⁻¹, Subgroup.inv_mem _ hm1, ?_⟩; rw [hφ m hmM, map_inv, mul_assoc, mul_inv_cancel, mul_one]
    have hM_top : M = ⊤ := GaloisGroups.subdirect_eq_top_of_not_linked hNonab M hM_surj hM_nolink
    refine le_antisymm hN₀_baseT fun g hg => ?_
    obtain ⟨ρ, hρ, rfl⟩ := mem_baseGroup.1 hg
    have hmem : (fun j => (⟨ρ j, hρ j⟩ : T)) ∈ M := hM_top.symm ▸ Subgroup.mem_top _; exact hmem
  obtain ⟨N₀, hN₀_min⟩ := exists_minimalNormal_of_nontrivial (G := G')
  have hEq := hmin_eq N₀ hN₀_min
  have hBase_le : baseGroup T l ≤ G' := fun _ hg => by rw [← hEq] at hg; obtain ⟨x, -, rfl⟩ := hg; exact x.2
  have hsub_eq : (baseGroup T l).subgroupOf G' = N₀ := by
    ext x; refine ⟨fun hx => let ⟨y, hy, hyx⟩ := hEq.symm ▸ hx; Subtype.ext hyx ▸ hy, fun hx => hEq ▸ ⟨x, hx, rfl⟩⟩
  exact ⟨hBase_le, hsub_eq.symm ▸ hN₀_min, hmin_eq⟩

end ClassicalSocleCert
end Proofs
end GaloisGroups.E2E.Primitive.PhaseB_PA_Classical
