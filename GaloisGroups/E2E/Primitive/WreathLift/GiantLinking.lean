import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingBase
import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingJoin
import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingCost
import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingPartition
import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingSocle
import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingSound

/-!
# Giant Linking and Case 1 Giant-Fiber Wreath Lifting (`GiantLinking`)

Implements Wave 2 Case 1 giant-fiber infrastructure (`Full_B_Algorithm.md` §2):
1. `GiantLinkData (m r : ℕ)` and polynomial-time `giantLinkingP` (`_sound`, `_complete`, `_cost`)
   deciding linked coordinate classes and extracting `β_{c, c'} ∈ Aut(A_m)` and diagonal socle
   generators `coreGens : List (Wr m r)`.
2. `case1GiantLiftP` (`_sound`, `_complete`, `_cost`) lifting `P = Gal(base)` to `Gal(top)` across
   a giant `TowerStep` (`5 ≤ step.fiberDeg`, `A_m ≤ Gal(h_c/F_c)`), covering both `N = 1`
   (Subcase 1c via simple quotients and invariant SLPs) and `N ≠ 1` (Subcases 1a/1b via
   `giantLinkingP` and `C_2 ≀ P` cocycle extraction callback `c2ExtP`).
-/

set_option autoImplicit false
set_option maxErrors 500

namespace GaloisGroups.E2E.Primitive

open Polynomial IntermediateField Equiv MulAction Finset
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

section GiantLinkingSpecs

/-! ### Decomposition of `giantLinkingP_sound` into its three parts

The proof splits as follows; each part is stated as a `Prop` so that the remaining gap is explicit.

1. `GiantLinkPartition` (proved in `GiantLinkingPartition.lean`) — the fold of `giantLinkStep` over
   `List.finRange r` produces nonempty `Nodup` blocks that partition `Fin r`. Purely combinatorial;
   the fold additionally records the `linkIso` provenance (identity or a successful `testPairLinkP`
   result), which feeds the socle assembly in Part 2.
2. `GiantLinkSocle` (proved in `GiantLinkingSocle.lean` under `SocleLinkInput`) — the socle
   assembly: the blocks are the fibres of the subdirect decomposition of `commOf G`, `linkApply
   (ld.linkIso c₀ c)` is `φ_c ∘ φ_{c₀}⁻¹`, and `threeCyclesL m` generates `alternatingGroup
   (Fin m)`; this identifies `closure ld.coreGens` with `(commOf G).map inl` and places it in
   `G ⊓ Wr.altBase m r`. The `SocleLinkInput` fields are the Part 3 linking data. -/

/-- **Soundness of `giantLinkingP`**. -/
theorem giantLinkingP_sound {O : GOracle} (hO : Level0Spec O) {nf : NFSubProg} (hnf : CitedNFSubAlg nf)
    (hAut : AutAlternating) {m r : ℕ} {baseNF : Fin r → NFData} {relPolys : Fin r → NFPoly}
    {relApprox : Fin r → List (ℚ × ℚ)} {G : Subgroup (Wr m r)}
    (hs : GiantRelSystem m r baseNF relPolys relApprox G)
    {ld : GiantLinkData m r}
    (hrun : (giantLinkingP nf m r baseNF relPolys relApprox).run O = some ld) :
    (∀ B ∈ ld.blocks, B ≠ [] ∧ B.Nodup) ∧
    (∀ c : Fin r, ∃! B ∈ ld.blocks, c ∈ B) ∧
    (∀ B ∈ ld.blocks, ∀ c₀ ∈ B.head?.toList, ∀ c ∈ B, LinkAutValid (ld.linkIso c₀ c) ∧
      ∀ n ∈ commOf G, (n c : Perm (Fin m)) = linkApply (ld.linkIso c₀ c) (n c₀)) ∧
    Subgroup.closure {x | x ∈ ld.coreGens} = (commOf G).map SemidirectProduct.inl ∧
    Subgroup.closure {x | x ∈ ld.coreGens} ≤ G ⊓ Wr.altBase m r :=
  giantLinkingP_sound_proved hO hnf hAut hs hrun

/-- **Completeness of `giantLinkingP`** (`5 ≤ m`, `A_m ≤ H_c`, `N ≠ 1`). -/
theorem giantLinkingP_complete {O : GOracle} (_hO : Level0Spec O) {nf : NFSubProg} (_hnf : CitedNFSubAlg nf)
    (_hAut : AutAlternating) {m r : ℕ} {baseNF : Fin r → NFData} {relPolys : Fin r → NFPoly}
    {relApprox : Fin r → List (ℚ × ℚ)} {G : Subgroup (Wr m r)}
    (hs : GiantRelSystem m r baseNF relPolys relApprox G) :
    ∃ ld, (giantLinkingP nf m r baseNF relPolys relApprox).run O = some ld := by
  rw [giantLinkingP]
  simp only [hs.hm, ↓reduceDIte, Prog.run_bind, Prog.run_pure']
  exact ⟨_, rfl⟩

/-! ## Cost of `giantLinkStep` -/

/-- The linking-block list grows by at most one entry per step. -/
private lemma giantLinkStep_fst_len_le {m r : ℕ} (nf : NFSubProg)
    (baseNF : Fin r → NFData) (relPolys : Fin r → NFPoly)
    (relApprox : Fin r → List (ℚ × ℚ)) (O : GOracle)
    (acc : List (List (Fin r)) × (Fin r → Fin r → LinkAut m)) (c : Fin r) :
    ((giantLinkStep nf m r baseNF relPolys relApprox acc c).run O).1.length ≤ acc.1.length + 1 := by
  unfold giantLinkStep
  simp only [Prog.run_bind]
  split
  · simp
  · simp

/-- One linking step costs at most `(r + 1)` times the pairwise-test bound. -/
private lemma giantLinkStep_cost_le {m r : ℕ} {nf : NFSubProg} (baseNF : Fin r → NFData)
    (relPolys : Fin r → NFPoly) (relApprox : Fin r → List (ℚ × ℚ)) (O : GOracle) {t : ℕ}
    (ht : ∀ (c₁ c₂ : Fin r),
      (testPairLinkP nf m r baseNF relPolys relApprox c₁ c₂).cost O ≤ t) :
    ∀ (acc : List (List (Fin r)) × (Fin r → Fin r → LinkAut m)) (c : Fin r),
      acc.1.length ≤ r → (giantLinkStep nf m r baseNF relPolys relApprox acc c).cost O ≤
        (r + 1) * t := by
  intro acc c hacc
  have hfind : (acc.1.findSomeM? (fun (B : List (Fin r)) => do
      match B.head? with
      | none => pure none
      | some c₀ =>
        match ← testPairLinkP nf m r baseNF relPolys relApprox c₀ c with
        | none => pure none
        | some iso => pure (some (c₀, iso)))).cost O ≤ acc.1.length * t := by
    refine cost_findSomeM?_le O _ acc.1 ?_
    intro B _
    cases hB : B.head? with
    | none =>
      show (0 : ℕ) ≤ t
      omega
    | some c₀ =>
      simp only [Prog.cost_bind]
      cases (testPairLinkP nf m r baseNF relPolys relApprox c₀ c).run O <;>
        simp only [Prog.cost_pure', add_zero] <;>
        exact ht c₀ c
  unfold giantLinkStep
  simp only [Prog.cost_bind]
  split
  · simp only [Prog.cost_pure', add_zero]
    exact hfind.trans (Nat.mul_le_mul_right t (by omega : acc.1.length ≤ r + 1))
  · simp only [Prog.cost_pure', add_zero]
    exact hfind.trans (Nat.mul_le_mul_right t (by omega : acc.1.length ≤ r + 1))

set_option maxHeartbeats 1000000 in
/-- **Polynomial cost of `giantLinkingP`** (`poly(r, m, ∑ size)`). -/
theorem giantLinkingP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {nf : NFSubProg} (hnf : CitedNFSubAlg nf) :
    ∃ K : ℕ, ∀ (m r : ℕ) (baseNF : Fin r → NFData) (relPolys : Fin r → NFPoly)
      (relApprox : Fin r → List (ℚ × ℚ)),
      (giantLinkingP nf m r baseNF relPolys relApprox).cost O ≤
        K * (r + m + (Finset.univ.sum fun c : Fin r =>
          (baseNF c).size + (relPolys c).size + approxListSize (relApprox c)) + 2) ^ K := by
  obtain ⟨Kt, hKt⟩ := testPairLinkP_cost hO hA hnf
  obtain ⟨Kq, hKq⟩ := hO.cost
  let tB : ℕ → ℕ := fun X => Kt * (X + 2) ^ Kt
  let fB : ℕ → ℕ := fun X => X * ((X + 1) * tB X)
  let sB : ℕ → ℕ := fun X => (X * X * X ^ 3 + 1) * (Kq * 3 ^ Kq)
  let gB : ℕ → ℕ := fun X => fB X + sB X
  have htB : PolyB tB := polyB_cbd polyB_id Kt
  have hfB : PolyB fB :=
    polyB_mul polyB_id (polyB_mul (polyB_add polyB_id (polyB_const 1)) htB)
  have hsB : PolyB sB := polyB_mul
    (polyB_add (polyB_mul (polyB_mul polyB_id polyB_id) (polyB_pow polyB_id 3))
      (polyB_const 1)) (polyB_const (Kq * 3 ^ Kq))
  obtain ⟨K, hK⟩ := polyB_add hfB hsB
  refine ⟨K, fun m r baseNF relPolys relApprox => ?_⟩
  set S : ℕ := Finset.univ.sum
    (fun c : Fin r => (baseNF c).size + (relPolys c).size + approxListSize (relApprox c)) with hS
  set X : ℕ := r + m + S with hX
  have hCX : gB X ≤ K * (X + 2) ^ K := hK X
  dsimp only [gB] at hCX
  have hrX : r ≤ X := by omega
  have hmX : m ≤ X := by omega
  have htest : ∀ (c₁ c₂ : Fin r),
      (testPairLinkP nf m r baseNF relPolys relApprox c₁ c₂).cost O ≤ tB X := by
    intro c₁ c₂
    have h := hKt m r baseNF relPolys relApprox c₁ c₂
    dsimp only [tB]
    exact h
  have hfold : ((List.finRange r).foldlM (giantLinkStep nf m r baseNF relPolys relApprox)
      ([], fun _ _ => .inner 1)).cost O ≤ fB X := by
    have key : ∀ (l : List (Fin r))
        (s : List (List (Fin r)) × (Fin r → Fin r → LinkAut m)),
        s.1.length + l.length ≤ r →
        (l.foldlM (giantLinkStep nf m r baseNF relPolys relApprox) s).cost O ≤
          l.length * ((r + 1) * tB X) := by
      intro l
      induction l with
      | nil => intro s _; simp
      | cons a l ih =>
        intro s hs
        rw [List.foldlM_cons, Prog.cost_bind]
        have hs1 : s.1.length ≤ r := by
          simp only [List.length_cons] at hs
          omega
        have h1 := giantLinkStep_cost_le baseNF relPolys relApprox O htest s a hs1
        have h3 := giantLinkStep_fst_len_le nf baseNF relPolys relApprox O s a
        have h2 := ih ((giantLinkStep nf m r baseNF relPolys relApprox s a).run O) (by
          simp only [List.length_cons] at hs
          omega)
        simp only [List.length_cons]
        refine (Nat.add_le_add h1 h2).trans (le_of_eq ?_)
        ring
    have h0 := key (List.finRange r) ([], fun _ _ => .inner 1) (by simp)
    rw [List.length_finRange] at h0
    refine h0.trans ?_
    dsimp only [fB]
    exact Nat.mul_le_mul hrX (Nat.mul_le_mul (by omega) le_rfl)
  have hstr : (stepsLinP (r * r * m ^ 3 + 1)).cost O ≤ sB X := by
    refine (cost_stepsLinP hKq (r * r * m ^ 3 + 1)).trans ?_
    dsimp only [sB]
    refine Nat.mul_le_mul_right _ ?_
    have h1 : r * r ≤ X * X := Nat.mul_le_mul hrX hrX
    have h2 : m ^ 3 ≤ X ^ 3 := Nat.pow_le_pow_left hmX 3
    have h3 := Nat.mul_le_mul h1 h2
    omega
  unfold giantLinkingP
  by_cases hm5 : 5 ≤ m
  · simp only [hm5, ↓reduceDIte, Prog.cost_bind, Prog.cost_pure', add_zero]
    omega
  · simp only [hm5, ↓reduceDIte, Prog.cost_pure']
    omega

end GiantLinkingSpecs

end GaloisGroups.E2E.Primitive
