import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreCost

/-!
# Top-Level Specification and Single-Exponential Cost of `GiantCoreTree` (`O2_GiantCoreTree.md` Theorem 2.4)

This module exports the complete Wave 2 API for the Giant-Core Tree SLP algorithm:
1. `giantCoreSLPBndP_spec`: unconditional Theorem 2.4 for any subgroup `H ≤ GalLab f ℓ` with
   `[GalLab f ℓ : H] ≤ orbitBound` (`U ≤ H`, `InPStar U`, `U ≤ Aut(T')`, `[H : U] ≤ 8^(n-1)`,
   `Stab_H(z) = U`, `z.gates.length ≤ 30 * n ^ 3`, `z.deg ≤ 14 * n ^ 2`, `z.ConstBitsLe (8 * n + 6)`,
   sharp height bound and Lipschitz precision error bound per `Full_B_Algorithm.md` Lemma 1.1).
2. `giantCoreSLPP_spec`: specialization to `H = GalLab f ℓ` (`orbitBound = 1`).
3. `giantCoreSLPBndP_cost`, `giantCoreSLPP_cost`: single-exponential cost
   `2 ^ (K * (n + 1)) * (orbitBound + inSize f a + H_gens.length + 2) ^ K` under
   `Level0Spec O`, `AnsSizeBound O`, and `PraegerSaxl1980` (CFSG-free, QRH-free).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Polynomial Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Top-level correctness (`giantCoreSLPBndP_spec`, `giantCoreSLPP_spec`) -/

section TopLevelSpec

variable {O : GOracle}

/-- **Full unconditional Theorem 2.4 (`O2_GiantCoreTree.md`) for arbitrary `H ≤ GalLab f ℓ`**
with known index bound `[GalLab f ℓ : H] ≤ orbitBound`, including sharp gate height and Lipschitz
error bounds (`Full_B_Algorithm.md` Lemma 1.1). -/
theorem giantCoreSLPBndP_spec (hO : Level0Spec O) (hPS : PraegerSaxl1980)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) (hn : 0 < f.natDegree)
    {orbitBound : ℕ} {H_gens : List (Perm (Fin f.natDegree))}
    (hHG : genGroup H_gens ≤ GalLab f ℓ)
    (hIdx : (genGroup H_gens).relIndex (GalLab f ℓ) ≤ orbitBound) :
    let n := f.natDegree
    let H := genGroup H_gens
    let out := (giantCoreSLPBndP f a orbitBound H_gens).run O
    let U := genGroup out.uGens
    let z := out.zSLPOf
    U ≤ H ∧
    InPStar U ∧
    out.uGens.length ≤ n * n ∧
    out.tree.Valid ∧
    (∀ x : Fin n, x ∈ out.tree.leaves) ∧
    InAutTree U out.tree ∧
    IsLeftTransversal H U out.cosets ∧
    out.cosets.head? = some 1 ∧
    out.cosets.length ≤ 8 ^ (n - 1) ∧
    U.relIndex H * treePotential U out.tree ≤ 8 ^ (n - 1) ∧
    (out.zSLP = none ↔ U = H) ∧
    (∀ g ∈ H, slpVal ℓ (z.relabel g) = slpVal ℓ z ↔ g ∈ U) ∧
    z.WellFormed ∧
    z.gates.length ≤ 30 * n ^ 3 ∧
    z.deg ≤ 14 * n ^ 2 ∧
    z.ConstBitsLe (8 * n + 6) ∧
    (∀ (x : Fin n → ℂ) {R : ℝ}, 1 ≤ R → (∀ i, ‖x i‖ ≤ R) →
      ∀ v ∈ z.values x, ‖v‖ ≤ ((2 : ℝ) ^ (8 * n + 7) * R) ^ (14 * n ^ 2)) ∧
    (∀ (x : Fin n → ℂ) (y : Fin n → ℚ × ℚ) (p : ℕ) {R δ : ℝ},
      1 ≤ R → (∀ i, ‖x i‖ ≤ R) → 0 ≤ δ → (∀ i, ‖toC (y i) - x i‖ ≤ δ) →
      (4 * ((2 : ℝ) ^ (8 * n + 7) * R) ^ z.deg) ^ z.depth * (δ + 2 ^ (-(p : ℤ))) ≤ 1 →
      ‖toC (z.evalApprox p y) - z.eval x‖ ≤
        (4 * ((2 : ℝ) ^ (8 * n + 7) * R) ^ z.deg) ^ z.depth * (δ + 2 ^ (-(p : ℤ)))) := by
  intro n H out U z
  have hn0 : f.natDegree ≠ 0 := by omega
  let reds := tableGens (sims [] H_gens)
  have hsr : (simsReduceP H_gens).run O = reds := run_simsReduceP O H_gens
  have hreds : genGroup reds = H := by rw [← hsr]; exact (simsReduceP_spec O H_gens).1
  obtain ⟨hV₀, hL₀, hAut₀, hfk₀⟩ := star_finRange_props hn
  let T₀ := RootTree.star (List.finRange f.natDegree)
  have hT₀_len : T₀.leaves.length = n := by rw [hL₀, List.length_finRange]
  have hpot₀_le : treePotential H T₀ ≤ 8 ^ (n - 1) := by
    have := (treePotential_pos_and_le H hV₀).2
    rwa [hT₀_len] at this
  have hM : H.relIndex (GalLab f ℓ) * treePotential H T₀ ≤ max orbitBound 1 * 8 ^ n := by
    refine Nat.mul_le_mul (hIdx.trans (le_max_left _ _)) ?_
    exact hpot₀_le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hfuel : fuelMeasure H T₀ ≤ 4 * n + 1 := by
    have := fuelMeasure_le_four_mul H hV₀
    change fuelMeasure H T₀ ≤ 4 * T₀.leaves.length at this
    rw [hT₀_len] at this; omega
  have hout_eq : out = (giantCoreRecP (4 * n + 1) f a (max orbitBound 1 * 8 ^ n) reds T₀).run O := by
    simp only [out, giantCoreSLPBndP, Prog.run_bind, run_simsReduceP, hn0, ↓reduceIte, reds, T₀, n]
  have hspec : GiantCoreRecSpec f ℓ H T₀ out := by
    rw [hout_eq]
    have hrec := giantCoreRecP_spec hO hPS hg hn (4 * n + 1) reds T₀
      (hreds.symm ▸ hHG) hV₀ (hreds.symm ▸ hAut₀ H) (hreds.symm ▸ hM) (hreds.symm ▸ hfuel)
    rwa [hreds] at hrec
  have hU_pstar : InPStar U := by
    have hP := hspec.inPStar_quot
    dsimp only at hP
    have hbot : (U ⊓ fixKer T₀).subgroupOf U = ⊥ := by
      rw [hfk₀, inf_bot_eq]; ext x; simp
    have : ((U ⊓ fixKer T₀).subgroupOf U).Normal := by
      rw [← fixKer_eq_of_leaves_iff hspec.tree_leaves_iff]
      exact fixKer_subgroupOf_normal hspec.inAutTree
    have e1 : (U ⧸ (U ⊓ fixKer T₀).subgroupOf U) ≃* (U ⧸ (⊥ : Subgroup U)) :=
      QuotientGroup.quotientMulEquivOfEq hbot
    exact inPStar_of_mulEquiv (e1.trans QuotientGroup.quotientBot) hP
  have hpot_bnd : U.relIndex H * treePotential U out.tree ≤ 8 ^ (n - 1) :=
    hspec.pot_conserve.trans hpot₀_le
  have hcos_len : out.cosets.length ≤ 8 ^ (n - 1) := by
    rw [isLeftTransversal_length_eq_relIndex hspec.u_le hspec.cosets_trans]
    exact (Nat.le_mul_of_pos_right _ (treePotential_pos_and_le U hspec.tree_valid).1).trans hpot_bnd
  have hz_all :
      (∀ g ∈ H, slpVal ℓ (z.relabel g) = slpVal ℓ z ↔ g ∈ U) ∧
      z.WellFormed ∧
      z.gates.length ≤ 30 * n ^ 3 ∧
      z.deg ≤ 14 * n ^ 2 ∧
      z.ConstBitsLe (8 * n + 6) := by
    cases hzopt : out.zSLP with
    | none =>
      have hUH : U = H := hspec.zSLP_none_iff.1 hzopt
      have hz_eq : z = slpConstOne n := by simp [z, GiantCoreOut.zSLPOf, hzopt, n]
      rw [hz_eq]
      have hb := slpConstOne_bounds n
      refine ⟨fun g hg => ?_, slpConstOne_wellFormed n, ?_, ?_, ?_⟩
      · have h1 : slpVal ℓ ((slpConstOne n).relabel g) = slpVal ℓ (slpConstOne n) := by
          change ((slpConstOne n).relabel g).eval _ = (slpConstOne n).eval _
          rw [SLP.eval_relabel, slpConstOne_eval, slpConstOne_eval]
        rw [hUH]; simp [h1, hg]
      · rw [hb.1]; have : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn; omega
      · rw [hb.2.1]; have : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn; omega
      · intro g hg
        simp only [slpConstOne, List.mem_singleton] at hg
        subst hg; change bitLen 1 ≤ 8 * n + 6
        have : bitLen 1 = 2 := by decide
        omega
    | some z0 =>
      have hz_eq : z = z0 := by simp [z, GiantCoreOut.zSLPOf, hzopt]
      rw [hz_eq]
      obtain ⟨hW, _, hCB, hG, hDeg, hStab⟩ := hspec.zSLP_some z0 hzopt
      have hD_le : potLog H T₀ - potLog U out.tree ≤ 3 * n := by
        have := potLog_le_three_mul H hV₀
        change potLog H T₀ ≤ 3 * (T₀.leaves.length - 1) at this
        rw [hT₀_len] at this; omega
      rw [hT₀_len] at hG hDeg
      refine ⟨hStab, hW, ?_, ?_, hCB⟩
      · have h1 : 10 * n ^ 2 * (potLog H T₀ - potLog U out.tree) ≤ 10 * n ^ 2 * (3 * n) :=
          Nat.mul_le_mul_left _ hD_le
        have h2 : 10 * n ^ 2 * (3 * n) = 30 * n ^ 3 := by ring
        dsimp only [U] at h1
        omega
      · have h1 : 4 * n * (potLog H T₀ - potLog U out.tree) ≤ 4 * n * (3 * n) :=
          Nat.mul_le_mul_left _ hD_le
        have h2 : 2 * n ^ 2 + 4 * n * (3 * n) = 14 * n ^ 2 := by ring
        dsimp only [U] at h1
        omega
  obtain ⟨hzStab, hzW, hzG, hzDeg, hzCB⟩ := hz_all
  refine ⟨hspec.u_le, hU_pstar, hspec.uGens_len, hspec.tree_valid,
    fun x => (hspec.tree_leaves_iff x).2 (hL₀ ▸ List.mem_finRange x),
    hspec.inAutTree, hspec.cosets_trans, hspec.cosets_head, hcos_len, hpot_bnd,
    hspec.zSLP_none_iff, hzStab, hzW, hzG, hzDeg, hzCB, ?_, ?_⟩
  · intro x R hR hx v hv
    have h1 := SLP.norm_values_le_of_constBitsLe hzCB x hR hx v hv
    have hC1 : (1 : ℝ) ≤ (2 : ℝ) ^ (8 * n + 7) * R :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hR
    exact h1.trans (pow_le_pow_right₀ hC1 hzDeg)
  · intro x y p R δ hR hx hδ hxy hsmall
    exact SLP.norm_evalApprox_sub_eval_le_of_constBitsLe hzCB x y p hR hx hδ hxy hsmall

/-- **Full unconditional Theorem 2.4 (`O2_GiantCoreTree.md`) for `H = GalLab f ℓ`**. -/
theorem giantCoreSLPP_spec (hO : Level0Spec O) (hPS : PraegerSaxl1980)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) (hn : 0 < f.natDegree)
    {H_gens : List (Perm (Fin f.natDegree))} (hHG : genGroup H_gens = GalLab f ℓ) :
    let n := f.natDegree
    let H := GalLab f ℓ
    let out := (giantCoreSLPP f a H_gens).run O
    let U := genGroup out.uGens
    let z := out.zSLPOf
    U ≤ H ∧
    InPStar U ∧
    out.uGens.length ≤ n * n ∧
    out.tree.Valid ∧
    (∀ x : Fin n, x ∈ out.tree.leaves) ∧
    InAutTree U out.tree ∧
    IsLeftTransversal H U out.cosets ∧
    out.cosets.head? = some 1 ∧
    out.cosets.length ≤ 8 ^ (n - 1) ∧
    U.relIndex H * treePotential U out.tree ≤ 8 ^ (n - 1) ∧
    (out.zSLP = none ↔ U = H) ∧
    (∀ g ∈ H, slpVal ℓ (z.relabel g) = slpVal ℓ z ↔ g ∈ U) ∧
    z.WellFormed ∧
    z.gates.length ≤ 30 * n ^ 3 ∧
    z.deg ≤ 14 * n ^ 2 ∧
    z.ConstBitsLe (8 * n + 6) ∧
    (∀ (x : Fin n → ℂ) {R : ℝ}, 1 ≤ R → (∀ i, ‖x i‖ ≤ R) →
      ∀ v ∈ z.values x, ‖v‖ ≤ ((2 : ℝ) ^ (8 * n + 7) * R) ^ (14 * n ^ 2)) ∧
    (∀ (x : Fin n → ℂ) (y : Fin n → ℚ × ℚ) (p : ℕ) {R δ : ℝ},
      1 ≤ R → (∀ i, ‖x i‖ ≤ R) → 0 ≤ δ → (∀ i, ‖toC (y i) - x i‖ ≤ δ) →
      (4 * ((2 : ℝ) ^ (8 * n + 7) * R) ^ z.deg) ^ z.depth * (δ + 2 ^ (-(p : ℤ))) ≤ 1 →
      ‖toC (z.evalApprox p y) - z.eval x‖ ≤
        (4 * ((2 : ℝ) ^ (8 * n + 7) * R) ^ z.deg) ^ z.depth * (δ + 2 ^ (-(p : ℤ)))) := by
  have h := giantCoreSLPBndP_spec hO hPS hg hn (orbitBound := 1) hHG.le
    (by rw [hHG, Subgroup.relIndex_self])
  dsimp only [giantCoreSLPP] at h ⊢
  rwa [hHG] at h

end TopLevelSpec

/-! ## 2. Top-level single-exponential cost (`giantCoreSLPBndP_cost`, `giantCoreSLPP_cost`) -/

section TopLevelCost

variable {O : GOracle}

/-- **Top-level single-exponential cost bound for `giantCoreSLPBndP`**:
`2 ^ (K * (f.natDegree + 1)) * (orbitBound + inSize f a + H_gens.length + 2) ^ K`. -/
theorem giantCoreSLPBndP_cost (hO : Level0Spec O) (hA : AnsSizeBound O) (hPS : PraegerSaxl1980) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f) (orbitBound : ℕ)
      (H_gens : List (Perm (Fin f.natDegree))),
      GoodInput f a ℓ → 0 < f.natDegree →
      genGroup H_gens ≤ GalLab f ℓ →
      (genGroup H_gens).relIndex (GalLab f ℓ) ≤ orbitBound →
      (giantCoreSLPBndP f a orbitBound H_gens).cost O ≤
        2 ^ (K * (f.natDegree + 1)) * (orbitBound + inSize f a + H_gens.length + 2) ^ K := by
  obtain ⟨Ks, hKs⟩ := cost_simsReduceP hO
  obtain ⟨Kr, hKr⟩ := giantCoreRecP_cost hO hA hPS
  let K : ℕ := Ks + 6 * Kr + 6
  refine ⟨K, fun f a ℓ orbitBound H_gens hg hn hHG hIdx => ?_⟩
  let n := f.natDegree
  have hn0 : f.natDegree ≠ 0 := by omega
  let reds := tableGens (sims [] H_gens)
  have hsr : (simsReduceP H_gens).run O = reds := run_simsReduceP O H_gens
  have hreds : genGroup reds = genGroup H_gens := by rw [← hsr]; exact (simsReduceP_spec O H_gens).1
  have hreds_len : reds.length ≤ n * n := by rw [← hsr]; exact (simsReduceP_spec O H_gens).2
  obtain ⟨hV₀, hL₀, hAut₀, _⟩ := star_finRange_props hn
  let T₀ := RootTree.star (List.finRange f.natDegree)
  have hT₀_len : T₀.leaves.length = n := by rw [hL₀, List.length_finRange]
  have hpot₀_le : treePotential (genGroup H_gens) T₀ ≤ 8 ^ (n - 1) := by
    have := (treePotential_pos_and_le (genGroup H_gens) hV₀).2; rwa [hT₀_len] at this
  have hM : (genGroup H_gens).relIndex (GalLab f ℓ) * treePotential (genGroup H_gens) T₀ ≤
      max orbitBound 1 * 8 ^ n :=
    Nat.mul_le_mul (hIdx.trans (le_max_left _ _)) (hpot₀_le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hfuel : fuelMeasure (genGroup H_gens) T₀ ≤ 4 * n + 1 := by
    have := fuelMeasure_le_four_mul (genGroup H_gens) hV₀
    change fuelMeasure (genGroup H_gens) T₀ ≤ 4 * T₀.leaves.length at this
    rw [hT₀_len] at this; omega
  simp only [giantCoreSLPBndP, Prog.cost_bind, run_simsReduceP, hn0, ↓reduceIte]
  have hcs := hKs n H_gens
  have hcr := hKr f a ℓ (max orbitBound 1 * 8 ^ n) (4 * n + 1) reds T₀ hg hn
    (hreds.symm ▸ hHG) hV₀ (hreds.symm ▸ hAut₀ _) hreds_len (hreds.symm ▸ hM) (hreds.symm ▸ hfuel)
  rw [hreds, hT₀_len] at hcr
  let B := orbitBound + inSize f a + H_gens.length + 2
  have hB2 : 2 ≤ B := by dsimp only [B]; omega
  have hn_in : n ≤ inSize f a := (natDegree_lt_polySize f).le.trans (by unfold inSize; omega)
  have hS_le : giantCoreScale f a (max orbitBound 1 * 8 ^ n) + 2 ≤ 2 ^ (6 * n + 1) * B := by
    unfold giantCoreScale
    have h8 : 8 ^ n ≤ 2 ^ (6 * n) := by
      calc 8 ^ n = (2 ^ 3) ^ n := by norm_num
        _ = 2 ^ (3 * n) := (pow_mul 2 3 n).symm
        _ ≤ 2 ^ (6 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : max orbitBound 1 * 8 ^ n ≤ (orbitBound + 1) * 2 ^ (6 * n) := Nat.mul_le_mul (by omega) h8
    have h1pow : 1 ≤ 2 ^ (6 * n) := Nat.one_le_pow _ _ (by norm_num)
    have hsum : (orbitBound + 1) * 2 ^ (6 * n) + 2 ^ (6 * n) + inSize f a + 2 ≤ 2 * (2 ^ (6 * n) * B) := by
      dsimp only [B]; nlinarith only [h1pow]
    have hpow : 2 ^ (6 * n + 1) * B = 2 * (2 ^ (6 * n) * B) := by rw [pow_succ]; ring
    dsimp only [n] at h1 hsum hpow ⊢
    omega
  have hpot_3n : potLog (genGroup H_gens) T₀ ≤ 3 * n := by
    have := potLog_le_three_mul (genGroup H_gens) hV₀
    change potLog (genGroup H_gens) T₀ ≤ 3 * (T₀.leaves.length - 1) at this
    rw [hT₀_len] at this; omega
  have hcs_le : (simsReduceP H_gens).cost O ≤ 2 ^ (Ks + 1) * B ^ K := by
    have hKs2 : Ks ≤ 2 ^ Ks := Nat.lt_two_pow_self.le
    calc (simsReduceP H_gens).cost O ≤ Ks * (n + H_gens.length + 2) ^ Ks := hcs
      _ ≤ 2 ^ Ks * B ^ Ks := Nat.mul_le_mul hKs2 (Nat.pow_le_pow_left (by dsimp only [B]; omega) Ks)
      _ ≤ 2 ^ (Ks + 1) * B ^ K := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
          (Nat.pow_le_pow_right (by omega) (by dsimp only [K]; omega))
  have hcr_le : (giantCoreRecP (4 * n + 1) f a (max orbitBound 1 * 8 ^ n) reds T₀).cost O ≤
      2 ^ (5 * n + Kr + (6 * n + 1) * Kr) * B ^ K := by
    have hKr2 : Kr ≤ 2 ^ Kr := Nat.lt_two_pow_self.le
    calc (giantCoreRecP (4 * n + 1) f a (max orbitBound 1 * 8 ^ n) reds T₀).cost O
        ≤ 2 ^ (2 * n + potLog (genGroup H_gens) T₀) * (Kr * (giantCoreScale f a (max orbitBound 1 * 8 ^ n) + 2) ^ Kr) := hcr
      _ ≤ 2 ^ (5 * n) * (2 ^ Kr * (2 ^ (6 * n + 1) * B) ^ Kr) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
            (Nat.mul_le_mul hKr2 (Nat.pow_le_pow_left hS_le Kr))
      _ = 2 ^ (5 * n + Kr + (6 * n + 1) * Kr) * B ^ Kr := by
          rw [mul_pow, ← pow_mul, pow_add, pow_add]; ring
      _ ≤ 2 ^ (5 * n + Kr + (6 * n + 1) * Kr) * B ^ K :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by dsimp only [K]; omega))
  have hexp1 : Ks + 1 + 1 ≤ K * (n + 1) := by dsimp only [K]; nlinarith only [hn]
  have hexp2 : 5 * n + Kr + (6 * n + 1) * Kr + 1 ≤ K * (n + 1) := by dsimp only [K]; nlinarith only [hn]
  calc (simsReduceP H_gens).cost O +
        (giantCoreRecP (4 * n + 1) f a (max orbitBound 1 * 8 ^ n) reds T₀).cost O
      ≤ 2 ^ (Ks + 1) * B ^ K + 2 ^ (5 * n + Kr + (6 * n + 1) * Kr) * B ^ K := Nat.add_le_add hcs_le hcr_le
    _ ≤ 2 ^ (K * (n + 1) - 1) * B ^ K + 2 ^ (K * (n + 1) - 1) * B ^ K :=
        Nat.add_le_add
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega)))
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega)))
    _ = 2 ^ (K * (n + 1)) * B ^ K := by
        have hpos : 1 ≤ K * (n + 1) := by dsimp only [K]; nlinarith only [hn]
        calc 2 ^ (K * (n + 1) - 1) * B ^ K + 2 ^ (K * (n + 1) - 1) * B ^ K
            = (2 * 2 ^ (K * (n + 1) - 1)) * B ^ K := by ring
          _ = 2 ^ (K * (n + 1)) * B ^ K := by rw [← pow_succ', Nat.sub_add_cancel hpos]

/-- **Top-level single-exponential cost bound for `giantCoreSLPP`** (`H = GalLab f ℓ`). -/
theorem giantCoreSLPP_cost (hO : Level0Spec O) (hA : AnsSizeBound O) (hPS : PraegerSaxl1980) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f)
      (H_gens : List (Perm (Fin f.natDegree))),
      GoodInput f a ℓ → 0 < f.natDegree →
      genGroup H_gens = GalLab f ℓ →
      (giantCoreSLPP f a H_gens).cost O ≤
        2 ^ (K * (f.natDegree + 1)) * (inSize f a + H_gens.length + 2) ^ K := by
  obtain ⟨K, hK⟩ := giantCoreSLPBndP_cost hO hA hPS
  refine ⟨2 * K + 1, fun f a ℓ H_gens hg hn hHG => ?_⟩
  have h1 := hK f a ℓ 1 H_gens hg hn hHG.le (by rw [hHG, Subgroup.relIndex_self])
  have h2 : 1 + inSize f a + H_gens.length + 2 ≤ 2 * (inSize f a + H_gens.length + 2) := by omega
  calc (giantCoreSLPP f a H_gens).cost O
      ≤ 2 ^ (K * (f.natDegree + 1)) * (1 + inSize f a + H_gens.length + 2) ^ K := h1
    _ ≤ 2 ^ (K * (f.natDegree + 1)) * (2 * (inSize f a + H_gens.length + 2)) ^ K :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 K)
    _ = 2 ^ (K * (f.natDegree + 1) + K) * (inSize f a + H_gens.length + 2) ^ K := by
        rw [mul_pow, pow_add]; ring
    _ ≤ 2 ^ ((2 * K + 1) * (f.natDegree + 1)) * (inSize f a + H_gens.length + 2) ^ (2 * K + 1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by nlinarith only [hn]))
          (Nat.pow_le_pow_right (by omega) (by omega))

end TopLevelCost

end GaloisGroups.E2E.Primitive
