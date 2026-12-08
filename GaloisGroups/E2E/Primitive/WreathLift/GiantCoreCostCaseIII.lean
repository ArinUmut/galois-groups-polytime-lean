import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreCostHelpers

/-!
# Case III Single-Exponential Cost Step for `giantCoreRecP`

Factors out the Case III (`d ≥ 5`, `d! ≤ 2 * |G_top|`) cost proof from `GiantCoreCost.lean`,
reusing `caseIII_transport_tree_spec` and `caseIII_subcase2_W_spec` from `GiantCoreCaseIIISub.lean`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Polynomial Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

section CaseIIICost

variable {O : GOracle}

/-- Cost of the final Vandermonde parity-separation tail in Case III (`if eCosets.length ≤ 1 ...`). -/
private theorem cost_caseIII_vdm_tail (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) (hn : 0 < f.natDegree)
    {M r₀ C_bp C_cb : ℕ} {cs : List (RootTree f.natDegree)}
    (hVnode : (RootTree.node cs).Valid) (hd2 : 2 ≤ cs.length) (hd5 : 5 ≤ cs.length)
    (h0 : 0 < cs.length) (hnd : (RootTree.node cs).leaves.Nodup)
    {A : Subgroup (Perm (Fin f.natDegree))} (hAG : A ≤ GalLab f ℓ) (hAaut : InAutTree A (.node cs))
    (htrans : ∀ i j : Fin cs.length, ∃ g ∈ A, topPermOfTree cs g i = j)
    (hAd_M : A.relIndex (GalLab f ℓ) * cs.length ≤ M)
    (hb_pos : 1 ≤ cs[0].leaves.length)
    (hcs_len_b : ∀ j : Fin cs.length, cs[j].leaves.length = cs[0].leaves.length)
    (hbd_eq_r : cs[0].leaves.length * cs.length = (RootTree.node cs).leaves.length)
    (hcost_bp : (findBlockProdsP f a M (cs.map RootTree.leaves) (RootTree.node cs).leaves.length).cost O ≤ C_bp)
    (hcomb_all : ∀ (z₁ z₂ : SLP f.natDegree) (ts : List (Perm (Fin f.natDegree))),
      z₁.WellFormed → z₂.WellFormed →
      z₁.gates.length ≤ 40 * f.natDegree ^ 4 → z₂.gates.length ≤ 40 * f.natDegree ^ 4 →
      z₁.deg ≤ 20 * f.natDegree ^ 2 → z₂.deg ≤ 20 * f.natDegree ^ 2 →
      z₁.ConstBitsLe (8 * f.natDegree + 6) → z₂.ConstBitsLe (8 * f.natDegree + 6) →
      ts.length ≤ 8 ^ r₀ → (combineSLPsP f a M z₁ z₂ ts).cost O ≤ C_cb)
    (uGensE eCosets cosetsE : List (Perm (Fin f.natDegree)))
    (zEOpt : Option (SLP f.natDegree)) (treeE : RootTree f.natDegree)
    (hzE_some : ∀ zE, zEOpt = some zE →
      zE.WellFormed ∧ zE.gates.length ≤ 40 * f.natDegree ^ 4 ∧
      zE.deg ≤ 20 * f.natDegree ^ 2 ∧ zE.ConstBitsLe (8 * f.natDegree + 6) ∧
      (composeTransversals eCosets cosetsE).tail.length ≤ 8 ^ r₀) :
    (if eCosets.length ≤ 1 then
      pure (GiantCoreOut.mk uGensE cosetsE zEOpt treeE)
    else do
      let allCosets := composeTransversals eCosets cosetsE
      let (gs, idxs, _) ← findBlockProdsP f a M (cs.map RootTree.leaves) (RootTree.node cs).leaves.length
      let vdm := vdmFromIdxs f.natDegree gs idxs
      let zFinal ←
        match zEOpt with
        | none => pure vdm
        | some zE => combineSLPsP f a M zE vdm allCosets.tail
      pure (GiantCoreOut.mk uGensE allCosets (some zFinal) treeE)).cost O ≤ C_bp + C_cb := by
  let n := f.natDegree
  let d := cs.length
  let r := (RootTree.node cs).leaves.length
  let b := cs[0].leaves.length
  have hr_le_n : r ≤ n := by have := hnd.length_le_card; simpa [Fintype.card_fin] using this
  have hd_le_r : d ≤ r := by
    have h1 : 1 * cs.length ≤ cs[0].leaves.length * cs.length := Nat.mul_le_mul_right cs.length hb_pos
    rw [one_mul, hbd_eq_r] at h1; exact h1
  split_ifs with hlen1
  · simp
  · rw [Prog.cost_bind]
    cases hz : zEOpt with
    | none =>
      dsimp only
      simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
      exact hcost_bp.trans (Nat.le_add_right _ _)
    | some zE =>
      dsimp only
      simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
      obtain ⟨hW_e, hG_e, hD_e, hC_e, hall_8n⟩ := hzE_some zE hz
      refine Nat.add_le_add hcost_bp ?_
      let bpV := (findBlockProdsP f a M (cs.map RootTree.leaves) r).run O
      have hbpV := findBlockProdsP_spec.{0} hO hg hn hVnode hAG hAaut htrans hAd_M
      have hgs_len : bpV.1.length = 2 * d + 3 * r := hbpV.2.2.2.1
      have hidx_len : bpV.2.1.length = d := hbpV.2.2.2.2.2.2.2.1
      have hvdm_b := vdmFromIdxs_bounds f.natDegree bpV.1 bpV.2.1 hbpV.2.2.2.2.1 hbpV.2.2.2.2.2.2.2.2.1
      have hvdm_G40 : (vdmFromIdxs n bpV.1 bpV.2.1).gates.length ≤ 40 * n ^ 4 := by
        rw [hvdm_b.2.1, hgs_len, hidx_len]
        have hd1 : d * (d - 1) ≤ n ^ 2 := by
          have := Nat.mul_le_mul (hd_le_r.trans hr_le_n) ((Nat.sub_le d 1).trans (hd_le_r.trans hr_le_n))
          simpa [sq] using this
        have hn1 : n ≤ n ^ 4 := le_self_pow₀ hn (by omega)
        have hn2 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by omega)
        dsimp only [n, d, r] at hd1 hn1 hn2 hr_le_n hd_le_r ⊢
        omega
      have hvdm_D20 : (vdmFromIdxs n bpV.1 bpV.2.1).deg ≤ 20 * n ^ 2 := by
        have hdeg_gs : List.foldr max 0 (slpScan (fun es g => SLPGate.deg es g) bpV.1 []) ≤ 1 + 2 * b :=
          hbpV.2.2.2.2.2.2.2.2.2.2.2 (1 + 2 * b) fun c hc => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hc
            have hj' : cs[j].leaves.length = b := hcs_len_b ⟨j, hj⟩
            omega
        have hmax : max (List.foldr max 0 (slpScan (fun es g => SLPGate.deg es g) bpV.1 [])) 1 ≤ 1 + 2 * b :=
          max_le hdeg_gs (by dsimp only [b]; omega)
        have h2 : (vdmFromIdxs n bpV.1 bpV.2.1).deg ≤
            (1 + 2 * b) + (orderedIndexPairs bpV.2.1).length * ((1 + 2 * b) + 1) :=
          hvdm_b.2.2.1.trans (Nat.add_le_add hmax (Nat.mul_le_mul_left _ (Nat.add_le_add_right hmax 1)))
        have hp2 : 2 * (orderedIndexPairs bpV.2.1).length = d * (d - 1) := by
          rw [length_orderedIndexPairs, hidx_len]
        have h3 := vdm_deg_bound_of_uniform hb_pos hd2 hp2
        rw [hbd_eq_r] at h3
        have hrr : r ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hr_le_n 2
        dsimp only [n, d, r, b] at h2 h3 hrr ⊢
        omega
      have hvdm_CB : (vdmFromIdxs n bpV.1 bpV.2.1).ConstBitsLe (8 * n + 6) :=
        vdmFromIdxs_constBitsLe (by omega) _ _ hbpV.2.2.2.2.2.2.1
      exact hcomb_all zE _ _ hW_e hvdm_b.1 hG_e hvdm_G40 hD_e hvdm_D20 hC_e hvdm_CB hall_8n

/-- Subcase III.2 Stage 1a: cost of `stabChainP` and `transversalStabP` plus properties of `W`, `T'`, `wC`. -/
private theorem cost_caseIII_subcase2_W (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hn : 0 < f.natDegree)
    {M r₀ Ka Ksc C_a C_sc : ℕ}
    (hKa : ∀ (n : ℕ) {α : Type} [DecidableEq α] (act : Perm (Fin n) → α → α)
      (gens : List (Perm (Fin n))) (x₀ : α) (cap : ℕ),
      (actionStabP act gens x₀ cap).cost O ≤ Ka * (cap + n + gens.length + 2) ^ Ka)
    (hKsc : ∀ (n : ℕ) (gens : List (Perm (Fin n))),
      (stabChainP n gens).cost O ≤ Ksc * (n + gens.length + 2) ^ Ksc)
    (hCa_def : Ka * (giantCoreScaleOn f a M r₀ + giantCoreScaleOn f a M r₀ +
      giantCoreScaleOn f a M r₀ * giantCoreScaleOn f a M r₀ + 2) ^ Ka ≤ C_a)
    (hCsc_def : Ksc * (giantCoreScaleOn f a M r₀ + giantCoreScaleOn f a M r₀ * giantCoreScaleOn f a M r₀ + 2) ^ Ksc ≤ C_sc)
    {cs : List (RootTree f.natDegree)} (hVnode : (RootTree.node cs).Valid)
    (hch : ∀ c ∈ cs, c.Valid) (hnd : (RootTree.node cs).leaves.Nodup)
    (hd5 : 5 ≤ cs.length) (h0 : 0 < cs.length)
    (hr_r0 : (RootTree.node cs).leaves.length ≤ r₀)
    {A E H₁ : Subgroup (Perm (Fin f.natDegree))}
    {eGens : List (Perm (Fin f.natDegree))}
    (heGens_eq : genGroup eGens = E) (heGens_len : eGens.length ≤ f.natDegree * f.natDegree)
    (hAG : A ≤ GalLab f ℓ) (hAaut : InAutTree A (.node cs))
    (hE_le_A : E ≤ A) (hE_idx_pos : 1 ≤ E.relIndex A)
    (hE_iff : ∀ g, g ∈ E ↔ g ∈ A ∧ Equiv.Perm.sign (topPermOfTree cs g) = 1)
    (hH1_eq : H₁ = E ⊓ autTree cs[0])
    (blockReps : Fin cs.length → Perm (Fin f.natDegree))
    (hReps_spec : ∀ j : Fin cs.length, blockReps j ∈ E ∧ topPermOfTree cs (blockReps j) ⟨0, h0⟩ = j)
    (hReps_mt : ∀ j : Fin cs.length, TreeMapsTo (blockReps j) cs[0] cs[j])
    (hbr0 : blockReps ⟨0, h0⟩ = 1)
    (hb_pos : 1 ≤ cs[0].leaves.length)
    (hbd_eq_r : cs[0].leaves.length * cs.length = (RootTree.node cs).leaves.length)
    (hpot_E_node : treePotential E (.node cs) = 2 ^ (3 * cs.length - 5) * (treePotential H₁ cs[0]) ^ cs.length)
    (hpot_E_le_A : E.relIndex A * treePotential E (.node cs) ≤ treePotential A (.node cs))
    (hM : A.relIndex (GalLab f ℓ) * treePotential A (.node cs) ≤ M)
    {out0 : GiantCoreOut f.natDegree} (hout0_spec : GiantCoreRecSpec f ℓ H₁ cs[0] out0)
    {z0 : SLP f.natDegree} (hz0 : out0.zSLP = some z0)
    (T' : RootTree f.natDegree) (hT'_def : T' = .node (List.ofFn fun j : Fin cs.length => out0.tree.map (blockReps j)))
    (u0Chain : StabChain f.natDegree) (hu0Chain_def : u0Chain = (stabChainP f.natDegree out0.uGens).run O)
    (wG wC : List (Perm (Fin f.natDegree)))
    (hwG_def : wG = ((transversalStabP f.natDegree cs blockReps u0Chain out0.cosets eGens).run O).1)
    (hwC_def : wC = ((transversalStabP f.natDegree cs blockReps u0Chain out0.cosets eGens).run O).2.map Prod.snd) :
    (stabChainP f.natDegree out0.uGens).cost O ≤ C_sc ∧
    (transversalStabP f.natDegree cs blockReps u0Chain out0.cosets eGens).cost O ≤ C_a ∧
    T'.Valid ∧ T'.leaves.length = (RootTree.node cs).leaves.length ∧
    genGroup wG ≤ E ∧ wG.length ≤ f.natDegree * f.natDegree ∧
    IsLeftTransversal E (genGroup wG) wC ∧ InAutTree (genGroup wG) T' ∧
    wC.length ≤ 8 ^ r₀ ∧
    out0.cosets.length ^ cs.length ≤ 8 ^ r₀ ∧
    (genGroup wG).relIndex A * treePotential (genGroup wG) T' ≤ treePotential A (.node cs) ∧
    cs.length * (potLog H₁ cs[0] - potLog (genGroup out0.uGens) out0.tree) ≤
      potLog A (.node cs) - potLog (genGroup wG) T' ∧
    5 + potLog (genGroup wG) T' ≤ potLog A (.node cs) ∧
    fuelMeasure (genGroup wG) T' < fuelMeasure A (.node cs) ∧
    (genGroup wG).relIndex (GalLab f ℓ) * treePotential (genGroup wG) T' ≤ M := by
  subst hT'_def hu0Chain_def hwG_def hwC_def
  let X := giantCoreScaleOn f a M r₀
  obtain ⟨hnX, _, _, _, h8X, _⟩ := giantCoreScaleOn_le_bounds f a M r₀
  have hr_le_n : (RootTree.node cs).leaves.length ≤ f.natDegree := by
    have := hnd.length_le_card; simpa [Fintype.card_fin] using this
  let U₀ := genGroup out0.uGens
  have hU0_le_H1 : U₀ ≤ H₁ := hout0_spec.u_le
  have hU0_ne_H1 : U₀ ≠ H₁ := fun h => by
    have := hout0_spec.zSLP_none_iff.2 h; rw [hz0] at this; cases this
  have hm_eq : out0.cosets.length = U₀.relIndex H₁ :=
    isLeftTransversal_length_eq_relIndex hU0_le_H1 hout0_spec.cosets_trans
  have hm2 : 2 ≤ out0.cosets.length := by
    rw [hm_eq]; by_contra hlt; push Not at hlt
    have hpos := relIndex_pos' U₀ H₁
    exact hU0_ne_H1 (eq_of_le_of_relIndex_eq_one hU0_le_H1 (by omega))
  have hm_pos : 0 < out0.cosets.length := by omega
  have hm_md : out0.cosets.length ^ cs.length ≤ 8 ^ r₀ := by
    have hm_le : out0.cosets.length ≤ treePotential H₁ cs[0] :=
      hm_eq ▸ (Nat.le_mul_of_pos_right _ (treePotential_pos_and_le U₀ hout0_spec.tree_valid).1).trans
        hout0_spec.pot_conserve
    have hpot_b : treePotential H₁ cs[0] ≤ 8 ^ (cs[0].leaves.length - 1) :=
      (treePotential_pos_and_le H₁ (hch cs[0] (List.getElem_mem _))).2
    calc out0.cosets.length ^ cs.length
        ≤ (8 ^ (cs[0].leaves.length - 1)) ^ cs.length := Nat.pow_le_pow_left (hm_le.trans hpot_b) _
      _ = 8 ^ ((cs[0].leaves.length - 1) * cs.length) := (pow_mul _ _ _).symm
      _ ≤ 8 ^ (cs[0].leaves.length * cs.length) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (Nat.sub_le _ 1))
      _ ≤ 8 ^ r₀ := by rw [hbd_eq_r]; exact Nat.pow_le_pow_right (by norm_num) hr_r0
  obtain ⟨hTj_leaves, hT'_valid, hT'_leaves, htop_T'_eq⟩ :=
    caseIII_transport_tree_spec hVnode hch hnd hd5 h0 (hE_le_A.trans hAaut) blockReps hReps_mt
      hout0_spec.tree_valid hout0_spec.tree_leaves_iff
  have hT'_len := leaves_length_eq_of_valid_iff hT'_valid hVnode hT'_leaves
  obtain ⟨hW_le_E, hW_len, hW_tr, _, _, _, hW_aut_T', hpot_WE, hDW_E, hDW5_E, hW_fuel_lt, hW_M, _, _⟩ :=
    caseIII_subcase2_W_spec O hVnode hch hnd hd5 h0 heGens_eq hAG hAaut hE_le_A hE_idx_pos hE_iff
      hH1_eq blockReps hReps_spec hReps_mt hbr0 hpot_E_node hpot_E_le_A hM hout0_spec hz0
      hTj_leaves hT'_valid hT'_leaves htop_T'_eq
  let T'₀ : RootTree f.natDegree := .node (List.ofFn fun j : Fin cs.length => out0.tree.map (blockReps j))
  let wRes₀ := (transversalStabP f.natDegree cs blockReps ((stabChainP f.natDegree out0.uGens).run O)
      out0.cosets eGens).run O
  let W₀ := genGroup wRes₀.1
  have hpotLog_E_le_A : potLog E (.node cs) ≤ potLog A (.node cs) :=
    potLog_le_iff.2 ((Nat.le_mul_of_pos_left _ hE_idx_pos).trans hpot_E_le_A)
  have hpot_W_conserve : W₀.relIndex A * treePotential W₀ T'₀ ≤ treePotential A (.node cs) := by
    have hmul := Subgroup.relIndex_mul_relIndex W₀ E A hW_le_E hE_le_A
    calc W₀.relIndex A * treePotential W₀ T'₀
        = E.relIndex A * (W₀.relIndex E * treePotential W₀ T'₀) := by rw [← hmul]; ring
      _ ≤ E.relIndex A * treePotential E (.node cs) := Nat.mul_le_mul_left _ hpot_WE
      _ ≤ treePotential A (.node cs) := hpot_E_le_A
  have hwC_8n : (wRes₀.2.map Prod.snd).length ≤ 8 ^ r₀ := by
    rw [isLeftTransversal_length_eq_relIndex hW_le_E hW_tr]
    have h1 := (Nat.le_mul_of_pos_right _ (treePotential_pos_and_le W₀ hT'_valid).1).trans hpot_WE
    have h2 := (Nat.le_mul_of_pos_left _ hE_idx_pos).trans hpot_E_le_A
    exact (h1.trans h2).trans ((treePotential_pos_and_le A hVnode).2.trans
      (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hcost_sc : (stabChainP f.natDegree out0.uGens).cost O ≤ C_sc := by
    refine (hKsc f.natDegree out0.uGens).trans ((Nat.mul_le_mul_left Ksc (Nat.pow_le_pow_left ?_ Ksc)).trans hCsc_def)
    have := hout0_spec.uGens_len; have := Nat.mul_le_mul hnX hnX; omega
  have hcost_tr : (transversalStabP f.natDegree cs blockReps ((stabChainP f.natDegree out0.uGens).run O)
      out0.cosets eGens).cost O ≤ C_a := by
    simp only [transversalStabP, hm_pos, ↓reduceDIte]
    refine (hKa f.natDegree _ eGens _ (out0.cosets.length ^ cs.length)).trans
      ((Nat.mul_le_mul_left Ka (Nat.pow_le_pow_left ?_ Ka)).trans hCa_def)
    have := Nat.mul_le_mul hnX hnX
    have hmdX : out0.cosets.length ^ cs.length ≤ X := hm_md.trans h8X
    dsimp only [X] at *; omega
  exact ⟨hcost_sc, hcost_tr, hT'_valid, hT'_len, hW_le_E, hW_len, hW_tr, hW_aut_T', hwC_8n, hm_md,
    hpot_W_conserve, by omega, by omega, hW_fuel_lt, hW_M⟩

/-- Subcase III.2 Stage 1b: cost of `μ0` and `tW` separation searches plus circuit bounds on `zW`,
taking `wC`, `tsVal`, and `potW` as opaque parameters for fast elaboration. -/
private theorem cost_caseIII_subcase2_zW (_hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hn : 0 < f.natDegree)
    {M r₀ Ksp C_mu C_tW : ℕ} (hr₀_le : r₀ ≤ f.natDegree)
    (hKsp : ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ) (E : SLP f.natDegree)
      (pairs : List (Perm (Fin f.natDegree) × Perm (Fin f.natDegree))),
      (sepPairsRelabelP f a M E pairs).cost O ≤
        Ksp * (M + slpMeasure E + pairs.length + inSize f a + 2) ^ Ksp)
    (hCmu_def : (giantCoreScaleOn f a M r₀ ^ 3 + 1) * (Ksp * (giantCoreScaleOn f a M r₀ +
      (600 * giantCoreScaleOn f a M r₀ ^ 4 + 20 * giantCoreScaleOn f a M r₀ ^ 2 + 50) +
      giantCoreScaleOn f a M r₀ ^ 3 + giantCoreScaleOn f a M r₀ + 2) ^ Ksp) ≤ C_mu)
    (hCtW_def : (giantCoreScaleOn f a M r₀ * giantCoreScaleOn f a M r₀ + 1) * (Ksp * (giantCoreScaleOn f a M r₀ +
      (800 * giantCoreScaleOn f a M r₀ ^ 5 + 30 * giantCoreScaleOn f a M r₀ ^ 3 + 20) +
      giantCoreScaleOn f a M r₀ + giantCoreScaleOn f a M r₀ + 2) ^ Ksp) ≤ C_tW)
    {cs : List (RootTree f.natDegree)} (hVnode : (RootTree.node cs).Valid)
    (hch : ∀ c ∈ cs, c.Valid) (hnd : (RootTree.node cs).leaves.Nodup)
    (hd5 : 5 ≤ cs.length) (h0 : 0 < cs.length)
    {A H₁ : Subgroup (Perm (Fin f.natDegree))}
    (hH1_aut0 : InAutTree H₁ cs[0])
    (blockReps : Fin cs.length → Perm (Fin f.natDegree))
    (hb_pos : 1 ≤ cs[0].leaves.length)
    (hbd_eq_r : cs[0].leaves.length * cs.length = (RootTree.node cs).leaves.length)
    {out0 : GiantCoreOut f.natDegree} (hout0_spec : GiantCoreRecSpec f ℓ H₁ cs[0] out0)
    {z0 : SLP f.natDegree} (hz0 : out0.zSLP = some z0)
    (wC : List (Perm (Fin f.natDegree))) (hwC_8n : wC.length ≤ 8 ^ r₀)
    (hm_md : out0.cosets.length ^ cs.length ≤ 8 ^ r₀)
    (potW : ℕ) (hDW_ge : cs.length * (potLog H₁ cs[0] - potLog (genGroup out0.uGens) out0.tree) ≤
      potLog A (.node cs) - potW)
    (tsVal : ℤ) (hts1 : 0 ≤ tsVal) (hts2 : tsVal ≤ (((RootTree.node cs).leaves.length ^ 3 : ℕ) : ℤ)) :
    let s0 := blockProdAtSLP f.natDegree tsVal cs[0].leaves
    let cbPairs := crossBucketPairs blockReps out0.cosets
    let μ0 := (findSepIntP 1 cbPairs.length fun μ =>
      sepPairsRelabelP f a M (slpAddConstMul z0 s0 μ) cbPairs).run O
    let z0' := slpAddConstMul z0 s0 μ0
    let zs' := List.ofFn fun j : Fin cs.length => z0'.relabel (blockReps j)
    let tW := (findSepIntP 0 (cs.length * wC.length) fun t =>
      sepFromOneP f a M (prodShiftSLP f.natDegree t zs') wC.tail).run O
    let zW := prodShiftSLP f.natDegree tW zs'
    (findSepIntP 1 cbPairs.length fun μ =>
      sepPairsRelabelP f a M (slpAddConstMul z0 s0 μ) cbPairs).cost O ≤ C_mu ∧
    (findSepIntP 0 (cs.length * wC.length) fun t =>
      sepFromOneP f a M (prodShiftSLP f.natDegree t zs') wC.tail).cost O ≤ C_tW ∧
    zW.WellFormed ∧ zW.gates.length ≤ 30 * f.natDegree ^ 3 ∧
    zW.gates.length ≤ 40 * f.natDegree ^ 4 ∧ zW.deg ≤ 14 * f.natDegree ^ 2 ∧
    zW.ConstBitsLe (8 * f.natDegree + 6) := by
  intro s0 cbPairs μ0 z0' zs' tW zW
  let X := giantCoreScaleOn f a M r₀
  obtain ⟨hnX, hMX, hinX, _, h8X, h64X⟩ := giantCoreScaleOn_le_bounds f a M r₀
  have h8r0_n : 8 ^ r₀ ≤ 8 ^ f.natDegree := Nat.pow_le_pow_right (by norm_num) hr₀_le
  have h64r0_n : 64 ^ r₀ ≤ 64 ^ f.natDegree := Nat.pow_le_pow_right (by norm_num) hr₀_le
  have hr_le_n : (RootTree.node cs).leaves.length ≤ f.natDegree := by
    have := hnd.length_le_card; simpa [Fintype.card_fin] using this
  have hd_le_r : cs.length ≤ (RootTree.node cs).leaves.length := by
    have h1 : 1 * cs.length ≤ cs[0].leaves.length * cs.length := Nat.mul_le_mul_right cs.length hb_pos
    rw [one_mul, hbd_eq_r] at h1; exact h1
  have hdn : cs.length ≤ f.natDegree := hd_le_r.trans hr_le_n
  have hn5 : 5 ≤ f.natDegree := hd5.trans hdn
  have hdX : cs.length ≤ X := hdn.trans hnX
  have hb_le : cs[0].leaves.length ≤ f.natDegree := by
    have := (RootTree.leaves_nodup_of_valid (hch cs[0] (List.getElem_mem _))).length_le_card
    simpa [Fintype.card_fin] using this
  have hU0_le_H1 : genGroup out0.uGens ≤ H₁ := hout0_spec.u_le
  have hU0_ne_H1 : genGroup out0.uGens ≠ H₁ := fun h => by
    have := hout0_spec.zSLP_none_iff.2 h; rw [hz0] at this; cases this
  obtain ⟨hWz0, _, hCBz0, hGz0, hDegz0, _⟩ := hout0_spec.zSLP_some z0 hz0
  have hm_eq : out0.cosets.length = (genGroup out0.uGens).relIndex H₁ :=
    isLeftTransversal_length_eq_relIndex hU0_le_H1 hout0_spec.cosets_trans
  have hm_pos : 1 ≤ out0.cosets.length := by rw [hm_eq]; exact relIndex_pos' _ _
  have hD0_pos : 1 ≤ potLog H₁ cs[0] - potLog (genGroup out0.uGens) out0.tree := by
    have := potLog_sub_pos_of_ne hU0_le_H1 hU0_ne_H1 hout0_spec.pot_conserve; omega
  have hts_bits : bitLen tsVal ≤ 8 * f.natDegree + 6 :=
    (giantCore_const_bitLen_le hn).1 tsVal hts1 (hts2.trans (Int.ofNat_le.2 (Nat.pow_le_pow_left hr_le_n 3)))
  have hs0_sp := blockProdAtSLP_spec.{0} f.natDegree tsVal cs[0].leaves
  have hs0_cb : s0.ConstBitsLe (8 * f.natDegree + 6) := blockProdAtSLP_constBitsLe hts_bits (by omega) _
  have hcb_len : cbPairs.length ≤ f.natDegree ^ 2 * 64 ^ r₀ := by
    have h1 : cbPairs.length ≤ cs.length * cs.length * out0.cosets.length * out0.cosets.length := by
      unfold cbPairs crossBucketPairs
      have hl1 : ∀ l : List (Fin cs.length),
          (l.flatMap fun j => ((List.finRange cs.length).filter fun k => decide (j.1 < k.1)).flatMap fun k =>
            out0.cosets.flatMap fun c₁ => out0.cosets.map fun c₂ =>
              (normPerm (blockReps j * c₁), normPerm (blockReps k * c₂))).length ≤
          l.length * (cs.length * (out0.cosets.length * out0.cosets.length)) := by
        intro l; induction l with
        | nil => simp
        | cons j tl ihL =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
          have hf : ∀ l₂ : List (Fin cs.length),
              (l₂.flatMap fun k => out0.cosets.flatMap fun c₁ => out0.cosets.map fun c₂ =>
                (normPerm (blockReps j * c₁), normPerm (blockReps k * c₂))).length ≤
              l₂.length * (out0.cosets.length * out0.cosets.length) := by
            intro l₂; induction l₂ with
            | nil => simp
            | cons k tl₂ ih2 =>
              simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
              have hf2 : ∀ l₃ : List (Perm (Fin f.natDegree)),
                  (l₃.flatMap fun c₁ => out0.cosets.map fun c₂ =>
                    (normPerm (blockReps j * c₁), normPerm (blockReps k * c₂))).length =
                  l₃.length * out0.cosets.length := by
                intro l₃; induction l₃ with | nil => simp | cons _ _ ih3 => simp [List.flatMap_cons]; ring
              rw [hf2 out0.cosets]; omega
          have hfl : (((List.finRange cs.length).filter fun k => decide (j.1 < k.1)).flatMap fun k =>
              out0.cosets.flatMap fun c₁ => out0.cosets.map fun c₂ =>
                (normPerm (blockReps j * c₁), normPerm (blockReps k * c₂))).length ≤
              cs.length * (out0.cosets.length * out0.cosets.length) :=
            (hf _).trans (Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans_eq (List.length_finRange)))
          omega
      have := hl1 (List.finRange cs.length); simp only [List.length_finRange] at this
      calc cbPairs.length ≤ cs.length * (cs.length * (out0.cosets.length * out0.cosets.length)) := this
        _ = cs.length * cs.length * out0.cosets.length * out0.cosets.length := by ring
    have hm_8n : out0.cosets.length ≤ 8 ^ r₀ :=
      (le_self_pow₀ hm_pos (by omega : cs.length ≠ 0)).trans hm_md
    calc cbPairs.length ≤ cs.length * cs.length * out0.cosets.length * out0.cosets.length := h1
      _ ≤ f.natDegree * f.natDegree * 8 ^ r₀ * 8 ^ r₀ :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hdn hdn) hm_8n) hm_8n
      _ = f.natDegree ^ 2 * 64 ^ r₀ := by rw [show (64 : ℕ) = 8 * 8 by norm_num, mul_pow]; ring
  have hcb_len_n : cbPairs.length ≤ f.natDegree ^ 2 * 64 ^ f.natDegree :=
    hcb_len.trans (Nat.mul_le_mul_left _ h64r0_n)
  have hcb_X3 : cbPairs.length ≤ X ^ 3 := by
    calc cbPairs.length ≤ f.natDegree ^ 2 * 64 ^ r₀ := hcb_len
      _ ≤ X ^ 2 * X := Nat.mul_le_mul (Nat.pow_le_pow_left hnX 2) h64X
      _ = X ^ 3 := by ring
  have hD0_le : potLog H₁ cs[0] - potLog (genGroup out0.uGens) out0.tree ≤ 3 * f.natDegree := by
    have := potLog_le_three_mul H₁ (hch cs[0] (List.getElem_mem _)); omega
  have hGz0_30 : z0.gates.length ≤ 30 * f.natDegree ^ 3 := by
    have h1 := hGz0.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hb_le 2)) hD0_le)
    have h2 : 10 * f.natDegree ^ 2 * (3 * f.natDegree) = 30 * f.natDegree ^ 3 := by ring
    omega
  have hDz0_14 : z0.deg ≤ 14 * f.natDegree ^ 2 := by
    have h1 := hDegz0.trans (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hb_le 2))
      (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hb_le) hD0_le))
    have h2 : 2 * f.natDegree ^ 2 + 4 * f.natDegree * (3 * f.natDegree) = 14 * f.natDegree ^ 2 := by ring
    omega
  have hs0_deg : s0.deg ≤ 1 + 2 * cs[0].leaves.length := hs0_sp.2.2.2.1
  have hs0_gates : s0.gates.length = 2 + 3 * cs[0].leaves.length := hs0_sp.2.2.1
  have hcost_mu : (findSepIntP 1 cbPairs.length fun μ =>
      sepPairsRelabelP f a M (slpAddConstMul z0 s0 μ) cbPairs).cost O ≤ C_mu := by
    refine (cost_findSepIntP_le O 1 cbPairs.length
      (Ksp * (X + (600 * X ^ 4 + 20 * X ^ 2 + 50) + X ^ 3 + X + 2) ^ Ksp) _ fun k hk => ?_).trans
      ((Nat.mul_le_mul_right _ (Nat.add_le_add_right hcb_X3 1)).trans hCmu_def)
    refine (hKsp f a M _ _).trans (Nat.mul_le_mul_left Ksp (Nat.pow_le_pow_left ?_ Ksp))
    have hμb : bitLen ((1 + k : ℕ) : ℤ) ≤ 8 * f.natDegree + 6 :=
      (giantCore_const_bitLen_le hn).2.2.2.1 _ (by omega) (Int.ofNat_le.2 (by omega))
    have hsp := slpAddConstMul_spec.{0} hWz0 hs0_sp.1 ((1 + k : ℕ) : ℤ)
    have hcb_z := slpAddConstMul_constBitsLe hCBz0 hs0_cb hμb
    have hsz : (slpAddConstMul z0 s0 ((1 + k : ℕ) : ℤ)).size ≤ 600 * X ^ 4 + 45 := by
      have h1 := SLP.size_le_of_constBitsLe hcb_z
      have hg_le : (slpAddConstMul z0 s0 ((1 + k : ℕ) : ℤ)).gates.length ≤ 30 * f.natDegree ^ 3 + 3 * f.natDegree + 5 := by
        have hgl : (slpAddConstMul z0 s0 ((1 + k : ℕ) : ℤ)).gates.length = z0.gates.length + s0.gates.length + 3 := hsp.2.2.1
        omega
      have hmul : (30 * f.natDegree ^ 3 + 3 * f.natDegree + 5) * (8 * f.natDegree + 6 + 1) =
          240 * f.natDegree ^ 4 + 210 * f.natDegree ^ 3 + 24 * f.natDegree ^ 2 + 61 * f.natDegree + 35 := by ring
      have hn14 : f.natDegree ≤ f.natDegree ^ 4 := le_self_pow₀ hn (by omega)
      have hn24 : f.natDegree ^ 2 ≤ f.natDegree ^ 4 := Nat.pow_le_pow_right hn (by omega)
      have hn34 : f.natDegree ^ 3 ≤ f.natDegree ^ 4 := Nat.pow_le_pow_right hn (by omega)
      have h3 : (30 * f.natDegree ^ 3 + 3 * f.natDegree + 5) * (8 * f.natDegree + 6 + 1) ≤ 600 * f.natDegree ^ 4 + 45 := by omega
      have h4X' : 600 * f.natDegree ^ 4 ≤ 600 * X ^ 4 := Nat.mul_le_mul_left 600 (Nat.pow_le_pow_left hnX 4)
      exact h1.trans ((Nat.mul_le_mul_right _ hg_le).trans (h3.trans (by omega)))
    have hdg : (slpAddConstMul z0 s0 ((1 + k : ℕ) : ℤ)).deg ≤ 20 * X ^ 2 + 4 := by
      have h1 : (slpAddConstMul z0 s0 ((1 + k : ℕ) : ℤ)).deg ≤ max z0.deg s0.deg + 2 := hsp.2.2.2.1
      have hn2 : f.natDegree ≤ f.natDegree ^ 2 := le_self_pow₀ hn (by omega)
      have h2X : 20 * f.natDegree ^ 2 ≤ 20 * X ^ 2 := Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left hnX 2)
      omega
    unfold slpMeasure; omega
  have hμ0_b := findSepIntP_run_bounds O 1 cbPairs.length
    (fun μ => sepPairsRelabelP f a M (slpAddConstMul z0 s0 μ) cbPairs)
  have hμ0_bits : bitLen μ0 ≤ 8 * f.natDegree + 6 :=
    (giantCore_const_bitLen_le hn).2.2.2.1 μ0 (by omega) (hμ0_b.2.trans (Int.ofNat_le.2 (by omega)))
  have hz0'_sp := slpAddConstMul_spec.{0} hWz0 hs0_sp.1 μ0
  have hz0'_cb : z0'.ConstBitsLe (8 * f.natDegree + 6) := slpAddConstMul_constBitsLe hCBz0 hs0_cb hμ0_bits
  have hzs'_W : ∀ z ∈ zs', z.WellFormed := fun z hz => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hz; exact slp_wellFormed_relabel hz0'_sp.1 _
  have hz0'_g : z0'.gates.length ≤ 30 * f.natDegree ^ 3 + 3 * f.natDegree + 5 := by
    have hgl : z0'.gates.length = z0.gates.length + s0.gates.length + 3 := hz0'_sp.2.2.1
    omega
  have hz0'_d : z0'.deg ≤ 14 * f.natDegree ^ 2 + 2 * f.natDegree + 3 := by
    have h1 : z0'.deg ≤ max z0.deg s0.deg + 2 := hz0'_sp.2.2.2.1
    omega
  have hps_bounds : ∀ t : ℤ, bitLen t ≤ 8 * f.natDegree + 6 →
      (prodShiftSLP f.natDegree t zs').WellFormed ∧
      (prodShiftSLP f.natDegree t zs').gates.length ≤ 40 * f.natDegree ^ 4 ∧
      (prodShiftSLP f.natDegree t zs').deg ≤ 20 * f.natDegree ^ 3 + 1 ∧
      (prodShiftSLP f.natDegree t zs').ConstBitsLe (8 * f.natDegree + 6) := fun t ht => by
    have hsp := prodShiftSLP_spec.{0} f.natDegree t zs' hzs'_W
    have hcb_ps : (prodShiftSLP f.natDegree t zs').ConstBitsLe (8 * f.natDegree + 6) :=
      prodShiftSLP_constBitsLe ht (by omega) zs' fun z hz => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hz; exact (SLP.constBitsLe_relabel _ _).2 hz0'_cb
    have hsumG : (zs'.map fun z => z.gates.length + 2).sum = cs.length * (z0'.gates.length + 2) := by
      have : zs'.map (fun z => z.gates.length + 2) = List.replicate cs.length (z0'.gates.length + 2) := by
        apply List.ext_getElem (by simp [zs']); intro j _ _; simp [zs', SLP.relabel]
      rw [this, List.sum_replicate, smul_eq_mul]
    have hsumD : (zs'.map fun z => max z.deg 1 + 1).sum = cs.length * (max z0'.deg 1 + 1) := by
      have : zs'.map (fun z => max z.deg 1 + 1) = List.replicate cs.length (max z0'.deg 1 + 1) := by
        apply List.ext_getElem (by simp [zs']); intro j _ _; simp [zs', slp_deg_relabel]
      rw [this, List.sum_replicate, smul_eq_mul]
    refine ⟨hsp.1, ?_, ?_, hcb_ps⟩
    · rw [hsp.2.2.1, hsumG]
      have h1 : cs.length * (z0'.gates.length + 2) ≤ f.natDegree * (30 * f.natDegree ^ 3 + 3 * f.natDegree + 7) :=
        Nat.mul_le_mul hdn (by omega)
      have hmul : f.natDegree * (30 * f.natDegree ^ 3 + 3 * f.natDegree + 7) =
          30 * f.natDegree ^ 4 + 3 * f.natDegree ^ 2 + 7 * f.natDegree := by ring
      have h23 : 5 * f.natDegree ^ 2 ≤ f.natDegree ^ 3 := by
        calc 5 * f.natDegree ^ 2 ≤ f.natDegree * f.natDegree ^ 2 := Nat.mul_le_mul_right _ hn5
          _ = f.natDegree ^ 3 := by ring
      have h24 : 5 * f.natDegree ^ 2 ≤ f.natDegree ^ 4 := h23.trans (Nat.pow_le_pow_right hn (by omega))
      have h12 : f.natDegree ≤ f.natDegree ^ 2 := le_self_pow₀ hn (by omega)
      have h14 : 1 ≤ f.natDegree ^ 4 := Nat.one_le_pow _ _ hn
      omega
    · refine hsp.2.2.2.1.trans ?_; rw [hsumD]
      have h1 : cs.length * (max z0'.deg 1 + 1) ≤ f.natDegree * (14 * f.natDegree ^ 2 + 2 * f.natDegree + 4) :=
        Nat.mul_le_mul hdn (by omega)
      have hmul : f.natDegree * (14 * f.natDegree ^ 2 + 2 * f.natDegree + 4) =
          14 * f.natDegree ^ 3 + 2 * f.natDegree ^ 2 + 4 * f.natDegree := by ring
      have hn13 : f.natDegree ≤ f.natDegree ^ 3 := le_self_pow₀ hn (by omega)
      have hn23 : f.natDegree ^ 2 ≤ f.natDegree ^ 3 := Nat.pow_le_pow_right hn (by omega)
      omega
  have hcost_tW : (findSepIntP 0 (cs.length * wC.length) fun t =>
      sepFromOneP f a M (prodShiftSLP f.natDegree t zs') wC.tail).cost O ≤ C_tW := by
    refine (cost_findSepIntP_le O 0 (cs.length * wC.length)
      (Ksp * (X + (800 * X ^ 5 + 30 * X ^ 3 + 20) + X + X + 2) ^ Ksp) _ fun k hk => ?_).trans
      ((Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul hdX (hwC_8n.trans h8X)) 1)).trans hCtW_def)
    unfold sepFromOneP
    refine (hKsp f a M _ _).trans (Nat.mul_le_mul_left Ksp (Nat.pow_le_pow_left ?_ Ksp))
    have htb : bitLen ((0 + k : ℕ) : ℤ) ≤ 8 * f.natDegree + 6 :=
      (giantCore_const_bitLen_le hn).2.2.2.2 _ (by omega)
        (Int.ofNat_le.2 (by simpa using hk.trans (Nat.mul_le_mul hdn (hwC_8n.trans h8r0_n))))
    obtain ⟨_, hGps, hDps, hCps⟩ := hps_bounds _ htb
    have hsz : (prodShiftSLP f.natDegree ((0 + k : ℕ) : ℤ) zs').size ≤ 800 * X ^ 5 + 10 := by
      have h1 := (SLP.size_le_of_constBitsLe hCps).trans (Nat.mul_le_mul_right _ hGps)
      have hmul : 40 * f.natDegree ^ 4 * (8 * f.natDegree + 6 + 1) =
          320 * f.natDegree ^ 5 + 280 * f.natDegree ^ 4 := by ring
      have h45 : f.natDegree ^ 4 ≤ f.natDegree ^ 5 := Nat.pow_le_pow_right hn (by omega)
      have h5X : 800 * f.natDegree ^ 5 ≤ 800 * X ^ 5 := Nat.mul_le_mul_left 800 (Nat.pow_le_pow_left hnX 5)
      omega
    have hdg : (prodShiftSLP f.natDegree ((0 + k : ℕ) : ℤ) zs').deg ≤ 30 * X ^ 3 + 1 := by
      have h3X : 20 * f.natDegree ^ 3 ≤ 20 * X ^ 3 := Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left hnX 3)
      omega
    have htl : wC.tail.length ≤ X :=
      (by cases wC <;> simp : wC.tail.length ≤ wC.length).trans (hwC_8n.trans h8X)
    rw [List.length_map]; unfold slpMeasure; omega
  have htW_b := findSepIntP_run_bounds O 0 (cs.length * wC.length)
    (fun t => sepFromOneP f a M (prodShiftSLP f.natDegree t zs') wC.tail)
  have htW_bits : bitLen tW ≤ 8 * f.natDegree + 6 :=
    (giantCore_const_bitLen_le hn).2.2.2.2 tW (by omega)
      (htW_b.2.trans (Int.ofNat_le.2 (by simpa using Nat.mul_le_mul hdn (hwC_8n.trans h8r0_n))))
  have hb2 : 2 ≤ cs[0].leaves.length := by
    by_contra hlt; push Not at hlt
    have hfix := le_fixKer_of_leaves_length_le_one (hch cs[0] (List.getElem_mem _)) hH1_aut0 (by omega)
    exact hU0_ne_H1 (le_antisymm hU0_le_H1 fun g hg => hout0_spec.fixKer_le_u ⟨hg, hfix hg⟩)
  have hzW_bnds := subcaseIII2_zW_bounds hd5 hb2 hD0_pos hDW_ge hGz0 hDegz0
  have hzW_deg14 : zW.deg ≤ 14 * f.natDegree ^ 2 := by
    have hsp := prodShiftSLP_spec.{0} f.natDegree tW zs' hzs'_W
    have hsumD : (zs'.map fun z => max z.deg 1 + 1).sum = cs.length * (max z0'.deg 1 + 1) := by
      have : zs'.map (fun z => max z.deg 1 + 1) = List.replicate cs.length (max z0'.deg 1 + 1) := by
        apply List.ext_getElem (by simp [zs']); intro j _ _; simp [zs', slp_deg_relabel]
      rw [this, List.sum_replicate, smul_eq_mul]
    have h1 := hsp.2.2.2.1; rw [hsumD] at h1
    have hz0'_d' : z0'.deg ≤ max z0.deg (1 + 2 * cs[0].leaves.length) + 2 :=
      hz0'_sp.2.2.2.1.trans (Nat.add_le_add_right (max_le_max_left _ hs0_sp.2.2.2.1) 2)
    have h2 : zW.deg ≤ 1 + cs.length * (max (max z0.deg (1 + 2 * cs[0].leaves.length) + 2) 1 + 1) :=
      h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left cs.length (by omega)) 1)
    have h3 : 1 + cs.length * (max (max z0.deg (1 + 2 * cs[0].leaves.length) + 2) 1 + 1) ≤
        2 * (RootTree.node cs).leaves.length ^ 2 +
          4 * (RootTree.node cs).leaves.length * (potLog H₁ cs[0] - potLog (genGroup out0.uGens) out0.tree) := by
      rw [← hbd_eq_r]; exact hzW_bnds.2
    have h4 : 2 * (RootTree.node cs).leaves.length ^ 2 +
        4 * (RootTree.node cs).leaves.length * (potLog H₁ cs[0] - potLog (genGroup out0.uGens) out0.tree) ≤
        14 * f.natDegree ^ 2 := by
      have := Nat.pow_le_pow_left hr_le_n 2
      have := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hr_le_n) hD0_le
      have : 2 * f.natDegree ^ 2 + 4 * f.natDegree * (3 * f.natDegree) = 14 * f.natDegree ^ 2 := by ring
      omega
    exact h2.trans (h3.trans h4)
  have hzW_G30 : zW.gates.length ≤ 30 * f.natDegree ^ 3 := by
    have hsp := prodShiftSLP_spec.{0} f.natDegree tW zs' hzs'_W
    have hsumG : (zs'.map fun z => z.gates.length + 2).sum = cs.length * (z0'.gates.length + 2) := by
      have : zs'.map (fun z => z.gates.length + 2) = List.replicate cs.length (z0'.gates.length + 2) := by
        apply List.ext_getElem (by simp [zs']); intro j _ _; simp [zs', SLP.relabel]
      rw [this, List.sum_replicate, smul_eq_mul]
    have h1 : zW.gates.length = 2 + cs.length * (z0.gates.length + (2 + 3 * cs[0].leaves.length) + 3 + 2) := by
      have hgl : z0'.gates.length = z0.gates.length + s0.gates.length + 3 := hz0'_sp.2.2.1
      rw [hsp.2.2.1, hsumG, hgl, hs0_gates]
    have h2 : zW.gates.length + 3 ≤ 10 * (RootTree.node cs).leaves.length ^ 2 * (potLog A (.node cs) - potW) := by
      rw [h1, ← hbd_eq_r]; exact hzW_bnds.1
    have hDA : potLog A (.node cs) - potW ≤ 3 * f.natDegree := by
      have := potLog_le_three_mul A hVnode; omega
    have h3 := h2.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hr_le_n 2)) hDA)
    have h4 : 10 * f.natDegree ^ 2 * (3 * f.natDegree) = 30 * f.natDegree ^ 3 := by ring
    omega
  obtain ⟨hzW_W, hzW_G40, _, hzW_CB⟩ := hps_bounds tW htW_bits
  exact ⟨hcost_mu, hcost_tW, hzW_W, hzW_G30, hzW_G40, hzW_deg14, hzW_CB⟩

/-- Cost of Subcase III.2 (`out0.zSLP = some z0`) including the second recursive call `outW` and
the final Vandermonde tail. -/
private theorem cost_caseIII_subcase2 (hO : Level0Spec O) (hPS : PraegerSaxl1980)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) (hn : 0 < f.natDegree)
    {M r₀ fuel Ka Ksc Ksp C_a C_sc C_bp C_mu C_tW C_cb C_step : ℕ}
    (hr₀_le : r₀ ≤ f.natDegree)
    (hKa : ∀ (n : ℕ) {α : Type} [DecidableEq α] (act : Perm (Fin n) → α → α)
      (gens : List (Perm (Fin n))) (x₀ : α) (cap : ℕ),
      (actionStabP act gens x₀ cap).cost O ≤ Ka * (cap + n + gens.length + 2) ^ Ka)
    (hKsc : ∀ (n : ℕ) (gens : List (Perm (Fin n))),
      (stabChainP n gens).cost O ≤ Ksc * (n + gens.length + 2) ^ Ksc)
    (hKsp : ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ) (E : SLP f.natDegree)
      (pairs : List (Perm (Fin f.natDegree) × Perm (Fin f.natDegree))),
      (sepPairsRelabelP f a M E pairs).cost O ≤
        Ksp * (M + slpMeasure E + pairs.length + inSize f a + 2) ^ Ksp)
    (hCa_def : Ka * (giantCoreScaleOn f a M r₀ + giantCoreScaleOn f a M r₀ +
      giantCoreScaleOn f a M r₀ * giantCoreScaleOn f a M r₀ + 2) ^ Ka ≤ C_a)
    (hCsc_def : Ksc * (giantCoreScaleOn f a M r₀ + giantCoreScaleOn f a M r₀ * giantCoreScaleOn f a M r₀ + 2) ^ Ksc ≤ C_sc)
    (hCmu_def : (giantCoreScaleOn f a M r₀ ^ 3 + 1) * (Ksp * (giantCoreScaleOn f a M r₀ +
      (600 * giantCoreScaleOn f a M r₀ ^ 4 + 20 * giantCoreScaleOn f a M r₀ ^ 2 + 50) +
      giantCoreScaleOn f a M r₀ ^ 3 + giantCoreScaleOn f a M r₀ + 2) ^ Ksp) ≤ C_mu)
    (hCtW_def : (giantCoreScaleOn f a M r₀ * giantCoreScaleOn f a M r₀ + 1) * (Ksp * (giantCoreScaleOn f a M r₀ +
      (800 * giantCoreScaleOn f a M r₀ ^ 5 + 30 * giantCoreScaleOn f a M r₀ ^ 3 + 20) +
      giantCoreScaleOn f a M r₀ + giantCoreScaleOn f a M r₀ + 2) ^ Ksp) ≤ C_tW)
    (hih : ∀ (aGens : List (Perm (Fin f.natDegree))) (T : RootTree f.natDegree),
      genGroup aGens ≤ GalLab f ℓ → T.Valid → InAutTree (genGroup aGens) T →
      aGens.length ≤ f.natDegree * f.natDegree →
      (genGroup aGens).relIndex (GalLab f ℓ) * treePotential (genGroup aGens) T ≤ M →
      fuelMeasure (genGroup aGens) T ≤ fuel → T.leaves.length ≤ r₀ →
      (giantCoreRecP fuel f a M aGens T).cost O ≤
        2 ^ (2 * T.leaves.length + potLog (genGroup aGens) T) * C_step)
    {cs : List (RootTree f.natDegree)} (hVnode : (RootTree.node cs).Valid)
    (hch : ∀ c ∈ cs, c.Valid) (hnd : (RootTree.node cs).leaves.Nodup)
    (hd2 : 2 ≤ cs.length) (hd5 : 5 ≤ cs.length) (h0 : 0 < cs.length)
    (hr_r0 : (RootTree.node cs).leaves.length ≤ r₀)
    {A E H₁ : Subgroup (Perm (Fin f.natDegree))}
    {eGens eCosets : List (Perm (Fin f.natDegree))}
    (heGens_eq : genGroup eGens = E) (heGens_len : eGens.length ≤ f.natDegree * f.natDegree)
    (hAG : A ≤ GalLab f ℓ) (hAaut : InAutTree A (.node cs))
    (htrans : ∀ i j : Fin cs.length, ∃ g ∈ A, topPermOfTree cs g i = j)
    (hE_le_A : E ≤ A) (hE_idx_pos : 1 ≤ E.relIndex A)
    (hE_iff : ∀ g, g ∈ E ↔ g ∈ A ∧ Equiv.Perm.sign (topPermOfTree cs g) = 1)
    (hE_tr : IsLeftTransversal A E eCosets)
    (hH1_eq : H₁ = E ⊓ autTree cs[0])
    (blockReps : Fin cs.length → Perm (Fin f.natDegree))
    (hReps_spec : ∀ j : Fin cs.length, blockReps j ∈ E ∧ topPermOfTree cs (blockReps j) ⟨0, h0⟩ = j)
    (hReps_mt : ∀ j : Fin cs.length, TreeMapsTo (blockReps j) cs[0] cs[j])
    (hbr0 : blockReps ⟨0, h0⟩ = 1)
    (hb_pos : 1 ≤ cs[0].leaves.length)
    (hcs_len_b : ∀ j : Fin cs.length, cs[j].leaves.length = cs[0].leaves.length)
    (hbd_eq_r : cs[0].leaves.length * cs.length = (RootTree.node cs).leaves.length)
    (hpot_E_node : treePotential E (.node cs) = 2 ^ (3 * cs.length - 5) * (treePotential H₁ cs[0]) ^ cs.length)
    (hpot_E_le_A : E.relIndex A * treePotential E (.node cs) ≤ treePotential A (.node cs))
    (hAd_M : A.relIndex (GalLab f ℓ) * cs.length ≤ M)
    (hM : A.relIndex (GalLab f ℓ) * treePotential A (.node cs) ≤ M)
    (hfuel : fuelMeasure A (.node cs) ≤ fuel + 1)
    (hcost_bp : (findBlockProdsP f a M (cs.map RootTree.leaves) (RootTree.node cs).leaves.length).cost O ≤ C_bp)
    (hcomb_all : ∀ (z₁ z₂ : SLP f.natDegree) (ts : List (Perm (Fin f.natDegree))),
      z₁.WellFormed → z₂.WellFormed →
      z₁.gates.length ≤ 40 * f.natDegree ^ 4 → z₂.gates.length ≤ 40 * f.natDegree ^ 4 →
      z₁.deg ≤ 20 * f.natDegree ^ 2 → z₂.deg ≤ 20 * f.natDegree ^ 2 →
      z₁.ConstBitsLe (8 * f.natDegree + 6) → z₂.ConstBitsLe (8 * f.natDegree + 6) →
      ts.length ≤ 8 ^ r₀ → (combineSLPsP f a M z₁ z₂ ts).cost O ≤ C_cb)
    {out0 : GiantCoreOut f.natDegree} (hout0_spec : GiantCoreRecSpec f ℓ H₁ cs[0] out0)
    {z0 : SLP f.natDegree} (hz0 : out0.zSLP = some z0) :
    let n := f.natDegree
    let d := cs.length
    let r := (RootTree.node cs).leaves.length
    let T' : RootTree n := .node (List.ofFn fun j : Fin d => out0.tree.map (blockReps j))
    (do
      let u0Chain ← stabChainP n out0.uGens
      let (wG, wOrb) ← transversalStabP n cs blockReps u0Chain out0.cosets eGens
      let wC := wOrb.map Prod.snd
      let (_, _, tsVal) ← findBlockProdsP f a M (cs.map RootTree.leaves) r
      let s0 := blockProdAtSLP n tsVal cs[0].leaves
      let cbPairs := crossBucketPairs blockReps out0.cosets
      let μ0 ← findSepIntP 1 cbPairs.length fun μ =>
        sepPairsRelabelP f a M (slpAddConstMul z0 s0 μ) cbPairs
      let z0' := slpAddConstMul z0 s0 μ0
      let zs' := List.ofFn fun j : Fin d => z0'.relabel (blockReps j)
      let tW ← findSepIntP 0 (d * wC.length) fun t =>
        sepFromOneP f a M (prodShiftSLP n t zs') wC.tail
      let zW := prodShiftSLP n tW zs'
      let outW ← giantCoreRecP fuel f a M wG T'
      let ewCosets := composeTransversals wC outW.cosets
      let zEW ←
        match outW.zSLP with
        | none => pure zW
        | some zSub => combineSLPsP f a M zW zSub ewCosets.tail
      if eCosets.length ≤ 1 then
        pure (GiantCoreOut.mk outW.uGens ewCosets (some zEW) outW.tree)
      else do
        let allCosets := composeTransversals eCosets ewCosets
        let (gs, idxs, _) ← findBlockProdsP f a M (cs.map RootTree.leaves) r
        let vdm := vdmFromIdxs n gs idxs
        let zFinal ← combineSLPsP f a M zEW vdm allCosets.tail
        pure (GiantCoreOut.mk outW.uGens allCosets (some zFinal) outW.tree)).cost O ≤
      (C_sc + C_a + 2 * C_bp + C_mu + C_tW + 2 * C_cb) +
        2 ^ (2 * r + (potLog A (.node cs) - 5)) * C_step := by
  intro n d r T'
  have hr_le_n : r ≤ n := by have := hnd.length_le_card; simpa [Fintype.card_fin] using this
  have hd_le_r : d ≤ r := by
    have h1 : 1 * cs.length ≤ cs[0].leaves.length * cs.length := Nat.mul_le_mul_right cs.length hb_pos
    rw [one_mul, hbd_eq_r] at h1; exact h1
  have hn5 : 5 ≤ n := hd5.trans (hd_le_r.trans hr_le_n)
  generalize hu0 : (stabChainP n out0.uGens).run O = u0Chain
  generalize hwG : ((transversalStabP n cs blockReps u0Chain out0.cosets eGens).run O).1 = wG
  generalize hwC : ((transversalStabP n cs blockReps u0Chain out0.cosets eGens).run O).2.map Prod.snd = wC
  obtain ⟨hcost_sc, hcost_tr, hT'_valid, hT'_len, hW_le_E, hW_len, hW_tr, hW_aut_T', hwC_8n, hm_md,
    hpot_W_conserve, hDW_ge, hDW_ge5, hW_fuel_lt, hW_M⟩ :=
    cost_caseIII_subcase2_W hO hn hKa hKsc hCa_def hCsc_def hVnode hch hnd hd5 h0 hr_r0 heGens_eq heGens_len
      hAG hAaut hE_le_A hE_idx_pos hE_iff hH1_eq blockReps hReps_spec hReps_mt hbr0 hb_pos hbd_eq_r
      hpot_E_node hpot_E_le_A hM hout0_spec hz0 T' rfl u0Chain hu0.symm wG wC hwG.symm hwC.symm
  have htsVal_b := findSepIntP_run_bounds O 0 (r ^ 3)
    (fun t => sepDistinctSLPsP f a M ((cs.map RootTree.leaves).map (blockProdAtSLP n t)))
  have hts1 : 0 ≤ ((findBlockProdsP f a M (cs.map RootTree.leaves) r).run O).2.2 := by
    simpa [findBlockProdsP] using htsVal_b.1
  have hts2 : ((findBlockProdsP f a M (cs.map RootTree.leaves) r).run O).2.2 ≤ ((r ^ 3 : ℕ) : ℤ) := by
    simpa [findBlockProdsP] using htsVal_b.2
  generalize hts : ((findBlockProdsP f a M (cs.map RootTree.leaves) r).run O).2.2 = tsVal at hts1 hts2
  obtain ⟨hcost_mu, hcost_tW, hzW_W, hzW_G30, hzW_G40, hzW_deg14, hzW_CB⟩ :=
    cost_caseIII_subcase2_zW hO hn hr₀_le hKsp hCmu_def hCtW_def hVnode hch hnd hd5 h0
      (hH1_eq.le.trans inf_le_right) blockReps hb_pos hbd_eq_r hout0_spec hz0 wC hwC_8n hm_md
      (potLog (genGroup wG) T') hDW_ge tsVal hts1 hts2
  let s0 := blockProdAtSLP n tsVal cs[0].leaves
  let cbPairs := crossBucketPairs blockReps out0.cosets
  let μ0 := (findSepIntP 1 cbPairs.length fun μ =>
    sepPairsRelabelP f a M (slpAddConstMul z0 s0 μ) cbPairs).run O
  let z0' := slpAddConstMul z0 s0 μ0
  let zs' := List.ofFn fun j : Fin d => z0'.relabel (blockReps j)
  let tW := (findSepIntP 0 (d * wC.length) fun t =>
    sepFromOneP f a M (prodShiftSLP n t zs') wC.tail).run O
  let zW := prodShiftSLP n tW zs'
  have hW_le_A : genGroup wG ≤ A := hW_le_E.trans hE_le_A
  have hW_fuel : fuelMeasure (genGroup wG) T' ≤ fuel := by omega
  have houtW_spec := giantCoreRecP_spec hO hPS hg hn fuel wG T'
    (hW_le_A.trans hAG) hT'_valid hW_aut_T' hW_M hW_fuel
  have hcost_outW : (giantCoreRecP fuel f a M wG T').cost O ≤ 2 ^ (2 * r + potLog (genGroup wG) T') * C_step := by
    have h1 := hih wG T' (hW_le_A.trans hAG) hT'_valid hW_aut_T' hW_len hW_M hW_fuel (hT'_len.le.trans hr_r0)
    rwa [hT'_len] at h1
  have hcostW_le : (giantCoreRecP fuel f a M wG T').cost O ≤
      2 ^ (2 * r + (potLog A (.node cs) - 5)) * C_step :=
    hcost_outW.trans (Nat.mul_le_mul_right C_step (Nat.pow_le_pow_right (by norm_num) (by omega)))
  generalize houtW : (giantCoreRecP fuel f a M wG T').run O = outW at houtW_spec
  let ewCosets := composeTransversals wC outW.cosets
  have hpotU : (genGroup outW.uGens).relIndex A * treePotential (genGroup outW.uGens) outW.tree ≤
      treePotential A (.node cs) := by
    have hmul3 := Subgroup.relIndex_mul_relIndex (genGroup outW.uGens) (genGroup wG) A houtW_spec.u_le hW_le_A
    calc (genGroup outW.uGens).relIndex A * treePotential (genGroup outW.uGens) outW.tree
        = (genGroup wG).relIndex A * ((genGroup outW.uGens).relIndex (genGroup wG) *
            treePotential (genGroup outW.uGens) outW.tree) := by rw [← hmul3]; ring
      _ ≤ (genGroup wG).relIndex A * treePotential (genGroup wG) T' := Nat.mul_le_mul_left _ houtW_spec.pot_conserve
      _ ≤ treePotential A (.node cs) := hpot_W_conserve
  have hew_8n : ewCosets.tail.length ≤ 8 ^ r₀ := by
    have htl : ewCosets.tail.length ≤ ewCosets.length := by cases ewCosets <;> simp
    refine htl.trans ?_
    have htr := isLeftTransversal_compose houtW_spec.u_le hW_le_E hW_tr houtW_spec.cosets_trans
    rw [isLeftTransversal_length_eq_relIndex (houtW_spec.u_le.trans hW_le_E) htr]
    have hmul2 := Subgroup.relIndex_mul_relIndex (genGroup outW.uGens) E A (houtW_spec.u_le.trans hW_le_E) hE_le_A
    have hleA : (genGroup outW.uGens).relIndex E ≤ (genGroup outW.uGens).relIndex A := by
      rw [← hmul2]; exact Nat.le_mul_of_pos_right _ hE_idx_pos
    exact (hleA.trans ((Nat.le_mul_of_pos_right _ (treePotential_pos_and_le _ houtW_spec.tree_valid).1).trans hpotU)).trans
      ((treePotential_pos_and_le A hVnode).2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hall_8n : (composeTransversals eCosets ewCosets).tail.length ≤ 8 ^ r₀ := by
    have htl : (composeTransversals eCosets ewCosets).tail.length ≤
        (composeTransversals eCosets ewCosets).length := by
      cases composeTransversals eCosets ewCosets <;> simp
    refine htl.trans ?_
    have htrE := isLeftTransversal_compose houtW_spec.u_le hW_le_E hW_tr houtW_spec.cosets_trans
    have htrA := isLeftTransversal_compose (houtW_spec.u_le.trans hW_le_E) hE_le_A hE_tr htrE
    rw [isLeftTransversal_length_eq_relIndex (houtW_spec.u_le.trans hW_le_A) htrA]
    exact ((Nat.le_mul_of_pos_right _ (treePotential_pos_and_le _ houtW_spec.tree_valid).1).trans hpotU).trans
      ((treePotential_pos_and_le A hVnode).2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  rw [Prog.cost_bind, hu0, Prog.cost_bind, Prog.cost_bind, Prog.cost_bind, Prog.cost_bind, Prog.cost_bind]
  dsimp only
  rw [hwG, hwC, hts, houtW]
  dsimp only [n, d, r, s0, cbPairs, μ0, z0', zs', tW, zW, ewCosets] at *
  cases hwz : outW.zSLP with
  | none =>
    simp only [Prog.cost_bind, Prog.cost_pure', Prog.run_pure', zero_add]
    have hv := cost_caseIII_vdm_tail hO hg hn hVnode hd2 hd5 h0 hnd hAG hAaut htrans hAd_M
      hb_pos hcs_len_b hbd_eq_r hcost_bp hcomb_all outW.uGens eCosets
      (composeTransversals wC outW.cosets) (some zW) outW.tree
      (fun zE hz => by cases hz; exact ⟨hzW_W, hzW_G40, hzW_deg14.trans (Nat.mul_le_mul_right _ (by decide)), hzW_CB, hall_8n⟩)
    dsimp only [zW, tW, zs', z0', μ0, cbPairs, s0, n, d, r] at hv
    omega
  | some zSub =>
    simp only [Prog.cost_bind]
    obtain ⟨hWS, _, hCBS, hGS, hDS, _⟩ := houtW_spec.zSLP_some zSub hwz
    have hDS_le : potLog (genGroup wG) T' - potLog (genGroup outW.uGens) outW.tree ≤ 3 * f.natDegree := by
      have := potLog_le_three_mul (genGroup wG) hT'_valid
      rw [hT'_len] at this; omega
    rw [hT'_len] at hGS hDS
    have hGS_le : zSub.gates.length ≤ 30 * f.natDegree ^ 3 := by
      have h1 := hGS.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hr_le_n 2)) hDS_le)
      have h2 : 10 * f.natDegree ^ 2 * (3 * f.natDegree) = 30 * f.natDegree ^ 3 := by ring
      omega
    have hGS40 : zSub.gates.length ≤ 40 * f.natDegree ^ 4 := by
      have h3 : f.natDegree ^ 3 ≤ f.natDegree ^ 4 := Nat.pow_le_pow_right hn (by omega)
      omega
    have hDS_14 : zSub.deg ≤ 14 * f.natDegree ^ 2 := by
      have h1 := hDS.trans (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hr_le_n 2))
        (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hr_le_n) hDS_le))
      have h2 : 2 * f.natDegree ^ 2 + 4 * f.natDegree * (3 * f.natDegree) = 14 * f.natDegree ^ 2 := by ring
      omega
    have hcombW := hcomb_all zW zSub (composeTransversals wC outW.cosets).tail hzW_W hWS hzW_G40 hGS40
      (hzW_deg14.trans (Nat.mul_le_mul_right _ (by decide))) (by omega) hzW_CB hCBS hew_8n
    dsimp only [zW, tW, zs', z0', μ0, cbPairs, s0, n, d, r] at hcombW
    let zEW := (combineSLPsP f a M zW zSub (composeTransversals wC outW.cosets).tail).run O
    have hzEW_bnds : zEW.WellFormed ∧ zEW.gates.length ≤ 40 * f.natDegree ^ 4 ∧
        zEW.deg ≤ 20 * f.natDegree ^ 2 ∧ zEW.ConstBitsLe (8 * f.natDegree + 6) := by
      simp only [zEW, combineSLPsP, Prog.run_bind, Prog.run_pure']
      let μW := (findSepIntP 1 (composeTransversals wC outW.cosets).tail.length fun μ =>
        sepFromOneP f a M (slpAddConstMul zW zSub μ) (composeTransversals wC outW.cosets).tail).run O
      have hμW_b := findSepIntP_run_bounds O 1 (composeTransversals wC outW.cosets).tail.length
        (fun μ => sepFromOneP f a M (slpAddConstMul zW zSub μ) (composeTransversals wC outW.cosets).tail)
      have hμW_bits : bitLen μW ≤ 8 * f.natDegree + 6 := by
        have hew_8n_n : (composeTransversals wC outW.cosets).tail.length ≤ 8 ^ f.natDegree :=
          hew_8n.trans (Nat.pow_le_pow_right (by norm_num) hr₀_le)
        exact (giantCore_const_bitLen_le hn).2.1 μW (by omega) (hμW_b.2.trans (Int.ofNat_le.2 (by omega)))
      have hspW := slpAddConstMul_spec.{0} hzW_W hWS μW
      have hdeg_ew : (slpAddConstMul zW zSub μW).deg ≤ 20 * f.natDegree ^ 2 := by
        have h1 : (slpAddConstMul zW zSub μW).deg ≤ max zW.deg zSub.deg + 2 := hspW.2.2.2.1
        have h2 : max zW.deg zSub.deg ≤ 14 * f.natDegree ^ 2 := max_le hzW_deg14 hDS_14
        have h3 : 1 ≤ f.natDegree ^ 2 := Nat.one_le_pow _ _ hn
        omega
      refine ⟨hspW.1, ?_, hdeg_ew, slpAddConstMul_constBitsLe hzW_CB hCBS hμW_bits⟩
      rw [hspW.2.2.1]
      have h34 : 5 * f.natDegree ^ 3 ≤ f.natDegree ^ 4 := by
        calc 5 * f.natDegree ^ 3 ≤ f.natDegree * f.natDegree ^ 3 := Nat.mul_le_mul_right _ hn5
          _ = f.natDegree ^ 4 := by ring
      have h14 : 1 ≤ f.natDegree ^ 4 := Nat.one_le_pow _ _ hn
      omega
    have hv := cost_caseIII_vdm_tail hO hg hn hVnode hd2 hd5 h0 hnd hAG hAaut htrans hAd_M
      hb_pos hcs_len_b hbd_eq_r hcost_bp hcomb_all outW.uGens eCosets
      (composeTransversals wC outW.cosets) (some zEW) outW.tree
      (fun zE hz => by cases hz; exact ⟨hzEW_bnds.1, hzEW_bnds.2.1, hzEW_bnds.2.2.1, hzEW_bnds.2.2.2, hall_8n⟩)
    dsimp only [zEW, zW, tW, zs', z0', μ0, cbPairs, s0, n, d, r] at hv
    omega

/-- Case III Steps 1–2 setup for cost: constructs `E`, `H₁`, `blockReps`, potential identities,
and the two `actionStabP` cost bounds `≤ C_a`. -/
private theorem cost_caseIII_setup (O : GOracle)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hn : 0 < f.natDegree)
    {M r₀ Ka C_a : ℕ} (hr₀_pos : 1 ≤ r₀)
    (hKa : ∀ (n : ℕ) {α : Type} [DecidableEq α] (act : Perm (Fin n) → α → α)
      (gens : List (Perm (Fin n))) (x₀ : α) (cap : ℕ),
      (actionStabP act gens x₀ cap).cost O ≤ Ka * (cap + n + gens.length + 2) ^ Ka)
    (hCa_def : Ka * (giantCoreScaleOn f a M r₀ + giantCoreScaleOn f a M r₀ +
      giantCoreScaleOn f a M r₀ * giantCoreScaleOn f a M r₀ + 2) ^ Ka ≤ C_a)
    {cs : List (RootTree f.natDegree)} (hVnode : (RootTree.node cs).Valid)
    (hch : ∀ c ∈ cs, c.Valid) (hnd : (RootTree.node cs).leaves.Nodup)
    (hd2 : 2 ≤ cs.length) (hd5 : 5 ≤ cs.length) (h0 : 0 < cs.length)
    {A : Subgroup (Perm (Fin f.natDegree))} {reds : List (Perm (Fin f.natDegree))}
    (hreds : genGroup reds = A) (hreds_len : reds.length ≤ f.natDegree * f.natDegree)
    (hAG : A ≤ GalLab f ℓ) (hAaut : InAutTree A (.node cs))
    (htrans : ∀ i j : Fin cs.length, ∃ g ∈ A, topPermOfTree cs g i = j)
    (hGiant : cs.length.factorial ≤ 2 * Nat.card (genGroup (reds.map (topPermOfTree cs))))
    (hM : A.relIndex (GalLab f ℓ) * treePotential A (.node cs) ≤ M)
    (eGens : List (Perm (Fin f.natDegree))) (eOrb : List (Bool × Perm (Fin f.natDegree)))
    (heRes : (evenTopSubgroupP f.natDegree cs reds).run O = (eGens, eOrb))
    (h1Gens : List (Perm (Fin f.natDegree))) (childOrb : List (Fin cs.length × Perm (Fin f.natDegree)))
    (hchRes : (stabChildP f.natDegree cs eGens ⟨0, h0⟩).run O = (h1Gens, childOrb)) :
    let E := genGroup eGens
    let H₁ := genGroup h1Gens
    let blockReps := blockRepsFromOrb childOrb
    (evenTopSubgroupP f.natDegree cs reds).cost O ≤ C_a ∧
    (stabChildP f.natDegree cs eGens ⟨0, h0⟩).cost O ≤ C_a ∧
    eGens.length ≤ f.natDegree * f.natDegree ∧
    h1Gens.length ≤ f.natDegree * f.natDegree ∧
    E ≤ A ∧ 1 ≤ E.relIndex A ∧
    (∀ g, g ∈ E ↔ g ∈ A ∧ Equiv.Perm.sign (topPermOfTree cs g) = 1) ∧
    IsLeftTransversal A E (eOrb.map Prod.snd) ∧
    H₁ = E ⊓ autTree cs[0] ∧ H₁ ≤ A ∧ InAutTree H₁ cs[0] ∧
    (∀ j : Fin cs.length, blockReps j ∈ E ∧ topPermOfTree cs (blockReps j) ⟨0, h0⟩ = j) ∧
    (∀ j : Fin cs.length, TreeMapsTo (blockReps j) cs[0] cs[j]) ∧
    blockReps ⟨0, h0⟩ = 1 ∧
    1 ≤ cs[0].leaves.length ∧
    (∀ j : Fin cs.length, cs[j].leaves.length = cs[0].leaves.length) ∧
    cs[0].leaves.length * cs.length = (RootTree.node cs).leaves.length ∧
    treePotential E (.node cs) = 2 ^ (3 * cs.length - 5) * (treePotential H₁ cs[0]) ^ cs.length ∧
    E.relIndex A * treePotential E (.node cs) ≤ treePotential A (.node cs) ∧
    A.relIndex (GalLab f ℓ) * cs.length ≤ M ∧
    H₁.relIndex (GalLab f ℓ) * treePotential H₁ cs[0] ≤ M ∧
    potLog H₁ cs[0] ≤ potLog A (.node cs) ∧
    5 ≤ potLog A (.node cs) := by
  intro E H₁ blockReps
  let X := giantCoreScaleOn f a M r₀
  obtain ⟨hnX, _, _, _, _, h64X⟩ := giantCoreScaleOn_le_bounds f a M r₀
  have hr_le_n : (RootTree.node cs).leaves.length ≤ f.natDegree := by
    have := hnd.length_le_card; simpa [Fintype.card_fin] using this
  have htop_gen := genGroup_topGens_eq hVnode hreds hAaut
  have hAlt_le : alternatingGroup (Fin cs.length) ≤ genGroup (reds.map (topPermOfTree cs)) :=
    (isGiant_iff_card_ge hd2 _).2 hGiant
  have hcost_even : (evenTopSubgroupP f.natDegree cs reds).cost O ≤ C_a := by
    refine (hKa f.natDegree _ reds false 2).trans ((Nat.mul_le_mul_left Ka (Nat.pow_le_pow_left ?_ Ka)).trans hCa_def)
    have := Nat.mul_le_mul hnX hnX
    have h2X : 2 ≤ X := by
      have : 2 ≤ 64 ^ r₀ := (by norm_num : 2 ≤ 64 ^ 1).trans (Nat.pow_le_pow_right (by norm_num) hr₀_pos)
      dsimp only [X] at *; omega
    dsimp only [X] at *; omega
  have hact_s := isLeftAction_topSign hVnode hAaut
  have hact_sr : IsLeftActionOn (genGroup reds) _ := hreds.symm ▸ hact_s
  have heven := actionStabP_spec (x₀ := false) O (by omega : 1 ≤ 2) hact_sr
    ⟨Finset.univ, by decide, fun _ _ => Finset.mem_univ _⟩
  have heG_len : eGens.length ≤ f.natDegree * f.natDegree := by
    have h1 := heven.2.1; change ((evenTopSubgroupP f.natDegree cs reds).run O).1.length ≤ _ at h1
    rw [heRes] at h1; exact h1
  have hcost_ch : (stabChildP f.natDegree cs eGens ⟨0, h0⟩).cost O ≤ C_a := by
    refine (hKa f.natDegree _ eGens (⟨0, h0⟩ : Fin cs.length) cs.length).trans
      ((Nat.mul_le_mul_left Ka (Nat.pow_le_pow_left ?_ Ka)).trans hCa_def)
    have := Nat.mul_le_mul hnX hnX
    have hdX : cs.length ≤ X := by
      have hdl : cs.length ≤ (RootTree.node cs).leaves.length := by
        have aux : ∀ l : List (RootTree f.natDegree), (∀ c ∈ l, 1 ≤ c.leaves.length) →
            l.length ≤ (RootTree.leavesList l).length := by
          intro l; induction l with
          | nil => intro _; simp [RootTree.leavesList]
          | cons c tl ihL =>
            intro h; have := h c (by simp); have := ihL fun x hx => h x (by simp [hx])
            simp only [RootTree.leavesList, List.length_append, List.length_cons]; omega
        exact aux cs fun c hc => RootTree.leaves_length_pos_of_valid (hch c hc)
      exact (hdl.trans hr_le_n).trans hnX
    dsimp only [X] at *; omega
  have hE_eq : E = stabOfAct hact_sr false := by
    have h1 := heven.1; change genGroup ((evenTopSubgroupP f.natDegree cs reds).run O).1 = _ at h1
    rw [heRes] at h1; exact h1
  have hE_iff : ∀ g, g ∈ E ↔ g ∈ A ∧ Equiv.Perm.sign (topPermOfTree cs g) = 1 := fun g => by
    rw [hE_eq]; change (g ∈ genGroup reds ∧ _) ↔ _; rw [hreds]
    refine and_congr_right fun _ => ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign (topPermOfTree cs g)) with hs | hs <;> simp [hs]
  have hE_le : E ≤ A := fun g hg => ((hE_iff g).1 hg).1
  have hEaut : InAutTree E (.node cs) := hE_le.trans hAaut
  have hE_top : ∀ σ : Perm (Fin cs.length), (∃ e ∈ E, topPermOfTree cs e = σ) ↔ σ ∈ alternatingGroup (Fin cs.length) := fun σ => by
    constructor
    · rintro ⟨e, he, rfl⟩; exact Equiv.Perm.mem_alternatingGroup.2 ((hE_iff e).1 he).2
    · intro hσ; obtain ⟨g, hg, htop⟩ := (htop_gen σ).1 (hAlt_le hσ)
      exact ⟨g, (hE_iff g).2 ⟨hg, htop.symm ▸ Equiv.Perm.mem_alternatingGroup.1 hσ⟩, htop⟩
  have hE_trans : ∀ i j : Fin cs.length, ∃ e ∈ E, topPermOfTree cs e i = j := fun i j => by
    obtain ⟨σ, hσ, hσij⟩ := alternatingGroup_transitive (by omega) i j
    obtain ⟨e, he, htop⟩ := (hE_top σ).2 hσ
    exact ⟨e, he, htop.symm ▸ hσij⟩
  have hact_ch := isLeftAction_topPerm hVnode hEaut
  have hch_sp := actionStabP_spec (x₀ := (⟨0, h0⟩ : Fin cs.length)) O (by omega : 1 ≤ cs.length) hact_ch
    ⟨Finset.univ, by simp, fun _ _ => Finset.mem_univ _⟩
  have hch_head := actionOrbitBFSP_head? O (fun g (i : Fin cs.length) => topPermOfTree cs g i)
    (tableGens (sims [] eGens)) ⟨0, h0⟩ cs.length
  have hh1_len : h1Gens.length ≤ f.natDegree * f.natDegree := by
    have h1 := hch_sp.2.1; change ((stabChildP f.natDegree cs eGens ⟨0, h0⟩).run O).1.length ≤ _ at h1
    rw [hchRes] at h1; exact h1
  have hH1_eq : H₁ = E ⊓ autTree cs[0] := by
    have h1 : H₁ = stabOfAct hact_ch ⟨0, h0⟩ := by
      have h0' := hch_sp.1; change genGroup ((stabChildP f.natDegree cs eGens ⟨0, h0⟩).run O).1 = _ at h0'
      rw [hchRes] at h0'; exact h0'
    rw [h1]; ext g; constructor
    · rintro ⟨hgE, hfix0⟩
      refine ⟨hgE, ?_⟩
      have hsp := topPermOfTree_spec hVnode (hEaut hgE) ⟨0, h0⟩
      exact (congrArg (fun idx => cs[idx]) hfix0) ▸ hsp
    · rintro ⟨hgE, hmt⟩
      refine ⟨hgE, ?_⟩
      by_contra hne
      have hsp := topPermOfTree_spec hVnode (hEaut hgE) ⟨0, h0⟩
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil cs[0].leaves
        (RootTree.leaves_ne_nil_of_valid (hch cs[0] (List.getElem_mem _)))
      exact RootTree.leaves_disjoint_of_valid hnd hne
        ((treeMapsTo_leaves_iff hsp x).1 hx) ((treeMapsTo_leaves_iff hmt x).1 hx)
  have hH1_le_E : H₁ ≤ E := hH1_eq.le.trans inf_le_left
  have hH1_le_A : H₁ ≤ A := hH1_le_E.trans hE_le
  have hH1_aut0 : InAutTree H₁ cs[0] := hH1_eq.le.trans inf_le_right
  have hReps_spec : ∀ j : Fin cs.length, blockReps j ∈ E ∧ topPermOfTree cs (blockReps j) ⟨0, h0⟩ = j := fun j => by
    obtain ⟨e, he, hej⟩ := hE_trans ⟨0, h0⟩ j
    have hcov := hch_sp.2.2.2.2.2.1 e he
    change ∃ p ∈ ((stabChildP f.natDegree cs eGens ⟨0, h0⟩).run O).2, _ at hcov
    rw [hchRes] at hcov
    obtain ⟨p, hp, hp1⟩ := hcov
    cases hf : childOrb.find? fun q => decide (q.1 = j) with
    | none =>
      have := List.find?_eq_none.1 hf p hp
      simp [hp1, hej] at this
    | some q =>
      have hq_mem := List.mem_of_find?_eq_some hf
      have hq1 : q.1 = j := of_decide_eq_true
        (List.find?_some (p := fun q : Fin cs.length × Perm (Fin f.natDegree) => decide (q.1 = j)) hf)
      have hqv := hch_sp.2.2.2.2.1 q (by
        change q ∈ ((stabChildP f.natDegree cs eGens ⟨0, h0⟩).run O).2; rw [hchRes]; exact hq_mem)
      have hbr : blockReps j = q.2 := by simp [blockReps, blockRepsFromOrb, hf]
      rw [hbr]; exact ⟨hqv.1, hqv.2.trans hq1⟩
  have hbr0 : blockReps ⟨0, h0⟩ = 1 := by
    have hhd : childOrb.head? = some (⟨0, h0⟩, 1) := by
      have h0' : ((stabChildP f.natDegree cs eGens ⟨0, h0⟩).run O).2.head? = some (⟨0, h0⟩, 1) := by
        simpa [stabChildP, actionStabP, run_simsReduceP] using hch_head
      rw [hchRes] at h0'; exact h0'
    cases hco' : childOrb with
    | nil => simp [hco'] at hhd
    | cons p0 tl' =>
      simp only [hco', List.head?_cons, Option.some.injEq] at hhd
      subst hhd; simp [blockReps, blockRepsFromOrb, hco']
  have hReps_mt : ∀ j : Fin cs.length, TreeMapsTo (blockReps j) cs[0] cs[j] := fun j => by
    have hsp := topPermOfTree_spec hVnode (hEaut (hReps_spec j).1) ⟨0, h0⟩
    exact (congrArg (fun idx => cs[idx]) (hReps_spec j).2) ▸ hsp
  have hb_pos : 1 ≤ cs[0].leaves.length := RootTree.leaves_length_pos_of_valid (hch cs[0] (List.getElem_mem _))
  have hcs_len_b : ∀ j : Fin cs.length, cs[j].leaves.length = cs[0].leaves.length := fun j => by
    have hperm : (cs[0].leaves.map (blockReps j)).Perm cs[j].leaves :=
      (List.perm_ext_iff_of_nodup
        ((RootTree.leaves_nodup_of_valid (hch cs[0] (List.getElem_mem _))).map (blockReps j).injective)
        (RootTree.leaves_nodup_of_valid (hch cs[j] (List.getElem_mem _)))).2 fun y => by
          simp only [List.mem_map]
          exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ (treeMapsTo_leaves_iff (hReps_mt j) x).1 hx,
                 fun hy => ⟨(blockReps j)⁻¹ y, (treeMapsTo_leaves_iff (hReps_mt j) _).2 (by simpa using hy), by simp⟩⟩
    simpa using hperm.length_eq.symm
  have hbd_eq_r : cs[0].leaves.length * cs.length = (RootTree.node cs).leaves.length := by
    have hsum : ∀ l : List (RootTree f.natDegree), (∀ c ∈ l, c.leaves.length = cs[0].leaves.length) →
        (RootTree.leavesList l).length = cs[0].leaves.length * l.length := by
      intro l; induction l with
      | nil => intro _; simp [RootTree.leavesList]
      | cons c tl ihL =>
        intro hl; have h1 := hl c (by simp); have h2 := ihL fun x hx => hl x (by simp [hx])
        simp only [RootTree.leavesList, List.length_append, List.length_cons, Nat.mul_succ]; omega
    exact (hsum cs fun c hc => by obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hc; exact hcs_len_b ⟨j, hj⟩).symm
  have hE_tr : IsLeftTransversal A E (eOrb.map Prod.snd) := by
    have h1 := heven.2.2.2.2.2.2
    rw [← heven.1, hreds] at h1
    change IsLeftTransversal A (genGroup ((evenTopSubgroupP f.natDegree cs reds).run O).1)
      (((evenTopSubgroupP f.natDegree cs reds).run O).2.map Prod.snd) at h1
    rw [heRes] at h1; exact h1
  have hE_idx_le2 : E.relIndex A ≤ 2 := by
    rw [← isLeftTransversal_length_eq_relIndex hE_le hE_tr, List.length_map]
    have h1 := heven.2.2.2.1; change ((evenTopSubgroupP f.natDegree cs reds).run O).2.length ≤ 2 at h1
    rw [heRes] at h1; exact h1
  have hE_idx_pos : 1 ≤ E.relIndex A := relIndex_pos' E A
  have hpot_A_list : treePotentialList A cs = (treePotential (A ⊓ autTree cs[0]) cs[0]) ^ cs.length := by
    rw [treePotentialList_eq_fin_prod]
    calc ∏ i : Fin cs.length, treePotential (A ⊓ autTree cs[i]) cs[i]
        = ∏ _ : Fin cs.length, treePotential (A ⊓ autTree cs[0]) cs[0] :=
            Finset.prod_congr rfl fun i _ =>
              child_pot_eq_of_rep (hch cs[0] (List.getElem_mem _)) (hch cs[i] (List.getElem_mem _))
                (hE_le (hReps_spec i).1) (hReps_mt i)
      _ = (treePotential (A ⊓ autTree cs[0]) cs[0]) ^ cs.length := by simp
  have hpot_E_list : treePotentialList E cs = (treePotential H₁ cs[0]) ^ cs.length := by
    rw [treePotentialList_eq_fin_prod]
    calc ∏ i : Fin cs.length, treePotential (E ⊓ autTree cs[i]) cs[i]
        = ∏ _ : Fin cs.length, treePotential (E ⊓ autTree cs[0]) cs[0] :=
            Finset.prod_congr rfl fun i _ =>
              child_pot_eq_of_rep (hch cs[0] (List.getElem_mem _)) (hch cs[i] (List.getElem_mem _))
                (hReps_spec i).1 (hReps_mt i)
      _ = (treePotential H₁ cs[0]) ^ cs.length := by rw [← hH1_eq]; simp
  have hpot_H1_le_ch : treePotential H₁ cs[0] ≤ treePotential (A ⊓ autTree cs[0]) cs[0] := by
    rw [hH1_eq]; exact treePotential_mono (inf_le_inf_right _ hE_le) cs[0]
  have hNotTriv_A : ¬ ∀ g ∈ A, topPermOfTree cs g = 1 := fun h => by
    obtain ⟨g, hg, h01⟩ := htrans ⟨0, h0⟩ ⟨1, by omega⟩
    rw [h g hg] at h01; exact absurd (congrArg (Fin.val : Fin cs.length → ℕ) h01) (by simp)
  have hNotTriv_E : ¬ ∀ e ∈ E, topPermOfTree cs e = 1 := fun h => by
    obtain ⟨e, he, h01⟩ := hE_trans ⟨0, h0⟩ ⟨1, by omega⟩
    rw [h e he] at h01; exact absurd (congrArg (Fin.val : Fin cs.length → ℕ) h01) (by simp)
  have hE_eq_A_iff : E = A ↔ ¬ ∀ σ : Perm (Fin cs.length), ∃ g ∈ A, topPermOfTree cs g = σ := by
    constructor
    · intro hEA hfull
      obtain ⟨g, hg, hgswap⟩ := hfull (Equiv.swap ⟨0, h0⟩ ⟨1, by omega⟩)
      have hs1 := ((hE_iff g).1 (hEA.symm ▸ hg)).2
      rw [hgswap, Equiv.Perm.sign_swap (by simp [Fin.ext_iff])] at hs1; exact absurd hs1 (by decide)
    · intro hnotFull; apply le_antisymm hE_le; intro g hg; rw [hE_iff]; refine ⟨hg, ?_⟩
      by_contra hne1
      rcases Int.units_eq_one_or (Equiv.Perm.sign (topPermOfTree cs g)) with hs | hs
      · exact hne1 hs
      · apply hnotFull; intro σ
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
        · obtain ⟨e, he, htop⟩ := (hE_top σ).2 (Equiv.Perm.mem_alternatingGroup.2 hσ)
          exact ⟨e, hE_le he, htop⟩
        · have heven' : (topPermOfTree cs g)⁻¹ * σ ∈ alternatingGroup (Fin cs.length) := by
            rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hs, hσ]; rfl
          obtain ⟨e, he, htop⟩ := (hE_top _).2 heven'
          refine ⟨g * e, A.mul_mem hg (hE_le he), ?_⟩
          have hm := (topHom hVnode).map_mul ⟨g, hAaut hg⟩ ⟨e, hAaut (hE_le he)⟩
          change topPermOfTree cs (g * e) = topPermOfTree cs g * topPermOfTree cs e at hm
          rw [hm, htop, mul_inv_cancel_left]
  have hphi_A_eq : phi (nodeActionOf A cs) cs.length = E.relIndex A * 2 ^ (3 * cs.length - 5) := by
    classical
    have hna : nodeActionOf A cs = if ∀ σ : Perm (Fin cs.length), ∃ g ∈ A, topPermOfTree cs g = σ then
        NodeAction.fullSym else NodeAction.other := by
      unfold nodeActionOf; exact ite_eq_right_iff.2 fun h => absurd h hNotTriv_A
    rw [hna]
    by_cases hfull : ∀ σ : Perm (Fin cs.length), ∃ g ∈ A, topPermOfTree cs g = σ
    · rw [ite_eq_left_iff.2 fun h => absurd hfull h]
      have hEneA : E ≠ A := fun h => (hE_eq_A_iff.1 h) hfull
      have hidx2 : E.relIndex A = 2 := by
        by_contra hne2; exact hEneA (eq_of_le_of_relIndex_eq_one hE_le (by omega))
      rw [hidx2, phi, ite_eq_left_iff.2 fun h => absurd hd5 h, ← pow_succ']; congr 1; omega
    · rw [ite_eq_right_iff.2 fun h => absurd h hfull]
      rw [hE_eq_A_iff.2 hfull, Subgroup.relIndex_self, one_mul]; rfl
  have hphi_E_eq : phi (nodeActionOf E cs) cs.length = 2 ^ (3 * cs.length - 5) := by
    classical
    have hnotFull : ¬ ∀ σ : Perm (Fin cs.length), ∃ e ∈ E, topPermOfTree cs e = σ := fun hfull => by
      obtain ⟨e, he, heswap⟩ := hfull (Equiv.swap ⟨0, h0⟩ ⟨1, by omega⟩)
      have hs1 := ((hE_iff e).1 he).2
      rw [heswap, Equiv.Perm.sign_swap (by simp [Fin.ext_iff])] at hs1; exact absurd hs1 (by decide)
    have hna : nodeActionOf E cs = NodeAction.other := by
      unfold nodeActionOf
      rw [ite_eq_right_iff.2 fun h => absurd h hNotTriv_E]
      exact ite_eq_right_iff.2 fun h => absurd h hnotFull
    rw [hna]; rfl
  have hpot_E_node : treePotential E (.node cs) = 2 ^ (3 * cs.length - 5) * (treePotential H₁ cs[0]) ^ cs.length := by
    rw [treePotential, hphi_E_eq, hpot_E_list]
  have hpot_E_le_A : E.relIndex A * treePotential E (.node cs) ≤ treePotential A (.node cs) := by
    rw [hpot_E_node, treePotential, hphi_A_eq, hpot_A_list]
    calc E.relIndex A * (2 ^ (3 * cs.length - 5) * treePotential H₁ cs[0] ^ cs.length)
        = (E.relIndex A * 2 ^ (3 * cs.length - 5)) * treePotential H₁ cs[0] ^ cs.length := by ring
      _ ≤ (E.relIndex A * 2 ^ (3 * cs.length - 5)) * treePotential (A ⊓ autTree cs[0]) cs[0] ^ cs.length :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpot_H1_le_ch cs.length)
  have hAd_M : A.relIndex (GalLab f ℓ) * cs.length ≤ M := by
    have hpos := (treePotential_pos_and_le (A ⊓ autTree cs[0]) (hch cs[0] (List.getElem_mem _))).1
    have h1 : cs.length ≤ treePotential A (.node cs) := by
      rw [treePotential, hphi_A_eq, hpot_A_list]
      calc cs.length ≤ 2 ^ (3 * cs.length - 5) := (subcaseIII2_ambient_bound hd5).le
        _ ≤ E.relIndex A * 2 ^ (3 * cs.length - 5) := Nat.le_mul_of_pos_left _ hE_idx_pos
        _ ≤ (E.relIndex A * 2 ^ (3 * cs.length - 5)) * treePotential (A ⊓ autTree cs[0]) cs[0] ^ cs.length :=
            Nat.le_mul_of_pos_right _ (Nat.pow_pos hpos)
    exact (Nat.mul_le_mul_left _ h1).trans hM
  have hH1_idx_E : H₁.relIndex E = cs.length := by
    have htr : IsLeftTransversal E H₁ (childOrb.map Prod.snd) := by
      have h1 := hch_sp.2.2.2.2.2.2; rw [← hch_sp.1] at h1
      change IsLeftTransversal E (genGroup ((stabChildP f.natDegree cs eGens ⟨0, h0⟩).run O).1)
        (((stabChildP f.natDegree cs eGens ⟨0, h0⟩).run O).2.map Prod.snd) at h1
      rw [hchRes] at h1; exact h1
    rw [← isLeftTransversal_length_eq_relIndex hH1_le_E htr, List.length_map]
    have hnd_ch : (childOrb.map Prod.fst).Nodup := by
      have h1 := hch_sp.2.2.1; change (((stabChildP f.natDegree cs eGens ⟨0, h0⟩).run O).2.map Prod.fst).Nodup at h1
      rw [hchRes] at h1; exact h1
    have hperm : (childOrb.map Prod.fst).Perm (List.finRange cs.length) :=
      (List.perm_ext_iff_of_nodup hnd_ch (List.nodup_finRange cs.length)).2 fun j => by
        simp only [List.mem_map, List.mem_finRange, iff_true]
        obtain ⟨e, he, hej⟩ := hE_trans ⟨0, h0⟩ j
        have hcov := hch_sp.2.2.2.2.2.1 e he
        change ∃ p ∈ ((stabChildP f.natDegree cs eGens ⟨0, h0⟩).run O).2, _ at hcov
        rw [hchRes] at hcov
        obtain ⟨p, hp, hp1⟩ := hcov
        exact ⟨p, hp, hp1.trans hej⟩
    simpa using hperm.length_eq
  have hH1_M : H₁.relIndex (GalLab f ℓ) * treePotential H₁ cs[0] ≤ M := by
    have hH1_A : H₁.relIndex A = E.relIndex A * cs.length := by
      have := Subgroup.relIndex_mul_relIndex H₁ E A hH1_le_E hE_le
      rw [hH1_idx_E, mul_comm] at this; exact this.symm
    have hpos0 := (treePotential_pos_and_le H₁ (hch cs[0] (List.getElem_mem _))).1
    have h1 : H₁.relIndex A * treePotential H₁ cs[0] ≤ treePotential A (.node cs) := by
      rw [hH1_A, treePotential, hphi_A_eq, hpot_A_list]
      calc E.relIndex A * cs.length * treePotential H₁ cs[0]
          ≤ E.relIndex A * 2 ^ (3 * cs.length - 5) * treePotential H₁ cs[0] ^ cs.length :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (subcaseIII2_ambient_bound hd5).le) (le_self_pow₀ hpos0 (by omega))
        _ ≤ E.relIndex A * 2 ^ (3 * cs.length - 5) * treePotential (A ⊓ autTree cs[0]) cs[0] ^ cs.length :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpot_H1_le_ch cs.length)
    have hmul := Subgroup.relIndex_mul_relIndex H₁ A (GalLab f ℓ) hH1_le_A hAG
    calc H₁.relIndex (GalLab f ℓ) * treePotential H₁ cs[0]
        = A.relIndex (GalLab f ℓ) * (H₁.relIndex A * treePotential H₁ cs[0]) := by rw [← hmul]; ring
      _ ≤ A.relIndex (GalLab f ℓ) * treePotential A (.node cs) := Nat.mul_le_mul_left _ h1
      _ ≤ M := hM
  have hH1_log : potLog H₁ cs[0] ≤ potLog A (.node cs) := by
    have hpos0 := (treePotential_pos_and_le H₁ (hch cs[0] (List.getElem_mem _))).1
    refine potLog_le_iff.2 ?_
    rw [treePotential, hphi_A_eq, hpot_A_list]
    calc treePotential H₁ cs[0]
        ≤ treePotential H₁ cs[0] ^ cs.length := le_self_pow₀ hpos0 (by omega)
      _ ≤ treePotential (A ⊓ autTree cs[0]) cs[0] ^ cs.length := Nat.pow_le_pow_left hpot_H1_le_ch cs.length
      _ ≤ (E.relIndex A * 2 ^ (3 * cs.length - 5)) * treePotential (A ⊓ autTree cs[0]) cs[0] ^ cs.length :=
          Nat.le_mul_of_pos_left _ (Nat.mul_pos hE_idx_pos (by positivity))
  have hpot5 : 5 ≤ potLog A (.node cs) := by
    have hpos := (treePotential_pos_and_le (A ⊓ autTree cs[0]) (hch cs[0] (List.getElem_mem _))).1
    have h1 : 2 ^ 5 ≤ treePotential A (.node cs) := by
      rw [treePotential, hphi_A_eq, hpot_A_list]
      calc 2 ^ 5 ≤ 2 ^ (3 * cs.length - 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ E.relIndex A * 2 ^ (3 * cs.length - 5) := Nat.le_mul_of_pos_left _ hE_idx_pos
        _ ≤ (E.relIndex A * 2 ^ (3 * cs.length - 5)) * treePotential (A ⊓ autTree cs[0]) cs[0] ^ cs.length :=
            Nat.le_mul_of_pos_right _ (Nat.pow_pos hpos)
    have h2 : 2 ^ 5 ≤ 2 ^ potLog A (.node cs) := by rw [two_pow_potLog]; exact h1
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h2
  exact ⟨hcost_even, hcost_ch, heG_len, hh1_len, hE_le, hE_idx_pos, hE_iff, hE_tr, hH1_eq,
    hH1_le_A, hH1_aut0, hReps_spec, hReps_mt, hbr0, hb_pos, hcs_len_b, hbd_eq_r,
    hpot_E_node, hpot_E_le_A, hAd_M, hH1_M, hH1_log, hpot5⟩

/-- Full Case III cost step (`d ≥ 5`, `d! ≤ 2 * |G_top|`) for `giantCoreRecP`. -/
theorem cost_caseIII_step (hO : Level0Spec O) (hPS : PraegerSaxl1980)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) (hn : 0 < f.natDegree)
    {M r₀ fuel Ka Ksc Ksp C_a C_sc C_bp C_mu C_tW C_cb C_step : ℕ}
    (hr₀_pos : 1 ≤ r₀) (hr₀_le : r₀ ≤ f.natDegree)
    (hKa : ∀ (n : ℕ) {α : Type} [DecidableEq α] (act : Perm (Fin n) → α → α)
      (gens : List (Perm (Fin n))) (x₀ : α) (cap : ℕ),
      (actionStabP act gens x₀ cap).cost O ≤ Ka * (cap + n + gens.length + 2) ^ Ka)
    (hKsc : ∀ (n : ℕ) (gens : List (Perm (Fin n))),
      (stabChainP n gens).cost O ≤ Ksc * (n + gens.length + 2) ^ Ksc)
    (hKsp : ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ) (E : SLP f.natDegree)
      (pairs : List (Perm (Fin f.natDegree) × Perm (Fin f.natDegree))),
      (sepPairsRelabelP f a M E pairs).cost O ≤
        Ksp * (M + slpMeasure E + pairs.length + inSize f a + 2) ^ Ksp)
    (hCa_def : Ka * (giantCoreScaleOn f a M r₀ + giantCoreScaleOn f a M r₀ +
      giantCoreScaleOn f a M r₀ * giantCoreScaleOn f a M r₀ + 2) ^ Ka ≤ C_a)
    (hCsc_def : Ksc * (giantCoreScaleOn f a M r₀ + giantCoreScaleOn f a M r₀ * giantCoreScaleOn f a M r₀ + 2) ^ Ksc ≤ C_sc)
    (hCmu_def : (giantCoreScaleOn f a M r₀ ^ 3 + 1) * (Ksp * (giantCoreScaleOn f a M r₀ +
      (600 * giantCoreScaleOn f a M r₀ ^ 4 + 20 * giantCoreScaleOn f a M r₀ ^ 2 + 50) +
      giantCoreScaleOn f a M r₀ ^ 3 + giantCoreScaleOn f a M r₀ + 2) ^ Ksp) ≤ C_mu)
    (hCtW_def : (giantCoreScaleOn f a M r₀ * giantCoreScaleOn f a M r₀ + 1) * (Ksp * (giantCoreScaleOn f a M r₀ +
      (800 * giantCoreScaleOn f a M r₀ ^ 5 + 30 * giantCoreScaleOn f a M r₀ ^ 3 + 20) +
      giantCoreScaleOn f a M r₀ + giantCoreScaleOn f a M r₀ + 2) ^ Ksp) ≤ C_tW)
    (hih : ∀ (aGens : List (Perm (Fin f.natDegree))) (T : RootTree f.natDegree),
      genGroup aGens ≤ GalLab f ℓ → T.Valid → InAutTree (genGroup aGens) T →
      aGens.length ≤ f.natDegree * f.natDegree →
      (genGroup aGens).relIndex (GalLab f ℓ) * treePotential (genGroup aGens) T ≤ M →
      fuelMeasure (genGroup aGens) T ≤ fuel → T.leaves.length ≤ r₀ →
      (giantCoreRecP fuel f a M aGens T).cost O ≤
        2 ^ (2 * T.leaves.length + potLog (genGroup aGens) T) * C_step)
    {cs : List (RootTree f.natDegree)} (hVnode : (RootTree.node cs).Valid)
    (hch : ∀ c ∈ cs, c.Valid) (hnd : (RootTree.node cs).leaves.Nodup)
    (hd2 : 2 ≤ cs.length) (hd5 : 5 ≤ cs.length) (h0 : 0 < cs.length)
    (hr_r0 : (RootTree.node cs).leaves.length ≤ r₀)
    {A : Subgroup (Perm (Fin f.natDegree))} {reds : List (Perm (Fin f.natDegree))}
    (hreds : genGroup reds = A) (hreds_len : reds.length ≤ f.natDegree * f.natDegree)
    (hAG : A ≤ GalLab f ℓ) (hAaut : InAutTree A (.node cs))
    (htrans : ∀ i j : Fin cs.length, ∃ g ∈ A, topPermOfTree cs g i = j)
    (hGiant : cs.length.factorial ≤ 2 * Nat.card (genGroup (reds.map (topPermOfTree cs))))
    (hM : A.relIndex (GalLab f ℓ) * treePotential A (.node cs) ≤ M)
    (hfuel : fuelMeasure A (.node cs) ≤ fuel + 1)
    (hcost_bp : (findBlockProdsP f a M (cs.map RootTree.leaves) (RootTree.node cs).leaves.length).cost O ≤ C_bp)
    (hcomb_all : ∀ (z₁ z₂ : SLP f.natDegree) (ts : List (Perm (Fin f.natDegree))),
      z₁.WellFormed → z₂.WellFormed →
      z₁.gates.length ≤ 40 * f.natDegree ^ 4 → z₂.gates.length ≤ 40 * f.natDegree ^ 4 →
      z₁.deg ≤ 20 * f.natDegree ^ 2 → z₂.deg ≤ 20 * f.natDegree ^ 2 →
      z₁.ConstBitsLe (8 * f.natDegree + 6) → z₂.ConstBitsLe (8 * f.natDegree + 6) →
      ts.length ≤ 8 ^ r₀ → (combineSLPsP f a M z₁ z₂ ts).cost O ≤ C_cb)
    {preCost : ℕ}
    (hloc : preCost + 2 * C_a + (C_sc + C_a + 2 * C_bp + C_mu + C_tW + 2 * C_cb) ≤ C_step) :
    let n := f.natDegree
    let d := cs.length
    let r := (RootTree.node cs).leaves.length
    preCost + (do
      let (eGens, eOrb) ← evenTopSubgroupP n cs reds
      let eCosets := eOrb.map Prod.snd
      let (h1Gens, childOrb) ← stabChildP n cs eGens ⟨0, h0⟩
      let blockReps := blockRepsFromOrb childOrb
      let out0 ← giantCoreRecP fuel f a M h1Gens cs[0]
      let T' : RootTree n := .node (List.ofFn fun j : Fin d => out0.tree.map (blockReps j))
      let (uGensE, cosetsE, zEOpt, treeE) ←
        match out0.zSLP with
        | none => pure (eGens, ([1] : List (Perm (Fin n))), none, T')
        | some z0 => do
          let u0Chain ← stabChainP n out0.uGens
          let (wG, wOrb) ← transversalStabP n cs blockReps u0Chain out0.cosets eGens
          let wC := wOrb.map Prod.snd
          let (_, _, tsVal) ← findBlockProdsP f a M (cs.map RootTree.leaves) r
          let s0 := blockProdAtSLP n tsVal cs[0].leaves
          let cbPairs := crossBucketPairs blockReps out0.cosets
          let μ0 ← findSepIntP 1 cbPairs.length fun μ =>
            sepPairsRelabelP f a M (slpAddConstMul z0 s0 μ) cbPairs
          let z0' := slpAddConstMul z0 s0 μ0
          let zs' := List.ofFn fun j : Fin d => z0'.relabel (blockReps j)
          let tW ← findSepIntP 0 (d * wC.length) fun t =>
            sepFromOneP f a M (prodShiftSLP n t zs') wC.tail
          let zW := prodShiftSLP n tW zs'
          let outW ← giantCoreRecP fuel f a M wG T'
          let ewCosets := composeTransversals wC outW.cosets
          let zEW ←
            match outW.zSLP with
            | none => pure zW
            | some zSub => combineSLPsP f a M zW zSub ewCosets.tail
          pure (outW.uGens, ewCosets, some zEW, outW.tree)
      if eCosets.length ≤ 1 then
        pure (GiantCoreOut.mk uGensE cosetsE zEOpt treeE)
      else
        let allCosets := composeTransversals eCosets cosetsE
        let (gs, idxs, _) ← findBlockProdsP f a M (cs.map RootTree.leaves) r
        let vdm := vdmFromIdxs n gs idxs
        let zFinal ←
          match zEOpt with
          | none => pure vdm
          | some zE => combineSLPsP f a M zE vdm allCosets.tail
        pure (GiantCoreOut.mk uGensE allCosets (some zFinal) treeE)).cost O ≤
      2 ^ (2 * r + potLog A (.node cs)) * C_step := by
  intro n d r
  dsimp only [n, d, r]
  rw [Prog.cost_bind]
  cases heRes : (evenTopSubgroupP f.natDegree cs reds).run O with
  | mk eGens eOrb =>
  dsimp only
  rw [Prog.cost_bind]
  cases hchRes : (stabChildP f.natDegree cs eGens ⟨0, h0⟩).run O with
  | mk h1Gens childOrb =>
  dsimp only
  rw [Prog.cost_bind]
  generalize hout0 : (giantCoreRecP fuel f a M h1Gens cs[0]).run O = out0
  obtain ⟨hcost_even, hcost_ch, heG_len, hh1_len, hE_le, hE_idx_pos, hE_iff, hE_tr, hH1_eq,
    hH1_le_A, hH1_aut0, hReps_spec, hReps_mt, hbr0, hb_pos, hcs_len_b, hbd_eq_r,
    hpot_E_node, hpot_E_le_A, hAd_M, hH1_M, hH1_log, hpot5⟩ :=
    cost_caseIII_setup O hn hr₀_pos hKa hCa_def hVnode hch hnd hd2 hd5 h0 hreds hreds_len hAG hAaut
      htrans hGiant hM eGens eOrb heRes h1Gens childOrb hchRes
  have h5b_le_r : 5 * cs[0].leaves.length ≤ (RootTree.node cs).leaves.length := by
    rw [← hbd_eq_r, mul_comm]; exact Nat.mul_le_mul_left _ hd5
  have hr5 : 5 ≤ (RootTree.node cs).leaves.length := by omega
  have hH1_fuel : fuelMeasure (genGroup h1Gens) cs[0] ≤ fuel := by
    unfold fuelMeasure at hfuel ⊢; omega
  have hout0_spec : GiantCoreRecSpec f ℓ (genGroup h1Gens) cs[0] out0 := by
    rw [← hout0]
    exact giantCoreRecP_spec hO hPS hg hn fuel h1Gens cs[0]
      (hH1_le_A.trans hAG) (hch cs[0] (List.getElem_mem _)) hH1_aut0 hH1_M hH1_fuel
  have hcost_out0 := hih h1Gens cs[0] (hH1_le_A.trans hAG) (hch cs[0] (List.getElem_mem _))
    hH1_aut0 hh1_len hH1_M hH1_fuel (by omega)
  have hcost_out0' : (giantCoreRecP fuel f a M h1Gens cs[0]).cost O ≤
      2 ^ (2 * (RootTree.node cs).leaves.length - 3 + potLog A (.node cs)) * C_step :=
    hcost_out0.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega)))
  cases hz0 : out0.zSLP with
  | none =>
    dsimp only
    simp only [Prog.cost_bind, Prog.cost_pure', Prog.run_pure', zero_add]
    have htail := cost_caseIII_vdm_tail hO hg hn hVnode hd2 hd5 h0 hnd hAG hAaut htrans hAd_M
      hb_pos hcs_len_b hbd_eq_r hcost_bp hcomb_all eGens (eOrb.map Prod.snd) [1] none
      (.node (List.ofFn fun j : Fin cs.length => out0.tree.map (blockRepsFromOrb childOrb j)))
      (fun _ h => by cases h)
    dsimp only at htail
    have hcc : 1 + 2 ^ (2 * (RootTree.node cs).leaves.length - 3 + potLog A (.node cs)) ≤
        2 ^ (2 * (RootTree.node cs).leaves.length + potLog A (.node cs)) := by
      have h1 : 1 ≤ 2 ^ (2 * (RootTree.node cs).leaves.length - 3 + potLog A (.node cs)) :=
        Nat.one_le_pow _ _ (by norm_num)
      have h2 : 2 * 2 ^ (2 * (RootTree.node cs).leaves.length - 3 + potLog A (.node cs)) ≤
          2 ^ (2 * (RootTree.node cs).leaves.length + potLog A (.node cs)) := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    calc _ ≤ C_step + 2 ^ (2 * (RootTree.node cs).leaves.length - 3 + potLog A (.node cs)) * C_step := by omega
      _ = (1 + 2 ^ (2 * (RootTree.node cs).leaves.length - 3 + potLog A (.node cs))) * C_step := by ring
      _ ≤ 2 ^ (2 * (RootTree.node cs).leaves.length + potLog A (.node cs)) * C_step := Nat.mul_le_mul_right _ hcc
  | some z0 =>
    dsimp only
    have hsub2 := cost_caseIII_subcase2 hO hPS hg hn hr₀_le hKa hKsc hKsp hCa_def hCsc_def hCmu_def hCtW_def
      hih hVnode hch hnd hd2 hd5 h0 hr_r0 rfl heG_len hAG hAaut htrans hE_le hE_idx_pos hE_iff hE_tr
      hH1_eq (blockRepsFromOrb childOrb) hReps_spec hReps_mt hbr0 hb_pos hcs_len_b hbd_eq_r
      hpot_E_node hpot_E_le_A hAd_M hM hfuel hcost_bp hcomb_all hout0_spec hz0
    have hsub2_eq :
        (Prog.cost O (do
          let u0Chain ← stabChainP f.natDegree out0.uGens
          let (wG, wOrb) ← transversalStabP f.natDegree cs (blockRepsFromOrb childOrb) u0Chain out0.cosets eGens
          let wC := wOrb.map Prod.snd
          let (_, _, tsVal) ← findBlockProdsP f a M (cs.map RootTree.leaves) (RootTree.node cs).leaves.length
          let s0 := blockProdAtSLP f.natDegree tsVal cs[0].leaves
          let cbPairs := crossBucketPairs (blockRepsFromOrb childOrb) out0.cosets
          let μ0 ← findSepIntP 1 cbPairs.length fun μ =>
            sepPairsRelabelP f a M (slpAddConstMul z0 s0 μ) cbPairs
          let z0' := slpAddConstMul z0 s0 μ0
          let zs' := List.ofFn fun j : Fin cs.length => z0'.relabel (blockRepsFromOrb childOrb j)
          let tW ← findSepIntP 0 (cs.length * wC.length) fun t =>
            sepFromOneP f a M (prodShiftSLP f.natDegree t zs') wC.tail
          let zW := prodShiftSLP f.natDegree tW zs'
          let outW ← giantCoreRecP fuel f a M wG (.node (List.ofFn fun j : Fin cs.length => out0.tree.map (blockRepsFromOrb childOrb j)))
          let ewCosets := composeTransversals wC outW.cosets
          let zEW ←
            match outW.zSLP with
            | none => pure zW
            | some zSub => combineSLPsP f a M zW zSub ewCosets.tail
          let (uGensE, cosetsE, zEOpt, treeE) ← pure (outW.uGens, ewCosets, some zEW, outW.tree)
          if (eOrb.map Prod.snd).length ≤ 1 then
            pure (GiantCoreOut.mk uGensE cosetsE zEOpt treeE)
          else
            let allCosets := composeTransversals (eOrb.map Prod.snd) cosetsE
            let (gs, idxs, _) ← findBlockProdsP f a M (cs.map RootTree.leaves) (RootTree.node cs).leaves.length
            let vdm := vdmFromIdxs f.natDegree gs idxs
            let zFinal ←
              match zEOpt with
              | none => pure vdm
              | some zE => combineSLPsP f a M zE vdm allCosets.tail
            pure (GiantCoreOut.mk uGensE allCosets (some zFinal) treeE))) ≤
        (C_sc + C_a + 2 * C_bp + C_mu + C_tW + 2 * C_cb) +
          2 ^ (2 * (RootTree.node cs).leaves.length + (potLog A (.node cs) - 5)) * C_step := by
      refine (le_of_eq ?_).trans hsub2
      simp only [Prog.cost_bind]
      congr 1
    dsimp only at hsub2_eq
    have hcc := call_count_step_bound.2.2 hr5 hpot5
    refine (Nat.add_le_add_left (Nat.add_le_add hcost_even (Nat.add_le_add hcost_ch
      (Nat.add_le_add hcost_out0' hsub2_eq))) preCost).trans ?_
    calc preCost + (C_a + (C_a + (2 ^ (2 * (RootTree.node cs).leaves.length - 3 + potLog A (.node cs)) * C_step +
          ((C_sc + C_a + 2 * C_bp + C_mu + C_tW + 2 * C_cb) +
            2 ^ (2 * (RootTree.node cs).leaves.length + (potLog A (.node cs) - 5)) * C_step))))
        ≤ C_step + 2 ^ (2 * (RootTree.node cs).leaves.length - 3 + potLog A (.node cs)) * C_step +
          2 ^ (2 * (RootTree.node cs).leaves.length + (potLog A (.node cs) - 5)) * C_step := by omega
      _ = (1 + 2 ^ (2 * (RootTree.node cs).leaves.length - 3 + potLog A (.node cs)) +
          2 ^ (2 * (RootTree.node cs).leaves.length + (potLog A (.node cs) - 5))) * C_step := by ring
      _ ≤ 2 ^ (2 * (RootTree.node cs).leaves.length + potLog A (.node cs)) * C_step := Nat.mul_le_mul_right _ hcc

end CaseIIICost

end GaloisGroups.E2E.Primitive
