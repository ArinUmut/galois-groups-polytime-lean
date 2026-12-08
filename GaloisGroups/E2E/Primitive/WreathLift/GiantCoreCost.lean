import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreCostCaseIII

/-!
# Single-Exponential Cost of `giantCoreRecP`

Proves `giantCoreRecP_cost`: under `Level0Spec O`, `AnsSizeBound O`, and `PraegerSaxl1980`
(CFSG-free, QRH-free), every recursive call satisfies
`(giantCoreRecP fuel f a M aGens T).cost O ≤ 2 ^ (2 * T.leaves.length + potLog A T) * K * (giantCoreScale f a M + 2) ^ K`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Polynomial Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

section GiantCoreRecCost

variable {O : GOracle}

/-- Case II cost step (`d ≤ 4` or `2 * |G_top| < d!`) for `giantCoreRecP`. -/
private theorem cost_caseII_step (hO : Level0Spec O) (hPS : PraegerSaxl1980)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) (hn : 0 < f.natDegree)
    {M r₀ fuel Ka Ksp C_a C_bp C_horner C_cb C_step : ℕ}
    (hr₀_le : r₀ ≤ f.natDegree)
    (hKa : ∀ (n : ℕ) {α : Type} [DecidableEq α] (act : Perm (Fin n) → α → α)
      (gens : List (Perm (Fin n))) (x₀ : α) (cap : ℕ),
      (actionStabP act gens x₀ cap).cost O ≤ Ka * (cap + n + gens.length + 2) ^ Ka)
    (hKsp : ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ) (E : SLP f.natDegree)
      (pairs : List (Perm (Fin f.natDegree) × Perm (Fin f.natDegree))),
      (sepPairsRelabelP f a M E pairs).cost O ≤
        Ksp * (M + slpMeasure E + pairs.length + inSize f a + 2) ^ Ksp)
    (hCa_def : Ka * (giantCoreScaleOn f a M r₀ + giantCoreScaleOn f a M r₀ +
      giantCoreScaleOn f a M r₀ * giantCoreScaleOn f a M r₀ + 2) ^ Ka ≤ C_a)
    (hChorner_def : (giantCoreScaleOn f a M r₀ * giantCoreScaleOn f a M r₀ + 1) * (Ksp * (giantCoreScaleOn f a M r₀ +
      (130 * giantCoreScaleOn f a M r₀ ^ 2 + 4 * giantCoreScaleOn f a M r₀ + 20) +
      giantCoreScaleOn f a M r₀ + giantCoreScaleOn f a M r₀ + 2) ^ Ksp) ≤ C_horner)
    (hih : ∀ (aGens : List (Perm (Fin f.natDegree))) (T : RootTree f.natDegree),
      genGroup aGens ≤ GalLab f ℓ → T.Valid → InAutTree (genGroup aGens) T →
      aGens.length ≤ f.natDegree * f.natDegree →
      (genGroup aGens).relIndex (GalLab f ℓ) * treePotential (genGroup aGens) T ≤ M →
      fuelMeasure (genGroup aGens) T ≤ fuel → T.leaves.length ≤ r₀ →
      (giantCoreRecP fuel f a M aGens T).cost O ≤
        2 ^ (2 * T.leaves.length + potLog (genGroup aGens) T) * C_step)
    {cs : List (RootTree f.natDegree)} (hVnode : (RootTree.node cs).Valid)
    (hch : ∀ c ∈ cs, c.Valid) (hnd : (RootTree.node cs).leaves.Nodup) (hd2 : 2 ≤ cs.length)
    (hr_r0 : (RootTree.node cs).leaves.length ≤ r₀)
    {A : Subgroup (Perm (Fin f.natDegree))} {reds : List (Perm (Fin f.natDegree))}
    (hreds : genGroup reds = A) (hreds_len : reds.length ≤ f.natDegree * f.natDegree)
    (hAG : A ≤ GalLab f ℓ) (hAaut : InAutTree A (.node cs))
    (htrans : ∀ i j : Fin cs.length, ∃ g ∈ A, topPermOfTree cs g i = j)
    (hPrim : MulAction.IsPreprimitive (genGroup (reds.map (topPermOfTree cs))) (Fin cs.length))
    (hCII : cs.length ≤ 4 ∨ 2 * Nat.card (genGroup (reds.map (topPermOfTree cs))) < cs.length.factorial)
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
    (hloc : preCost + C_a + cs.length * C_cb + C_bp + C_horner + C_cb ≤ C_step) :
    let n := f.natDegree
    let d := cs.length
    let r := (RootTree.node cs).leaves.length
    preCost + (do
      let (kGens, kOrb) ← kernelTopP n cs reds (4 ^ d)
      let kCosets := kOrb.map Prod.snd
      let outK ← runCaseIChildrenP f a M (giantCoreRecP fuel f a M) cs kGens
      let allCosets := composeTransversals kCosets outK.cosets
      let (gs, idxs, _) ← findBlockProdsP f a M (cs.map RootTree.leaves) r
      let cVal ← findSepIntP 0 (d * kCosets.length) fun c =>
        sepFromOneP f a M (hornerFromIdxs n c gs idxs) kCosets.tail
      let zTop := hornerFromIdxs n cVal gs idxs
      let zFinal ←
        match outK.zSLP with
        | none => pure zTop
        | some zK => combineSLPsP f a M zK zTop allCosets.tail
      pure (GiantCoreOut.mk outK.uGens allCosets (some zFinal) outK.tree)).cost O ≤
      2 ^ (2 * r + potLog A (.node cs)) * C_step := by
  intro n d r
  let X := giantCoreScaleOn f a M r₀
  obtain ⟨hnX, hMX, hinX, h4X, _, _⟩ := giantCoreScaleOn_le_bounds f a M r₀
  have hr_le_n : r ≤ n := by have := hnd.length_le_card; simpa [Fintype.card_fin] using this
  have hd_le_r : d ≤ r := by
    have aux : ∀ l : List (RootTree n), (∀ c ∈ l, 1 ≤ c.leaves.length) →
        l.length ≤ (RootTree.leavesList l).length := by
      intro l; induction l with
      | nil => intro _; simp [RootTree.leavesList]
      | cons c tl ihL =>
        intro h; have := h c (by simp); have := ihL fun x hx => h x (by simp [hx])
        simp only [RootTree.leavesList, List.length_append, List.length_cons]; omega
    exact aux cs fun c hc => RootTree.leaves_length_pos_of_valid (hch c hc)
  have hr2 : 2 ≤ r := hd2.trans hd_le_r
  have hdn : d ≤ n := hd_le_r.trans hr_le_n
  have hdX : d ≤ X := hdn.trans hnX
  have hL_le : ∀ c ∈ cs, c.leaves.length ≤ n := fun c hc => by
    have := (RootTree.leaves_nodup_of_valid (hch c hc)).length_le_card; simpa [Fintype.card_fin] using this
  have htop_gen := genGroup_topGens_eq hVnode hreds hAaut
  have hGtop_le : Nat.card (genGroup (reds.map (topPermOfTree cs))) ≤ 4 ^ d ∧
      Nat.card (genGroup (reds.map (topPermOfTree cs))) ≤ 2 ^ (3 * d - 5) := by
    have hcard_fac : Nat.card (genGroup (reds.map (topPermOfTree cs))) ≤ d.factorial := by
      calc Nat.card (genGroup (reds.map (topPermOfTree cs))) ≤ Nat.card (Perm (Fin d)) :=
            Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
        _ = d.factorial := by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rcases hCII with hd4 | hlt_fac
    · have hfac4 : d.factorial ≤ 4 ^ d := by
        rcases (by omega : d = 2 ∨ d = 3 ∨ d = 4) with h | h | h <;> rw [h] <;> decide
      exact ⟨hcard_fac.trans hfac4, hcard_fac.trans (caseII_small_deg_bound hd2 hd4)⟩
    · by_cases hd4 : d ≤ 4
      · have hfac4 : d.factorial ≤ 4 ^ d := by
          rcases (by omega : d = 2 ∨ d = 3 ∨ d = 4) with h | h | h <;> rw [h] <;> decide
        exact ⟨hcard_fac.trans hfac4, hcard_fac.trans (caseII_small_deg_bound hd2 hd4)⟩
      · have hd5 : 5 ≤ d := by omega
        have hnotG : ¬ IsGiant (genGroup (reds.map (topPermOfTree cs))) := by
          rw [isGiant_iff_card_ge hd2]; omega
        have hps := hPS (Fin d) (genGroup (reds.map (topPermOfTree cs))) (by rw [Fintype.card_fin]; omega) hPrim hnotG
        rw [Fintype.card_fin] at hps
        exact ⟨hps.le, hps.le.trans (caseII_praeger_saxl_bound hd5)⟩
  have hact_k := isLeftAction_topList hVnode hAaut
  have hact_kr : IsLeftActionOn (genGroup reds) (fun g (l : List (Fin d)) => l.map (topPermOfTree cs g)) :=
    hreds.symm ▸ hact_k
  have hfin_k : ∃ S : Finset (List (Fin d)), S.card ≤ 4 ^ d ∧
      ∀ g ∈ genGroup reds, (List.finRange d).map (topPermOfTree cs g) ∈ S := by
    classical
    refine ⟨Finset.univ.image (fun σ : genGroup (reds.map (topPermOfTree cs)) => (List.finRange d).map σ.1),
      ?_, fun g hg => ?_⟩
    · exact Finset.card_image_le.trans (by rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; exact hGtop_le.1)
    · exact Finset.mem_image.2 ⟨⟨topPermOfTree cs g, (htop_gen _).2 ⟨g, hreds ▸ hg, rfl⟩⟩, Finset.mem_univ _, rfl⟩
  have hker := actionStabP_spec (x₀ := List.finRange d) O (Nat.one_le_pow _ _ (by norm_num)) hact_kr hfin_k
  let kRes := (kernelTopP n cs reds (4 ^ d)).run O
  let K_A := genGroup kRes.1
  let kCosets := kRes.2.map Prod.snd
  have hKA_eq : K_A = stabOfAct hact_kr (List.finRange d) := hker.1
  have hKA_iff : ∀ g, g ∈ K_A ↔ g ∈ A ∧ topPermOfTree cs g = 1 := fun g => by
    rw [hKA_eq]
    change (g ∈ genGroup reds ∧ _) ↔ _; rw [hreds]
    refine and_congr_right fun _ => ⟨fun hm => ?_, fun h1 => by dsimp only; rw [h1]; exact List.map_id' _⟩
    ext i; have hget := congrArg (fun l : List (Fin d) => l[i.1]?) hm
    rw [List.getElem?_map, List.getElem?_eq_getElem (by simp [d]), List.getElem_finRange] at hget
    simp only [Option.map_some, Option.some.injEq] at hget
    exact congrArg (Fin.val : Fin d → ℕ) hget
  have hKA_le : K_A ≤ A := fun g hg => ((hKA_iff g).1 hg).1
  have hKA_triv : ∀ g ∈ K_A, topPermOfTree cs g = 1 := fun g hg => ((hKA_iff g).1 hg).2
  have hKA_tr : IsLeftTransversal A K_A kCosets := by
    have := hker.2.2.2.2.2.2; rw [← hker.1, hreds] at this; exact this
  have hNotTriv : ¬ ∀ g ∈ A, topPermOfTree cs g = 1 := fun h => by
    obtain ⟨g, hg, h01⟩ := htrans ⟨0, by omega⟩ ⟨1, by omega⟩
    rw [h g hg] at h01; exact absurd (congrArg (Fin.val : Fin d → ℕ) h01) (by simp)
  have hphi_ge : 2 ^ (3 * d - 5) ≤ phi (nodeActionOf A cs) d := by
    classical
    have hna : nodeActionOf A cs = if ∀ σ : Perm (Fin d), ∃ g ∈ A, topPermOfTree cs g = σ then
        NodeAction.fullSym else NodeAction.other := by
      unfold nodeActionOf; exact ite_eq_right_iff.2 fun h => absurd h hNotTriv
    rw [hna]
    by_cases hfull : ∀ σ : Perm (Fin d), ∃ g ∈ A, topPermOfTree cs g = σ
    · rw [ite_eq_left_iff.2 fun h => absurd hfull h]
      simp only [phi]; split_ifs with h5
      · exact Nat.pow_le_pow_right (by norm_num) (by omega)
      · exact le_rfl
    · rw [ite_eq_right_iff.2 fun h => absurd h hfull]; exact le_rfl
  have hKA_idx_le : K_A.relIndex A ≤ 2 ^ (3 * d - 5) := by
    have : K_A.relIndex A ≤ Nat.card (genGroup (reds.map (topPermOfTree cs))) := by
      let φ : (A ⧸ K_A.subgroupOf A) → genGroup (reds.map (topPermOfTree cs)) :=
        Quotient.lift (fun g : A => ⟨topPermOfTree cs g.1, (htop_gen _).2 ⟨g.1, g.2, rfl⟩⟩)
          (fun g₁ g₂ hrel => by
            have hu : g₁.1⁻¹ * g₂.1 ∈ K_A := (QuotientGroup.leftRel_apply (s := K_A.subgroupOf A)).1 hrel
            have h1 := hKA_triv _ hu
            have hm := (topHom hVnode).map_mul ⟨g₁.1⁻¹, hAaut (A.inv_mem g₁.2)⟩ ⟨g₂.1, hAaut g₂.2⟩
            have hi := (topHom hVnode).map_inv ⟨g₁.1, hAaut g₁.2⟩
            change topPermOfTree cs (g₁.1⁻¹ * g₂.1) = topPermOfTree cs g₁.1⁻¹ * topPermOfTree cs g₂.1 at hm
            change topPermOfTree cs g₁.1⁻¹ = (topPermOfTree cs g₁.1)⁻¹ at hi
            rw [hm, hi, inv_mul_eq_one] at h1; exact Subtype.ext h1)
      have hinj : Function.Injective φ := fun q₁ q₂ heq => by
        induction q₁ using QuotientGroup.induction_on with | H g₁ =>
        induction q₂ using QuotientGroup.induction_on with | H g₂ =>
        apply QuotientGroup.eq.2; change g₁.1⁻¹ * g₂.1 ∈ K_A; rw [hKA_iff]
        refine ⟨A.mul_mem (A.inv_mem g₁.2) g₂.2, ?_⟩
        have hm := (topHom hVnode).map_mul ⟨g₁.1⁻¹, hAaut (A.inv_mem g₁.2)⟩ ⟨g₂.1, hAaut g₂.2⟩
        have hi := (topHom hVnode).map_inv ⟨g₁.1, hAaut g₁.2⟩
        change topPermOfTree cs (g₁.1⁻¹ * g₂.1) = topPermOfTree cs g₁.1⁻¹ * topPermOfTree cs g₂.1 at hm
        change topPermOfTree cs g₁.1⁻¹ = (topPermOfTree cs g₁.1)⁻¹ at hi
        rw [hm, hi, inv_mul_eq_one]; exact congrArg Subtype.val heq
      simpa [Subgroup.relIndex, Subgroup.index] using Nat.card_le_card_of_injective φ hinj
    exact this.trans hGtop_le.2
  have hpot_KA_eq : treePotential K_A (.node cs) = treePotentialList K_A cs := by
    have hact : nodeActionOf K_A cs = .triv := by unfold nodeActionOf; exact ite_eq_left hKA_triv
    simp [treePotential, hact, phi]
  have hpot_KA_le : K_A.relIndex A * treePotential K_A (.node cs) ≤ treePotential A (.node cs) := by
    rw [hpot_KA_eq, treePotential]
    exact Nat.mul_le_mul (hKA_idx_le.trans hphi_ge) (treePotentialList_mono hKA_le cs)
  have hKA_M : K_A.relIndex (GalLab f ℓ) * treePotential K_A (.node cs) ≤ M := by
    have hmul := Subgroup.relIndex_mul_relIndex K_A A (GalLab f ℓ) hKA_le hAG
    calc K_A.relIndex (GalLab f ℓ) * treePotential K_A (.node cs)
        = A.relIndex (GalLab f ℓ) * (K_A.relIndex A * treePotential K_A (.node cs)) := by rw [← hmul]; ring
      _ ≤ A.relIndex (GalLab f ℓ) * treePotential A (.node cs) := Nat.mul_le_mul_left _ hpot_KA_le
      _ ≤ M := hM
  have hcost_ker : (kernelTopP n cs reds (4 ^ d)).cost O ≤ C_a := by
    refine (hKa n _ reds _ (4 ^ d)).trans ((Nat.mul_le_mul_left Ka (Nat.pow_le_pow_left ?_ Ka)).trans hCa_def)
    have h4d : 4 ^ d ≤ 4 ^ r₀ := Nat.pow_le_pow_right (by norm_num) (hd_le_r.trans hr_r0)
    have := Nat.mul_le_mul hnX hnX
    dsimp only [n, d, X] at *; omega
  have hRecSpecK : ∀ (gens : List (Perm (Fin n))) (c : RootTree n),
      c ∈ cs → genGroup gens ≤ K_A → gens.length ≤ n * n →
      (genGroup gens).relIndex (GalLab f ℓ) * treePotential (genGroup gens) c ≤ M →
      GiantCoreRecSpec f ℓ (genGroup gens) c ((giantCoreRecP fuel f a M gens c).run O) := by
    intro gens c hc hle _ hMc
    have hBc : InAutTree (genGroup gens) c := hle.trans fun g hg => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
      have hsp := topPermOfTree_spec hVnode (hAaut (hKA_le hg)) ⟨i, hi⟩
      have h1 : topPermOfTree cs g ⟨i, hi⟩ = ⟨i, hi⟩ := by rw [hKA_triv g hg]; rfl
      exact (congrArg (fun idx => cs[idx]) h1) ▸ hsp
    have hfuel_c : fuelMeasure (genGroup gens) c ≤ fuel := by
      have := child_leaves_lt_node_leaves hVnode hc
      have := potLog_le_iff.2 (treePotential_child_le_node hVnode (hle.trans hKA_le) hc hBc)
      unfold fuelMeasure at hfuel ⊢; omega
    exact giantCoreRecP_spec hO hPS hg hn fuel gens c ((hle.trans hKA_le).trans hAG) (hch c hc) hBc hMc hfuel_c
  have hRecCostK : ∀ (gens : List (Perm (Fin n))) (c : RootTree n),
      c ∈ cs → genGroup gens ≤ K_A → gens.length ≤ n * n →
      (genGroup gens).relIndex (GalLab f ℓ) * treePotential (genGroup gens) c ≤ M →
      (giantCoreRecP fuel f a M gens c).cost O ≤ 2 ^ (2 * c.leaves.length + potLog (genGroup gens) c) * C_step := by
    intro gens c hc hle hlen hMc
    have hBc : InAutTree (genGroup gens) c := hle.trans fun g hg => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
      have hsp := topPermOfTree_spec hVnode (hAaut (hKA_le hg)) ⟨i, hi⟩
      have h1 : topPermOfTree cs g ⟨i, hi⟩ = ⟨i, hi⟩ := by rw [hKA_triv g hg]; rfl
      exact (congrArg (fun idx => cs[idx]) h1) ▸ hsp
    have hfuel_c : fuelMeasure (genGroup gens) c ≤ fuel := by
      have := child_leaves_lt_node_leaves hVnode hc
      have := potLog_le_iff.2 (treePotential_child_le_node hVnode (hle.trans hKA_le) hc hBc)
      unfold fuelMeasure at hfuel ⊢; omega
    exact hih gens c ((hle.trans hKA_le).trans hAG) (hch c hc) hBc hlen hMc hfuel_c
      (by have := child_leaves_lt_node_leaves hVnode hc; omega)
  have houtK_spec := runCaseIChildrenP_spec hO hg hn hVnode rfl hker.2.1 (hKA_le.trans hAG)
    (hKA_le.trans hAaut) hKA_triv hKA_M hRecSpecK
  have hcost_outK := cost_runCaseIChildrenP_le hO hn hVnode rfl hker.2.1 (hKA_le.trans hAG)
    (hKA_le.trans hAaut) hKA_triv hKA_M
    (fun z₁ z₂ ts h1 h2 h3 h4 h5 h6 h7 h8 hts =>
      hcomb_all z₁ z₂ ts h1 h2 h3 h4 h5 h6 h7 h8 (hts.trans (Nat.pow_le_pow_right (by norm_num) hr_r0)))
    hRecSpecK hRecCostK
  let outK := (runCaseIChildrenP f a M (giantCoreRecP fuel f a M) cs kRes.1).run O
  let bpRes := (findBlockProdsP f a M (cs.map RootTree.leaves) r).run O
  have hAd_M : A.relIndex (GalLab f ℓ) * d ≤ M := by
    have hd_le_phi : d ≤ 2 ^ (3 * d - 5) := by
      by_cases hd5 : 5 ≤ d
      · exact (subcaseIII2_ambient_bound hd5).le
      · rcases (by omega : d = 2 ∨ d = 3 ∨ d = 4) with h | h | h <;> rw [h] <;> decide
    have h1 : d ≤ treePotential A (.node cs) := by
      rw [treePotential]
      exact (hd_le_phi.trans hphi_ge).trans (Nat.le_mul_of_pos_right _ (treePotentialList_pos A cs hch))
    exact (Nat.mul_le_mul_left _ h1).trans hM
  have hbp := findBlockProdsP_spec.{0} hO hg hn hVnode hAG hAaut htrans hAd_M
  have hkCos_4d : kCosets.length ≤ 4 ^ d := by
    dsimp only [kCosets, kRes]; rw [List.length_map]; exact hker.2.2.2.1
  have hkCos_4r0 : kCosets.length ≤ 4 ^ r₀ :=
    hkCos_4d.trans (Nat.pow_le_pow_right (by norm_num) (hd_le_r.trans hr_r0))
  have hkCos_4n : kCosets.length ≤ 4 ^ n :=
    hkCos_4d.trans (Nat.pow_le_pow_right (by norm_num) hdn)
  have hcost_horner : (findSepIntP 0 (d * kCosets.length) fun c =>
      sepFromOneP f a M (hornerFromIdxs n c bpRes.1 bpRes.2.1) kCosets.tail).cost O ≤ C_horner := by
    refine (cost_findSepIntP_le O 0 (d * kCosets.length)
      (Ksp * (X + (130 * X ^ 2 + 4 * X + 20) + X + X + 2) ^ Ksp) _ fun k hk => ?_).trans
      ((Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul hdX (hkCos_4r0.trans h4X)) 1)).trans hChorner_def)
    unfold sepFromOneP
    refine (hKsp f a M _ _).trans (Nat.mul_le_mul_left Ksp (Nat.pow_le_pow_left ?_ Ksp))
    have hcb : bitLen ((0 + k : ℕ) : ℤ) ≤ 8 * n + 6 :=
      (giantCore_const_bitLen_le hn).2.2.1 _ (by omega)
        (Int.ofNat_le.2 (by simpa using hk.trans (Nat.mul_le_mul hdn hkCos_4n)))
    have hhb := hornerFromIdxs_bounds n ((0 + k : ℕ) : ℤ) bpRes.1 bpRes.2.1
      hbp.2.2.2.2.1 hbp.2.2.2.2.2.2.2.2.1
    have hcb_z := hornerFromIdxs_constBitsLe hcb (by omega) bpRes.1 bpRes.2.1 hbp.2.2.2.2.2.2.1
    have hgs_len : bpRes.1.length = 2 * d + 3 * r := hbp.2.2.2.1
    have hidx_len : bpRes.2.1.length = d := hbp.2.2.2.2.2.2.2.1
    have hdeg_gs : List.foldr max 0 (slpScan (fun es g => SLPGate.deg es g) bpRes.1 []) ≤ 1 + 2 * n :=
      hbp.2.2.2.2.2.2.2.2.2.2.2 (1 + 2 * n) fun c hc => by have := hL_le c hc; omega
    have hsz : (hornerFromIdxs n ((0 + k : ℕ) : ℤ) bpRes.1 bpRes.2.1).size ≤ 130 * X ^ 2 + 18 := by
      have h1 := SLP.size_le_of_constBitsLe hcb_z
      have h2 : (hornerFromIdxs n ((0 + k : ℕ) : ℤ) bpRes.1 bpRes.2.1).gates.length ≤ 7 * n + 2 := by
        have := hhb.2.1; dsimp only [n, d, r] at this hgs_len hidx_len hr_le_n hdn ⊢; omega
      have hmul : (7 * n + 2) * (8 * n + 6 + 1) = 56 * n ^ 2 + 65 * n + 14 := by ring
      have hn2 : n ≤ n ^ 2 := le_self_pow₀ hn (by omega)
      have h3 : (7 * n + 2) * (8 * n + 6 + 1) ≤ 130 * n ^ 2 + 18 := by omega
      have h4 : 130 * n ^ 2 ≤ 130 * X ^ 2 := Nat.mul_le_mul_left 130 (Nat.pow_le_pow_left hnX 2)
      exact h1.trans ((Nat.mul_le_mul_right _ h2).trans (h3.trans (by omega)))
    have hdg : (hornerFromIdxs n ((0 + k : ℕ) : ℤ) bpRes.1 bpRes.2.1).deg ≤ 4 * X + 1 := by
      have := hhb.2.2.1; dsimp only [n, d] at this hidx_len hdn hdeg_gs ⊢; omega
    have htl : kCosets.tail.length ≤ X :=
      (by cases kCosets <;> simp : kCosets.tail.length ≤ kCosets.length).trans (hkCos_4r0.trans h4X)
    rw [List.length_map]; unfold slpMeasure; omega
  have hcost_comb2_some : ∀ zK, outK.zSLP = some zK →
      (combineSLPsP f a M zK
        (hornerFromIdxs n ((findSepIntP 0 (d * kCosets.length) fun c =>
          sepFromOneP f a M (hornerFromIdxs n c bpRes.1 bpRes.2.1) kCosets.tail).run O) bpRes.1 bpRes.2.1)
        (composeTransversals kCosets outK.cosets).tail).cost O ≤ C_cb := by
    intro zK hoz
    obtain ⟨hWK, _, hCBK, hGK, hDegK, _⟩ := houtK_spec.zSLP_some zK hoz
    have hDK : potLog K_A (.node cs) - potLog (genGroup outK.uGens) outK.tree ≤ 3 * n := by
      have := potLog_le_three_mul K_A hVnode; dsimp only [r, n] at hr_le_n ⊢; omega
    have hGK40 : zK.gates.length ≤ 40 * n ^ 4 := by
      have h1 := hGK.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hr_le_n 2)) hDK)
      have h2 : 10 * n ^ 2 * (3 * n) = 30 * n ^ 3 := by ring
      have h3 : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by omega)
      dsimp only [n] at h1 h2 h3 ⊢; omega
    have hDK20 : zK.deg ≤ 20 * n ^ 2 := by
      have h1 := hDegK.trans (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hr_le_n 2))
        (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hr_le_n) hDK))
      have h2 : 2 * n ^ 2 + 4 * n * (3 * n) = 14 * n ^ 2 := by ring
      dsimp only [n] at h1 h2 ⊢; omega
    let cVal := (findSepIntP 0 (d * kCosets.length) fun c =>
      sepFromOneP f a M (hornerFromIdxs n c bpRes.1 bpRes.2.1) kCosets.tail).run O
    have hcb_c : bitLen cVal ≤ 8 * n + 6 := by
      have hb := findSepIntP_run_bounds O 0 (d * kCosets.length)
        (fun c => sepFromOneP f a M (hornerFromIdxs n c bpRes.1 bpRes.2.1) kCosets.tail)
      exact (giantCore_const_bitLen_le hn).2.2.1 cVal (by omega)
        (hb.2.trans (Int.ofNat_le.2 (by
          have := Nat.mul_le_mul hdn hkCos_4n
          dsimp only [n, d] at this ⊢; omega)))
    have hgs_len : bpRes.1.length = 2 * d + 3 * r := hbp.2.2.2.1
    have hidx_len : bpRes.2.1.length = d := hbp.2.2.2.2.2.2.2.1
    have hhb := hornerFromIdxs_bounds n cVal bpRes.1 bpRes.2.1 hbp.2.2.2.2.1 hbp.2.2.2.2.2.2.2.2.1
    have hdeg_gs : List.foldr max 0 (slpScan (fun es g => SLPGate.deg es g) bpRes.1 []) ≤ 1 + 2 * n :=
      hbp.2.2.2.2.2.2.2.2.2.2.2 (1 + 2 * n) fun c hc => by have := hL_le c hc; omega
    have hH_G40 : (hornerFromIdxs n cVal bpRes.1 bpRes.2.1).gates.length ≤ 40 * n ^ 4 := by
      have h1 : (hornerFromIdxs n cVal bpRes.1 bpRes.2.1).gates.length = 2 * d + 3 * r + 2 + 2 * d := by
        rw [hhb.2.1, hgs_len, hidx_len]
      have hn1 : n ≤ n ^ 4 := le_self_pow₀ hn (by omega)
      dsimp only [n, d, r] at h1 hn1 hdn hr_le_n ⊢; omega
    have hH_D20 : (hornerFromIdxs n cVal bpRes.1 bpRes.2.1).deg ≤ 20 * n ^ 2 := by
      have h1 := hhb.2.2.1; rw [hidx_len] at h1
      have hn1 : n ≤ n ^ 2 := le_self_pow₀ hn (by omega)
      dsimp only [n, d] at h1 hn1 hdn hdeg_gs ⊢; omega
    have hall_8n : (composeTransversals kCosets outK.cosets).tail.length ≤ 8 ^ r₀ := by
      have htl : (composeTransversals kCosets outK.cosets).tail.length ≤
          (composeTransversals kCosets outK.cosets).length := by cases composeTransversals kCosets outK.cosets <;> simp
      refine htl.trans ?_
      have htr : IsLeftTransversal A (genGroup outK.uGens) (composeTransversals kCosets outK.cosets) :=
        isLeftTransversal_compose houtK_spec.u_le hKA_le hKA_tr houtK_spec.cosets_trans
      rw [isLeftTransversal_length_eq_relIndex (houtK_spec.u_le.trans hKA_le) htr]
      have hmul := Subgroup.relIndex_mul_relIndex (genGroup outK.uGens) K_A A houtK_spec.u_le hKA_le
      have hpotU : (genGroup outK.uGens).relIndex A * treePotential (genGroup outK.uGens) outK.tree ≤
          treePotential A (.node cs) := by
        calc (genGroup outK.uGens).relIndex A * treePotential (genGroup outK.uGens) outK.tree
            = K_A.relIndex A * ((genGroup outK.uGens).relIndex K_A * treePotential (genGroup outK.uGens) outK.tree) := by
                rw [← hmul]; ring
          _ ≤ K_A.relIndex A * treePotential K_A (.node cs) := Nat.mul_le_mul_left _ houtK_spec.pot_conserve
          _ ≤ treePotential A (.node cs) := hpot_KA_le
      exact ((Nat.le_mul_of_pos_right _ (treePotential_pos_and_le _ houtK_spec.tree_valid).1).trans hpotU).trans
        ((treePotential_pos_and_le A hVnode).2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
    exact hcomb_all zK _ _ hWK hhb.1 hGK40 hH_G40 hDK20 hH_D20 hCBK
      (hornerFromIdxs_constBitsLe hcb_c (by omega) _ _ hbp.2.2.2.2.2.2.1) hall_8n
  have hlog_KA : potLog K_A (.node cs) ≤ potLog A (.node cs) :=
    potLog_le_iff.2 ((Nat.le_mul_of_pos_left _ (relIndex_pos' K_A A)).trans hpot_KA_le)
  have hpow_le : 2 ^ (2 * r - 1 + potLog K_A (.node cs)) ≤ 2 ^ (2 * r - 1 + potLog A (.node cs)) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcc := (call_count_step_bound (r := r) (L := potLog A (.node cs))).1 hr2
  have hmul_pow := Nat.mul_le_mul_right C_step hpow_le
  have hcost_outK' : (runCaseIChildrenP f a M (giantCoreRecP fuel f a M) cs kRes.1).cost O ≤
      d * C_cb + 2 ^ (2 * r - 1 + potLog A (.node cs)) * C_step :=
    hcost_outK.trans (Nat.add_le_add_left hmul_pow _)
  rw [Prog.cost_bind, Prog.cost_bind, Prog.cost_bind, Prog.cost_bind]
  dsimp only
  rw [show ((runCaseIChildrenP f a M (giantCoreRecP fuel f a M) cs
      ((kernelTopP n cs reds (4 ^ d)).run O).1).run O).zSLP = outK.zSLP from rfl]
  cases hoz : outK.zSLP with
  | none =>
    simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
    refine (Nat.add_le_add_left (Nat.add_le_add hcost_ker (Nat.add_le_add hcost_outK'
      (Nat.add_le_add hcost_bp hcost_horner))) preCost).trans ?_
    calc preCost + (C_a + ((d * C_cb + 2 ^ (2 * r - 1 + potLog A (.node cs)) * C_step) + (C_bp + C_horner)))
        ≤ C_step + 2 ^ (2 * r - 1 + potLog A (.node cs)) * C_step := by dsimp only [d]; omega
      _ = (1 + 2 ^ (2 * r - 1 + potLog A (.node cs))) * C_step := by ring
      _ ≤ 2 ^ (2 * r + potLog A (.node cs)) * C_step := Nat.mul_le_mul_right _ hcc
  | some zK =>
    have hc2 := hcost_comb2_some zK hoz
    simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
    refine (Nat.add_le_add_left (Nat.add_le_add hcost_ker (Nat.add_le_add hcost_outK'
      (Nat.add_le_add hcost_bp (Nat.add_le_add hcost_horner hc2)))) preCost).trans ?_
    calc preCost + (C_a + ((d * C_cb + 2 ^ (2 * r - 1 + potLog A (.node cs)) * C_step) + (C_bp + (C_horner + C_cb))))
        ≤ C_step + 2 ^ (2 * r - 1 + potLog A (.node cs)) * C_step := by dsimp only [d]; omega
      _ = (1 + 2 ^ (2 * r - 1 + potLog A (.node cs))) * C_step := by ring
      _ ≤ 2 ^ (2 * r + potLog A (.node cs)) * C_step := Nat.mul_le_mul_right _ hcc

/-- **Parameterized single-exponential cost bound for `giantCoreRecP`**:
when `T.leaves.length ≤ r₀` and `1 ≤ r₀ ≤ f.natDegree`,
`(giantCoreRecP fuel f a M aGens T).cost O ≤ 2 ^ (2 * T.leaves.length + potLog A T) * K * (giantCoreScaleOn f a M r₀ + 2) ^ K`. -/
theorem giantCoreRecP_cost_on (hO : Level0Spec O) (hA : AnsSizeBound O) (hPS : PraegerSaxl1980) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f) (M r₀ fuel : ℕ)
      (aGens : List (Perm (Fin f.natDegree))) (T : RootTree f.natDegree),
      GoodInput f a ℓ → 0 < f.natDegree → 1 ≤ r₀ → r₀ ≤ f.natDegree →
      genGroup aGens ≤ GalLab f ℓ → T.Valid → InAutTree (genGroup aGens) T →
      aGens.length ≤ f.natDegree * f.natDegree →
      (genGroup aGens).relIndex (GalLab f ℓ) * treePotential (genGroup aGens) T ≤ M →
      fuelMeasure (genGroup aGens) T ≤ fuel → T.leaves.length ≤ r₀ →
      (giantCoreRecP fuel f a M aGens T).cost O ≤
        2 ^ (2 * T.leaves.length + potLog (genGroup aGens) T) * (K * (giantCoreScaleOn f a M r₀ + 2) ^ K) := by
  obtain ⟨Ks, hKs⟩ := cost_simsReduceP hO
  obtain ⟨Kb, hKb⟩ := cost_findBlockSystemP hO
  obtain ⟨Ko, hKo⟩ := cost_groupOrderP hO
  obtain ⟨Ka, hKa⟩ := cost_actionStabP hO
  obtain ⟨Ksc, hKsc⟩ := cost_stabChainP hO
  obtain ⟨Ksp, hKsp⟩ := cost_sepPairsRelabelP hO hA
  obtain ⟨Kbp, hKbp⟩ := cost_findBlockProdsP_polyB_on hO hA
  obtain ⟨Kcb, hKcb⟩ := cost_combineSLPsP_polyB_on hO hA
  let C_s : ℕ → ℕ := fun X => Ks * (X + X * X + 2) ^ Ks
  let C_b : ℕ → ℕ := fun X => Kb * (X + X * X + 2) ^ Kb
  let C_o : ℕ → ℕ := fun X => Ko * (X + X * X + 2) ^ Ko
  let C_a : ℕ → ℕ := fun X => Ka * (X + X + X * X + 2) ^ Ka
  let C_sc : ℕ → ℕ := fun X => Ksc * (X + X * X + 2) ^ Ksc
  let C_bp : ℕ → ℕ := fun X => Kbp * (X + 2) ^ Kbp
  let C_cb : ℕ → ℕ := fun X => Kcb * (X + 2) ^ Kcb
  let C_horner : ℕ → ℕ := fun X =>
    (X * X + 1) * (Ksp * (X + (130 * X ^ 2 + 4 * X + 20) + X + X + 2) ^ Ksp)
  let C_mu : ℕ → ℕ := fun X =>
    (X ^ 3 + 1) * (Ksp * (X + (600 * X ^ 4 + 20 * X ^ 2 + 50) + X ^ 3 + X + 2) ^ Ksp)
  let C_tW : ℕ → ℕ := fun X =>
    (X * X + 1) * (Ksp * (X + (800 * X ^ 5 + 30 * X ^ 3 + 20) + X + X + 2) ^ Ksp)
  let G : ℕ → ℕ := fun X =>
    C_s X + C_b X + C_o X + 3 * C_a X + C_sc X + 2 * C_bp X +
      (X + 2) * C_cb X + C_horner X + C_mu X + C_tW X
  have hG : PolyB G := by
    have hCs : PolyB C_s := polyB_mul (polyB_const Ks) (polyB_pow (polyB_add (polyB_add polyB_id (polyB_mul polyB_id polyB_id)) (polyB_const 2)) Ks)
    have hCb : PolyB C_b := polyB_mul (polyB_const Kb) (polyB_pow (polyB_add (polyB_add polyB_id (polyB_mul polyB_id polyB_id)) (polyB_const 2)) Kb)
    have hCo : PolyB C_o := polyB_mul (polyB_const Ko) (polyB_pow (polyB_add (polyB_add polyB_id (polyB_mul polyB_id polyB_id)) (polyB_const 2)) Ko)
    have hCa : PolyB C_a := polyB_mul (polyB_const Ka) (polyB_pow (polyB_add (polyB_add (polyB_add polyB_id polyB_id) (polyB_mul polyB_id polyB_id)) (polyB_const 2)) Ka)
    have hCsc : PolyB C_sc := polyB_mul (polyB_const Ksc) (polyB_pow (polyB_add (polyB_add polyB_id (polyB_mul polyB_id polyB_id)) (polyB_const 2)) Ksc)
    have hCbp : PolyB C_bp := polyB_mul (polyB_const Kbp) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Kbp)
    have hCcb : PolyB C_cb := polyB_mul (polyB_const Kcb) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Kcb)
    have hChorner : PolyB C_horner := polyB_mul (polyB_add (polyB_mul polyB_id polyB_id) (polyB_const 1))
      (polyB_mul (polyB_const Ksp) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add polyB_id
        (polyB_add (polyB_add (polyB_mul (polyB_const 130) (polyB_pow polyB_id 2)) (polyB_mul (polyB_const 4) polyB_id)) (polyB_const 20)))
        polyB_id) polyB_id) (polyB_const 2)) Ksp))
    have hCmu : PolyB C_mu := polyB_mul (polyB_add (polyB_pow polyB_id 3) (polyB_const 1))
      (polyB_mul (polyB_const Ksp) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add polyB_id
        (polyB_add (polyB_add (polyB_mul (polyB_const 600) (polyB_pow polyB_id 4)) (polyB_mul (polyB_const 20) (polyB_pow polyB_id 2))) (polyB_const 50)))
        (polyB_pow polyB_id 3)) polyB_id) (polyB_const 2)) Ksp))
    have hCtW : PolyB C_tW := polyB_mul (polyB_add (polyB_mul polyB_id polyB_id) (polyB_const 1))
      (polyB_mul (polyB_const Ksp) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add polyB_id
        (polyB_add (polyB_add (polyB_mul (polyB_const 800) (polyB_pow polyB_id 5)) (polyB_mul (polyB_const 30) (polyB_pow polyB_id 3))) (polyB_const 20)))
        polyB_id) polyB_id) (polyB_const 2)) Ksp))
    exact polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add
      hCs hCb) hCo) (polyB_mul (polyB_const 3) hCa)) hCsc) (polyB_mul (polyB_const 2) hCbp))
      (polyB_mul (polyB_add polyB_id (polyB_const 2)) hCcb)) hChorner) hCmu) hCtW
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a ℓ M r₀ fuel aGens T hg hn hr₀_pos hr₀_le => ?_⟩
  let X := giantCoreScaleOn f a M r₀
  let C_step := K * (X + 2) ^ K
  have hGX : G X ≤ C_step := hK X
  revert aGens T
  induction fuel with
  | zero =>
    intro aGens T _ hV _ _ _ hfuel _
    have h1 := RootTree.leaves_length_pos_of_valid hV
    unfold fuelMeasure at hfuel; omega
  | succ fuel ih =>
    intro aGens T hAG hV hAaut haLen hM hfuel hT_r0
    let n := f.natDegree
    let A := genGroup aGens
    let reds := tableGens (sims [] aGens)
    have hsr : (simsReduceP aGens).run O = reds := run_simsReduceP O aGens
    have hreds : genGroup reds = A := by rw [← hsr]; exact (simsReduceP_spec O aGens).1
    have hreds_len : reds.length ≤ n * n := by rw [← hsr]; exact (simsReduceP_spec O aGens).2
    obtain ⟨hnX, _, _, _, _, _⟩ := giantCoreScaleOn_le_bounds f a M r₀
    have hcost_sims : (simsReduceP aGens).cost O ≤ C_s X :=
      (hKs n aGens).trans (Nat.mul_le_mul_left Ks (Nat.pow_le_pow_left
        (by have := Nat.mul_le_mul hnX hnX; dsimp only [n, X] at *; omega) Ks))
    cases T with
    | leaf x =>
      simp only [giantCoreRecP, Prog.cost_bind, run_simsReduceP, Prog.cost_pure', add_zero]
      have h1 : 1 ≤ 2 ^ (2 * (RootTree.leaf x).leaves.length + potLog A (.leaf x)) :=
        Nat.one_le_pow _ _ (by norm_num)
      calc (simsReduceP aGens).cost O ≤ C_s X := hcost_sims
        _ ≤ G X := by dsimp only [G]; omega
        _ ≤ C_step := hGX
        _ ≤ 2 ^ (2 * (RootTree.leaf x).leaves.length + potLog A (.leaf x)) * C_step :=
            Nat.le_mul_of_pos_left _ h1
    | node cs =>
      cases hV with
      | node hd2 hch hnd =>
      have hVnode : (RootTree.node cs).Valid := RootTree.Valid.node hd2 hch hnd
      let r := (RootTree.node cs).leaves.length
      let d := cs.length
      have hr_le_n : r ≤ n := by have := hnd.length_le_card; simpa [Fintype.card_fin] using this
      have hd_le_r : d ≤ r := by
        have aux : ∀ l : List (RootTree n), (∀ c ∈ l, 1 ≤ c.leaves.length) →
            l.length ≤ (RootTree.leavesList l).length := by
          intro l; induction l with
          | nil => intro _; simp [RootTree.leavesList]
          | cons c tl ihL =>
            intro h; have := h c (by simp); have := ihL fun x hx => h x (by simp [hx])
            simp only [RootTree.leavesList, List.length_append, List.length_cons]; omega
        exact aux cs fun c hc => RootTree.leaves_length_pos_of_valid (hch c hc)
      have hr2 : 2 ≤ r := hd2.trans hd_le_r
      have hdX : d ≤ X := (hd_le_r.trans hr_le_n).trans hnX
      have hL_le : ∀ c ∈ cs, c.leaves.length ≤ n := fun c hc => by
        have := (RootTree.leaves_nodup_of_valid (hch c hc)).length_le_card; simpa [Fintype.card_fin] using this
      have hcost_bp : (findBlockProdsP f a M (cs.map RootTree.leaves) r).cost O ≤ C_bp X :=
        hKbp f a M r₀ (cs.map RootTree.leaves) r hn (by simp; dsimp only [d, r, n] at hd_le_r hr_le_n ⊢; omega)
          (fun L hL => by obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hL; exact hL_le c hc) hr_le_n
      have hcomb_all : ∀ (z₁ z₂ : SLP n) (ts : List (Perm (Fin n))),
          z₁.WellFormed → z₂.WellFormed →
          z₁.gates.length ≤ 40 * n ^ 4 → z₂.gates.length ≤ 40 * n ^ 4 →
          z₁.deg ≤ 20 * n ^ 2 → z₂.deg ≤ 20 * n ^ 2 →
          z₁.ConstBitsLe (8 * n + 6) → z₂.ConstBitsLe (8 * n + 6) →
          ts.length ≤ 8 ^ r₀ → (combineSLPsP f a M z₁ z₂ ts).cost O ≤ C_cb X :=
        fun z₁ z₂ ts hW1 hW2 hG1 hG2 hD1 hD2 hC1 hC2 hts =>
          hKcb f a M r₀ z₁ z₂ ts hn hr₀_le hW1 hW2 hG1 hG2 hD1 hD2 hC1 hC2 hts
      simp only [giantCoreRecP, Prog.cost_bind, run_simsReduceP, dite_eq_left hd2]
      by_cases hfix : (reds.all fun g => (RootTree.node cs).leaves.all fun x => decide (g x = x)) = true
      · rw [ite_eq_left hfix]
        simp only [Prog.cost_pure', add_zero]
        have h1 : 1 ≤ 2 ^ (2 * r + potLog A (.node cs)) := Nat.one_le_pow _ _ (by norm_num)
        calc (simsReduceP aGens).cost O ≤ G X := by dsimp only [G]; omega
          _ ≤ C_step := hGX
          _ ≤ 2 ^ (2 * r + potLog A (.node cs)) * C_step := Nat.le_mul_of_pos_left _ h1
      · rw [ite_eq_right hfix]
        by_cases htriv : ((reds.map (topPermOfTree cs)).all fun σ => decide (σ = 1)) = true
        · rw [ite_eq_left htriv]
          have hTopTriv : ∀ g ∈ A, topPermOfTree cs g = 1 := by
            have htg := genGroup_topGens_eq hVnode hreds hAaut
            have hall1 : ∀ σ ∈ genGroup (reds.map (topPermOfTree cs)), σ = 1 := fun σ hσ => by
              induction hσ using Subgroup.closure_induction with
              | mem s hs => simpa using List.all_eq_true.1 htriv s hs
              | one => rfl
              | mul _ _ _ _ ih1 ih2 => rw [ih1, ih2, mul_one]
              | inv _ _ ih1 => rw [ih1, inv_one]
            intro g hg; exact hall1 _ ((htg _).2 ⟨g, hg, rfl⟩)
          have hfuelA : fuelMeasure A (.node cs) ≤ fuel + 1 := hfuel
          have hcaseI := cost_runCaseIChildrenP_le hO hn hVnode hreds hreds_len hAG hAaut hTopTriv hM
            (fun z₁ z₂ ts h1 h2 h3 h4 h5 h6 h7 h8 hts =>
              hcomb_all z₁ z₂ ts h1 h2 h3 h4 h5 h6 h7 h8 (hts.trans (Nat.pow_le_pow_right (by norm_num) hT_r0)))
            (fun gens c hc hle _ hMc => by
              have hAc : A ≤ autTree c := fun g hg => by
                obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
                have hsp := topPermOfTree_spec hVnode (hAaut hg) ⟨i, hi⟩
                have h1 : topPermOfTree cs g ⟨i, hi⟩ = ⟨i, hi⟩ := by rw [hTopTriv g hg]; rfl
                exact (congrArg (fun idx => cs[idx]) h1) ▸ hsp
              have hBc := hle.trans hAc
              have hfuel_c : fuelMeasure (genGroup gens) c ≤ fuel := by
                have := child_leaves_lt_node_leaves hVnode hc
                have := potLog_le_iff.2 (treePotential_child_le_node hVnode hle hc hBc)
                unfold fuelMeasure at hfuelA ⊢; omega
              exact giantCoreRecP_spec hO hPS hg hn fuel gens c (hle.trans hAG) (hch c hc) hBc hMc hfuel_c)
            (fun gens c hc hle hlen hMc => by
              have hAc : A ≤ autTree c := fun g hg => by
                obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
                have hsp := topPermOfTree_spec hVnode (hAaut hg) ⟨i, hi⟩
                have h1 : topPermOfTree cs g ⟨i, hi⟩ = ⟨i, hi⟩ := by rw [hTopTriv g hg]; rfl
                exact (congrArg (fun idx => cs[idx]) h1) ▸ hsp
              have hBc := hle.trans hAc
              have hfuel_c : fuelMeasure (genGroup gens) c ≤ fuel := by
                have := child_leaves_lt_node_leaves hVnode hc
                have := potLog_le_iff.2 (treePotential_child_le_node hVnode hle hc hBc)
                unfold fuelMeasure at hfuelA ⊢; omega
              have hclr := child_leaves_lt_node_leaves hVnode hc
              exact ih gens c (hle.trans hAG) (hch c hc) hBc hlen hMc hfuel_c (by omega))
          have hloc : (simsReduceP aGens).cost O + d * C_cb X ≤ C_step := by
            have h1 : d * C_cb X ≤ (X + 2) * C_cb X := Nat.mul_le_mul_right _ (by omega)
            have h2 : C_s X + (X + 2) * C_cb X ≤ G X := by dsimp only [G]; omega
            omega
          have hcc := (call_count_step_bound (r := r) (L := potLog A (.node cs))).1 hr2
          refine (Nat.add_le_add_left hcaseI _).trans ?_
          calc (simsReduceP aGens).cost O + (d * C_cb X + 2 ^ (2 * r - 1 + potLog A (.node cs)) * C_step)
              ≤ C_step + 2 ^ (2 * r - 1 + potLog A (.node cs)) * C_step := by omega
            _ = (1 + 2 ^ (2 * r - 1 + potLog A (.node cs))) * C_step := by ring
            _ ≤ 2 ^ (2 * r + potLog A (.node cs)) * C_step := Nat.mul_le_mul_right _ hcc
        · rw [ite_eq_right htriv]
          by_cases horb : ((orbit (reds.map (topPermOfTree cs)) ⟨0, by omega⟩).map Prod.fst).length < d
          · rw [ite_eq_left horb]
            have hNotTriv : ¬ ∀ g ∈ A, topPermOfTree cs g = 1 := by
              intro hall
              apply htriv; rw [List.all_eq_true]; intro σ hσ
              obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hσ
              simp [hall r' (hreds ▸ mem_genGroup_of_mem hr')]
            have hfuelA : fuelMeasure A (.node cs) ≤ fuel + 1 := hfuel
            obtain ⟨hVref, hLref, hAutRef, hTopRef, hPotRef⟩ :=
              stepA1_invariants hVnode hreds hAaut (by omega : 0 < d) hNotTriv horb
            dsimp only at hVref hLref hAutRef hTopRef hPotRef
            have hPotLe : treePotential A _ ≤ treePotential A (.node cs) :=
              (Nat.le_mul_of_pos_left _ (by omega : 0 < 4)).trans hPotRef
            have hLogLe := potLog_le_iff.2 hPotLe
            have hLenEq := leaves_length_eq_of_valid_iff hVref hVnode hLref
            have hMref : A.relIndex (GalLab f ℓ) * treePotential A _ ≤ M :=
              (Nat.mul_le_mul_left _ hPotLe).trans hM
            have hcaseI := cost_runCaseIChildrenP_le hO hn hVref hreds hreds_len hAG hAutRef hTopRef hMref
              (fun z₁ z₂ ts h1 h2 h3 h4 h5 h6 h7 h8 hts =>
                hcomb_all z₁ z₂ ts h1 h2 h3 h4 h5 h6 h7 h8 (hts.trans (Nat.pow_le_pow_right (by norm_num) (hLenEq ▸ hT_r0))))
              (fun gens c hc hle _ hMc => by
                have hAc : A ≤ autTree c := fun g hg => by
                  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
                  have hsp := topPermOfTree_spec hVref (hAutRef hg) ⟨i, hi⟩
                  have h1 : topPermOfTree _ g ⟨i, hi⟩ = ⟨i, hi⟩ := by rw [hTopRef g hg]; rfl
                  simp only [h1] at hsp; exact hsp
                have hBc := hle.trans hAc
                have hcV : c.Valid := by cases hVref with | node _ hch' _ => exact hch' c hc
                have hfuel_c : fuelMeasure (genGroup gens) c ≤ fuel := by
                  have := child_leaves_lt_node_leaves hVref hc
                  have := potLog_le_iff.2 ((treePotential_child_le_node hVref hle hc hBc).trans hPotLe)
                  unfold fuelMeasure at hfuelA ⊢; omega
                exact giantCoreRecP_spec hO hPS hg hn fuel gens c (hle.trans hAG) hcV hBc hMc hfuel_c)
              (fun gens c hc hle hlen hMc => by
                have hAc : A ≤ autTree c := fun g hg => by
                  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
                  have hsp := topPermOfTree_spec hVref (hAutRef hg) ⟨i, hi⟩
                  have h1 : topPermOfTree _ g ⟨i, hi⟩ = ⟨i, hi⟩ := by rw [hTopRef g hg]; rfl
                  simp only [h1] at hsp; exact hsp
                have hBc := hle.trans hAc
                have hcV : c.Valid := by cases hVref with | node _ hch' _ => exact hch' c hc
                have hfuel_c : fuelMeasure (genGroup gens) c ≤ fuel := by
                  have := child_leaves_lt_node_leaves hVref hc
                  have := potLog_le_iff.2 ((treePotential_child_le_node hVref hle hc hBc).trans hPotLe)
                  unfold fuelMeasure at hfuelA ⊢; omega
                have hclr := child_leaves_lt_node_leaves hVref hc
                exact ih gens c (hle.trans hAG) hcV hBc hlen hMc hfuel_c (by omega))
            have hloc : (simsReduceP aGens).cost O + 2 * C_cb X ≤ C_step := by
              have h1 : 2 * C_cb X ≤ (X + 2) * C_cb X := Nat.mul_le_mul_right _ (by omega)
              have h2 : C_s X + (X + 2) * C_cb X ≤ G X := by dsimp only [G]; omega
              omega
            have hcc := (call_count_step_bound (r := r) (L := potLog A (.node cs))).1 hr2
            have hpow_le := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.add_le_add_left hLogLe (2 * r - 1))
            rw [hLenEq] at hcaseI
            simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hcaseI
            have hcaseI' := hcaseI.trans (Nat.add_le_add_left (Nat.mul_le_mul_right C_step hpow_le) _)
            refine (Nat.add_le_add_left (le_of_eq_of_le ?_ hcaseI') _).trans ?_
            · dsimp only [reds]
              congr 2
              congr 1
              · generalize List.filter (fun i => List.elem i (List.map Prod.fst (orbit (List.map (topPermOfTree cs) (tableGens (sims [] aGens))) ⟨0, by omega⟩))) (List.finRange cs.length) = l
                cases l with | nil => rfl | cons x tl => cases tl <;> rfl
              · congr 1
                generalize List.filter (fun i => !List.elem i (List.map Prod.fst (orbit (List.map (topPermOfTree cs) (tableGens (sims [] aGens))) ⟨0, by omega⟩))) (List.finRange cs.length) = l
                cases l with | nil => rfl | cons x tl => cases tl <;> rfl
            · calc (simsReduceP aGens).cost O + (2 * C_cb X + 2 ^ (2 * r - 1 + potLog A (.node cs)) * C_step)
                  ≤ C_step + 2 ^ (2 * r - 1 + potLog A (.node cs)) * C_step := by omega
                _ = (1 + 2 ^ (2 * r - 1 + potLog A (.node cs))) * C_step := by ring
                _ ≤ 2 ^ (2 * r + potLog A (.node cs)) * C_step := Nat.mul_le_mul_right _ hcc
          · rw [ite_eq_right horb]
            have htrans : ∀ i j : Fin d, ∃ g ∈ A, topPermOfTree cs g i = j :=
              topAction_transitive_of_orbit_ge hVnode (by omega) hreds hAaut (by omega)
            have hcost_bs : (findBlockSystemP d (reds.map (topPermOfTree cs))).cost O ≤ C_b X :=
              (hKb d _).trans (Nat.mul_le_mul_left Kb (Nat.pow_le_pow_left
                (by rw [List.length_map]; have := Nat.mul_le_mul hnX hnX; dsimp only [n, d, X] at *; omega) Kb))
            rw [Prog.cost_bind]
            cases hBS : (findBlockSystemP d (reds.map (topPermOfTree cs))).run O with
            | some blocks =>
              let T_ref : RootTree n := .node (blocks.map fun B => .node (B.map fun i => cs[i]))
              obtain ⟨hVref, hLref, hAutRef, hPotRef⟩ := stepA2_invariants hVnode hreds hAaut htrans hBS
              have hPotRef' : 2 ^ 2 * treePotential A T_ref ≤ treePotential A (.node cs) := hPotRef
              have hPotLe : treePotential A T_ref ≤ treePotential A (.node cs) :=
                (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 ^ 2)).trans hPotRef'
              have hLogDrop : 2 + potLog A T_ref ≤ potLog A (.node cs) :=
                potLog_add_le_of_mul_le hPotRef'
              have hLenEq : T_ref.leaves.length = (RootTree.node cs).leaves.length :=
                leaves_length_eq_of_valid_iff hVref hVnode hLref
              have hMref : A.relIndex (GalLab f ℓ) * treePotential A T_ref ≤ M :=
                (Nat.mul_le_mul_left _ hPotLe).trans hM
              have hfuelA : fuelMeasure A (.node cs) ≤ fuel + 1 := hfuel
              have hfuel_ref : fuelMeasure A T_ref ≤ fuel := by unfold fuelMeasure at hfuelA ⊢; omega
              have hih := ih reds T_ref (hreds.symm ▸ hAG) hVref (hreds.symm ▸ hAutRef) hreds_len
                (hreds.symm ▸ hMref) (hreds.symm ▸ hfuel_ref) (hLenEq.le.trans hT_r0)
              rw [hreds, hLenEq] at hih
              have hloc : (simsReduceP aGens).cost O +
                  (findBlockSystemP d (reds.map (topPermOfTree cs))).cost O ≤ C_step := by
                have : C_s X + C_b X ≤ G X := by dsimp only [G]; omega
                omega
              have hpow_le : 2 ^ (2 * r + potLog A T_ref) ≤ 2 ^ (2 * r + (potLog A (.node cs) - 2)) :=
                Nat.pow_le_pow_right (by norm_num) (by omega)
              have hih' : (giantCoreRecP fuel f a M reds T_ref).cost O ≤
                  2 ^ (2 * r + (potLog A (.node cs) - 2)) * C_step :=
                hih.trans (Nat.mul_le_mul_right C_step hpow_le)
              have hcc := (call_count_step_bound (r := r) (L := potLog A (.node cs))).2.1 (by omega : 2 ≤ potLog A (.node cs))
              calc (simsReduceP aGens).cost O + ((findBlockSystemP d (reds.map (topPermOfTree cs))).cost O +
                    (giantCoreRecP fuel f a M reds T_ref).cost O)
                  ≤ C_step + 2 ^ (2 * r + (potLog A (.node cs) - 2)) * C_step := by omega
                _ = (1 + 2 ^ (2 * r + (potLog A (.node cs) - 2))) * C_step := by ring
                _ ≤ 2 ^ (2 * r + potLog A (.node cs)) * C_step := Nat.mul_le_mul_right _ hcc
            | none =>
              have htop_gen := genGroup_topGens_eq hVnode hreds hAaut
              have htrans_top : ∀ i j : Fin d, ∃ σ ∈ genGroup (reds.map (topPermOfTree cs)), σ i = j := by
                intro i j; obtain ⟨g, hg, hij⟩ := htrans i j
                exact ⟨topPermOfTree cs g, (htop_gen _).2 ⟨g, hg, rfl⟩, hij⟩
              have hPrim := isPreprimitive_of_findBlockSystemP_none hd2 htrans_top hBS
              have hord_eq : (groupOrderP d (reds.map (topPermOfTree cs))).run O =
                  Nat.card (genGroup (reds.map (topPermOfTree cs))) := run_groupOrderP O _ _
              have hcost_ord : (groupOrderP d (reds.map (topPermOfTree cs))).cost O ≤ C_o X :=
                (hKo d _).trans (Nat.mul_le_mul_left Ko (Nat.pow_le_pow_left
                  (by rw [List.length_map]; have := Nat.mul_le_mul hnX hnX; dsimp only [n, d, X] at *; omega) Ko))
              rw [Prog.cost_bind]
              by_cases hcaseII : (decide (d ≤ 4) ||
                  decide (2 * (groupOrderP d (reds.map (topPermOfTree cs))).run O < d.factorial)) = true
              · rw [ite_eq_left hcaseII, ← Nat.add_assoc, ← Nat.add_assoc]
                have hCII : d ≤ 4 ∨ 2 * Nat.card (genGroup (reds.map (topPermOfTree cs))) < d.factorial := by
                  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, hord_eq] at hcaseII; exact hcaseII
                have hloc : (simsReduceP aGens).cost O +
                    (findBlockSystemP d (reds.map (topPermOfTree cs))).cost O +
                    (groupOrderP d (reds.map (topPermOfTree cs))).cost O +
                    C_a X + d * C_cb X + C_bp X + C_horner X + C_cb X ≤ C_step := by
                  have h1 : d * C_cb X + C_cb X ≤ (X + 2) * C_cb X := by
                    have hmul : (d + 1) * C_cb X = d * C_cb X + C_cb X := by ring
                    have := Nat.mul_le_mul_right (C_cb X) (show d + 1 ≤ X + 2 by omega)
                    omega
                  have h2 : C_s X + C_b X + C_o X + C_a X + (X + 2) * C_cb X + C_bp X + C_horner X ≤ G X := by
                    dsimp only [G]; omega
                  omega
                exact cost_caseII_step hO hPS hg hn hr₀_le hKa hKsp le_rfl le_rfl
                  (fun gens T' h1 h2 h3 h4 h5 h6 h7 => ih gens T' h1 h2 h3 h4 h5 h6 h7)
                  hVnode hch hnd hd2 hT_r0 hreds hreds_len hAG hAaut htrans hPrim hCII hM hfuel hcost_bp hcomb_all hloc
              · rw [ite_eq_right hcaseII, ← Nat.add_assoc, ← Nat.add_assoc]
                have hnotCII : ¬ (d ≤ 4 ∨ 2 * Nat.card (genGroup (reds.map (topPermOfTree cs))) < d.factorial) := by
                  intro h; apply hcaseII
                  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, hord_eq]; exact h
                have hd5 : 5 ≤ d := by omega
                have hGiant : d.factorial ≤ 2 * Nat.card (genGroup (reds.map (topPermOfTree cs))) := by omega
                have hloc : (simsReduceP aGens).cost O +
                    (findBlockSystemP d (reds.map (topPermOfTree cs))).cost O +
                    (groupOrderP d (reds.map (topPermOfTree cs))).cost O +
                    2 * C_a X + (C_sc X + C_a X + 2 * C_bp X + C_mu X + C_tW X + 2 * C_cb X) ≤ C_step := by
                  have h1 : 2 * C_cb X ≤ (X + 2) * C_cb X := Nat.mul_le_mul_right _ (by omega)
                  have h2 : C_s X + C_b X + C_o X + 3 * C_a X + C_sc X + 2 * C_bp X +
                      (X + 2) * C_cb X + C_mu X + C_tW X ≤ G X := by
                    dsimp only [G]; omega
                  omega
                exact cost_caseIII_step hO hPS hg hn hr₀_pos hr₀_le hKa hKsc hKsp le_rfl le_rfl le_rfl le_rfl
                  (fun gens T' h1 h2 h3 h4 h5 h6 h7 => ih gens T' h1 h2 h3 h4 h5 h6 h7)
                  hVnode hch hnd hd2 hd5 (by omega) hT_r0 hreds hreds_len hAG hAaut htrans hGiant hM hfuel
                  hcost_bp hcomb_all hloc

/-- **Main single-exponential cost bound for `giantCoreRecP`**:
`(giantCoreRecP fuel f a M aGens T).cost O ≤ 2 ^ (2 * T.leaves.length + potLog A T) * K * (giantCoreScale f a M + 2) ^ K`. -/
theorem giantCoreRecP_cost (hO : Level0Spec O) (hA : AnsSizeBound O) (hPS : PraegerSaxl1980) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f) (M fuel : ℕ)
      (aGens : List (Perm (Fin f.natDegree))) (T : RootTree f.natDegree),
      GoodInput f a ℓ → 0 < f.natDegree →
      genGroup aGens ≤ GalLab f ℓ → T.Valid → InAutTree (genGroup aGens) T →
      aGens.length ≤ f.natDegree * f.natDegree →
      (genGroup aGens).relIndex (GalLab f ℓ) * treePotential (genGroup aGens) T ≤ M →
      fuelMeasure (genGroup aGens) T ≤ fuel →
      (giantCoreRecP fuel f a M aGens T).cost O ≤
        2 ^ (2 * T.leaves.length + potLog (genGroup aGens) T) * (K * (giantCoreScale f a M + 2) ^ K) := by
  obtain ⟨K, hK⟩ := giantCoreRecP_cost_on (O := O) hO hA hPS
  refine ⟨K, fun f a ℓ M fuel aGens T hg hn hAG hV hAaut haLen hM hfuel => ?_⟩
  have hT_n : T.leaves.length ≤ f.natDegree := by
    have := (RootTree.leaves_nodup_of_valid hV).length_le_card
    simpa [Fintype.card_fin] using this
  exact hK f a ℓ M f.natDegree fuel aGens T hg hn hn le_rfl hAG hV hAaut haLen hM hfuel hT_n

end GiantCoreRecCost

end GaloisGroups.E2E.Primitive
