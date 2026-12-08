import GaloisGroups.E2E.Primitive.WreathLift.Case2Sub2aSubst

/-!
# Coset-Invariant Horner / Product SLPs and Pigeonhole Separators (`Case2Sub2aHelpers`)

`hornerCoordSLP`, `betaProdSLP`, `findBetaSepParamsP`: left-coset invariants `β_{c, M, h}` and the
pigeonhole separation finder over `Q = cosetReps H0_els M_els`. The theta and transversal layers
(`thetaBlockSLP`, `findThetaSepP`, `thetaTransversalSLP`, `findTransversalSepP`) are in `Case2Sub2aHelpers2`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Polynomial Finset BigOperators IntermediateField
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Coset-Invariant Horner / Product SLPs and Pigeonhole Separators -/

section BetaAndThetaSLPs

/-- Total `slpMeasure` across all coordinate SLPs `coord : Fin l → Fin m → SLP n`. -/
def allFibMeasures {n l m : ℕ} (coord : Fin l → Fin m → SLP n) : ℕ :=
  ((List.finRange l).flatMap fun c => (List.finRange m).map fun j => slpMeasure (coord c j)).sum

/-- Total `slpMeasure` across all top-block SLPs `topSLP : Fin l → SLP n`. -/
def sumTopMeasures {n l : ℕ} (topSLP : Fin l → SLP n) : ℕ :=
  ((List.finRange l).map fun c => slpMeasure (topSLP c)).sum

private lemma perm_fib_measure_le {n l m : ℕ} (coord : Fin l → Fin m → SLP n)
    (c : Fin l) (h : Perm (Fin m)) :
    (((List.finRange m).map fun j => coord c (h j)).map slpMeasure).sum ≤ allFibMeasures coord := by
  have h1 : (((List.finRange m).map fun j => coord c (h j)).map slpMeasure).sum =
      ∑ j : Fin m, slpMeasure (coord c (h j)) := by
    rw [List.map_map, Function.comp_def, ← List.ofFn_eq_map, List.sum_ofFn]
  have h2 : ∑ j : Fin m, slpMeasure (coord c (h j)) = ∑ j : Fin m, slpMeasure (coord c j) :=
    Fintype.sum_equiv h _ (fun j => slpMeasure (coord c j)) fun _ => rfl
  have h3 : ∑ j : Fin m, slpMeasure (coord c j) =
      ((List.finRange m).map fun j => slpMeasure (coord c j)).sum := by
    rw [← List.ofFn_eq_map, List.sum_ofFn]
  have h4 : ((List.finRange m).map fun j => slpMeasure (coord c j)).sum ≤ allFibMeasures coord := by
    unfold allFibMeasures
    have hmem : (List.finRange m).map (fun j => slpMeasure (coord c j)) ∈
        (List.finRange l).map (fun c' => (List.finRange m).map fun j => slpMeasure (coord c' j)) :=
      List.mem_map.2 ⟨c, List.mem_finRange c, rfl⟩
    rw [List.flatMap_def, List.sum_flatten]
    exact List.le_sum_of_mem (List.mem_map.2 ⟨_, hmem, rfl⟩)
  omega

/-- Fiber Horner SLP `∑_{j} sepT^j · coord c (h j)` combining all coordinates of block `c`. -/
def hornerCoordSLP (n : ℕ) (sepT : ℤ) {l m : ℕ}
    (coord : Fin l → Fin m → SLP n) (c : Fin l) (h : Perm (Fin m)) : SLP n :=
  hornerSanSLP sepT ((List.finRange m).map fun j => coord c (h j))

theorem hornerCoordSLP_wf (n : ℕ) (sepT : ℤ) {l m : ℕ}
    (coord : Fin l → Fin m → SLP n) (c : Fin l) (h : Perm (Fin m)) :
    (hornerCoordSLP n sepT coord c h).WellFormed :=
  hornerSanSLP_wf sepT _

theorem hornerCoordSLP_eval {n l m : ℕ} (sepT : ℤ) {R : Type*} [CommRing R]
    (x : Fin n → R) (coord : Fin l → Fin m → SLP n) (c : Fin l) (h : Perm (Fin m)) :
    (hornerCoordSLP n sepT coord c h).eval x =
      ∑ j : Fin m, (sepT : R) ^ j.1 * (coord c (h j)).eval x := by
  rw [hornerCoordSLP, hornerSanSLP_eval]
  refine Finset.sum_equiv (finCongr (by simp)) (fun _ => by simp) fun j _ => ?_
  simp only [finCongr_apply, Fin.getElem_fin, List.getElem_map, List.getElem_finRange,
    Fin.val_cast]
  rfl

theorem hornerCoordSLP_relabel {f : ℤ[X]} (ℓ : Labelling f) (sepT : ℤ) {l m : ℕ}
    (coord : Fin l → Fin m → SLP f.natDegree)
    {w : Wr m l} {π : Perm (Fin f.natDegree)}
    (hact : ∀ c j, slpVal ℓ ((coord c j).relabel π) = slpVal ℓ (coord (w.right c) (w.left (w.right c) j)))
    (c : Fin l) (h : Perm (Fin m)) :
    slpVal ℓ ((hornerCoordSLP f.natDegree sepT coord c h).relabel π) =
      slpVal ℓ (hornerCoordSLP f.natDegree sepT coord (w.right c) (w.left (w.right c) * h)) := by
  simp only [slpVal, SLP.eval_relabel]
  rw [hornerCoordSLP_eval, hornerCoordSLP_eval]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Equiv.Perm.mul_apply]
  have hcj := hact c (h j)
  simp only [slpVal, SLP.eval_relabel] at hcj
  rw [hcj]

theorem hornerCoordSLP_measure_le (n : ℕ) (sepT : ℤ) {l m : ℕ}
    (coord : Fin l → Fin m → SLP n) (c : Fin l) (h : Perm (Fin m)) :
    slpMeasure (hornerCoordSLP n sepT coord c h) ≤
      3 * allFibMeasures coord + (bitLen sepT + 9) * m + 5 := by
  unfold hornerCoordSLP
  have hm := hornerSanSLP_measure_le sepT ((List.finRange m).map fun j => coord c (h j))
  have h1 := perm_fib_measure_le coord c h
  have h2 : (((List.finRange m).map fun j => coord c (h j)).map SLP.size).sum ≤
      (((List.finRange m).map fun j => coord c (h j)).map slpMeasure).sum :=
    List.sum_le_sum fun _ _ => by unfold slpMeasure; omega
  have hlen : ((List.finRange m).map fun j => coord c (h j)).length = m := by simp
  rw [hlen] at hm
  omega

/-- Left-coset product `β_{c, M, h} = ∏_{σ ∈ M} (t - y_{c, h * σ})`. -/
def betaProdSLP (n : ℕ) {l m : ℕ} (coord : Fin l → Fin m → SLP n) (sepT : ℤ)
    (M_els : List (Perm (Fin m))) (t : ℤ) (c : Fin l) (h : Perm (Fin m)) : SLP n :=
  prodShiftSLP n t (M_els.map fun σ => hornerCoordSLP n sepT coord c (h * σ))

theorem betaProdSLP_wf (n : ℕ) {l m : ℕ} (coord : Fin l → Fin m → SLP n) (sepT : ℤ)
    (M_els : List (Perm (Fin m))) (t : ℤ) (c : Fin l) (h : Perm (Fin m)) :
    (betaProdSLP n coord sepT M_els t c h).WellFormed :=
  (prodShiftSLP_spec.{0} n t _ fun z hz => by
    obtain ⟨σ, -, rfl⟩ := List.mem_map.1 hz; exact hornerCoordSLP_wf _ _ _ _ _).1

theorem betaProdSLP_eval {n l m : ℕ} (coord : Fin l → Fin m → SLP n) (sepT : ℤ)
    (M_els : List (Perm (Fin m))) (t : ℤ) {R : Type*} [CommRing R] (x : Fin n → R)
    (c : Fin l) (h : Perm (Fin m)) :
    (betaProdSLP n coord sepT M_els t c h).eval x =
      (M_els.map fun σ => (t : R) - (hornerCoordSLP n sepT coord c (h * σ)).eval x).prod := by
  have hs := (prodShiftSLP_spec n t
    (M_els.map fun σ => hornerCoordSLP n sepT coord c (h * σ))
    fun z hz => by obtain ⟨σ, -, rfl⟩ := List.mem_map.1 hz; exact hornerCoordSLP_wf _ _ _ _ _).2.1 x
  rw [betaProdSLP, hs, List.map_map]
  rfl

theorem betaProdSLP_coset_eq {f : ℤ[X]} (ℓ : Labelling f) {l m : ℕ}
    (coord : Fin l → Fin m → SLP f.natDegree) (sepT : ℤ)
    {H0_els M_els : List (Perm (Fin m))} (hM : ExplicitSubgroup H0_els M_els)
    (t : ℤ) (c : Fin l) (h u : Perm (Fin m)) (hu : u ∈ M_els) :
    slpVal ℓ (betaProdSLP f.natDegree coord sepT M_els t c (h * u)) =
      slpVal ℓ (betaProdSLP f.natDegree coord sepT M_els t c h) := by
  simp only [slpVal]
  rw [betaProdSLP_eval, betaProdSLP_eval]
  have hnd : M_els.Nodup := hM.1
  rw [← List.prod_toFinset _ hnd, ← List.prod_toFinset _ hnd]
  refine Finset.prod_bij (fun σ _ => u * σ)
    (fun σ hσ => List.mem_toFinset.2 ((hM.2.2.2 _ hu _ (List.mem_toFinset.1 hσ)).1))
    (fun _ _ _ _ heq => mul_left_cancel heq)
    (fun τ hτ => ⟨u⁻¹ * τ, List.mem_toFinset.2
      ((hM.2.2.2 _ (hM.2.2.2 _ hu _ hu).2 _ (List.mem_toFinset.1 hτ)).1), by group⟩)
    (fun σ _ => by rw [mul_assoc])

theorem betaProdSLP_cosetRep_eq {f : ℤ[X]} (ℓ : Labelling f) {l m : ℕ}
    (coord : Fin l → Fin m → SLP f.natDegree) (sepT : ℤ)
    {H0_els M_els : List (Perm (Fin m))} (hH : ExplicitSubgroup H0_els H0_els)
    (hM : ExplicitSubgroup H0_els M_els) (t : ℤ) (c : Fin l) {h : Perm (Fin m)} (hh : h ∈ H0_els) :
    slpVal ℓ (betaProdSLP f.natDegree coord sepT M_els t c h) =
      slpVal ℓ (betaProdSLP f.natDegree coord sepT M_els t c (cosetRep H0_els M_els h)) := by
  set q := cosetRep H0_els M_els h
  have hu : q⁻¹ * h ∈ M_els := cosetRep_inv_mul_mem hM hh
  have hq : h = q * (q⁻¹ * h) := by group
  conv_lhs => rw [hq]
  exact betaProdSLP_coset_eq ℓ coord sepT hM t c q (q⁻¹ * h) hu

theorem betaProdSLP_relabel {f : ℤ[X]} (ℓ : Labelling f) {l m : ℕ}
    (coord : Fin l → Fin m → SLP f.natDegree) (sepT : ℤ)
    (M_els : List (Perm (Fin m))) (t : ℤ)
    {w : Wr m l} {π : Perm (Fin f.natDegree)}
    (hact : ∀ c j, slpVal ℓ ((coord c j).relabel π) = slpVal ℓ (coord (w.right c) (w.left (w.right c) j)))
    (c : Fin l) (h : Perm (Fin m)) :
    slpVal ℓ ((betaProdSLP f.natDegree coord sepT M_els t c h).relabel π) =
      slpVal ℓ (betaProdSLP f.natDegree coord sepT M_els t (w.right c) (w.left (w.right c) * h)) := by
  simp only [slpVal, SLP.eval_relabel]
  rw [betaProdSLP_eval, betaProdSLP_eval]
  congr 1
  refine List.map_congr_left fun σ _ => ?_
  have hr := hornerCoordSLP_relabel ℓ sepT coord hact c (h * σ)
  simp only [slpVal, SLP.eval_relabel, mul_assoc] at hr ⊢
  rw [hr]

theorem betaProdSLP_measure_le (n : ℕ) {l m : ℕ} (coord : Fin l → Fin m → SLP n) (sepT : ℤ)
    (M_els : List (Perm (Fin m))) (t : ℤ) (c : Fin l) (h : Perm (Fin m)) :
    slpMeasure (betaProdSLP n coord sepT M_els t c h) ≤
      2 * M_els.length * (3 * allFibMeasures coord + (bitLen sepT + 9) * m + 7) +
        bitLen t + bitLen 1 + 3 := by
  set zs := M_els.map fun σ => hornerCoordSLP n sepT coord c (h * σ)
  have hW : ∀ z ∈ zs, z.WellFormed := fun z hz => by
    obtain ⟨σ, -, rfl⟩ := List.mem_map.1 hz; exact hornerCoordSLP_wf _ _ _ _ _
  have hps := prodShiftSLP_spec.{0} n t zs hW
  set B_h := 3 * allFibMeasures coord + (bitLen sepT + 9) * m + 5
  have hz_meas : ∀ z ∈ zs, slpMeasure z ≤ B_h := fun z hz => by
    obtain ⟨σ, -, rfl⟩ := List.mem_map.1 hz
    exact hornerCoordSLP_measure_le n sepT coord c (h * σ)
  have hdeg_sum : (zs.map fun z => max z.deg 1 + 1).sum ≤ M_els.length * (B_h + 2) := by
    have hle : (zs.map fun z => max z.deg 1 + 1).sum ≤ (zs.map fun _ => B_h + 2).sum :=
      List.sum_le_sum fun z hz => by
        have := hz_meas z hz; unfold slpMeasure at this; omega
    simpa [zs, List.map_map, Function.comp_def, List.map_const', List.sum_replicate, smul_eq_mul] using hle
  have hsize_sum : (zs.map fun z => z.size + 2).sum ≤ M_els.length * (B_h + 2) := by
    have hle : (zs.map fun z => z.size + 2).sum ≤ (zs.map fun _ => B_h + 2).sum :=
      List.sum_le_sum fun z hz => by
        have := hz_meas z hz; unfold slpMeasure at this; omega
    simpa [zs, List.map_map, Function.comp_def, List.map_const', List.sum_replicate, smul_eq_mul] using hle
  change (prodShiftSLP n t zs).size + (prodShiftSLP n t zs).deg ≤ _
  have h1 := hps.2.2.2.1
  have h2 := hps.2.2.2.2
  have hB : 2 * M_els.length * (3 * allFibMeasures coord + (bitLen sepT + 9) * m + 7) =
      M_els.length * (B_h + 2) + M_els.length * (B_h + 2) := by
    simp only [B_h]; ring
  rw [h2]
  omega

/-- Shared pigeonhole lemma: if a finite family of nonzero polynomials `P i : ℂ[X]` of degree `≤ D`
satisfies `pairs.card * D < B + 1`, some integer `0 ≤ k ≤ B` is a non-root of every `P i`. -/
lemma exists_nat_not_isRoot_family {ι : Type*} [DecidableEq ι] (pairs : Finset ι)
    (P : ι → ℂ[X]) (D B : ℕ)
    (hne : ∀ i ∈ pairs, P i ≠ 0)
    (hdeg : ∀ i ∈ pairs, (P i).natDegree ≤ D)
    (hcard : pairs.card * D < B + 1) :
    ∃ k : ℕ, k ≤ B ∧ ∀ i ∈ pairs, ¬ (P i).IsRoot (k : ℂ) := by
  classical
  let bad : Finset ℕ := pairs.biUnion fun i =>
    (Finset.range (B + 1)).filter fun k : ℕ => (P i).IsRoot (k : ℂ)
  have hbad_i : ∀ i ∈ pairs,
      ((Finset.range (B + 1)).filter fun k : ℕ => (P i).IsRoot (k : ℂ)).card ≤ D := by
    intro i hi
    let S := (Finset.range (B + 1)).filter fun k : ℕ => (P i).IsRoot (k : ℂ)
    have hinj : Set.InjOn (fun k : ℕ => (k : ℂ)) S := fun x _ y _ h => Nat.cast_injective h
    have hsub : S.image (fun k : ℕ => (k : ℂ)) ⊆ (P i).roots.toFinset := by
      intro z hz
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
      exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots (hne i hi)).2 (Finset.mem_filter.1 hk).2)
    have hc1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj] at hc1
    exact hc1.trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (hdeg i hi)))
  have hbad_le : bad.card ≤ pairs.card * D :=
    (Finset.card_biUnion_le).trans ((Finset.sum_le_sum hbad_i).trans_eq (by simp))
  have hlt : bad.card < (Finset.range (B + 1)).card := by rw [Finset.card_range]; omega
  obtain ⟨k, hk_range, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨k, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk_range), fun i hi hroot => ?_⟩
  exact hk_not (Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_filter.2 ⟨hk_range, hroot⟩⟩)

/-- Upper `slpΔ` bound for `betaProdSLP` parameters up to `bound`. -/
def betaProdDeltaBound {n l m : ℕ} (coord : Fin l → Fin m → SLP n) (sepT : ℤ)
    (M_els : List (Perm (Fin m))) (bound : ℕ) : ℕ :=
  let meas := 2 * M_els.length * (3 * allFibMeasures coord + (bitLen sepT + 9) * m + 7) +
    bitLen (bound : ℤ) + bitLen 1 + 3
  (meas + 1) ^ 2 * (meas + 1) + 1

private lemma betaProdSLP_delta_le {n l m : ℕ} (coord : Fin l → Fin m → SLP n) (sepT : ℤ)
    (M_els : List (Perm (Fin m))) {bound : ℕ} {t : ℤ} (ht0 : 0 ≤ t) (ht_le : t ≤ bound)
    (c : Fin l) (h : Perm (Fin m)) :
    slpΔ (betaProdSLP n coord sepT M_els t c h) ≤ betaProdDeltaBound coord sepT M_els bound := by
  have hm := betaProdSLP_measure_le n coord sepT M_els t c h
  have hb : bitLen t ≤ bitLen (bound : ℤ) := bitLen_mono_nonneg ht0 ht_le
  set meas := 2 * M_els.length * (3 * allFibMeasures coord + (bitLen sepT + 9) * m + 7) +
    bitLen (bound : ℤ) + bitLen 1 + 3
  have hm' : slpMeasure (betaProdSLP n coord sepT M_els t c h) ≤ meas := by omega
  unfold slpMeasure at hm'
  unfold slpΔ
  calc ((betaProdSLP n coord sepT M_els t c h).size + 1) ^ 2 *
        ((betaProdSLP n coord sepT M_els t c h).deg + 1) + 1
      ≤ (meas + 1) ^ 2 * (meas + 1) + 1 :=
        Nat.succ_le_succ (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega))
    _ = betaProdDeltaBound coord sepT M_els bound := rfl

/-- Find `t ≥ 0` separating left-coset products `betaProdSLP ... t c q` within every block `c : Fin l`. -/
def findBetaSepParamsP (f : ℤ[X]) (a : List (ℚ × ℚ)) {l m : ℕ}
    (coord : Fin l → Fin m → SLP f.natDegree) (sepT : ℤ)
    (H0_els M_els : List (Perm (Fin m))) : GProg ℤ :=
  let Q := cosetReps H0_els M_els
  let bound := l * H0_els.length ^ 3
  let Δ_beta := betaProdDeltaBound coord sepT M_els bound
  findSepIntP 0 bound fun t =>
    progAllM (fun c => sepBoundedSLPsP f a (l * H0_els.length) Δ_beta
      (Q.map fun q => betaProdSLP f.natDegree coord sepT M_els t c q)) (List.finRange l)

#assert_computable GaloisGroups.E2E.Primitive.findBetaSepParamsP

private lemma beta_sepBounded_hyps {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {l m : ℕ} {topSLP : Fin l → SLP f.natDegree} {coord : Fin l → Fin m → SLP f.natDegree}
    {baseNF : Fin l → NFData} {topGens : List (Perm (Fin l))} {baseCap : ℕ} {G : Subgroup (Wr m l)}
    {H0_els M_els : List (Perm (Fin m))}
    (hc : Case2CoreHyp a ℓ topSLP coord baseNF topGens baseCap G)
    (hG_fib : ∀ w ∈ G, ∀ c : Fin l, w.left c ∈ H0_els)
    (hH : ExplicitSubgroup H0_els H0_els) (hM : ExplicitSubgroup H0_els M_els)
    {sepT : ℤ} (c₀ : Fin l) {bound : ℕ} {t : ℤ} (ht0 : 0 ≤ t) (ht_le : t ≤ bound) :
    let Q := cosetReps H0_els M_els
    let Δ_beta := betaProdDeltaBound coord sepT M_els bound
    let Eset : Finset ℂ := Finset.univ.image fun p : Fin l × Fin Q.length =>
      slpVal ℓ (betaProdSLP f.natDegree coord sepT M_els t p.1 Q[p.2])
    let Es := Q.map fun q => betaProdSLP f.natDegree coord sepT M_els t c₀ q
    (∀ e ∈ Eset, e ∈ rootField (fQ f) ℂ) ∧
    (∀ e ∈ Eset, IsIntegral ℤ e) ∧
    (∀ σ : rootField (fQ f) ℂ ≃ₐ[ℚ] rootField (fQ f) ℂ,
      ∀ x : rootField (fQ f) ℂ, (x : ℂ) ∈ Eset → (σ x : ℂ) ∈ Eset) ∧
    Eset.card ≤ l * H0_els.length + 1 ∧
    (∀ e ∈ Eset, ‖e‖ ≤ (2 : ℝ) ^ (max Δ_beta ((Es.map slpΔ).foldr max 1) * (polySize f + 2))) ∧
    (∀ E ∈ Es, slpVal ℓ E ∈ Eset) := by
  intro Q Δ_beta Eset Es
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he; obtain ⟨⟨c, idx⟩, -, rfl⟩ := Finset.mem_image.1 he; exact slpVal_mem_rootField ℓ _
  · intro e he; obtain ⟨⟨c, idx⟩, -, rfl⟩ := Finset.mem_image.1 he; exact slpVal_isIntegral hc.hg.1 ℓ _
  · intro σ x hx
    obtain ⟨⟨c, idx⟩, -, hcx⟩ := Finset.mem_image.1 hx
    have hπ_mem : permOfAut (fQ f) ℂ ℓ σ ∈ GalLab f ℓ := permOfAut_mem (fQ f) ℂ ℓ σ
    have hπ_eq : ∀ i : Fin f.natDegree,
        (σ ⟨(ℓ i : ℂ), mem_rootField (fQ f) ℂ (ℓ i).2⟩ : ℂ) = ℓ (permOfAut (fQ f) ℂ ℓ σ i) :=
      fun i => (coe_permOfAut (fQ f) ℂ ℓ σ i).symm
    have hsx : x = ⟨slpVal ℓ (betaProdSLP f.natDegree coord sepT M_els t c Q[idx]),
        slpVal_mem_rootField ℓ _⟩ := Subtype.ext hcx.symm
    rw [hsx, aut_apply_slpVal ℓ σ hπ_eq]
    obtain ⟨w, hwG, -, hw_coord⟩ := hc.hG_back _ hπ_mem
    have hact : ∀ c' j', slpVal ℓ ((coord c' j').relabel (permOfAut (fQ f) ℂ ℓ σ)) =
        slpVal ℓ (coord (w.right c') (w.left (w.right c') j')) := hw_coord
    rw [betaProdSLP_relabel ℓ coord sepT M_els t hact c Q[idx]]
    have hmem_H0 : w.left (w.right c) * Q[idx] ∈ H0_els :=
      (hH.2.2.2 _ (hG_fib w hwG (w.right c)) _ (cosetReps_mem_H0 hH (List.getElem_mem idx.isLt))).1
    rw [betaProdSLP_cosetRep_eq ℓ coord sepT hH hM t (w.right c) hmem_H0]
    obtain ⟨idx', hidx'_lt, hidx'_eq⟩ :=
      List.mem_iff_getElem.1 (cosetRep_mem_cosetReps H0_els M_els hmem_H0)
    have hfin : slpVal ℓ (betaProdSLP f.natDegree coord sepT M_els t (w.right c)
          (cosetRep H0_els M_els (w.left (w.right c) * Q[idx]))) =
        slpVal ℓ (betaProdSLP f.natDegree coord sepT M_els t (w.right c) Q[idx']) :=
      congrArg (fun q => slpVal ℓ (betaProdSLP f.natDegree coord sepT M_els t (w.right c) q)) hidx'_eq.symm
    rw [hfin]
    exact Finset.mem_image.2 ⟨(w.right c, ⟨idx', hidx'_lt⟩), Finset.mem_univ _, rfl⟩
  · calc Eset.card ≤ (Finset.univ : Finset (Fin l × Fin Q.length)).card := Finset.card_image_le
      _ = l * Q.length := by simp
      _ ≤ l * H0_els.length + 1 :=
          Nat.le_succ_of_le (Nat.mul_le_mul_left l (cosetReps_length_le H0_els M_els))
  · intro e he; obtain ⟨⟨c, idx⟩, -, rfl⟩ := Finset.mem_image.1 he
    have hΔ := (betaProdSLP_delta_le coord sepT M_els ht0 ht_le c Q[idx]).trans
      (le_max_left Δ_beta ((Es.map slpΔ).foldr max 1))
    exact (slp_val_le _ (fun k => (ℓ k : ℂ)) (fun k => norm_root_le hc.hg.1 (ℓ k).2)).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hΔ))
  · intro E hE; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hE
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hq
    exact Finset.mem_image.2 ⟨(c₀, ⟨idx, hidx⟩), Finset.mem_univ _, rfl⟩

theorem findBetaSepParamsP_spec {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {l m : ℕ} {topSLP : Fin l → SLP f.natDegree} {coord : Fin l → Fin m → SLP f.natDegree}
    {baseNF : Fin l → NFData} {topGens : List (Perm (Fin l))} {baseCap : ℕ} {G : Subgroup (Wr m l)}
    (hc : Case2CoreHyp a ℓ topSLP coord baseNF topGens baseCap G)
    {sepT : ℤ} {H0_els M_els : List (Perm (Fin m))}
    (hG_fib : ∀ w ∈ G, ∀ c : Fin l, w.left c ∈ H0_els)
    (hH : ExplicitSubgroup H0_els H0_els) (hM : ExplicitSubgroup H0_els M_els)
    (hsep_y : ∀ c : Fin l, ∀ h₁ h₂ : Perm (Fin m), h₁ ∈ H0_els → h₂ ∈ H0_els → h₁ ≠ h₂ →
      slpVal ℓ (hornerCoordSLP f.natDegree sepT coord c h₁) ≠
      slpVal ℓ (hornerCoordSLP f.natDegree sepT coord c h₂)) :
    let t := (findBetaSepParamsP f a coord sepT H0_els M_els).run O
    let Q := cosetReps H0_els M_els
    0 ≤ t ∧ t ≤ ((l * H0_els.length ^ 3 : ℕ) : ℤ) ∧
    ∀ c : Fin l, ∀ q₁ q₂ : Perm (Fin m), q₁ ∈ Q → q₂ ∈ Q → q₁ ≠ q₂ →
      slpVal ℓ (betaProdSLP f.natDegree coord sepT M_els t c q₁) ≠
      slpVal ℓ (betaProdSLP f.natDegree coord sepT M_els t c q₂) := by
  classical
  set Q := cosetReps H0_els M_els
  set bound := l * H0_els.length ^ 3
  set Δ_beta := betaProdDeltaBound coord sepT M_els bound
  have hQ_pos : 0 < Q.length := cosetReps_pos hH hM
  have hM_pos : 0 < M_els.length := List.length_pos_of_mem hM.2.2.1
  have hM_le_H0 : M_els.length ≤ H0_els.length := by
    have hsub : M_els.toFinset ⊆ H0_els.toFinset := fun x hx =>
      List.mem_toFinset.2 (hM.2.1 _ (List.mem_toFinset.1 hx))
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hM.1] at hcard
    exact hcard.trans (List.toFinset_card_le H0_els)
  have hQ_le_H0 : Q.length ≤ H0_els.length := cosetReps_length_le H0_els M_els
  have hex : ∃ k : ℕ, k ≤ bound ∧
      ((progAllM (fun c => sepBoundedSLPsP f a (l * H0_els.length) Δ_beta
        (Q.map fun q => betaProdSLP f.natDegree coord sepT M_els (0 + k : ℕ) c q))
        (List.finRange l)).run O = true) := by
    let Pdiff : Fin l × Fin Q.length × Fin Q.length → ℂ[X] := fun p =>
      (M_els.map fun σ => X - C (slpVal ℓ (hornerCoordSLP f.natDegree sepT coord p.1 (Q[p.2.1] * σ)))).prod -
      (M_els.map fun σ => X - C (slpVal ℓ (hornerCoordSLP f.natDegree sepT coord p.1 (Q[p.2.2] * σ)))).prod
    let pairs := (Finset.univ : Finset (Fin l × Fin Q.length × Fin Q.length)).filter fun p => p.2.1 ≠ p.2.2
    have hne : ∀ p ∈ pairs, Pdiff p ≠ 0 := by
      intro p hp h0
      have hpne : p.2.1 ≠ p.2.2 := (Finset.mem_filter.1 hp).2
      set c := p.1
      set q₁ := Q[p.2.1]
      set q₂ := Q[p.2.2]
      have hq₁_mem : q₁ ∈ H0_els := cosetReps_mem_H0 hH (List.getElem_mem p.2.1.isLt)
      have hq₂_mem : q₂ ∈ H0_els := cosetReps_mem_H0 hH (List.getElem_mem p.2.2.isLt)
      set y₁ := slpVal ℓ (hornerCoordSLP f.natDegree sepT coord c (q₁ * 1))
      have hev1 : Polynomial.eval y₁
          (M_els.map fun σ => X - C (slpVal ℓ (hornerCoordSLP f.natDegree sepT coord c (q₁ * σ)))).prod = 0 := by
        rw [Polynomial.eval_list_prod, List.prod_eq_zero_iff, List.mem_map]
        exact ⟨X - C y₁, List.mem_map.2 ⟨1, hM.2.2.1, rfl⟩, by simp⟩
      have hev2 : Polynomial.eval y₁
          (M_els.map fun σ => X - C (slpVal ℓ (hornerCoordSLP f.natDegree sepT coord c (q₂ * σ)))).prod = 0 := by
        have hsub0 : Polynomial.eval y₁ (M_els.map fun σ => X - C (slpVal ℓ (hornerCoordSLP f.natDegree sepT coord c (q₁ * σ)))).prod -
            Polynomial.eval y₁ (M_els.map fun σ => X - C (slpVal ℓ (hornerCoordSLP f.natDegree sepT coord c (q₂ * σ)))).prod = 0 := by
          have h := congrArg (Polynomial.eval y₁) h0
          simp only [Pdiff, Polynomial.eval_sub, Polynomial.eval_zero] at h
          exact h
        linear_combination hev1 - hsub0
      rw [Polynomial.eval_list_prod, List.prod_eq_zero_iff, List.mem_map] at hev2
      obtain ⟨_, hmem_lin, heq0⟩ := hev2
      rw [List.mem_map] at hmem_lin
      obtain ⟨σ, hσ, rfl⟩ := hmem_lin
      have hy_eq : y₁ = slpVal ℓ (hornerCoordSLP f.natDegree sepT coord c (q₂ * σ)) := by
        simpa [Polynomial.eval_sub, sub_eq_zero] using heq0
      have hperm_eq : q₁ * 1 = q₂ * σ := by
        by_contra hperm_ne
        exact hsep_y c (q₁ * 1) (q₂ * σ)
          ((hH.2.2.2 _ hq₁_mem _ hH.2.2.1).1)
          ((hH.2.2.2 _ hq₂_mem _ (hM.2.1 _ hσ)).1) hperm_ne hy_eq
      have hqdiff : q₁⁻¹ * q₂ ∈ M_els := by
        have hinvσ : σ⁻¹ ∈ M_els := (hM.2.2.2 _ hσ _ hσ).2
        have hqeq : q₁⁻¹ * q₂ = σ⁻¹ := by
          have := congrArg (fun x => q₁⁻¹ * x * σ⁻¹) hperm_eq
          simpa [mul_assoc] using this.symm
        rwa [hqeq]
      have hcreps : q₁ = q₂ := by
        have hi₁ := cosetReps_idem hH hM (List.getElem_mem p.2.1.isLt)
        have hi₂ := cosetReps_idem hH hM (List.getElem_mem p.2.2.isLt)
        have hq : cosetRep H0_els M_els q₁ = cosetRep H0_els M_els q₂ :=
          (cosetRep_eq_iff hM hq₁_mem hq₂_mem).2 hqdiff
        exact hi₁.symm.trans (hq.trans hi₂)
      exact hpne (Fin.ext ((cosetReps_nodup H0_els M_els).getElem_inj_iff.1 hcreps))
    have hdeg : ∀ p ∈ pairs, (Pdiff p).natDegree ≤ M_els.length := fun p _ => by
      have hprod_deg : ∀ g : Perm (Fin m) → ℂ,
          (M_els.map fun σ => X - C (g σ)).prod.natDegree ≤ M_els.length := fun g =>
        (natDegree_list_prod_le _).trans (by
          have : ((M_els.map fun σ => X - C (g σ)).map natDegree).sum = M_els.length := by
            rw [List.map_map]; simp [Function.comp_def]
          omega)
      exact (natDegree_sub_le _ _).trans (max_le (hprod_deg _) (hprod_deg _))
    have hpairs_le : pairs.card ≤ l * (Q.length * Q.length - 1) := by
      let q0 : Fin Q.length := ⟨0, hQ_pos⟩
      have hsub : pairs ⊆ Finset.univ.product ((Finset.univ : Finset (Fin Q.length × Fin Q.length)).filter
          fun x => x.1 ≠ x.2) := by
        intro p hp
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩⟩
      have hc_flt : ((Finset.univ : Finset (Fin Q.length × Fin Q.length)).filter fun x => x.1 ≠ x.2).card ≤
          Q.length * Q.length - 1 := by
        have hss : (Finset.univ : Finset (Fin Q.length × Fin Q.length)).filter (fun x => x.1 ≠ x.2) ⊂
            Finset.univ := Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun heq => by
          have := heq ▸ Finset.mem_univ (q0, q0)
          simp at this⟩
        have hlt := Finset.card_lt_card hss
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hlt
        omega
      calc pairs.card ≤ _ := Finset.card_le_card hsub
        _ = l * ((Finset.univ : Finset (Fin Q.length × Fin Q.length)).filter fun x => x.1 ≠ x.2).card := by
            rw [Finset.product_eq_sprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
        _ ≤ l * (Q.length * Q.length - 1) := Nat.mul_le_mul_left l hc_flt
    have hcard_lt : pairs.card * M_els.length < bound + 1 := by
      have hl1 : 1 ≤ l := hc.hl
      have hq2_1 : 1 ≤ Q.length * Q.length := Nat.mul_pos hQ_pos hQ_pos
      have h1 : l * (Q.length * Q.length - 1) * M_els.length + 1 ≤ l * (Q.length * Q.length) * M_els.length := by
        have hsub : l * (Q.length * Q.length - 1) + l = l * (Q.length * Q.length) := by
          conv_rhs => rw [← Nat.sub_add_cancel hq2_1]
          rw [Nat.mul_add, Nat.mul_one]
        nlinarith only [hl1, hM_pos, hsub]
      have h2 : Q.length * Q.length * M_els.length ≤ H0_els.length ^ 3 := by
        calc Q.length * Q.length * M_els.length
            ≤ H0_els.length * H0_els.length * H0_els.length :=
              Nat.mul_le_mul (Nat.mul_le_mul hQ_le_H0 hQ_le_H0) hM_le_H0
          _ = H0_els.length ^ 3 := by ring
      calc pairs.card * M_els.length ≤ l * (Q.length * Q.length - 1) * M_els.length :=
            Nat.mul_le_mul_right _ hpairs_le
        _ < l * (Q.length * Q.length) * M_els.length := by omega
        _ = l * (Q.length * Q.length * M_els.length) := by ring
        _ ≤ bound := Nat.mul_le_mul_left l h2
        _ < bound + 1 := Nat.lt_succ_self _
    obtain ⟨k, hk_le, hk_nroot⟩ := exists_nat_not_isRoot_family pairs Pdiff M_els.length bound hne hdeg hcard_lt
    refine ⟨k, hk_le, (progAllM_spec O _ _).2 fun c _ => ?_⟩
    rw [show ((0 + k : ℕ) : ℤ) = (k : ℤ) by omega]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      beta_sepBounded_hyps (t := (k : ℤ)) (bound := bound) hc hG_fib hH hM c (by omega) (by exact_mod_cast hk_le)
    rw [sepBoundedSLPsP_spec hO hc.hg h1 h2 h3 h4 h5 h6]
    intro i₁ i₂ hne_i heq
    have hi₁ : i₁.1 < Q.length := by simpa using i₁.isLt
    have hi₂ : i₂.1 < Q.length := by simpa using i₂.isLt
    have hmem_p : (c, (⟨i₁.1, hi₁⟩, ⟨i₂.1, hi₂⟩)) ∈ pairs :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hne_i (Fin.ext (by simpa using congrArg Fin.val h))⟩
    apply hk_nroot _ hmem_p
    change Polynomial.eval (k : ℂ) (Pdiff _) = 0
    simp only [Pdiff, Polynomial.eval_sub, Polynomial.eval_list_prod, List.map_map,
      Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hval1 := heq
    simp only [Fin.getElem_fin, List.getElem_map] at hval1
    have hv1 : slpVal ℓ (betaProdSLP f.natDegree coord sepT M_els (k : ℤ) c Q[i₁.1]) =
        (M_els.map fun σ => (k : ℂ) - slpVal ℓ (hornerCoordSLP f.natDegree sepT coord c (Q[i₁.1] * σ))).prod := by
      simpa [slpVal] using betaProdSLP_eval coord sepT M_els (k : ℤ) (fun j => (ℓ j : ℂ)) c Q[i₁.1]
    have hv2 : slpVal ℓ (betaProdSLP f.natDegree coord sepT M_els (k : ℤ) c Q[i₂.1]) =
        (M_els.map fun σ => (k : ℂ) - slpVal ℓ (hornerCoordSLP f.natDegree sepT coord c (Q[i₂.1] * σ))).prod := by
      simpa [slpVal] using betaProdSLP_eval coord sepT M_els (k : ℤ) (fun j => (ℓ j : ℂ)) c Q[i₂.1]
    rw [show (Q[(⟨i₁.1, hi₁⟩ : Fin Q.length)] : Perm (Fin m)) = Q[i₁.1] from rfl,
      show (Q[(⟨i₂.1, hi₂⟩ : Fin Q.length)] : Perm (Fin m)) = Q[i₂.1] from rfl, ← hv1, ← hv2, sub_eq_zero]
    exact hval1
  have hspec := findSepIntP_spec O 0 bound (fun t : ℤ => progAllM (fun c => sepBoundedSLPsP f a (l * H0_els.length) Δ_beta
    (Q.map fun q => betaProdSLP f.natDegree coord sepT M_els t c q)) (List.finRange l)) hex
  set t := (findBetaSepParamsP f a coord sepT H0_els M_els).run O
  have ht0 : 0 ≤ t := by
    have h := hspec.1
    simp only [Nat.cast_zero] at h
    exact h
  have htle : t ≤ (bound : ℤ) := by
    have h := hspec.2.1
    simp only [Nat.zero_add] at h
    exact h
  refine ⟨ht0, htle, fun c q₁ q₂ hq1 hq2 hne => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := beta_sepBounded_hyps hc hG_fib hH hM c ht0 htle
  have hc_true := (progAllM_spec O _ _).1 hspec.2.2 c (List.mem_finRange c)
  have hall := (sepBoundedSLPsP_spec hO hc.hg h1 h2 h3 h4 h5 h6).1 hc_true
  obtain ⟨i₁, hi1, rfl⟩ := List.mem_iff_getElem.1 hq1
  obtain ⟨i₂, hi2, rfl⟩ := List.mem_iff_getElem.1 hq2
  simpa using hall ⟨i₁, by simpa using hi1⟩ ⟨i₂, by simpa using hi2⟩
    (fun h => hne (by have : i₁ = i₂ := congrArg Fin.val h; subst this; rfl))

theorem cost_findBetaSepParamsP {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) {l m : ℕ}
      (coord : Fin l → Fin m → SLP f.natDegree) (sepT : ℤ)
      (H0_els M_els : List (Perm (Fin m))),
      (findBetaSepParamsP f a coord sepT H0_els M_els).cost O ≤
        K * (inSize f a + l + m + H0_els.length + M_els.length + bitLen sepT +
          allFibMeasures coord + 2) ^ K := by
  obtain ⟨Ks, hKs⟩ := cost_sepBoundedSLPsP hO hA
  refine ⟨2 * Ks * 70000 ^ Ks + 9 * Ks + 6, fun f a l m coord sepT H0_els M_els => ?_⟩
  generalize hN : inSize f a + l + m + H0_els.length + M_els.length + bitLen sepT + allFibMeasures coord + 2 = N
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  set Q := cosetReps H0_els M_els
  set bound := l * H0_els.length ^ 3
  set Δ_beta := betaProdDeltaBound coord sepT M_els bound
  have hQ_len : Q.length ≤ N := (cosetReps_length_le H0_els M_els).trans (by omega)
  have hbound_le : bound ≤ N ^ 4 := by
    have ha : l ≤ N := by omega
    have hb : H0_els.length ≤ N := by omega
    calc l * H0_els.length ^ 3 ≤ N * N ^ 3 := Nat.mul_le_mul ha (Nat.pow_le_pow_left hb 3)
      _ = N ^ 4 := by ring
  have hbit_of_le : ∀ k : ℕ, k ≤ bound → bitLen ((0 + k : ℕ) : ℤ) ≤ 4 * N + 2 := fun k hk => by
    have hlt : k < 2 ^ (4 * N) :=
      lt_of_le_of_lt (hk.trans hbound_le)
        (calc N ^ 4 < (2 ^ N) ^ 4 := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by norm_num)
          _ = 2 ^ (4 * N) := by rw [← pow_mul]; ring_nf)
    have hsz : Nat.size ((0 + k : ℕ) : ℤ).natAbs ≤ 4 * N := by
      simpa using Nat.size_le.2 hlt
    simp only [bitLen]
    omega
  have hbit1 : bitLen (1 : ℤ) ≤ 2 := by simp [bitLen]
  have hA15 : 3 * allFibMeasures coord + (bitLen sepT + 9) * m + 7 ≤ 15 * N ^ 2 := by
    have ha : allFibMeasures coord ≤ N := by omega
    have hb : bitLen sepT + 9 ≤ 6 * N := by omega
    have hc : m ≤ N := by omega
    have hm6 : (bitLen sepT + 9) * m ≤ 6 * N * N := Nat.mul_le_mul hb hc
    have hsq6 : 6 * N * N = 6 * N ^ 2 := by ring
    have hNN : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
    omega
  have hA30 : 2 * M_els.length * (3 * allFibMeasures coord + (bitLen sepT + 9) * m + 7) ≤ 30 * N ^ 3 := by
    have hM : M_els.length ≤ N := by omega
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hM) hA15
    have hsq30 : 2 * N * (15 * N ^ 2) = 30 * N ^ 3 := by ring
    exact hmul.trans hsq30.le
  have hmeas_le : ∀ (k : ℕ) (_hk : k ≤ bound) (c : Fin l) (q : Perm (Fin m)),
      slpMeasure (betaProdSLP f.natDegree coord sepT M_els ((0 + k : ℕ) : ℤ) c q) ≤ 40 * N ^ 3 := by
    intro k hk c q
    have hbm := betaProdSLP_measure_le f.natDegree coord sepT M_els ((0 + k : ℕ) : ℤ) c q
    have hbk := hbit_of_le k hk
    have h1_N3 : 1 ≤ N ^ 3 := Nat.one_le_pow 3 N hN1
    have hN_N3 : N ≤ N ^ 3 := Nat.le_self_pow (by omega) N
    omega
  have hΔ_le : Δ_beta ≤ 69000 * N ^ 9 := by
    have hB0 := hbit_of_le bound le_rfl
    have hm_bound : 2 * M_els.length * (3 * allFibMeasures coord + (bitLen sepT + 9) * m + 7) +
        bitLen (bound : ℤ) + bitLen 1 + 3 + 1 ≤ 41 * N ^ 3 := by
      have h1_N3 : 1 ≤ N ^ 3 := Nat.one_le_pow 3 N hN1
      have hN_N3 : N ≤ N ^ 3 := Nat.le_self_pow (by omega) N
      have hbb : bitLen (bound : ℤ) ≤ 4 * N + 2 := by simpa using hB0
      omega
    have hsq : (2 * M_els.length * (3 * allFibMeasures coord + (bitLen sepT + 9) * m + 7) +
        bitLen (bound : ℤ) + bitLen 1 + 3 + 1) ^ 2 *
        (2 * M_els.length * (3 * allFibMeasures coord + (bitLen sepT + 9) * m + 7) +
          bitLen (bound : ℤ) + bitLen 1 + 3 + 1) ≤ (41 * N ^ 3) ^ 2 * (41 * N ^ 3) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hm_bound 2) hm_bound
    have h41 : (41 * N ^ 3) ^ 2 * (41 * N ^ 3) = 68921 * N ^ 9 := by ring
    have h1_N9 : 1 ≤ N ^ 9 := Nat.one_le_pow 9 N hN1
    change _ ^ 2 * _ + 1 ≤ 69000 * N ^ 9
    omega
  have hStepCost : ∀ k : ℕ, k ≤ bound →
      (progAllM (fun c => sepBoundedSLPsP f a (l * H0_els.length) Δ_beta
        (Q.map fun q => betaProdSLP f.natDegree coord sepT M_els ((0 + k : ℕ) : ℤ) c q))
        (List.finRange l)).cost O ≤ N * (Ks * (70000 * N ^ 9) ^ Ks) := by
    intro k hk
    refine (progAllM_cost O _ (List.finRange l) (Ks * (70000 * N ^ 9) ^ Ks) fun c _ => ?_).trans
      (Nat.mul_le_mul_right _ (by simp; omega))
    set Es := Q.map fun q => betaProdSLP f.natDegree coord sepT M_els ((0 + k : ℕ) : ℤ) c q
    refine (hKs f a (l * H0_els.length) Δ_beta Es).trans (Nat.mul_le_mul_left Ks ?_)
    refine Nat.pow_le_pow_left ?_ Ks
    have hsum_meas : (Es.map slpMeasure).sum ≤ 40 * N ^ 4 := by
      have h1 : (Es.map slpMeasure).sum ≤ (Es.map fun _ => 40 * N ^ 3).sum := by
        apply List.sum_le_sum; intro z hz
        obtain ⟨q, -, rfl⟩ := List.mem_map.1 hz; exact hmeas_le k hk c q
      have h2 : (Es.map fun _ => 40 * N ^ 3).sum = Q.length * (40 * N ^ 3) := by
        simp only [Es, List.map_map, Function.comp_def, List.map_const', List.sum_replicate,
          smul_eq_mul]
      calc (Es.map slpMeasure).sum ≤ Q.length * (40 * N ^ 3) := h1.trans_eq h2
        _ ≤ N * (40 * N ^ 3) := Nat.mul_le_mul_right _ hQ_len
        _ = 40 * N ^ 4 := by ring
    have hM_le : l * H0_els.length ≤ N ^ 2 :=
      (Nat.mul_le_mul (by omega : l ≤ N) (by omega : H0_els.length ≤ N)).trans_eq (sq N).symm
    have hN2_N9 : N ^ 2 ≤ N ^ 9 := Nat.pow_le_pow_right hN1 (by omega)
    have hN4_N9 : N ^ 4 ≤ N ^ 9 := Nat.pow_le_pow_right hN1 (by omega)
    have hN_N9 : N ≤ N ^ 9 := Nat.le_self_pow (by omega) N
    have hEs_len : Es.length ≤ N := by simp [Es]; exact hQ_len
    omega
  refine (cost_findSepIntP_le O 0 bound _ _ hStepCost).trans ?_
  have h1_N4 : 1 ≤ N ^ 4 := Nat.one_le_pow 4 N hN1
  have hb1 : bound + 1 ≤ 2 * N ^ 4 := by omega
  calc (bound + 1) * (N * (Ks * (70000 * N ^ 9) ^ Ks))
      ≤ (2 * N ^ 4) * (N * (Ks * (70000 ^ Ks * N ^ (9 * Ks)))) := by
        rw [mul_pow, ← pow_mul]
        exact Nat.mul_le_mul hb1 le_rfl
    _ = (2 * Ks * 70000 ^ Ks) * N ^ (9 * Ks + 5) := by
        rw [pow_add]
        generalize (70000 : ℕ) ^ Ks = Y
        generalize N ^ (9 * Ks) = X
        ring
    _ ≤ (2 * Ks * 70000 ^ Ks + 9 * Ks + 6) * N ^ (2 * Ks * 70000 ^ Ks + 9 * Ks + 6) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hN1 (by omega))

end BetaAndThetaSLPs

end GaloisGroups.E2E.Primitive
