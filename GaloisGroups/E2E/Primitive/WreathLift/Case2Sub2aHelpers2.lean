import GaloisGroups.E2E.Primitive.WreathLift.Case2Sub2aHelpers

/-!
# Theta and Transversal Separators (`Case2Sub2aHelpers2`)

`thetaBlockSLP`, `findThetaSepP`, `thetaTransversalSLP`, `findTransversalSepP`: the global theta
separator over `Fin l × Q` and the transversal separator over duplicate-free `G'`-closed lists,
with their spec and cost lemmas. The beta layer is in `Case2Sub2aHelpers`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Polynomial Finset BigOperators IntermediateField
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

section ThetaAndTransversalSLPs
/-- Combine `E c h` and `topSLP c` into `E c h + s * topSLP c`. -/
def thetaBlockSLP (n : ℕ) {l m : ℕ} (topSLP : Fin l → SLP n) (s : ℤ)
    (E : Fin l → Perm (Fin m) → SLP n) (c : Fin l) (h : Perm (Fin m)) : SLP n :=
  hornerSanSLP s [E c h, topSLP c]

theorem thetaBlockSLP_wf (n : ℕ) {l m : ℕ} (topSLP : Fin l → SLP n) (s : ℤ)
    (E : Fin l → Perm (Fin m) → SLP n) (c : Fin l) (h : Perm (Fin m)) :
    (thetaBlockSLP n topSLP s E c h).WellFormed :=
  hornerSanSLP_wf s _

theorem thetaBlockSLP_eval {n l m : ℕ} (topSLP : Fin l → SLP n) (s : ℤ)
    (E : Fin l → Perm (Fin m) → SLP n) {R : Type*} [CommRing R] (x : Fin n → R)
    (c : Fin l) (h : Perm (Fin m)) :
    (thetaBlockSLP n topSLP s E c h).eval x =
      (E c h).eval x + (s : R) * (topSLP c).eval x := by
  rw [thetaBlockSLP, hornerSanSLP_eval]
  show ∑ k : Fin (1 + 1), (s : R) ^ k.1 * [E c h, topSLP c][k].eval x = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_one]
  simp

theorem thetaBlockSLP_relabel {f : ℤ[X]} (ℓ : Labelling f) {l m : ℕ}
    (topSLP : Fin l → SLP f.natDegree) (s : ℤ)
    (E : Fin l → Perm (Fin m) → SLP f.natDegree)
    {w : Wr m l} {π : Perm (Fin f.natDegree)}
    (htop : ∀ c, slpVal ℓ ((topSLP c).relabel π) = slpVal ℓ (topSLP (w.right c)))
    (hE : ∀ c h, slpVal ℓ ((E c h).relabel π) = slpVal ℓ (E (w.right c) (w.left (w.right c) * h)))
    (c : Fin l) (h : Perm (Fin m)) :
    slpVal ℓ ((thetaBlockSLP f.natDegree topSLP s E c h).relabel π) =
      slpVal ℓ (thetaBlockSLP f.natDegree topSLP s E (w.right c) (w.left (w.right c) * h)) := by
  simp only [slpVal, SLP.eval_relabel]
  rw [thetaBlockSLP_eval, thetaBlockSLP_eval]
  have h1 := hE c h
  have h2 := htop c
  simp only [slpVal, SLP.eval_relabel] at h1 h2
  rw [h1, h2]

theorem thetaBlockSLP_measure_le (n : ℕ) {l m : ℕ} (topSLP : Fin l → SLP n) (s : ℤ)
    (E : Fin l → Perm (Fin m) → SLP n) (c : Fin l) (h : Perm (Fin m)) :
    slpMeasure (thetaBlockSLP n topSLP s E c h) ≤
      3 * (slpMeasure (E c h) + slpMeasure (topSLP c)) + 2 * (bitLen s + 9) + 5 := by
  have hm := hornerSanSLP_measure_le s [E c h, topSLP c]
  have hsz : (E c h).size + (topSLP c).size ≤ slpMeasure (E c h) + slpMeasure (topSLP c) := by
    unfold slpMeasure; omega
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    List.length_cons, List.length_nil] at hm
  unfold thetaBlockSLP
  omega

/-- Upper `slpMeasure` / `slpΔ` bound for `thetaBlockSLP` over `(c, q)` up to `bound`. -/
def thetaBlockMeasBound {n l m : ℕ} (topSLP : Fin l → SLP n) (coord : Fin l → Fin m → SLP n)
    (sepT tBeta : ℤ) (M_els : List (Perm (Fin m))) (bound : ℕ) : ℕ :=
  let maxTop := sumTopMeasures topSLP
  let maxBeta := 2 * M_els.length * (3 * allFibMeasures coord + (bitLen sepT + 9) * m + 7) +
    bitLen tBeta + bitLen 1 + 3
  3 * (maxBeta + maxTop) + 2 * (bitLen (bound : ℤ) + 9) + 5

private lemma thetaBlockSLP_meas_le_bound {n l m : ℕ} (topSLP : Fin l → SLP n)
    (coord : Fin l → Fin m → SLP n) (sepT tBeta : ℤ) (M_els : List (Perm (Fin m)))
    {bound : ℕ} {s : ℤ} (hs0 : 0 ≤ s) (hs_le : s ≤ bound) (c : Fin l) (h : Perm (Fin m)) :
    slpMeasure (thetaBlockSLP n topSLP s (betaProdSLP n coord sepT M_els tBeta) c h) ≤
      thetaBlockMeasBound topSLP coord sepT tBeta M_els bound := by
  have h1 := thetaBlockSLP_measure_le n topSLP s (betaProdSLP n coord sepT M_els tBeta) c h
  have htop : slpMeasure (topSLP c) ≤ sumTopMeasures topSLP :=
    List.le_sum_of_mem (List.mem_map.2 ⟨c, List.mem_finRange c, rfl⟩)
  have hbeta := betaProdSLP_measure_le n coord sepT M_els tBeta c h
  have hbs := bitLen_mono_nonneg hs0 hs_le
  simp only [thetaBlockMeasBound]
  omega

/-- Find `s ≥ 0` globally separating `(c, q) ↦ betaProdSLP ... c q + s * topSLP c`
across ALL `(c, q) ∈ Fin l × Q`. -/
def findThetaSepP (f : ℤ[X]) (a : List (ℚ × ℚ)) {l m : ℕ}
    (topSLP : Fin l → SLP f.natDegree) (coord : Fin l → Fin m → SLP f.natDegree)
    (sepT tBeta : ℤ) (H0_els M_els : List (Perm (Fin m))) : GProg ℤ :=
  let Q := cosetReps H0_els M_els
  let E : Fin l → Perm (Fin m) → SLP f.natDegree := betaProdSLP f.natDegree coord sepT M_els tBeta
  let bound := (l * H0_els.length) ^ 2
  let meas := thetaBlockMeasBound topSLP coord sepT tBeta M_els bound
  let Δ_theta := (meas + 1) ^ 2 * (meas + 1) + 1
  findSepIntP 0 bound fun s =>
    sepBoundedSLPsP f a (l * H0_els.length) Δ_theta
      ((List.finRange (l * Q.length)).map fun idx =>
        let p := finProdFinEquiv.symm idx
        thetaBlockSLP f.natDegree topSLP s E p.1 Q[p.2])

#assert_computable GaloisGroups.E2E.Primitive.findThetaSepP

private lemma theta_sepBounded_hyps {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {l m : ℕ} {topSLP : Fin l → SLP f.natDegree} {coord : Fin l → Fin m → SLP f.natDegree}
    {baseNF : Fin l → NFData} {topGens : List (Perm (Fin l))} {baseCap : ℕ} {G : Subgroup (Wr m l)}
    {H0_els M_els : List (Perm (Fin m))}
    (hc : Case2CoreHyp a ℓ topSLP coord baseNF topGens baseCap G)
    (hG_fib : ∀ w ∈ G, ∀ c : Fin l, w.left c ∈ H0_els)
    (hH : ExplicitSubgroup H0_els H0_els) (hM : ExplicitSubgroup H0_els M_els)
    (sepT tBeta : ℤ) {bound : ℕ} {s : ℤ} (hs0 : 0 ≤ s) (hs_le : s ≤ bound) :
    let Q := cosetReps H0_els M_els
    let E : Fin l → Perm (Fin m) → SLP f.natDegree := betaProdSLP f.natDegree coord sepT M_els tBeta
    let meas := thetaBlockMeasBound topSLP coord sepT tBeta M_els bound
    let Δ_theta := (meas + 1) ^ 2 * (meas + 1) + 1
    let Es := (List.finRange (l * Q.length)).map fun idx =>
      let p := finProdFinEquiv.symm idx
      thetaBlockSLP f.natDegree topSLP s E p.1 Q[p.2]
    let Eset : Finset ℂ := Finset.univ.image fun p : Fin l × Fin Q.length =>
      slpVal ℓ (thetaBlockSLP f.natDegree topSLP s E p.1 Q[p.2])
    (∀ e ∈ Eset, e ∈ rootField (fQ f) ℂ) ∧
    (∀ e ∈ Eset, IsIntegral ℤ e) ∧
    (∀ σ : rootField (fQ f) ℂ ≃ₐ[ℚ] rootField (fQ f) ℂ,
      ∀ x : rootField (fQ f) ℂ, (x : ℂ) ∈ Eset → (σ x : ℂ) ∈ Eset) ∧
    Eset.card ≤ l * H0_els.length + 1 ∧
    (∀ e ∈ Eset, ‖e‖ ≤ (2 : ℝ) ^ (max Δ_theta ((Es.map slpΔ).foldr max 1) * (polySize f + 2))) ∧
    (∀ S ∈ Es, slpVal ℓ S ∈ Eset) := by
  intro Q E meas Δ_theta Es Eset
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he; obtain ⟨⟨c, idx⟩, -, rfl⟩ := Finset.mem_image.1 he; exact slpVal_mem_rootField ℓ _
  · intro e he; obtain ⟨⟨c, idx⟩, -, rfl⟩ := Finset.mem_image.1 he; exact slpVal_isIntegral hc.hg.1 ℓ _
  · intro σ x hx
    obtain ⟨⟨c, idx⟩, -, hcx⟩ := Finset.mem_image.1 hx
    have hπ_mem : permOfAut (fQ f) ℂ ℓ σ ∈ GalLab f ℓ := permOfAut_mem (fQ f) ℂ ℓ σ
    have hπ_eq : ∀ i : Fin f.natDegree,
        (σ ⟨(ℓ i : ℂ), mem_rootField (fQ f) ℂ (ℓ i).2⟩ : ℂ) = ℓ (permOfAut (fQ f) ℂ ℓ σ i) :=
      fun i => (coe_permOfAut (fQ f) ℂ ℓ σ i).symm
    have hsx : x = ⟨slpVal ℓ (thetaBlockSLP f.natDegree topSLP s E c Q[idx]),
        slpVal_mem_rootField ℓ _⟩ := Subtype.ext hcx.symm
    rw [hsx, aut_apply_slpVal ℓ σ hπ_eq]
    obtain ⟨w, hwG, hw_top, hw_coord⟩ := hc.hG_back _ hπ_mem
    have hE_rel : ∀ c' h', slpVal ℓ ((E c' h').relabel (permOfAut (fQ f) ℂ ℓ σ)) =
        slpVal ℓ (E (w.right c') (w.left (w.right c') * h')) := fun c' h' =>
      betaProdSLP_relabel ℓ coord sepT M_els tBeta hw_coord c' h'
    rw [thetaBlockSLP_relabel ℓ topSLP s E hw_top hE_rel c Q[idx]]
    have hmem_H0 : w.left (w.right c) * Q[idx] ∈ H0_els :=
      (hH.2.2.2 _ (hG_fib w hwG (w.right c)) _ (cosetReps_mem_H0 hH (List.getElem_mem idx.isLt))).1
    have hE_coset : slpVal ℓ (E (w.right c) (w.left (w.right c) * Q[idx])) =
        slpVal ℓ (E (w.right c) (cosetRep H0_els M_els (w.left (w.right c) * Q[idx]))) :=
      betaProdSLP_cosetRep_eq ℓ coord sepT hH hM tBeta (w.right c) hmem_H0
    obtain ⟨idx', hidx'_lt, hidx'_eq⟩ :=
      List.mem_iff_getElem.1 (cosetRep_mem_cosetReps H0_els M_els hmem_H0)
    have hval_eq : slpVal ℓ (thetaBlockSLP f.natDegree topSLP s E (w.right c) (w.left (w.right c) * Q[idx])) =
        slpVal ℓ (thetaBlockSLP f.natDegree topSLP s E (w.right c) Q[idx']) := by
      have hQidx : Q[idx'] = cosetRep H0_els M_els (w.left (w.right c) * Q[idx]) := hidx'_eq
      have hE' : slpVal ℓ (E (w.right c) (w.left (w.right c) * Q[idx])) =
          slpVal ℓ (E (w.right c) Q[idx']) := by
        rw [hQidx]; exact hE_coset
      simp only [slpVal] at hE' ⊢
      rw [thetaBlockSLP_eval, thetaBlockSLP_eval, hE']
    rw [hval_eq]
    exact Finset.mem_image.2 ⟨(w.right c, ⟨idx', hidx'_lt⟩), Finset.mem_univ _, rfl⟩
  · calc Eset.card ≤ (Finset.univ : Finset (Fin l × Fin Q.length)).card := Finset.card_image_le
      _ = l * Q.length := by simp
      _ ≤ l * H0_els.length + 1 :=
          Nat.le_succ_of_le (Nat.mul_le_mul_left l (cosetReps_length_le H0_els M_els))
  · intro e he; obtain ⟨⟨c, idx⟩, -, rfl⟩ := Finset.mem_image.1 he
    have hm_le : slpMeasure (thetaBlockSLP f.natDegree topSLP s E c Q[idx]) ≤ meas :=
      thetaBlockSLP_meas_le_bound topSLP coord sepT tBeta M_els hs0 hs_le c Q[idx]
    have hΔ1 : slpΔ (thetaBlockSLP f.natDegree topSLP s E c Q[idx]) ≤ Δ_theta := by
      unfold slpΔ
      unfold slpMeasure at hm_le
      exact Nat.succ_le_succ (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega))
    have hΔ := hΔ1.trans (le_max_left Δ_theta ((Es.map slpΔ).foldr max 1))
    exact (slp_val_le _ (fun k => (ℓ k : ℂ)) (fun k => norm_root_le hc.hg.1 (ℓ k).2)).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hΔ))
  · intro S hS
    obtain ⟨idx, -, rfl⟩ := List.mem_map.1 hS
    exact Finset.mem_image.2 ⟨finProdFinEquiv.symm idx, Finset.mem_univ _, rfl⟩

theorem findThetaSepP_spec {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {l m : ℕ} {topSLP : Fin l → SLP f.natDegree} {coord : Fin l → Fin m → SLP f.natDegree}
    {baseNF : Fin l → NFData} {topGens : List (Perm (Fin l))} {baseCap : ℕ} {G : Subgroup (Wr m l)}
    (hc : Case2CoreHyp a ℓ topSLP coord baseNF topGens baseCap G)
    (sepT tBeta : ℤ) {H0_els M_els : List (Perm (Fin m))}
    (hG_fib : ∀ w ∈ G, ∀ c : Fin l, w.left c ∈ H0_els)
    (hH : ExplicitSubgroup H0_els H0_els) (hM : ExplicitSubgroup H0_els M_els)
    (hsep_beta : ∀ c : Fin l, ∀ q₁ q₂ : Perm (Fin m), q₁ ∈ cosetReps H0_els M_els →
      q₂ ∈ cosetReps H0_els M_els → q₁ ≠ q₂ →
      slpVal ℓ (betaProdSLP f.natDegree coord sepT M_els tBeta c q₁) ≠
      slpVal ℓ (betaProdSLP f.natDegree coord sepT M_els tBeta c q₂)) :
    let s := (findThetaSepP f a topSLP coord sepT tBeta H0_els M_els).run O
    let Q := cosetReps H0_els M_els
    0 ≤ s ∧ s ≤ (((l * H0_els.length) ^ 2 : ℕ) : ℤ) ∧
    ∀ c₁ c₂ : Fin l, ∀ q₁ q₂ : Perm (Fin m), q₁ ∈ Q → q₂ ∈ Q → (c₁, q₁) ≠ (c₂, q₂) →
      slpVal ℓ (thetaBlockSLP f.natDegree topSLP s (betaProdSLP f.natDegree coord sepT M_els tBeta) c₁ q₁) ≠
      slpVal ℓ (thetaBlockSLP f.natDegree topSLP s (betaProdSLP f.natDegree coord sepT M_els tBeta) c₂ q₂) := by
  classical
  set Q := cosetReps H0_els M_els
  set E : Fin l → Perm (Fin m) → SLP f.natDegree := betaProdSLP f.natDegree coord sepT M_els tBeta
  set bound := (l * H0_els.length) ^ 2
  set meas := thetaBlockMeasBound topSLP coord sepT tBeta M_els bound
  set Δ_theta := (meas + 1) ^ 2 * (meas + 1) + 1
  have hQ_pos : 0 < Q.length := cosetReps_pos hH hM
  have hQ_le_H0 : Q.length ≤ H0_els.length := cosetReps_length_le H0_els M_els
  have hex : ∃ k : ℕ, k ≤ bound ∧
      ((sepBoundedSLPsP f a (l * H0_els.length) Δ_theta
        ((List.finRange (l * Q.length)).map fun idx =>
          let p := finProdFinEquiv.symm idx
          thetaBlockSLP f.natDegree topSLP (0 + k : ℕ) E p.1 Q[p.2])).run O = true) := by
    let Pdiff : (Fin l × Fin Q.length) × (Fin l × Fin Q.length) → ℂ[X] := fun p =>
      C (slpVal ℓ (E p.1.1 Q[p.1.2]) - slpVal ℓ (E p.2.1 Q[p.2.2])) +
        C (slpVal ℓ (topSLP p.1.1) - slpVal ℓ (topSLP p.2.1)) * X
    let pairs := (Finset.univ : Finset ((Fin l × Fin Q.length) × (Fin l × Fin Q.length))).filter fun p => p.1 ≠ p.2
    have hne : ∀ p ∈ pairs, Pdiff p ≠ 0 := by
      intro p hp h0
      have hpne : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2
      by_cases hc_eq : p.1.1 = p.2.1
      · have hqne : Q[p.1.2] ≠ Q[p.2.2] := fun hq =>
          hpne (Prod.ext hc_eq (Fin.ext ((cosetReps_nodup H0_els M_els).getElem_inj_iff.1 hq)))
        have hc0 := congrArg (fun P : ℂ[X] => P.coeff 0) h0
        simp only [Pdiff, Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, mul_zero, add_zero, Polynomial.coeff_zero, hc_eq, sub_self,
          sub_eq_zero, one_ne_zero, ↓reduceIte] at hc0
        exact hsep_beta p.2.1 Q[p.1.2] Q[p.2.2] (List.getElem_mem p.1.2.isLt)
          (List.getElem_mem p.2.2.isLt) hqne hc0
      · have hc1 := congrArg (fun P : ℂ[X] => P.coeff 1) h0
        simp only [Pdiff, Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_one, mul_one, zero_add, Polynomial.coeff_zero, sub_eq_zero] at hc1
        exact hc_eq (hc.htop_inj hc1)
    have hdeg : ∀ p ∈ pairs, (Pdiff p).natDegree ≤ 1 := fun p _ =>
      (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
    have hpairs_le : pairs.card ≤ (l * Q.length) ^ 2 - 1 := by
      let z0 : Fin l × Fin Q.length := (⟨0, hc.hl⟩, ⟨0, hQ_pos⟩)
      have hss : pairs ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun heq => by
        have := heq ▸ Finset.mem_univ (z0, z0)
        simp [pairs] at this⟩
      have hlt := Finset.card_lt_card hss
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hlt
      have : (l * Q.length) * (l * Q.length) = (l * Q.length) ^ 2 := (sq _).symm
      omega
    have hcard_lt : pairs.card * 1 < bound + 1 := by
      have hlQ_pos : 1 ≤ (l * Q.length) ^ 2 := by
        have := Nat.mul_pos hc.hl hQ_pos; nlinarith only [this]
      have hle_b : (l * Q.length) ^ 2 ≤ bound := Nat.pow_le_pow_left (Nat.mul_le_mul_left l hQ_le_H0) 2
      omega
    obtain ⟨k, hk_le, hk_nroot⟩ := exists_nat_not_isRoot_family pairs Pdiff 1 bound hne hdeg hcard_lt
    refine ⟨k, hk_le, ?_⟩
    rw [show ((0 + k : ℕ) : ℤ) = (k : ℤ) by omega]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      theta_sepBounded_hyps hc hG_fib hH hM sepT tBeta (s := (k : ℤ)) (bound := bound)
        (by omega) (by exact_mod_cast hk_le)
    rw [sepBoundedSLPsP_spec hO hc.hg h1 h2 h3 h4 h5 h6]
    intro i₁ i₂ hne_i heq
    have hi₁ : i₁.1 < l * Q.length := by simpa using i₁.isLt
    have hi₂ : i₂.1 < l * Q.length := by simpa using i₂.isLt
    set p₁ := finProdFinEquiv.symm ⟨i₁.1, hi₁⟩
    set p₂ := finProdFinEquiv.symm ⟨i₂.1, hi₂⟩
    have hp_ne : p₁ ≠ p₂ := fun heq_p => hne_i (Fin.ext (by
      have h : (⟨i₁.1, hi₁⟩ : Fin (l * Q.length)) = ⟨i₂.1, hi₂⟩ := by
        have := congrArg finProdFinEquiv heq_p
        simpa only [p₁, p₂, Equiv.apply_symm_apply] using this
      have hv : (⟨i₁.1, hi₁⟩ : Fin (l * Q.length)).val = (⟨i₂.1, hi₂⟩ : Fin (l * Q.length)).val :=
        congrArg Fin.val h
      exact hv))
    have hmem_p : (p₁, p₂) ∈ pairs := Finset.mem_filter.2 ⟨Finset.mem_univ _, hp_ne⟩
    apply hk_nroot _ hmem_p
    change Polynomial.eval (k : ℂ) (Pdiff (p₁, p₂)) = 0
    simp only [Pdiff, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    have h1' : slpVal ℓ (thetaBlockSLP f.natDegree topSLP (k : ℤ) E p₁.1 Q[p₁.2]) =
        slpVal ℓ (thetaBlockSLP f.natDegree topSLP (k : ℤ) E p₂.1 Q[p₂.2]) := by
      simpa [List.getElem_map, List.getElem_finRange, p₁, p₂] using heq
    simp only [slpVal] at h1'
    rw [thetaBlockSLP_eval, thetaBlockSLP_eval] at h1'
    change (slpVal ℓ (E p₁.1 Q[p₁.2]) - slpVal ℓ (E p₂.1 Q[p₂.2])) +
      (slpVal ℓ (topSLP p₁.1) - slpVal ℓ (topSLP p₂.1)) * (k : ℂ) = 0
    have hcalc : slpVal ℓ (E p₁.1 Q[p₁.2]) + (k : ℂ) * slpVal ℓ (topSLP p₁.1) =
        slpVal ℓ (E p₂.1 Q[p₂.2]) + (k : ℂ) * slpVal ℓ (topSLP p₂.1) := by
      simpa [slpVal] using h1'
    linear_combination hcalc
  have hspec := findSepIntP_spec O 0 bound
    (fun s => sepBoundedSLPsP f a (l * H0_els.length) Δ_theta
      ((List.finRange (l * Q.length)).map fun idx =>
        let p := finProdFinEquiv.symm idx
        thetaBlockSLP f.natDegree topSLP s E p.1 Q[p.2])) hex
  set s := (findThetaSepP f a topSLP coord sepT tBeta H0_els M_els).run O
  have hs0 : 0 ≤ s := by
    have h := hspec.1
    simp only [Nat.cast_zero] at h
    exact h
  have hs_le : s ≤ (bound : ℤ) := by
    have h := hspec.2.1
    simp only [Nat.zero_add] at h
    exact h
  refine ⟨hs0, hs_le, fun c₁ c₂ q₁ q₂ hq1 hq2 hne => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := theta_sepBounded_hyps hc hG_fib hH hM sepT tBeta hs0 hs_le
  have hall := (sepBoundedSLPsP_spec hO hc.hg h1 h2 h3 h4 h5 h6).1 hspec.2.2
  obtain ⟨i₁, hi1, rfl⟩ := List.mem_iff_getElem.1 hq1
  obtain ⟨i₂, hi2, rfl⟩ := List.mem_iff_getElem.1 hq2
  set idx₁ : ℕ := (finProdFinEquiv (c₁, ⟨i₁, hi1⟩) : ℕ)
  set idx₂ : ℕ := (finProdFinEquiv (c₂, ⟨i₂, hi2⟩) : ℕ)
  have hidx₁_lt : idx₁ < l * Q.length := (finProdFinEquiv (c₁, ⟨i₁, hi1⟩)).isLt
  have hidx₂_lt : idx₂ < l * Q.length := (finProdFinEquiv (c₂, ⟨i₂, hi2⟩)).isLt
  have hidx_ne : (⟨idx₁, by simpa using hidx₁_lt⟩ : Fin ((List.finRange (l * Q.length)).map fun idx =>
      let p := finProdFinEquiv.symm idx; thetaBlockSLP f.natDegree topSLP s E p.1 Q[p.2]).length) ≠
      ⟨idx₂, by simpa using hidx₂_lt⟩ := by
    intro heq
    have h2 := congrArg Fin.val heq
    have : idx₁ = idx₂ := h2
    have hpr := finProdFinEquiv.injective (Fin.ext this)
    have hceq : c₁ = c₂ := congrArg Prod.fst hpr
    have hi_eq : i₁ = i₂ := congrArg (fun x => (x.2 : ℕ)) hpr
    subst hceq hi_eq; exact hne rfl
  have hres := hall ⟨idx₁, by simpa using hidx₁_lt⟩ ⟨idx₂, by simpa using hidx₂_lt⟩ hidx_ne
  have e1 : finProdFinEquiv.symm ⟨idx₁, hidx₁_lt⟩ = (c₁, ⟨i₁, hi1⟩) :=
    (Equiv.symm_apply_eq finProdFinEquiv).2 (Fin.ext rfl)
  have e2 : finProdFinEquiv.symm ⟨idx₂, hidx₂_lt⟩ = (c₂, ⟨i₂, hi2⟩) :=
    (Equiv.symm_apply_eq finProdFinEquiv).2 (Fin.ext rfl)
  simp only [List.getElem_map, List.getElem_finRange, Fin.getElem_fin, Fin.cast_mk, e1, e2] at hres
  exact hres

theorem cost_findThetaSepP {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) {l m : ℕ}
      (topSLP : Fin l → SLP f.natDegree) (coord : Fin l → Fin m → SLP f.natDegree)
      (sepT tBeta : ℤ) (H0_els M_els : List (Perm (Fin m))),
      (findThetaSepP f a topSLP coord sepT tBeta H0_els M_els).cost O ≤
        K * (inSize f a + l + m + H0_els.length + M_els.length + bitLen sepT + bitLen tBeta +
          allFibMeasures coord + sumTopMeasures topSLP + 2) ^ K := by
  obtain ⟨Ks, hKs⟩ := cost_sepBoundedSLPsP hO hA
  refine ⟨2 * Ks * 2000000 ^ Ks + 9 * Ks + 6, fun f a l m topSLP coord sepT tBeta H0_els M_els => ?_⟩
  generalize hN : inSize f a + l + m + H0_els.length + M_els.length + bitLen sepT + bitLen tBeta +
    allFibMeasures coord + sumTopMeasures topSLP + 2 = N
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hlN : l ≤ N := by omega
  have hmN : m ≤ N := by omega
  have hH0N : H0_els.length ≤ N := by omega
  have hMN : M_els.length ≤ N := by omega
  have hN2sq : 4 ≤ N ^ 2 := by
    calc (4 : ℕ) = 2 ^ 2 := by norm_num
      _ ≤ N ^ 2 := Nat.pow_le_pow_left hN2 2
  have hNsq : N ≤ N ^ 2 := Nat.le_self_pow (by omega) N
  have h4N : 4 * N ≤ N ^ 3 := (Nat.mul_le_mul_right N hN2sq).trans_eq (by ring)
  have h1_N4 : 1 ≤ N ^ 4 := Nat.one_le_pow 4 N hN1
  set Q := cosetReps H0_els M_els
  set E : Fin l → Perm (Fin m) → SLP f.natDegree := betaProdSLP f.natDegree coord sepT M_els tBeta
  set bound := (l * H0_els.length) ^ 2
  set meas := thetaBlockMeasBound topSLP coord sepT tBeta M_els bound
  set Δ_theta := (meas + 1) ^ 2 * (meas + 1) + 1
  have hbound_le : bound ≤ N ^ 4 := by
    have h1 : l * H0_els.length ≤ N ^ 2 :=
      (Nat.mul_le_mul hlN hH0N).trans_eq (sq N).symm
    calc bound = (l * H0_els.length) ^ 2 := rfl
      _ ≤ (N ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = N ^ 4 := by ring
  have hbit_of_le : ∀ k : ℕ, k ≤ bound → bitLen ((0 + k : ℕ) : ℤ) ≤ 4 * N + 2 := fun k hk => by
    have hlt : k < 2 ^ (4 * N) :=
      lt_of_le_of_lt (hk.trans hbound_le)
        (calc N ^ 4 < (2 ^ N) ^ 4 := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by norm_num)
          _ = 2 ^ (4 * N) := by rw [← pow_mul]; ring_nf)
    have hsz : Nat.size ((0 + k : ℕ) : ℤ).natAbs ≤ 4 * N := by simpa using Nat.size_le.2 hlt
    simp only [bitLen]; omega
  have hbit1 : bitLen (1 : ℤ) ≤ 2 := by simp [bitLen]
  have hmeas_le : meas + 1 ≤ 100 * N ^ 3 := by
    have hA' : 3 * allFibMeasures coord + (bitLen sepT + 9) * m + 7 ≤ 15 * N ^ 2 := by
      have ha : allFibMeasures coord ≤ N := by omega
      have hb : bitLen sepT + 9 ≤ 6 * N := by omega
      have hb' : (bitLen sepT + 9) * m ≤ 6 * N * N := Nat.mul_le_mul hb hmN
      have hsq6 : 6 * N * N = 6 * N ^ 2 := by ring
      omega
    have hX : 2 * M_els.length * (3 * allFibMeasures coord + (bitLen sepT + 9) * m + 7) ≤ 30 * N ^ 3 :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hMN) hA').trans_eq (by ring)
    have hB0 := hbit_of_le bound le_rfl
    have hbb : bitLen (bound : ℤ) ≤ 4 * N + 2 := by simpa using hB0
    have htBN : bitLen tBeta ≤ N := by omega
    have htop : sumTopMeasures topSLP ≤ N := by omega
    dsimp only [meas, thetaBlockMeasBound]
    omega
  have hΔ_le : Δ_theta ≤ 1000001 * N ^ 9 := by
    have hsq : (meas + 1) ^ 2 * (meas + 1) ≤ (100 * N ^ 3) ^ 2 * (100 * N ^ 3) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hmeas_le 2) hmeas_le
    have h100 : (100 * N ^ 3) ^ 2 * (100 * N ^ 3) = 1000000 * N ^ 9 := by ring
    have h1_N9 : 1 ≤ N ^ 9 := Nat.one_le_pow 9 N hN1
    dsimp only [Δ_theta]; omega
  have hM_le : l * H0_els.length ≤ N ^ 2 :=
    (Nat.mul_le_mul hlN hH0N).trans_eq (sq N).symm
  have hN2_N9 : N ^ 2 ≤ N ^ 9 := Nat.pow_le_pow_right hN1 (by omega)
  have hN5_N9 : N ^ 5 ≤ N ^ 9 := Nat.pow_le_pow_right hN1 (by omega)
  have hN_N9 : N ≤ N ^ 9 := Nat.le_self_pow (by omega) N
  have h1_N9 : 1 ≤ N ^ 9 := Nat.one_le_pow 9 N hN1
  have hStepCost : ∀ k : ℕ, k ≤ bound →
      (sepBoundedSLPsP f a (l * H0_els.length) Δ_theta
        ((List.finRange (l * Q.length)).map fun idx =>
          let p := finProdFinEquiv.symm idx
          thetaBlockSLP f.natDegree topSLP ((0 + k : ℕ) : ℤ) E p.1 Q[p.2])).cost O ≤
        Ks * (2000000 * N ^ 9) ^ Ks := by
    intro k hk
    set Es := (List.finRange (l * Q.length)).map fun idx =>
      let p := finProdFinEquiv.symm idx
      thetaBlockSLP f.natDegree topSLP ((0 + k : ℕ) : ℤ) E p.1 Q[p.2]
    refine (hKs f a (l * H0_els.length) Δ_theta Es).trans
      (Nat.mul_le_mul_left Ks (Nat.pow_le_pow_left ?_ Ks))
    have hlen : Es.length ≤ N ^ 2 := by
      have hQ_len : Q.length ≤ N := (cosetReps_length_le H0_els M_els).trans hH0N
      simp only [Es, List.length_map, List.length_finRange]
      exact (Nat.mul_le_mul hlN hQ_len).trans_eq (sq N).symm
    have hmem_meas : ∀ z ∈ Es, slpMeasure z ≤ meas := fun z hz => by
      obtain ⟨idx, -, rfl⟩ := List.mem_map.1 hz
      exact thetaBlockSLP_meas_le_bound topSLP coord sepT tBeta M_els (by omega) (by omega) _ _
    have hsum : (Es.map slpMeasure).sum ≤ 100 * N ^ 5 := by
      have h1 : (Es.map slpMeasure).sum ≤ (Es.map fun _ => meas).sum :=
        List.sum_le_sum fun z hz => hmem_meas z hz
      simp only [List.map_const', List.sum_replicate, smul_eq_mul] at h1
      have hm100 : meas ≤ 100 * N ^ 3 := by omega
      calc (Es.map slpMeasure).sum ≤ Es.length * meas := h1
        _ ≤ N ^ 2 * (100 * N ^ 3) := Nat.mul_le_mul hlen hm100
        _ = 100 * N ^ 5 := by ring
    omega
  refine (cost_findSepIntP_le O 0 bound _
    (fun s => sepBoundedSLPsP f a (l * H0_els.length) Δ_theta
      ((List.finRange (l * Q.length)).map fun idx =>
        let p := finProdFinEquiv.symm idx
        thetaBlockSLP f.natDegree topSLP s E p.1 Q[p.2])) hStepCost).trans ?_
  have hb1 : bound + 1 ≤ 2 * N ^ 4 := by omega
  calc (bound + 1) * (Ks * (2000000 * N ^ 9) ^ Ks)
      ≤ (2 * N ^ 4) * (Ks * (2000000 ^ Ks * N ^ (9 * Ks))) := by
        rw [mul_pow, ← pow_mul N 9 Ks]
        exact Nat.mul_le_mul hb1 le_rfl
    _ = (2 * Ks * 2000000 ^ Ks) * N ^ (9 * Ks + 4) := by ring
    _ ≤ (2 * Ks * 2000000 ^ Ks + 9 * Ks + 6) * N ^ (2 * Ks * 2000000 ^ Ks + 9 * Ks + 6) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hN1 (by omega))

/-- Transversal product SLP `∏_{c : Fin l} (tT - θ_{c, T c})`. -/
def thetaTransversalSLP (n l m : ℕ) (topSLP : Fin l → SLP n) (sTheta : ℤ)
    (E : Fin l → Perm (Fin m) → SLP n) (tT : ℤ) (T : Fin l → Perm (Fin m)) : SLP n :=
  prodShiftSLP n tT ((List.finRange l).map fun c => thetaBlockSLP n topSLP sTheta E c (T c))

theorem thetaTransversalSLP_wf (n l m : ℕ) (topSLP : Fin l → SLP n) (sTheta : ℤ)
    (E : Fin l → Perm (Fin m) → SLP n) (tT : ℤ) (T : Fin l → Perm (Fin m)) :
    (thetaTransversalSLP n l m topSLP sTheta E tT T).WellFormed := by
  unfold thetaTransversalSLP
  refine (prodShiftSLP_spec.{0} n tT _ ?_).1
  intro z hz
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hz
  exact thetaBlockSLP_wf n topSLP sTheta E c (T c)

theorem thetaTransversalSLP_eval {n l m : ℕ} (topSLP : Fin l → SLP n) (sTheta : ℤ)
    (E : Fin l → Perm (Fin m) → SLP n) (tT : ℤ) {R : Type*} [CommRing R] (x : Fin n → R)
    (T : Fin l → Perm (Fin m)) :
    (thetaTransversalSLP n l m topSLP sTheta E tT T).eval x =
      ((List.finRange l).map fun c => (tT : R) - (thetaBlockSLP n topSLP sTheta E c (T c)).eval x).prod := by
  have hW : ∀ z ∈ ((List.finRange l).map fun c => thetaBlockSLP n topSLP sTheta E c (T c)),
      z.WellFormed := by
    intro z hz
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hz
    exact thetaBlockSLP_wf n topSLP sTheta E c (T c)
  have hs := (prodShiftSLP_spec n tT _ hW).2.1 x
  rw [thetaTransversalSLP, hs, List.map_map]
  rfl

theorem thetaTransversalSLP_relabel {f : ℤ[X]} (ℓ : Labelling f) {l m : ℕ}
    (topSLP : Fin l → SLP f.natDegree) (sTheta : ℤ) (coord : Fin l → Fin m → SLP f.natDegree)
    (sepT tBeta tT : ℤ) {H0_els M_els : List (Perm (Fin m))}
    (hH : ExplicitSubgroup H0_els H0_els) (hM : ExplicitSubgroup H0_els M_els)
    {w : Wr m l} {π : Perm (Fin f.natDegree)}
    (htop : ∀ c, slpVal ℓ ((topSLP c).relabel π) = slpVal ℓ (topSLP (w.right c)))
    (hw_coord : ∀ c j, slpVal ℓ ((coord c j).relabel π) =
      slpVal ℓ (coord (w.right c) (w.left (w.right c) j)))
    (hw_H0 : ∀ c, w.left c ∈ H0_els)
    (T : Fin l → Perm (Fin m)) (hT : ∀ c, T c ∈ H0_els) :
    slpVal ℓ ((thetaTransversalSLP f.natDegree l m topSLP sTheta
        (betaProdSLP f.natDegree coord sepT M_els tBeta) tT T).relabel π) =
      slpVal ℓ (thetaTransversalSLP f.natDegree l m topSLP sTheta
        (betaProdSLP f.natDegree coord sepT M_els tBeta) tT
        (fun c => cosetRep H0_els M_els (w.left c * T (w.right⁻¹ c)))) := by
  set E := betaProdSLP f.natDegree coord sepT M_els tBeta
  have hrel : ∀ c, slpVal ℓ ((thetaBlockSLP f.natDegree topSLP sTheta E c (T c)).relabel π) =
      slpVal ℓ (thetaBlockSLP f.natDegree topSLP sTheta E (w.right c)
        (cosetRep H0_els M_els (w.left (w.right c) * T c))) := by
    intro c
    have hE : ∀ c' h', slpVal ℓ ((E c' h').relabel π) =
        slpVal ℓ (E (w.right c') (w.left (w.right c') * h')) := fun c' h' =>
      betaProdSLP_relabel ℓ coord sepT M_els tBeta hw_coord c' h'
    rw [thetaBlockSLP_relabel ℓ topSLP sTheta E htop hE c (T c)]
    have hmem : w.left (w.right c) * T c ∈ H0_els := (hH.2.2.2 _ (hw_H0 _) _ (hT c)).1
    have hc_eq := betaProdSLP_cosetRep_eq ℓ coord sepT hH hM tBeta (w.right c) hmem
    simp only [slpVal] at hc_eq ⊢
    rw [thetaBlockSLP_eval, thetaBlockSLP_eval, hc_eq]
  have hLrel : slpVal ℓ ((thetaTransversalSLP f.natDegree l m topSLP sTheta E tT T).relabel π) =
      ∏ c, ((tT : ℂ) - slpVal ℓ ((thetaBlockSLP f.natDegree topSLP sTheta E c (T c)).relabel π)) := by
    simp only [slpVal, SLP.eval_relabel, thetaTransversalSLP_eval, ← Fin.prod_univ_def]
  have hgen : ∀ T' : Fin l → Perm (Fin m),
      slpVal ℓ (thetaTransversalSLP f.natDegree l m topSLP sTheta E tT T') =
        ∏ c, ((tT : ℂ) - slpVal ℓ (thetaBlockSLP f.natDegree topSLP sTheta E c (T' c))) := by
    intro T'
    simp only [slpVal, thetaTransversalSLP_eval, ← Fin.prod_univ_def]
  rw [hLrel, hgen]
  refine Fintype.prod_equiv w.right _ _ (fun c => ?_)
  have hinv : w.right⁻¹ (w.right c) = c := by simp
  simp only [hinv]
  exact congrArg (fun z => (tT : ℂ) - z) (hrel c)

theorem thetaTransversalSLP_measure_le (n l m : ℕ) (topSLP : Fin l → SLP n) (sTheta : ℤ)
    (coord : Fin l → Fin m → SLP n) (sepT tBeta tT : ℤ) (M_els : List (Perm (Fin m)))
    (T : Fin l → Perm (Fin m)) :
    slpMeasure (thetaTransversalSLP n l m topSLP sTheta
      (betaProdSLP n coord sepT M_els tBeta) tT T) ≤
      2 * l * (3 * (2 * M_els.length * (3 * allFibMeasures coord + (bitLen sepT + 9) * m + 7) +
        bitLen tBeta + bitLen 1 + 3 + sumTopMeasures topSLP) + 2 * (bitLen sTheta + 9) + 7) +
        bitLen tT + bitLen 1 + 3 := by
  set E := betaProdSLP n coord sepT M_els tBeta
  set zs := (List.finRange l).map fun c => thetaBlockSLP n topSLP sTheta E c (T c)
  have hW : ∀ z ∈ zs, z.WellFormed := fun z hz => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hz; exact thetaBlockSLP_wf n topSLP sTheta E c (T c)
  have hps := prodShiftSLP_spec.{0} n tT zs hW
  set Wθ := 3 * (2 * M_els.length * (3 * allFibMeasures coord + (bitLen sepT + 9) * m + 7) +
    bitLen tBeta + bitLen 1 + 3 + sumTopMeasures topSLP) + 2 * (bitLen sTheta + 9) + 7
  have hz_meas : ∀ z ∈ zs, slpMeasure z + 2 ≤ Wθ := fun z hz => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hz
    have hm1 := thetaBlockSLP_measure_le n topSLP sTheta E c (T c)
    have hbeta : slpMeasure (E c (T c)) ≤
        2 * M_els.length * (3 * allFibMeasures coord + (bitLen sepT + 9) * m + 7) +
        bitLen tBeta + bitLen 1 + 3 :=
      betaProdSLP_measure_le n coord sepT M_els tBeta c (T c)
    have htop : slpMeasure (topSLP c) ≤ sumTopMeasures topSLP :=
      List.le_sum_of_mem (List.mem_map.2 ⟨c, List.mem_finRange c, rfl⟩)
    dsimp only [Wθ]
    omega
  have hdeg_sum : (zs.map fun z => max z.deg 1 + 1).sum ≤ l * Wθ := by
    have hle : (zs.map fun z => max z.deg 1 + 1).sum ≤ (zs.map fun _ => Wθ).sum :=
      List.sum_le_sum fun z hz => by
        have := hz_meas z hz; unfold slpMeasure at this; omega
    have hc : (zs.map fun _ => Wθ).sum = l * Wθ := by
      simp only [zs, List.map_const', List.sum_replicate, List.length_map, List.length_finRange,
        smul_eq_mul]
    exact hle.trans_eq hc
  have hsize_sum : (zs.map fun z => z.size + 2).sum ≤ l * Wθ := by
    have hle : (zs.map fun z => z.size + 2).sum ≤ (zs.map fun _ => Wθ).sum :=
      List.sum_le_sum fun z hz => by
        have := hz_meas z hz; unfold slpMeasure at this; omega
    have hc : (zs.map fun _ => Wθ).sum = l * Wθ := by
      simp only [zs, List.map_const', List.sum_replicate, List.length_map, List.length_finRange,
        smul_eq_mul]
    exact hle.trans_eq hc
  have h1 := hps.2.2.2.1
  have h2 := hps.2.2.2.2
  have e2 : 2 * l * Wθ = 2 * (l * Wθ) := mul_assoc 2 l Wθ
  show (prodShiftSLP n tT zs).size + (prodShiftSLP n tT zs).deg ≤ _
  omega

/-- Find `tT ≥ 0` separating all transversal SLPs in a duplicate-free `G'`-closed list `Ts`. -/
def findTransversalSepP (f : ℤ[X]) (a : List (ℚ × ℚ)) {l m : ℕ}
    (topSLP : Fin l → SLP f.natDegree) (coord : Fin l → Fin m → SLP f.natDegree)
    (sepT tBeta sTheta : ℤ) (M_els : List (Perm (Fin m)))
    (Ts : List (Fin l → Perm (Fin m))) : GProg ℤ :=
  let E := betaProdSLP f.natDegree coord sepT M_els tBeta
  let bound := Ts.length ^ 2 * l
  let meas := 2 * l * (3 * (2 * M_els.length * (3 * allFibMeasures coord + (bitLen sepT + 9) * m + 7) +
    bitLen tBeta + bitLen 1 + 3 + sumTopMeasures topSLP) + 2 * (bitLen sTheta + 9) + 7) +
    bitLen (bound : ℤ) + bitLen 1 + 3
  let Δ_T := (meas + 1) ^ 2 * (meas + 1) + 1
  findSepIntP 0 bound fun t =>
    sepBoundedSLPsP f a Ts.length Δ_T
      (Ts.map fun T => thetaTransversalSLP f.natDegree l m topSLP sTheta E t T)

#assert_computable GaloisGroups.E2E.Primitive.findTransversalSepP

private lemma transversal_sepBounded_hyps {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {l m : ℕ} {topSLP : Fin l → SLP f.natDegree} {coord : Fin l → Fin m → SLP f.natDegree}
    {baseNF : Fin l → NFData} {topGens : List (Perm (Fin l))} {baseCap : ℕ} {G : Subgroup (Wr m l)}
    {H0_els M_els : List (Perm (Fin m))}
    (hc : Case2CoreHyp a ℓ topSLP coord baseNF topGens baseCap G)
    (hG_fib : ∀ w ∈ G, ∀ c : Fin l, w.left c ∈ H0_els)
    (hH : ExplicitSubgroup H0_els H0_els) (hM : ExplicitSubgroup H0_els M_els)
    (sepT tBeta sTheta : ℤ) (Ts : List (Fin l → Perm (Fin m)))
    (hTs_mem : ∀ T ∈ Ts, ∀ c, T c ∈ H0_els)
    (hTs_closed : ∀ T ∈ Ts, ∀ w ∈ G,
      (fun c => cosetRep H0_els M_els (w.left c * T (w.right⁻¹ c))) ∈ Ts)
    {bound : ℕ} {t : ℤ} (ht0 : 0 ≤ t) (ht_le : t ≤ bound) :
    let E := betaProdSLP f.natDegree coord sepT M_els tBeta
    let meas := 2 * l * (3 * (2 * M_els.length * (3 * allFibMeasures coord + (bitLen sepT + 9) * m + 7) +
      bitLen tBeta + bitLen 1 + 3 + sumTopMeasures topSLP) + 2 * (bitLen sTheta + 9) + 7) +
      bitLen (bound : ℤ) + bitLen 1 + 3
    let Δ_T := (meas + 1) ^ 2 * (meas + 1) + 1
    let Es := Ts.map fun T => thetaTransversalSLP f.natDegree l m topSLP sTheta E t T
    let Eset : Finset ℂ := Finset.univ.image fun idx : Fin Ts.length =>
      slpVal ℓ (thetaTransversalSLP f.natDegree l m topSLP sTheta E t Ts[idx])
    (∀ e ∈ Eset, e ∈ rootField (fQ f) ℂ) ∧
    (∀ e ∈ Eset, IsIntegral ℤ e) ∧
    (∀ σ : rootField (fQ f) ℂ ≃ₐ[ℚ] rootField (fQ f) ℂ,
      ∀ x : rootField (fQ f) ℂ, (x : ℂ) ∈ Eset → (σ x : ℂ) ∈ Eset) ∧
    Eset.card ≤ Ts.length + 1 ∧
    (∀ e ∈ Eset, ‖e‖ ≤ (2 : ℝ) ^ (max Δ_T ((Es.map slpΔ).foldr max 1) * (polySize f + 2))) ∧
    (∀ S ∈ Es, slpVal ℓ S ∈ Eset) := by
  intro E meas Δ_T Es Eset
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he; obtain ⟨idx, -, rfl⟩ := Finset.mem_image.1 he; exact slpVal_mem_rootField ℓ _
  · intro e he; obtain ⟨idx, -, rfl⟩ := Finset.mem_image.1 he; exact slpVal_isIntegral hc.hg.1 ℓ _
  · intro σ x hx
    obtain ⟨idx, -, hcx⟩ := Finset.mem_image.1 hx
    have hπ_mem : permOfAut (fQ f) ℂ ℓ σ ∈ GalLab f ℓ := permOfAut_mem (fQ f) ℂ ℓ σ
    have hπ_eq : ∀ i : Fin f.natDegree,
        (σ ⟨(ℓ i : ℂ), mem_rootField (fQ f) ℂ (ℓ i).2⟩ : ℂ) = ℓ (permOfAut (fQ f) ℂ ℓ σ i) :=
      fun i => (coe_permOfAut (fQ f) ℂ ℓ σ i).symm
    have hsx : x = ⟨slpVal ℓ (thetaTransversalSLP f.natDegree l m topSLP sTheta E t Ts[idx]),
        slpVal_mem_rootField ℓ _⟩ := Subtype.ext hcx.symm
    rw [hsx, aut_apply_slpVal ℓ σ hπ_eq]
    obtain ⟨w, hwG, hw_top, hw_coord⟩ := hc.hG_back _ hπ_mem
    have hrel := thetaTransversalSLP_relabel ℓ topSLP sTheta coord sepT tBeta t hH hM
      hw_top hw_coord (hG_fib w hwG) Ts[idx] (hTs_mem _ (List.getElem_mem idx.isLt))
    have hmem_T' := hTs_closed Ts[idx] (List.getElem_mem idx.isLt) w hwG
    obtain ⟨idx', hidx'_lt, hidx'_eq⟩ := List.mem_iff_getElem.1 hmem_T'
    rw [hrel, show (fun c => cosetRep H0_els M_els (w.left c * Ts[idx] (w.right⁻¹ c))) = Ts[idx'] from
      hidx'_eq.symm]
    exact Finset.mem_image.2 ⟨⟨idx', hidx'_lt⟩, Finset.mem_univ _, rfl⟩
  · calc Eset.card ≤ (Finset.univ : Finset (Fin Ts.length)).card := Finset.card_image_le
      _ = Ts.length := Finset.card_fin _
      _ ≤ Ts.length + 1 := Nat.le_succ _
  · intro e he; obtain ⟨idx, -, rfl⟩ := Finset.mem_image.1 he
    have hm1 := thetaTransversalSLP_measure_le f.natDegree l m topSLP sTheta coord sepT tBeta t M_els Ts[idx]
    have hb := bitLen_mono_nonneg ht0 ht_le
    have hm2 : slpMeasure (thetaTransversalSLP f.natDegree l m topSLP sTheta E t Ts[idx]) ≤ meas := by
      dsimp only [meas, E] at hm1 ⊢; omega
    have hΔ1 : slpΔ (thetaTransversalSLP f.natDegree l m topSLP sTheta E t Ts[idx]) ≤ Δ_T := by
      unfold slpΔ; unfold slpMeasure at hm2
      exact Nat.succ_le_succ (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega))
    have hΔ := hΔ1.trans (le_max_left Δ_T ((Es.map slpΔ).foldr max 1))
    exact (slp_val_le _ (fun k => (ℓ k : ℂ)) (fun k => norm_root_le hc.hg.1 (ℓ k).2)).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hΔ))
  · intro S hS; obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hS
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hT
    exact Finset.mem_image.2 ⟨⟨idx, hidx⟩, Finset.mem_univ _, rfl⟩

theorem findTransversalSepP_spec {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {l m : ℕ} {topSLP : Fin l → SLP f.natDegree} {coord : Fin l → Fin m → SLP f.natDegree}
    {baseNF : Fin l → NFData} {topGens : List (Perm (Fin l))} {baseCap : ℕ} {G : Subgroup (Wr m l)}
    (hc : Case2CoreHyp a ℓ topSLP coord baseNF topGens baseCap G)
    (sepT tBeta sTheta : ℤ) {H0_els M_els : List (Perm (Fin m))}
    (hG_fib : ∀ w ∈ G, ∀ c : Fin l, w.left c ∈ H0_els)
    (hH : ExplicitSubgroup H0_els H0_els) (hM : ExplicitSubgroup H0_els M_els)
    (hsep_theta : ∀ c₁ c₂ : Fin l, ∀ q₁ q₂ : Perm (Fin m),
      q₁ ∈ cosetReps H0_els M_els → q₂ ∈ cosetReps H0_els M_els → (c₁, q₁) ≠ (c₂, q₂) →
      slpVal ℓ (thetaBlockSLP f.natDegree topSLP sTheta (betaProdSLP f.natDegree coord sepT M_els tBeta) c₁ q₁) ≠
      slpVal ℓ (thetaBlockSLP f.natDegree topSLP sTheta (betaProdSLP f.natDegree coord sepT M_els tBeta) c₂ q₂))
    (Ts : List (Fin l → Perm (Fin m))) (hTs_pos : 0 < Ts.length) (hTs_nd : Ts.Nodup)
    (hTs_Q : ∀ T ∈ Ts, ∀ c, T c ∈ cosetReps H0_els M_els)
    (hTs_closed : ∀ T ∈ Ts, ∀ w ∈ G,
      (fun c => cosetRep H0_els M_els (w.left c * T (w.right⁻¹ c))) ∈ Ts) :
    let tT := (findTransversalSepP f a topSLP coord sepT tBeta sTheta M_els Ts).run O
    0 ≤ tT ∧ tT ≤ ((Ts.length ^ 2 * l : ℕ) : ℤ) ∧
    ∀ i₁ i₂ : Fin Ts.length, i₁ ≠ i₂ →
      slpVal ℓ (thetaTransversalSLP f.natDegree l m topSLP sTheta
        (betaProdSLP f.natDegree coord sepT M_els tBeta) tT Ts[i₁]) ≠
      slpVal ℓ (thetaTransversalSLP f.natDegree l m topSLP sTheta
        (betaProdSLP f.natDegree coord sepT M_els tBeta) tT Ts[i₂]) := by
  classical
  set Q := cosetReps H0_els M_els
  set E := betaProdSLP f.natDegree coord sepT M_els tBeta
  set bound := Ts.length ^ 2 * l
  set meas := 2 * l * (3 * (2 * M_els.length * (3 * allFibMeasures coord + (bitLen sepT + 9) * m + 7) +
    bitLen tBeta + bitLen 1 + 3 + sumTopMeasures topSLP) + 2 * (bitLen sTheta + 9) + 7) +
    bitLen (bound : ℤ) + bitLen 1 + 3
  set Δ_T := (meas + 1) ^ 2 * (meas + 1) + 1
  have hTs_H0 : ∀ T ∈ Ts, ∀ c, T c ∈ H0_els := fun T hT c => cosetReps_mem_H0 hH (hTs_Q T hT c)
  have hex : ∃ k : ℕ, k ≤ bound ∧
      ((sepBoundedSLPsP f a Ts.length Δ_T
        (Ts.map fun T => thetaTransversalSLP f.natDegree l m topSLP sTheta E (0 + k : ℕ) T)).run O = true) := by
    let Pdiff : Fin Ts.length × Fin Ts.length → ℂ[X] := fun p =>
      ((List.finRange l).map fun c =>
        X - C (slpVal ℓ (thetaBlockSLP f.natDegree topSLP sTheta E c (Ts[p.1] c)))).prod -
      ((List.finRange l).map fun c =>
        X - C (slpVal ℓ (thetaBlockSLP f.natDegree topSLP sTheta E c (Ts[p.2] c)))).prod
    let pairs := (Finset.univ : Finset (Fin Ts.length × Fin Ts.length)).filter fun p => p.1 ≠ p.2
    have hne : ∀ p ∈ pairs, Pdiff p ≠ 0 := by
      intro p hp h0
      have hpne : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2
      have hT_ne : Ts[p.1] ≠ Ts[p.2] := fun h => hpne (Fin.ext (hTs_nd.getElem_inj_iff.1 h))
      obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin l, Ts[p.1] c₀ ≠ Ts[p.2] c₀ := by
        by_contra hall; push Not at hall; exact hT_ne (funext hall)
      set y₁ := slpVal ℓ (thetaBlockSLP f.natDegree topSLP sTheta E c₀ (Ts[p.1] c₀))
      have hev1 : Polynomial.eval y₁ ((List.finRange l).map fun c =>
          X - C (slpVal ℓ (thetaBlockSLP f.natDegree topSLP sTheta E c (Ts[p.1] c)))).prod = 0 := by
        rw [Polynomial.eval_list_prod, List.prod_eq_zero_iff, List.mem_map]
        exact ⟨X - C y₁, List.mem_map.2 ⟨c₀, List.mem_finRange c₀, rfl⟩, by simp⟩
      have hev2 : Polynomial.eval y₁ ((List.finRange l).map fun c =>
          X - C (slpVal ℓ (thetaBlockSLP f.natDegree topSLP sTheta E c (Ts[p.2] c)))).prod = 0 := by
        have hsub0 := congrArg (Polynomial.eval y₁) h0
        simp only [Pdiff, Polynomial.eval_sub, Polynomial.eval_zero] at hsub0
        linear_combination hev1 - hsub0
      rw [Polynomial.eval_list_prod, List.prod_eq_zero_iff, List.mem_map] at hev2
      obtain ⟨_, hmem_lin, heq0⟩ := hev2
      rw [List.mem_map] at hmem_lin
      obtain ⟨c₂, _, rfl⟩ := hmem_lin
      have hy_eq : y₁ = slpVal ℓ (thetaBlockSLP f.natDegree topSLP sTheta E c₂ (Ts[p.2] c₂)) := by
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at heq0
        exact sub_eq_zero.1 heq0
      have hpr_eq : (c₀, Ts[p.1] c₀) = (c₂, Ts[p.2] c₂) := by
        by_contra hpr_ne
        exact hsep_theta c₀ c₂ (Ts[p.1] c₀) (Ts[p.2] c₂) (hTs_Q _ (List.getElem_mem p.1.isLt) c₀)
          (hTs_Q _ (List.getElem_mem p.2.isLt) c₂) hpr_ne hy_eq
      have hc_eq : c₀ = c₂ := congrArg Prod.fst hpr_eq
      have hq_eq : Ts[p.1] c₀ = Ts[p.2] c₂ := congrArg Prod.snd hpr_eq
      rw [← hc_eq] at hq_eq
      exact hc₀ hq_eq
    have hdeg : ∀ p ∈ pairs, (Pdiff p).natDegree ≤ l := fun p _ => by
      have hprod_deg : ∀ T : Fin l → Perm (Fin m),
          ((List.finRange l).map fun c =>
            X - C (slpVal ℓ (thetaBlockSLP f.natDegree topSLP sTheta E c (T c)))).prod.natDegree ≤ l := fun T =>
        (natDegree_list_prod_le _).trans (by
          have : (((List.finRange l).map fun c =>
              X - C (slpVal ℓ (thetaBlockSLP f.natDegree topSLP sTheta E c (T c)))).map natDegree).sum = l := by
            rw [List.map_map]; simp [Function.comp_def]
          omega)
      exact (natDegree_sub_le _ _).trans (max_le (hprod_deg _) (hprod_deg _))
    have hpairs_le : pairs.card ≤ Ts.length ^ 2 - 1 := by
      let z0 : Fin Ts.length := ⟨0, hTs_pos⟩
      have hss : pairs ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun heq => by
        have := heq ▸ Finset.mem_univ (z0, z0)
        simp [pairs] at this⟩
      have hlt := Finset.card_lt_card hss
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hlt
      have : Ts.length * Ts.length = Ts.length ^ 2 := (sq _).symm
      omega
    have hcard_lt : pairs.card * l < bound + 1 := by
      have hl1 : 1 ≤ l := hc.hl
      have hT2 : 1 ≤ Ts.length ^ 2 := by nlinarith only [hTs_pos]
      have hsub : (Ts.length ^ 2 - 1) * l + l = Ts.length ^ 2 * l := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hT2]
      calc pairs.card * l ≤ (Ts.length ^ 2 - 1) * l := Nat.mul_le_mul_right l hpairs_le
        _ < bound + 1 := by dsimp only [bound]; omega
    obtain ⟨k, hk_le, hk_nroot⟩ := exists_nat_not_isRoot_family pairs Pdiff l bound hne hdeg hcard_lt
    refine ⟨k, hk_le, ?_⟩
    rw [show ((0 + k : ℕ) : ℤ) = (k : ℤ) by omega]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      transversal_sepBounded_hyps hc hG_fib hH hM sepT tBeta sTheta Ts hTs_H0 hTs_closed
        (t := (k : ℤ)) (bound := bound) (by omega) (by exact_mod_cast hk_le)
    rw [sepBoundedSLPsP_spec hO hc.hg h1 h2 h3 h4 h5 h6]
    intro i₁ i₂ hne_i heq
    have hi₁ : i₁.1 < Ts.length := by simpa using i₁.isLt
    have hi₂ : i₂.1 < Ts.length := by simpa using i₂.isLt
    have hmem_p : (⟨i₁.1, hi₁⟩, ⟨i₂.1, hi₂⟩) ∈ pairs :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hne_i (Fin.ext (by simpa using congrArg Fin.val h))⟩
    apply hk_nroot _ hmem_p
    change Polynomial.eval (k : ℂ) (Pdiff _) = 0
    simp only [Pdiff, Polynomial.eval_sub, Polynomial.eval_list_prod, List.map_map,
      Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have h1' : slpVal ℓ (thetaTransversalSLP f.natDegree l m topSLP sTheta E (k : ℤ) Ts[i₁.1]) =
        slpVal ℓ (thetaTransversalSLP f.natDegree l m topSLP sTheta E (k : ℤ) Ts[i₂.1]) := by
      simpa [List.getElem_map] using heq
    simp only [slpVal] at h1'
    rw [thetaTransversalSLP_eval, thetaTransversalSLP_eval] at h1'
    simpa [slpVal, sub_eq_zero] using h1'
  have hspec := findSepIntP_spec O 0 bound
    (fun t => sepBoundedSLPsP f a Ts.length Δ_T
      (Ts.map fun T => thetaTransversalSLP f.natDegree l m topSLP sTheta E t T)) hex
  set tT := (findTransversalSepP f a topSLP coord sepT tBeta sTheta M_els Ts).run O
  have ht0 : 0 ≤ tT := by
    have h := hspec.1
    simp only [Nat.cast_zero] at h
    exact h
  have htle : tT ≤ (bound : ℤ) := by
    have h := hspec.2.1
    simp only [Nat.zero_add] at h
    exact h
  refine ⟨ht0, htle, fun i₁ i₂ hne => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    transversal_sepBounded_hyps hc hG_fib hH hM sepT tBeta sTheta Ts hTs_H0 hTs_closed ht0 htle
  have hall := (sepBoundedSLPsP_spec hO hc.hg h1 h2 h3 h4 h5 h6).1 hspec.2.2
  simpa using hall ⟨i₁.1, by simp⟩ ⟨i₂.1, by simp⟩
    (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))

theorem cost_findTransversalSepP {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) {l m : ℕ}
      (topSLP : Fin l → SLP f.natDegree) (coord : Fin l → Fin m → SLP f.natDegree)
      (sepT tBeta sTheta : ℤ) (M_els : List (Perm (Fin m)))
      (Ts : List (Fin l → Perm (Fin m))),
      (findTransversalSepP f a topSLP coord sepT tBeta sTheta M_els Ts).cost O ≤
        K * (inSize f a + l + m + M_els.length + Ts.length + bitLen sepT + bitLen tBeta +
          bitLen sTheta + allFibMeasures coord + sumTopMeasures topSLP + 2) ^ K := by
  obtain ⟨Ks, hKs⟩ := cost_sepBoundedSLPsP hO hA
  refine ⟨2 * Ks * (10 ^ 8) ^ Ks + 12 * Ks + 6,
    fun f a l m topSLP coord sepT tBeta sTheta M_els Ts => ?_⟩
  generalize hN : inSize f a + l + m + M_els.length + Ts.length + bitLen sepT + bitLen tBeta +
    bitLen sTheta + allFibMeasures coord + sumTopMeasures topSLP + 2 = N
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hlN : l ≤ N := by omega
  have hTsN : Ts.length ≤ N := by omega
  have hMN : M_els.length ≤ N := by omega
  have hmN : m ≤ N := by omega
  have hsTN : bitLen sTheta ≤ N := by omega
  have hsepN : bitLen sepT ≤ N := by omega
  have htBN : bitLen tBeta ≤ N := by omega
  have hN2sq : 4 ≤ N ^ 2 := by
    calc (4 : ℕ) = 2 ^ 2 := by norm_num
      _ ≤ N ^ 2 := Nat.pow_le_pow_left hN2 2
  have hNsq : N ≤ N ^ 2 := Nat.le_self_pow (by omega) N
  have h4N : 4 * N ≤ N ^ 3 := (Nat.mul_le_mul_right N hN2sq).trans_eq (by ring)
  have h1_N3 : 1 ≤ N ^ 3 := Nat.one_le_pow 3 N hN1
  set E := betaProdSLP f.natDegree coord sepT M_els tBeta
  set bound := Ts.length ^ 2 * l
  set meas := 2 * l * (3 * (2 * M_els.length * (3 * allFibMeasures coord + (bitLen sepT + 9) * m + 7) +
    bitLen tBeta + bitLen 1 + 3 + sumTopMeasures topSLP) + 2 * (bitLen sTheta + 9) + 7) +
    bitLen (bound : ℤ) + bitLen 1 + 3
  set Δ_T := (meas + 1) ^ 2 * (meas + 1) + 1
  have hbound_le : bound ≤ N ^ 3 := by
    calc bound = Ts.length ^ 2 * l := rfl
      _ ≤ N ^ 2 * N := Nat.mul_le_mul (Nat.pow_le_pow_left hTsN 2) hlN
      _ = N ^ 3 := by ring
  have hbit_of_le : ∀ k : ℕ, k ≤ bound → bitLen ((0 + k : ℕ) : ℤ) ≤ 3 * N + 2 := fun k hk => by
    have hlt : k < 2 ^ (3 * N) :=
      lt_of_le_of_lt (hk.trans hbound_le)
        (calc N ^ 3 < (2 ^ N) ^ 3 := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by norm_num)
          _ = 2 ^ (3 * N) := by rw [← pow_mul]; ring_nf)
    have hsz : Nat.size ((0 + k : ℕ) : ℤ).natAbs ≤ 3 * N := by simpa using Nat.size_le.2 hlt
    simp only [bitLen]; omega
  have hbit1 : bitLen (1 : ℤ) ≤ 2 := by simp [bitLen]
  have hmeas_le : meas + 1 ≤ 220 * N ^ 4 := by
    have hA' : 3 * allFibMeasures coord + (bitLen sepT + 9) * m + 7 ≤ 15 * N ^ 2 := by
      have ha : allFibMeasures coord ≤ N := by omega
      have hb : bitLen sepT + 9 ≤ 6 * N := by omega
      have hb' : (bitLen sepT + 9) * m ≤ 6 * N * N := Nat.mul_le_mul hb hmN
      have hsq6 : 6 * N * N = 6 * N ^ 2 := by ring
      omega
    have hX : 2 * M_els.length * (3 * allFibMeasures coord + (bitLen sepT + 9) * m + 7) ≤ 30 * N ^ 3 :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hMN) hA').trans_eq (by ring)
    have hB0 := hbit_of_le bound le_rfl
    have hbb : bitLen (bound : ℤ) ≤ 3 * N + 2 := by simpa using hB0
    have htop : sumTopMeasures topSLP ≤ N := by omega
    have hW : 3 * (2 * M_els.length * (3 * allFibMeasures coord + (bitLen sepT + 9) * m + 7) +
        bitLen tBeta + bitLen 1 + 3 + sumTopMeasures topSLP) + 2 * (bitLen sTheta + 9) + 7 ≤
        105 * N ^ 3 := by
      omega
    have hY : 2 * l * (3 * (2 * M_els.length * (3 * allFibMeasures coord + (bitLen sepT + 9) * m + 7) +
        bitLen tBeta + bitLen 1 + 3 + sumTopMeasures topSLP) + 2 * (bitLen sTheta + 9) + 7) ≤
        210 * N ^ 4 :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hlN) hW).trans_eq (by ring)
    have hN4 : N ≤ N ^ 4 := Nat.le_self_pow (by omega) N
    dsimp only [meas]
    omega
  have hΔ_le : Δ_T ≤ 11000000 * N ^ 12 := by
    have hsq : (meas + 1) ^ 2 * (meas + 1) ≤ (220 * N ^ 4) ^ 2 * (220 * N ^ 4) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hmeas_le 2) hmeas_le
    have h220 : (220 * N ^ 4) ^ 2 * (220 * N ^ 4) = 10648000 * N ^ 12 := by ring
    have h1_N12 : 1 ≤ N ^ 12 := Nat.one_le_pow 12 N hN1
    dsimp only [Δ_T]; omega
  have hStepCost : ∀ k : ℕ, k ≤ bound →
      (sepBoundedSLPsP f a Ts.length Δ_T
        (Ts.map fun T => thetaTransversalSLP f.natDegree l m topSLP sTheta E ((0 + k : ℕ) : ℤ) T)).cost O ≤
        Ks * (12000000 * N ^ 12) ^ Ks := by
    intro k hk
    set Es := Ts.map fun T => thetaTransversalSLP f.natDegree l m topSLP sTheta E ((0 + k : ℕ) : ℤ) T
    refine (hKs f a Ts.length Δ_T Es).trans (Nat.mul_le_mul_left Ks (Nat.pow_le_pow_left ?_ Ks))
    have hlen : Es.length ≤ N := by simp [Es]; omega
    have hmem_meas : ∀ z ∈ Es, slpMeasure z ≤ meas := fun z hz => by
      obtain ⟨T, -, rfl⟩ := List.mem_map.1 hz
      have hm1 := thetaTransversalSLP_measure_le f.natDegree l m topSLP sTheta coord sepT tBeta
        ((0 + k : ℕ) : ℤ) M_els T
      have hkZ : ((0 + k : ℕ) : ℤ) ≤ (bound : ℤ) := by omega
      have hbk := bitLen_mono_nonneg (by omega : (0 : ℤ) ≤ ((0 + k : ℕ) : ℤ)) hkZ
      dsimp only [meas, E] at hm1 ⊢
      omega
    have hsum : (Es.map slpMeasure).sum ≤ 220 * N ^ 5 := by
      have h1 : (Es.map slpMeasure).sum ≤ (Es.map fun _ => meas).sum :=
        List.sum_le_sum fun z hz => hmem_meas z hz
      simp only [List.map_const', List.sum_replicate, smul_eq_mul] at h1
      have hm220 : meas ≤ 220 * N ^ 4 := by omega
      calc (Es.map slpMeasure).sum ≤ Es.length * meas := h1
        _ ≤ N * (220 * N ^ 4) := Nat.mul_le_mul hlen hm220
        _ = 220 * N ^ 5 := by ring
    have hN5_N12 : N ^ 5 ≤ N ^ 12 := Nat.pow_le_pow_right hN1 (by omega)
    have hN_N12 : N ≤ N ^ 12 := Nat.le_self_pow (by omega) N
    have h1_N12 : 1 ≤ N ^ 12 := Nat.one_le_pow 12 N hN1
    omega
  refine (cost_findSepIntP_le O 0 bound _
    (fun t => sepBoundedSLPsP f a Ts.length Δ_T
      (Ts.map fun T => thetaTransversalSLP f.natDegree l m topSLP sTheta E t T)) hStepCost).trans ?_
  have hb1 : bound + 1 ≤ 2 * N ^ 3 := by omega
  have hpow : 12000000 ^ Ks ≤ (10 ^ 8) ^ Ks := Nat.pow_le_pow_left (by norm_num) Ks
  calc (bound + 1) * (Ks * (12000000 * N ^ 12) ^ Ks)
      ≤ (2 * N ^ 3) * (Ks * ((10 ^ 8) ^ Ks * N ^ (12 * Ks))) := by
        rw [mul_pow, ← pow_mul N 12 Ks]
        exact Nat.mul_le_mul hb1 (Nat.mul_le_mul_left Ks (Nat.mul_le_mul_right _ hpow))
    _ = (2 * Ks * (10 ^ 8) ^ Ks) * N ^ (12 * Ks + 3) := by ring
    _ ≤ (2 * Ks * (10 ^ 8) ^ Ks + 12 * Ks + 6) * N ^ (2 * Ks * (10 ^ 8) ^ Ks + 12 * Ks + 6) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hN1 (by omega))

end ThetaAndTransversalSLPs

end GaloisGroups.E2E.Primitive
