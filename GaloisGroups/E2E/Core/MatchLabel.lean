import Mathlib
import GaloisGroups.E2E.Core.LabApprox

/-!
# Identifying an approximate value with a root label

`matchLabelP f a z` computes approximations of the labelled roots to `sepPrec f` bits (beyond the
separation `2^{-(s+1)n²}` of the roots, `rootSep`) and returns the label whose approximation is
nearest to `z`. When `z` is three times closer to `α_i` than `α_i` is to every other root, the
answer is `i` (`matchLabel_spec`). With the cost bound (`matchLabel_cost`) this is the contract
`MatchLabelSpec`, under the answer-size hypothesis (`matchLabelSpec_of_ansSize`).
-/

namespace GaloisGroups.E2E.Core

open Polynomial GaloisGroups GaloisGroups.E2E

noncomputable section

/-! ### Separation of the roots -/

theorem conjClosed_roots {f : ℤ[X]} (hm : f.Monic) :
    ConjClosed ((fQ f).aroots ℂ).toFinset := by
  intro e he w hw
  have h0 : fQ f ≠ 0 := fQ_ne_zero hm.ne_zero
  rw [Multiset.mem_toFinset, mem_aroots] at he ⊢
  refine ⟨h0, ?_⟩
  have hint : IsIntegral ℚ e := IsAlgebraic.isIntegral ⟨_, h0, he.2⟩
  obtain ⟨q, hq⟩ := minpoly.dvd ℚ e he.2
  rw [hq, aeval_mul, hw, zero_mul]

/-- **Root separation.** Distinct complex roots of monic separable `f ∈ ℤ[X]` are at distance at
least `2^{-(size f + 1) n²}`. -/
theorem rootSep {f : ℤ[X]} (hm : f.Monic) (hsep : (fQ f).Separable) {x y : ℂ}
    (hx : x ∈ (fQ f).rootSet ℂ) (hy : y ∈ (fQ f).rootSet ℂ) (hxy : x ≠ y) :
    ((2 : ℝ) ^ ((polySize f + 1) * f.natDegree ^ 2))⁻¹ ≤ ‖x - y‖ := by
  classical
  have h0 : fQ f ≠ 0 := fQ_ne_zero hm.ne_zero
  set E := ((fQ f).aroots ℂ).toFinset
  have hmemE : ∀ z, z ∈ (fQ f).rootSet ℂ → z ∈ E := fun z hz => by
    rw [Multiset.mem_toFinset]
    exact (mem_rootSet.1 hz).2 |> fun h => (mem_aroots.2 ⟨h0, h⟩)
  have hEroot : ∀ z ∈ E, z ∈ (fQ f).rootSet ℂ := fun z hz => by
    rw [Multiset.mem_toFinset, mem_aroots] at hz
    exact (mem_rootSet_of_ne h0).2 hz.2
  have hcard : E.card ≤ f.natDegree := by
    rw [← natDegree_fQ]
    exact (Multiset.toFinset_card_le _).trans (card_roots' _ |>.trans natDegree_map_le)
  have hB : (1 : ℝ) ≤ 2 ^ polySize f := one_le_pow₀ (by norm_num)
  have h := separation_of_card_le (conjClosed_roots hm)
    (fun z hz => isIntegral_root hm ⟨z, hEroot z hz⟩) hB
    (fun z hz => norm_root_le hm (hEroot z hz)) hcard (hmemE x hx) (hmemE y hy) hxy
  refine le_trans (le_of_eq ?_) h
  rw [← pow_succ', ← pow_mul]

/-! ### The program -/

/-- Precision for identifying labels. -/
def sepPrec (f : ℤ[X]) : ℕ := (polySize f + 1) * f.natDegree ^ 2 + 3

/-- One step of the search for the nearest label. -/
def labelStep (v : ℕ → ℚ) (st : ℚ × ℕ) (k : ℕ) : ℚ × ℕ :=
  if st.1 ≤ v k then st else (v k, k)

/-- The step as a program.

Uncharged local steps: constant-size bookkeeping only. -/
def labelStepP (z : ℚ × ℚ) (c : List (ℚ × ℚ)) (st : ℚ × ℕ) (k : ℕ) : GProg (ℚ × ℕ) := do
  let d ← distSqP z (c.getD k (0, 0))
  let b ← qleP st.1 d
  pure (if b then st else (d, k))

/-- **Label matching.**

Uncharged local steps: `List.range n` and the final bound test on the index; `O(n)` list cells, each iteration charged by the queries of `labelStepP`. -/
def matchLabelP (f : ℤ[X]) (a : List (ℚ × ℚ)) (z : ℚ × ℚ) : GProg (Option (Fin f.natDegree)) := do
  let c ← labApproxP f a (sepPrec f)
  let d₀ ← distSqP z (c.getD 0 (0, 0))
  let r ← (List.range f.natDegree).foldlM (labelStepP z c) (d₀, 0)
  pure (if h : r.2 < f.natDegree then some ⟨r.2, h⟩ else none)

theorem foldl_labelStep (v : ℕ → ℚ) (l : List ℕ) (st : ℚ × ℕ) (hst : st.1 = v st.2) :
    let r := l.foldl (labelStep v) st
    r.1 = v r.2 ∧ (r.2 = st.2 ∨ r.2 ∈ l) ∧ r.1 ≤ st.1 ∧ ∀ k ∈ l, r.1 ≤ v k := by
  induction l generalizing st with
  | nil => simp [hst]
  | cons k l ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    by_cases h : st.1 ≤ v k
    · have e : labelStep v st k = st := by simp [labelStep, h]
      rw [e]
      obtain ⟨h1, h2, h3, h4⟩ := ih st hst
      exact ⟨h1, h2.imp_right Or.inr, h3, h3.trans h, h4⟩
    · have e : labelStep v st k = (v k, k) := by simp [labelStep, h]
      rw [e]
      obtain ⟨h1, h2, h3, h4⟩ := ih (v k, k) rfl
      exact ⟨h1, Or.inr h2,
        h3.trans (le_of_lt (not_le.1 h)), h3, h4⟩

variable {O : GOracle}

theorem run_labelStepP (hO : Level0Spec O) (z : ℚ × ℚ) (c : List (ℚ × ℚ)) (st : ℚ × ℕ) (k : ℕ) :
    (labelStepP z c st k).run O = labelStep (fun k => distSq z (c.getD k (0, 0))) st k := by
  simp only [labelStepP, Prog.run_bind, run_distSqP hO, run_qleP hO, Prog.run_pure', labelStep,
    decide_eq_true_eq]

/-- **Correctness of label matching**, for monic separable `f`. -/
theorem matchLabel_spec' (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hs : SepInput f a ℓ) (z : ℚ × ℚ) (i : Fin f.natDegree)
    (hz : ∀ j, j ≠ i → 3 * ‖toC z - ℓ i‖ < ‖(ℓ i : ℂ) - ℓ j‖) :
    (matchLabelP f a z).run O = some i := by
  have ⟨hm, hsep, _, _⟩ := hs
  obtain ⟨hclen, hc⟩ := labApprox_spec' hO hs (sepPrec f)
  set c := (labApproxP f a (sepPrec f)).run O
  set v : ℕ → ℚ := fun k => distSq z (c.getD k (0, 0))
  simp only [matchLabelP, Prog.run_bind, run_distSqP hO, run_foldlM, Prog.run_pure']
  have hfold : (List.range f.natDegree).foldl (fun s x => (labelStepP z c s x).run O)
      (v 0, 0) = (List.range f.natDegree).foldl (labelStep v) (v 0, 0) := by
    congr 1
    funext s x
    exact run_labelStepP hO z c s x
  change (if h : ((List.range f.natDegree).foldl (fun s x => (labelStepP z c s x).run O)
      (v 0, 0)).2 < f.natDegree then some ⟨_, h⟩ else none) = some i
  rw [hfold]
  obtain ⟨h1, h2, -, h4⟩ := foldl_labelStep v (List.range f.natDegree) (v 0, 0) rfl
  set r := (List.range f.natDegree).foldl (labelStep v) (v 0, 0)
  have hn : 0 < f.natDegree := lt_of_le_of_lt (Nat.zero_le _) i.2
  have hr : r.2 < f.natDegree := by
    rcases h2 with h | h
    · rw [h]; exact hn
    · exact List.mem_range.1 h
  rw [dite_cond_eq_true (eq_true hr)]
  congr 1
  -- the nearest approximation belongs to label `i`
  by_contra hne
  set k : Fin f.natDegree := ⟨r.2, hr⟩
  have hki : k ≠ i := fun h => hne (by rw [← h])
  have hmin := h4 i (List.mem_range.2 i.2)
  rw [h1] at hmin
  simp only [v] at hmin
  rw [distSq_le_iff] at hmin
  set ε : ℝ := (2 : ℝ) ^ (-(sepPrec f : ℤ))
  have hck := hc k
  have hci := hc i
  have hsepik := rootSep hm hsep (ℓ i).2 (ℓ k).2 (fun h => hki (ℓ.injective (Subtype.ext h)).symm)
  have hzk := hz k hki
  set s : ℝ := ((2 : ℝ) ^ ((polySize f + 1) * f.natDegree ^ 2))⁻¹
  have hε : 6 * ε < s := by
    have : ε = s / 8 := by
      simp only [ε, s, sepPrec, zpow_neg, zpow_natCast, pow_add]
      ring
    have hs : 0 < s := by positivity
    linarith
  have t1 : ‖toC z - ℓ k‖ - ε ≤ ‖toC z - toC (c.getD k (0, 0))‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub (toC z) (toC (c.getD k (0, 0))) (ℓ k : ℂ)
    linarith
  have t2 : ‖toC z - toC (c.getD i (0, 0))‖ ≤ ‖toC z - ℓ i‖ + ε := by
    have := norm_sub_le_norm_sub_add_norm_sub (toC z) (ℓ i : ℂ) (toC (c.getD i (0, 0)))
    rw [norm_sub_rev (ℓ i : ℂ)] at this
    linarith
  have t3 : ‖(ℓ i : ℂ) - ℓ k‖ ≤ ‖toC z - ℓ i‖ + ‖toC z - ℓ k‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub (ℓ i : ℂ) (toC z) (ℓ k : ℂ)
    rw [norm_sub_rev (ℓ i : ℂ) (toC z)] at this
    exact this
  have hmin' : ‖toC z - toC (c.getD r.2 (0, 0))‖ ≤ ‖toC z - toC (c.getD i (0, 0))‖ := hmin
  change ‖toC z - toC (c.getD k (0, 0))‖ ≤ _ at hmin'
  have hnn := norm_nonneg (toC z - ℓ i)
  nlinarith

/-! ### Cost -/

/-- **Correctness of label matching.** -/
theorem matchLabel_spec (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (z : ℚ × ℚ) (i : Fin f.natDegree)
    (hz : ∀ j, j ≠ i → 3 * ‖toC z - ℓ i‖ < ‖(ℓ i : ℂ) - ℓ j‖) :
    (matchLabelP f a z).run O = some i :=
  matchLabel_spec' hO (GoodInput.sepInput hg) z i hz

theorem labApprox_mem (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {P : ℕ} {w : ℚ × ℚ}
    (hw : w ∈ (labApproxP f a P).run O) :
    w ∈ ansRoots O f (matchPrec f a P) ∨ w = (0, 0) := by
  rw [run_labApproxP hO, List.mem_map] at hw
  obtain ⟨z, -, rfl⟩ := hw
  cases hb : ansRoots O f (matchPrec f a P) with
  | nil => right; rfl
  | cons w ws => left; exact nearest_mem z w ws

theorem approxSize_zero : approxSize ((0, 0) : ℚ × ℚ) = 6 := by
  simp [approxSize, ratSize, bitLen]

theorem approxSize_getD_le {c : List (ℚ × ℚ)} {B : ℕ} (hc : ∀ w ∈ c, approxSize w ≤ B) (k : ℕ) :
    approxSize (c.getD k (0, 0)) ≤ B + 6 := by
  rcases lt_or_ge k c.length with hk | hk
  · rw [List.getD_eq_getElem _ _ hk]; have := hc _ (List.getElem_mem hk); omega
  · rw [List.getD_eq_default _ _ hk, approxSize_zero]; omega

theorem queries_labelStepP (z : ℚ × ℚ) (c : List (ℚ × ℚ)) (st : ℚ × ℕ) (k : ℕ) :
    (labelStepP z c st k).queries O = 6 := by
  simp [labelStepP, queries_distSqP]

theorem allQ_labelFold (hO : Level0Spec O) (z : ℚ × ℚ) (c : List (ℚ × ℚ)) {B : ℕ}
    (hc : ∀ k, approxSize (c.getD k (0, 0)) ≤ B) (l : List ℕ) (st : ℚ × ℕ)
    (hst : st.1 = distSq z (c.getD st.2 (0, 0))) :
    (l.foldlM (labelStepP z c) st).AllQ O fun q => q.size ≤ 16 * (approxSize z + B) := by
  refine allQ_foldlM_inv (labelStepP z c) l (fun s => s.1 = distSq z (c.getD s.2 (0, 0))) st hst
    ?_ ?_
  · intro s k hs _
    rw [run_labelStepP hO]
    unfold labelStep
    split_ifs
    · exact hs
    · rfl
  · intro s k hs _
    simp only [labelStepP, allQ_bind, allQ_qleP, allQ_pure, and_true, run_distSqP hO]
    refine ⟨allQ_mono O (fun q hq => by have := hc k; omega) _ (allQ_distSqP hO z _), ?_⟩
    simp only [Query.size, PrimOp.size, hs]
    have := ratSize_distSq_le z (c.getD s.2 (0, 0))
    have := ratSize_distSq_le z (c.getD k (0, 0))
    have := hc k
    have := hc s.2
    omega

/-- **Cost of label matching.** -/
theorem matchLabel_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a z, (matchLabelP f a z).cost O ≤
      K * (f.natDegree + inSize f a + approxSize z + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := labApprox_cost hO hA
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨KA, hKA⟩ := hA
  let SP : ℕ → ℕ := fun X => (X + 1) * X ^ 2 + 3
  let E : ℕ → ℕ := fun X => (X + SP X) + matchExp (X + SP X) (X + SP X + 2) + 2
  let Bc : ℕ → ℕ := fun X => KA * (X + E X + 2) ^ KA + 12
  let S : ℕ → ℕ := fun X => 16 * (X + Bc X)
  let G : ℕ → ℕ := fun X => K₁ * (X + SP X + 2) ^ K₁ + (6 + 6 * X) * (K₀ * (S X + 2) ^ K₀)
  have hSP : PolyB SP := polyB_add (polyB_mul (polyB_add polyB_id (polyB_const 1))
    (polyB_pow polyB_id 2)) (polyB_const 3)
  have hXS : PolyB fun X => X + SP X := polyB_add polyB_id hSP
  have hE : PolyB E := polyB_add (polyB_add hXS (polyB_comp (h := fun Y => matchExp Y (Y + 2))
    (g := fun X => X + SP X) polyB_matchExp hXS)) (polyB_const 2)
  have hBc : PolyB Bc := polyB_add (polyB_mul (polyB_const KA)
    (polyB_pow (polyB_add (polyB_add polyB_id hE) (polyB_const 2)) KA)) (polyB_const 12)
  have hS : PolyB S := polyB_mul (polyB_const 16) (polyB_add polyB_id hBc)
  have hG : PolyB G := polyB_add (polyB_mul (polyB_const K₁)
    (polyB_pow (polyB_add hXS (polyB_const 2)) K₁))
    (polyB_mul (polyB_add (polyB_const 6) (polyB_mul (polyB_const 6) polyB_id))
      (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add hS (polyB_const 2)) K₀)))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a z => le_trans ?_ (hK (f.natDegree + inSize f a + approxSize z))⟩
  set X := f.natDegree + inSize f a + approxSize z with hX
  have hin : inSize f a ≤ X := by omega
  have hsp : sepPrec f ≤ SP X := by
    unfold sepPrec
    have hps : polySize f ≤ X := by unfold inSize at hin; omega
    have : f.natDegree ≤ X := by omega
    have : (polySize f + 1) * f.natDegree ^ 2 ≤ (X + 1) * X ^ 2 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left this 2)
    simp only [SP]; omega
  set c := (labApproxP f a (sepPrec f)).run O
  set P' := matchPrec f a (sepPrec f)
  have hP' : P' ≤ E X := by
    have h1 := matchPrec_le f a (sepPrec f)
    have h2 := matchExp_mono (n := inSize f a + sepPrec f) (n' := X + SP X)
      (T := inSize f a + sepPrec f + 2) (T' := X + SP X + 2) (by omega) (by omega)
    simp only [E]; omega
  have hcw : ∀ w ∈ c, approxSize w ≤ KA * (X + E X + 2) ^ KA + 6 := by
    intro w hw
    rcases labApprox_mem hO hw with hw | rfl
    · have h1 : approxSize w ≤ approxListSize (ansRoots O f P') := approxSize_le_of_mem hw
      have h2 := hKA (.approxRoots f P')
      change approxListSize (ansRoots O f P') ≤ KA * (polySize f + P' + 2) ^ KA at h2
      have h3 : KA * (polySize f + P' + 2) ^ KA ≤ KA * (X + E X + 2) ^ KA := by
        refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
        have : polySize f ≤ X := by unfold inSize at hin; omega
        omega
      omega
    · rw [approxSize_zero]; omega
  have hcsize : ∀ k, approxSize (c.getD k (0, 0)) ≤ Bc X := fun k =>
    (approxSize_getD_le hcw k).trans (by simp only [Bc]; omega)
  have hzX : approxSize z ≤ X := by omega
  have hcost1 : (labApproxP f a (sepPrec f)).cost O ≤ K₁ * (X + SP X + 2) ^ K₁ :=
    (hK₁ f a (sepPrec f)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hcost2 : (distSqP z (c.getD 0 (0, 0))).cost O ≤ 5 * (K₀ * (S X + 2) ^ K₀) := by
    have := cost_le_of_allQ_size O hK₀ _ (allQ_mono O (fun q hq => by
      have := hcsize 0; show _ ≤ 16 * (X + Bc X); omega) _ (allQ_distSqP hO z (c.getD 0 (0, 0))))
    rwa [queries_distSqP] at this
  have hcost3 : ((List.range f.natDegree).foldlM (labelStepP z c)
      ((distSqP z (c.getD 0 (0, 0))).run O, 0)).cost O ≤ (6 * X) * (K₀ * (S X + 2) ^ K₀) := by
    have hq := queries_foldlM_le O (labelStepP z c) (List.range f.natDegree)
      ((distSqP z (c.getD 0 (0, 0))).run O, 0) (c := 6) fun s k _ => (queries_labelStepP z c s k).le
    rw [List.length_range] at hq
    have hs := allQ_labelFold hO z c hcsize (List.range f.natDegree)
      ((distSqP z (c.getD 0 (0, 0))).run O, 0) (by rw [run_distSqP hO])
    have := cost_le_of_allQ_size O hK₀ _ (allQ_mono O (fun q hq => by
      show _ ≤ 16 * (X + Bc X); omega) _ hs)
    refine this.trans (Nat.mul_le_mul_right _ (hq.trans ?_))
    omega
  simp only [matchLabelP, Prog.cost_bind, Prog.cost_pure']
  simp only [G]
  nlinarith

/-- `MatchLabelSpec` with the answer-size hypothesis added to the oracle assumptions. -/
def MatchLabelSpecA : Prop :=
  ∃ prog : (f : ℤ[X]) → List (ℚ × ℚ) → (ℚ × ℚ) → GProg (Option (Fin f.natDegree)),
    ∀ O : GOracle, Level0Spec O → AnsSizeBound O →
      (∀ f a ℓ z, GoodInput f a ℓ → ∀ i : Fin f.natDegree,
        (∀ j, j ≠ i → 3 * ‖toC z - ℓ i‖ < ‖(ℓ i : ℂ) - ℓ j‖) → (prog f a z).run O = some i) ∧
      ∃ K : ℕ, ∀ f a z, (prog f a z).cost O ≤ K * (f.natDegree + inSize f a + approxSize z + 2) ^ K

/-- **Contract `MatchLabelSpec`**, under the answer-size hypothesis. -/
theorem matchLabelSpecA : MatchLabelSpecA :=
  ⟨matchLabelP, fun _ hO hA =>
    ⟨fun _ _ _ z hg i hz => matchLabel_spec hO hg z i hz, matchLabel_cost hO hA⟩⟩
end

end GaloisGroups.E2E.Core
