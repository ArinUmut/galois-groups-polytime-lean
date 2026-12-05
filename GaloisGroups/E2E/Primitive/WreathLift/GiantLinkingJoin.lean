import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingBase
/-!
# Giant-Linking Joining Specification (`joinBaseFieldsRefP`)

Exact specification and polynomial cost of `joinBaseFieldsRefP`, the base-field joining subroutine of
`testPairLinkP`. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace GaloisGroups.E2E.Primitive

open Polynomial IntermediateField Equiv MulAction Finset
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

section GiantLinkingSpecs

private lemma coeff_listToPoly (l : List ℚ) (i : ℕ) : (listToPoly l).coeff i = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp [listToPoly]
  | cons a l ih =>
    cases i with
    | zero => simp [listToPoly]
    | succ i => simp [listToPoly, ih, Polynomial.coeff_X_mul]

lemma length_qpolyAdd_le (p q : List ℚ) : (qpolyAdd p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [qpolyAdd]
  | cons _ _ ih => cases q with | nil => simp [qpolyAdd] | cons _ q => simp [qpolyAdd]; have := ih q; omega

lemma length_qpolyMul_le (p q : List ℚ) : (qpolyMul p q).length ≤ p.length + q.length := by
  induction p with
  | nil => simp [qpolyMul]
  | cons a p ih =>
    simp only [qpolyMul, List.length_cons]
    refine (length_qpolyAdd_le _ _).trans ?_
    simp only [qpolyScale, List.length_map, List.length_cons]; omega

private lemma aeval_listToPoly_polyToQList (μ : ℤ[X]) (z : ℂ) :
    aeval z (listToPoly (polyToQList μ)) = aeval z (fQ μ) := by
  have h1 : listToPoly (polyToQList μ) = fQ μ := by
    ext k; rw [coeff_listToPoly, polyToQList]
    by_cases hk : k < μ.natDegree + 1
    · simp [List.getD_eq_getElem?_getD, hk, fQ]
    · have hk' : μ.natDegree < k := by omega
      simp [List.getD_eq_getElem?_getD, hk, fQ, Polynomial.coeff_eq_zero_of_natDegree_lt hk']
  rw [h1]

/-- Algebraic evaluation correctness of `qpolyHorner`. -/
lemma eltVal_qpolyHorner (K : NFData) (p coord : List ℚ) :
    eltVal K (qpolyHorner p coord) = aeval (eltVal K coord) (listToPoly p) := by
  induction p with
  | nil => simp [qpolyHorner, eltVal, listToPoly]
  | cons q ps ih =>
    simp only [qpolyHorner, List.foldr_cons, listToPoly, map_add, aeval_C, map_mul, aeval_X] at ih ⊢
    rw [eltVal_qpolyAdd, eltVal_qpolyMul, ih]; simp [eltVal, listToPoly]

lemma toC_nfPolyLift (F K : NFData) (coord : List ℚ) (hcoord : eltVal F coord = K.gen)
    (g : NFPoly) : (nfPolyLift coord g).toC F = g.toC K := by
  induction g with
  | nil => simp [nfPolyLift, NFPoly.toC]
  | cons c g ih =>
    simp only [nfPolyLift, List.map_cons, NFPoly.toC] at ih ⊢
    rw [eltVal_qpolyHorner, hcoord, ih]; rfl

private lemma toC_nfPolyMul (K : NFData) (g₁ g₂ : NFPoly) :
    (nfPolyMul g₁ g₂).toC K = g₁.toC K * g₂.toC K := by
  have hadd : ∀ a b : NFPoly, NFPoly.toC K (nfPolyAdd a b) = a.toC K + b.toC K := fun a => by
    induction a with
    | nil => intro b; cases b <;> simp [nfPolyAdd, NFPoly.toC]
    | cons x xs ih =>
      intro b; cases b with
      | nil => simp [nfPolyAdd, NFPoly.toC]
      | cons y ys => simp only [nfPolyAdd, NFPoly.toC, eltVal_qpolyAdd, ih, map_add]; ring
  induction g₁ with
  | nil => simp [nfPolyMul, nfPolyMulAux, NFPoly.toC]
  | cons c cs ih =>
    simp only [nfPolyMul, nfPolyMulAux]
    rw [hadd]
    have hprod : NFPoly.toC K (g₂.map fun d => qpolyMul c d) = C (eltVal K c) * g₂.toC K := by
      clear ih; induction g₂ with
      | nil => simp [NFPoly.toC]
      | cons d ds ihd => simp only [List.map_cons, NFPoly.toC, eltVal_qpolyMul, map_mul]; rw [ihd]; ring
    have htail : NFPoly.toC K ([] :: nfPolyMulAux cs g₂) = X * (NFPoly.toC K cs * g₂.toC K) := by
      simp only [NFPoly.toC, eltVal, listToPoly, map_zero, zero_add]; exact congrArg (X * ·) ih
    rw [hprod, htail]
    change C (eltVal K c) * g₂.toC K + X * (NFPoly.toC K cs * g₂.toC K) = (C (eltVal K c) + X * NFPoly.toC K cs) * g₂.toC K
    ring

private lemma aeval_toC_eq_foldr (K : NFData) (z : ℂ) :
    ∀ g : NFPoly, aeval z (g.toC K) = (g.map (eltVal K)).foldr (fun c acc => c + z * acc) 0
  | [] => by simp [NFPoly.toC]
  | _ :: g => by simp only [NFPoly.toC, map_add, aeval_C, map_mul, aeval_X, List.map_cons, List.foldr_cons, aeval_toC_eq_foldr K z g]; rfl

private lemma aeval_listToPoly_eq_foldr (z : ℂ) :
    ∀ c : List ℚ, aeval z (listToPoly c) = (c.map fun q : ℚ => (q : ℂ)).foldr (fun a acc => a + z * acc) 0
  | [] => by simp [listToPoly]
  | _ :: c => by simp only [listToPoly, map_add, aeval_C, map_mul, aeval_X, List.map_cons, List.foldr_cons, aeval_listToPoly_eq_foldr z c]; rfl

lemma listSize_ge_length (l : List ℚ) : l.length ≤ listSize l := by
  induction l with
  | nil => simp [listSize]
  | cons x _ ih => have : 2 ≤ ratSize x := by unfold ratSize bitLen; omega
                   simp only [listSize, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega

lemma small_qpolyAdd {D k m₁ m₂ : ℕ} {a b : List ℚ}
    (ha : ∀ q ∈ a, Small D k m₁ q) (hb : ∀ q ∈ b, Small D k m₂ q) :
    ∀ q ∈ qpolyAdd a b, Small D k (max m₁ m₂ + 1) q := by
  induction a generalizing b with
  | nil => intro q hq; exact (hb q hq).mono le_rfl (by omega)
  | cons x xs ih => cases b with
    | nil => intro q hq; exact (ha q hq).mono le_rfl (by omega)
    | cons y ys =>
      intro q hq; rcases List.mem_cons.1 hq with rfl | hq
      · exact (ha x List.mem_cons_self |>.mono le_rfl (le_max_left _ _)).add
          (hb y List.mem_cons_self |>.mono le_rfl (le_max_right _ _))
      · exact ih (fun z hz => ha z (List.mem_cons_of_mem _ hz)) (fun z hz => hb z (List.mem_cons_of_mem _ hz)) q hq

lemma small_qpolyMul {D k₁ m₁ k₂ m₂ : ℕ} {a b : List ℚ}
    (ha : ∀ q ∈ a, Small D k₁ m₁ q) (hb : ∀ q ∈ b, Small D k₂ m₂ q) :
    ∀ q ∈ qpolyMul a b, Small D (k₁ + k₂) (a.length + m₁ + m₂) q := by
  induction a with
  | nil => simp [qpolyMul]
  | cons x xs ih =>
    intro q hq; simp only [qpolyMul] at hq
    have hsc : ∀ r ∈ qpolyScale x b, Small D (k₁ + k₂) (m₁ + m₂) r := fun r hr => by
      rcases List.mem_map.1 hr with ⟨y, hy, rfl⟩; exact (ha x List.mem_cons_self).mul (hb y hy)
    have htl : ∀ r ∈ (0 :: qpolyMul xs b), Small D (k₁ + k₂) (xs.length + m₁ + m₂) r := fun r hr => by
      rcases List.mem_cons.1 hr with rfl | hr; exact small_zero _ _ _; exact ih (fun z hz => ha z (List.mem_cons_of_mem _ hz)) r hr
    exact (small_qpolyAdd hsc htl q hq).mono le_rfl (by simp only [List.length_cons]; omega)

/-- Polynomial bit-size bound for `qpolyHorner`. -/
lemma listSize_qpolyHorner_le (p coord : List ℚ) :
    listSize (qpolyHorner p coord) ≤
      256 * (p.length + 1) ^ 2 * (coord.length + 1) * (listSize p + listSize coord + 4) ^ 2 := by
  set W := listSize p + listSize coord + 4
  set ls : List (ℚ × ℚ) := (p ++ coord).map fun q => (q, 0)
  have hlsW : ∀ z ∈ ls, approxSize z ≤ W := fun z hz => by
    rcases List.mem_map.1 hz with ⟨q, hq, rfl⟩
    have hr0 : ratSize 0 = 3 := by decide
    have hq_le : ratSize q ≤ listSize p + listSize coord := by
      rcases List.mem_append.1 hq with hp | hc
      · exact (List.le_sum_of_mem (List.mem_map_of_mem hp : ratSize q ∈ p.map ratSize)).trans (by unfold listSize; omega)
      · exact (List.le_sum_of_mem (List.mem_map_of_mem hc : ratSize q ∈ coord.map ratSize)).trans (by unfold listSize; omega)
    simp only [approxSize, hr0]; omega
  set D := listDen ls
  have hDpos : 0 < D := listDen_pos ls
  have hDle : D ≤ 2 ^ (2 * ls.length * W) := listDen_le ls hlsW
  have hc_sm : ∀ q ∈ coord, Small D 1 W q := fun q hq =>
    (cSmall_of_mem_listDen ls hlsW (List.mem_map_of_mem (List.mem_append_right _ hq))).1
  have hfold : ∀ ps : List ℚ, (∀ q ∈ ps, Small D 1 W q) →
      (qpolyHorner ps coord).length ≤ ps.length * (coord.length + 1) + 1 ∧
        ∀ r ∈ qpolyHorner ps coord, Small D (ps.length + 1) ((ps.length + 1) * (coord.length + W + 2)) r := by
    intro ps hps; induction ps with
    | nil => exact ⟨by simp [qpolyHorner], by simp [qpolyHorner]⟩
    | cons q ps ih =>
      obtain ⟨ih_len, ih_sm⟩ := ih fun z hz => hps z (List.mem_cons_of_mem _ hz)
      have hlen : (qpolyHorner (q :: ps) coord).length ≤ (q :: ps).length * (coord.length + 1) + 1 := by
        change (qpolyAdd [q] (qpolyMul coord (qpolyHorner ps coord))).length ≤ _
        refine (length_qpolyAdd_le _ _).trans ?_
        have hm := length_qpolyMul_le coord (qpolyHorner ps coord)
        have hlen1 : ([q] : List ℚ).length = 1 := rfl
        have hlen2 : (q :: ps).length = ps.length + 1 := rfl
        rw [hlen1, hlen2, Nat.succ_mul]; omega
      refine ⟨hlen, fun r hr => ?_⟩
      change r ∈ qpolyAdd [q] (qpolyMul coord (qpolyHorner ps coord)) at hr
      have hq1 : ∀ x ∈ [q], Small D (1 + (ps.length + 1)) W x := fun x hx => by
        rw [List.mem_singleton.1 hx]; exact (hps q List.mem_cons_self).mono (by omega) le_rfl
      have hm1 := small_qpolyMul hc_sm ih_sm
      have hsm := small_qpolyAdd hq1 hm1 r hr
      refine hsm.mono (by simp only [List.length_cons]; omega) ?_
      simp only [List.length_cons, Nat.succ_mul]; omega
  obtain ⟨hlen_res, hsm_res⟩ := hfold p fun q hq =>
    (cSmall_of_mem_listDen ls hlsW (List.mem_map_of_mem (List.mem_append_left _ hq))).1
  have hls_len : ls.length ≤ listSize p + listSize coord := by
    have := listSize_ge_length p; have := listSize_ge_length coord; simp [ls]; omega
  have hrat_bd : ∀ r ∈ qpolyHorner p coord, ratSize r ≤
      (p.length + 1) * (coord.length + W + 2) + 2 * ((p.length + 1) * (2 * (listSize p + listSize coord) * W)) + 4 :=
    fun r hr => (ratSize_le_of_small hDpos hDle (hsm_res r hr)).trans (by gcongr)
  have hsum_gen : ∀ (l : List ℚ) (M : ℕ), (∀ r ∈ l, ratSize r ≤ M) → (l.map ratSize).sum ≤ l.length * M := fun l M hl => by
    induction l with | nil => simp | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      linarith [hl r List.mem_cons_self, ih fun x hx => hl x (List.mem_cons_of_mem _ hx)]
  have hsum := hsum_gen (qpolyHorner p coord) _ hrat_bd
  have hm1 : (p.length + 1) * (coord.length + W + 2) + 2 * ((p.length + 1) * (2 * (listSize p + listSize coord) * W)) + 4 ≤
      16 * (p.length + 1) * W ^ 2 := by
    have hcl : coord.length ≤ listSize coord := listSize_ge_length coord
    dsimp only [W]; nlinarith
  have hm2 : (qpolyHorner p coord).length ≤ 2 * (p.length + 1) * (coord.length + 1) := by nlinarith
  have htot := Nat.add_le_add_right (hsum.trans (Nat.mul_le_mul hm2 hm1)) 1
  have hWge : 4 ≤ W := by dsimp only [W]; omega
  have h1c : 1 ≤ (p.length + 1) ^ 2 * (coord.length + 1) * W ^ 2 := by
    have : 0 < (p.length + 1) ^ 2 * (coord.length + 1) * W ^ 2 := by positivity
    omega
  have h32 : 2 * (p.length + 1) * (coord.length + 1) * (16 * (p.length + 1) * W ^ 2) + 1 =
      32 * ((p.length + 1) ^ 2 * (coord.length + 1) * W ^ 2) + 1 := by ring
  simp only [listSize]; exact htot.trans (by dsimp only [W] at h1c h32 ⊢; linarith)

private lemma norm_foldr_le {R : ℝ} (hR : 1 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ∀ cs : List ℂ, ‖cs.foldr (fun c acc => c + z * acc) 0‖ ≤ (cs.map norm).sum * R ^ cs.length
  | [] => by simp
  | c :: cs => by
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, List.length_cons]
    have h1 := norm_add_le c (z * cs.foldr (fun c acc => c + z * acc) 0)
    have h2 : ‖z * cs.foldr (fun c acc => c + z * acc) 0‖ ≤ R * ((cs.map norm).sum * R ^ cs.length) := by
      rw [norm_mul]; exact mul_le_mul hz (norm_foldr_le hR hz cs) (norm_nonneg _) (by positivity)
    have h3 : ‖c‖ ≤ ‖c‖ * R ^ (cs.length + 1) := le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hR)
    have h4 : R * ((cs.map norm).sum * R ^ cs.length) = (cs.map norm).sum * R ^ (cs.length + 1) := by rw [pow_succ]; ring
    linarith [add_mul ‖c‖ (cs.map norm).sum (R ^ (cs.length + 1))]

private lemma norm_foldr_eval_sub_le {R δ ε : ℝ} (hR : 1 ≤ R) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (zw z : ℂ) (hzw : ‖zw - z‖ ≤ δ) (hz : ‖z‖ ≤ R) (hzwR : ‖zw‖ ≤ R) :
    ∀ (cs₁ cs₂ : List ℂ) (hlen : cs₁.length = cs₂.length),
      (∀ i (h₁ : i < cs₁.length), ‖cs₁[i] - cs₂[i]'(by rw [← hlen]; exact h₁)‖ ≤ ε) →
      ‖cs₁.foldr (fun c acc => c + zw * acc) 0 - cs₂.foldr (fun c acc => c + z * acc) 0‖ ≤
        cs₁.length * R ^ cs₁.length * (ε + (cs₂.map norm).sum * δ) := by
  intro cs₁; induction cs₁ with
  | nil => intro cs₂ hlen _; cases cs₂ with | nil => simp | cons _ _ => simp at hlen
  | cons c₁ cs₁ ih =>
    intro cs₂ hlen hc; cases cs₂ with
    | nil => simp at hlen
    | cons c₂ cs₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have htail := ih cs₂ hlen fun i hi => hc (i + 1) (Nat.succ_lt_succ hi)
      set A₁ := cs₁.foldr (fun c acc => c + zw * acc) 0
      set A₂ := cs₂.foldr (fun c acc => c + z * acc) 0
      have hA₂ : ‖A₂‖ ≤ (cs₂.map norm).sum * R ^ cs₁.length := by simpa [hlen] using norm_foldr_le hR hz cs₂
      have htri : ‖(c₁ + zw * A₁) - (c₂ + z * A₂)‖ ≤ ‖c₁ - c₂‖ + ‖zw - z‖ * ‖A₂‖ + ‖zw‖ * ‖A₁ - A₂‖ := by
        calc ‖(c₁ + zw * A₁) - (c₂ + z * A₂)‖ = ‖((c₁ - c₂) + (zw - z) * A₂) + zw * (A₁ - A₂)‖ := by ring_nf
          _ ≤ ‖(c₁ - c₂) + (zw - z) * A₂‖ + ‖zw * (A₁ - A₂)‖ := norm_add_le _ _
          _ ≤ ‖c₁ - c₂‖ + ‖(zw - z) * A₂‖ + ‖zw * (A₁ - A₂)‖ := add_le_add (norm_add_le _ _) le_rfl
          _ = ‖c₁ - c₂‖ + ‖zw - z‖ * ‖A₂‖ + ‖zw‖ * ‖A₁ - A₂‖ := by rw [norm_mul, norm_mul]
      have hsum_le : (cs₂.map norm).sum ≤ ((c₂ :: cs₂).map norm).sum := by
        simp only [List.map_cons, List.sum_cons]; linarith [norm_nonneg c₂]
      have hsum_nn : 0 ≤ (cs₂.map norm).sum :=
        List.sum_nonneg fun x hx => by rcases List.mem_map.1 hx with ⟨y, _, rfl⟩; exact norm_nonneg _
      have h1 : ‖c₁ - c₂‖ ≤ R ^ (cs₁.length + 1) * ε := (hc 0 (by simp)).trans (le_mul_of_one_le_left hε (one_le_pow₀ hR))
      have h2 : ‖zw - z‖ * ‖A₂‖ ≤ R ^ (cs₁.length + 1) * (((c₂ :: cs₂).map norm).sum * δ) := by
        have ha := mul_le_mul hzw hA₂ (norm_nonneg _) hδ
        have hb : R ^ cs₁.length ≤ R ^ (cs₁.length + 1) := pow_le_pow_right₀ hR (Nat.le_succ _)
        calc ‖zw - z‖ * ‖A₂‖ ≤ δ * ((cs₂.map norm).sum * R ^ cs₁.length) := ha
          _ = R ^ cs₁.length * ((cs₂.map norm).sum * δ) := by ring
          _ ≤ R ^ (cs₁.length + 1) * (((c₂ :: cs₂).map norm).sum * δ) := by gcongr
      have h3 : ‖zw‖ * ‖A₁ - A₂‖ ≤ cs₁.length * R ^ (cs₁.length + 1) * (ε + ((c₂ :: cs₂).map norm).sum * δ) := by
        have ha := mul_le_mul hzwR htail (norm_nonneg _) (by positivity)
        calc ‖zw‖ * ‖A₁ - A₂‖ ≤ R * (↑cs₁.length * R ^ cs₁.length * (ε + (cs₂.map norm).sum * δ)) := ha
          _ = ↑cs₁.length * R ^ (cs₁.length + 1) * (ε + (cs₂.map norm).sum * δ) := by rw [pow_succ]; ring
          _ ≤ ↑cs₁.length * R ^ (cs₁.length + 1) * (ε + ((c₂ :: cs₂).map norm).sum * δ) := by gcongr
      simp only [List.foldr_cons, List.length_cons, Nat.cast_add, Nat.cast_one]; nlinarith

lemma nfPoly_len_le_size (g : NFPoly) : g.length ≤ g.size := by
  unfold NFPoly.size; induction g with
  | nil => simp
  | cons c cs ih => have : 1 ≤ listSize c := by unfold listSize; omega
                    simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega

lemma nfPolyEvalAtP_err_bound {O : GOracle} (hO : Level0Spec O) (K : NFData)
    (g : NFPoly) (z : ℚ × ℚ) (w : ℂ) (prec : ℕ)
    {R εK δ : ℝ} (hR : 1 ≤ R) (hεK : 0 ≤ εK) (hδ : 0 ≤ δ)
    (hKbd : ‖K.gen‖ ≤ R) (hθbd : ‖toC ((approxNFGenP K prec).run O)‖ ≤ R)
    (hθerr : ‖toC ((approxNFGenP K prec).run O) - K.gen‖ ≤ εK)
    (hwbd : ‖w‖ ≤ R) (hzbd : ‖toC z‖ ≤ R) (hzerr : ‖toC z - w‖ ≤ δ) :
    ‖toC ((nfPolyEvalAtP K g z prec).run O) - aeval w (g.toC K)‖ ≤
      (g.size + 1) ^ 3 * (2 * R) ^ (2 * g.size + 2) * (εK + δ) := by
  rw [nfPolyEvalAtP_spec hO, aeval_toC_eq_foldr]
  set θ := (approxNFGenP K prec).run O
  have hmem_sz : ∀ c ∈ g, listSize c ≤ g.size := fun c hc =>
    (List.le_sum_of_mem (List.mem_map_of_mem hc : listSize c ∈ g.map listSize)).trans (by unfold NFPoly.size; omega)
  have hglen : g.length ≤ g.size := nfPoly_len_le_size g
  have hqbd : ∀ c ∈ g, (c.map fun q : ℚ => ‖(q : ℂ)‖).sum ≤ g.size * 2 ^ g.size := fun c hc => by
    have hcl : ∀ q ∈ c, ‖(q : ℂ)‖ ≤ (2 : ℝ) ^ g.size := fun q hq => by
      have h2 : ratSize q ≤ g.size := (by
        have := List.le_sum_of_mem (List.mem_map_of_mem hq : ratSize q ∈ c.map ratSize); unfold listSize; omega : ratSize q ≤ listSize c).trans (hmem_sz c hc)
      simpa using (abs_le_two_pow_ratSize q).trans (pow_le_pow_right₀ (by norm_num) h2)
    have hsum : (c.map fun q : ℚ => ‖(q : ℂ)‖).sum ≤ c.length * (2 : ℝ) ^ g.size := by
      clear hc; induction c with | nil => simp | cons q cs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith [hcl q List.mem_cons_self, ih fun x hx => hcl x (List.mem_cons_of_mem _ hx)]
    exact hsum.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((listSize_ge_length c).trans (hmem_sz c hc))) (by positivity))
  have hm_norm : ∀ c : List ℚ, ((c.map fun q : ℚ => (q : ℂ)).map norm).sum = (c.map fun q : ℚ => ‖(q : ℂ)‖).sum :=
    fun c => by simp [List.map_map, Function.comp_def]
  have hc_err : ∀ i (hi : i < (g.map fun c => aeval (toC θ) (listToPoly c)).length),
      ‖(g.map fun c => aeval (toC θ) (listToPoly c))[i] - (g.map (eltVal K))[i]'(by simpa using hi)‖ ≤
        g.size * (R ^ g.size * (g.size * (2 ^ g.size * εK))) := fun i hi => by
    simp only [List.length_map] at hi; set c := g[i]; have hc_mem := List.getElem_mem hi
    have hclen : c.length ≤ g.size := (listSize_ge_length c).trans (hmem_sz c hc_mem)
    rw [List.getElem_map, List.getElem_map, eltVal, aeval_listToPoly_eq_foldr, aeval_listToPoly_eq_foldr]
    have h1 := norm_foldr_eval_sub_le hR hεK le_rfl (toC θ) K.gen hθerr hKbd hθbd
      (c.map fun q : ℚ => (q : ℂ)) (c.map fun q : ℚ => (q : ℂ)) rfl (fun j _ => by simp)
    rw [hm_norm, List.length_map] at h1; have hqs := hqbd c hc_mem
    refine h1.trans ?_; rw [zero_add]
    have hsum_nn : 0 ≤ (c.map fun q : ℚ => ‖(q : ℂ)‖).sum :=
      List.sum_nonneg fun x hx => by rcases List.mem_map.1 hx with ⟨_, _, rfl⟩; exact norm_nonneg _
    have h0 : 0 ≤ R ^ c.length * ((c.map fun q : ℚ => ‖(q : ℂ)‖).sum * εK) := by positivity
    calc (c.length : ℝ) * R ^ c.length * ((c.map fun q : ℚ => ‖(q : ℂ)‖).sum * εK)
        = (c.length : ℝ) * (R ^ c.length * ((c.map fun q : ℚ => ‖(q : ℂ)‖).sum * εK)) := by ring
      _ ≤ (g.size : ℝ) * (R ^ g.size * (g.size * 2 ^ g.size * εK)) :=
          mul_le_mul (Nat.cast_le.2 hclen)
            (mul_le_mul (pow_le_pow_right₀ hR hclen) (mul_le_mul_of_nonneg_right hqs hεK) (by positivity) (by positivity))
            h0 (by positivity)
      _ = _ := by ring
  have hcs_sum : ((g.map (eltVal K)).map norm).sum ≤ g.length * (g.size * 2 ^ g.size * R ^ g.size) := by
    have hel : ∀ c ∈ g, ‖eltVal K c‖ ≤ g.size * 2 ^ g.size * R ^ g.size := fun c hc => by
      have h1 := norm_foldr_le hR hKbd (c.map fun q : ℚ => (q : ℂ))
      rw [eltVal, aeval_listToPoly_eq_foldr]; rw [hm_norm, List.length_map] at h1
      exact h1.trans (mul_le_mul (hqbd c hc) (pow_le_pow_right₀ hR ((listSize_ge_length c).trans (hmem_sz c hc)))
        (by positivity) (by positivity))
    have hel_sum : ∀ (l : List (List ℚ)) (B : ℝ), (∀ c ∈ l, ‖eltVal K c‖ ≤ B) →
        ((l.map (eltVal K)).map norm).sum ≤ l.length * B := fun l B hl => by
      induction l with | nil => simp | cons c cs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith [hl c List.mem_cons_self, ih fun x hx => hl x (List.mem_cons_of_mem _ hx)]
    exact hel_sum g _ hel
  have hmain := norm_foldr_eval_sub_le hR hδ (by positivity) (toC z) w hzerr hwbd hzbd
    (g.map fun c => aeval (toC θ) (listToPoly c)) (g.map (eltVal K)) (by simp) hc_err
  rw [List.length_map] at hmain
  have hglenR : (g.length : ℝ) ≤ (g.size : ℝ) + 1 := by exact_mod_cast hglen.trans (Nat.le_succ _)
  have h2R : (2 : ℝ) ^ g.size * R ^ (2 * g.size) ≤ (2 * R) ^ (2 * g.size + 2) := by
    rw [mul_pow]; exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) (pow_le_pow_right₀ hR (by omega)) (by positivity) (by positivity)
  have hpowR : (1 : ℝ) ≤ R ^ g.size := one_le_pow₀ hR
  have hpow2 : (1 : ℝ) ≤ (2 : ℝ) ^ g.size := one_le_pow₀ (by norm_num)
  refine hmain.trans ?_
  have hRl : R ^ g.length ≤ R ^ g.size := pow_le_pow_right₀ hR hglen
  have hs1 : ((g.map (eltVal K)).map norm).sum ≤ (g.size + 1) * (g.size * 2 ^ g.size * R ^ g.size) :=
    hcs_sum.trans (mul_le_mul_of_nonneg_right hglenR (by positivity))
  have hm0 : 0 ≤ (g.size : ℝ) * (R ^ g.size * (g.size * (2 ^ g.size * εK))) + ((g.map (eltVal K)).map norm).sum * δ := by
    have : 0 ≤ ((g.map (eltVal K)).map norm).sum :=
      List.sum_nonneg fun x hx => by rcases List.mem_map.1 hx with ⟨y, _, rfl⟩; exact norm_nonneg _
    positivity
  calc (g.length : ℝ) * R ^ g.length * (g.size * (R ^ g.size * (g.size * (2 ^ g.size * εK))) + ((g.map (eltVal K)).map norm).sum * δ)
      ≤ ((g.size : ℝ) + 1) * R ^ g.size * ((g.size + 1) * (R ^ g.size * ((g.size + 1) * (2 ^ g.size * εK))) +
          ((g.size + 1) * (g.size * 2 ^ g.size * R ^ g.size)) * δ) := by
        refine mul_le_mul (mul_le_mul hglenR hRl (by positivity) (by positivity))
          (add_le_add (by gcongr <;> linarith) (mul_le_mul_of_nonneg_right hs1 hδ)) hm0 (by positivity)
    _ = ((g.size : ℝ) + 1) * ((g.size + 1) ^ 2 * (R ^ g.size * R ^ g.size) * 2 ^ g.size * εK +
          g.size * (g.size + 1) * (R ^ g.size * R ^ g.size) * 2 ^ g.size * δ) := by ring
    _ ≤ ((g.size : ℝ) + 1) * ((g.size + 1) ^ 2 * R ^ (2 * g.size) * 2 ^ g.size * εK +
          (g.size + 1) ^ 2 * R ^ (2 * g.size) * 2 ^ g.size * δ) := by
        rw [← pow_add, two_mul]; gcongr; linarith
    _ = ((g.size : ℝ) + 1) ^ 3 * (2 ^ g.size * R ^ (2 * g.size)) * (εK + δ) := by ring
    _ ≤ ((g.size : ℝ) + 1) ^ 3 * (2 * R) ^ (2 * g.size + 2) * (εK + δ) := by gcongr

lemma approx_dist_lower {p q : ℚ × ℚ} (hne : p ≠ q) :
    ((2 : ℝ) ^ (approxSize p + approxSize q))⁻¹ ≤ ‖toC p - toC q‖ := by
  have hd : ∀ r : ℚ, (r.den : ℝ) ≤ 2 ^ ratSize r := fun r => den_le_two_pow_ratSize r
  have hone : ∀ a b : ℚ, a ≠ b → ((2 : ℝ) ^ (ratSize a + ratSize b))⁻¹ ≤ |(a : ℝ) - b| := fun a b hab => by
    have hne' : a.num * (b.den : ℤ) - b.num * (a.den : ℤ) ≠ 0 := fun h => hab (by
      rw [← Rat.num_div_den a, ← Rat.num_div_den b, div_eq_div_iff (Nat.cast_ne_zero.2 a.pos.ne') (Nat.cast_ne_zero.2 b.pos.ne')]; exact_mod_cast (sub_eq_zero.1 h))
    have hpos : (1 : ℕ) ≤ (a.num * (b.den : ℤ) - b.num * (a.den : ℤ)).natAbs := Int.natAbs_pos.2 hne'
    have h1 : (1 : ℝ) ≤ |(a.num * (b.den : ℤ) - b.num * (a.den : ℤ) : ℝ)| := by
      have hz : (1 : ℤ) ≤ |a.num * (b.den : ℤ) - b.num * (a.den : ℤ)| := by
        rw [← Int.natCast_natAbs]; exact_mod_cast hpos
      exact_mod_cast hz
    have hdiff : ((a : ℝ) - b) = (a.num * (b.den : ℤ) - b.num * (a.den : ℤ) : ℝ) / ((a.den : ℝ) * b.den) := by
      rw [show (a : ℝ) = a.num / a.den from by exact_mod_cast (Rat.num_div_den a).symm,
          show (b : ℝ) = b.num / b.den from by exact_mod_cast (Rat.num_div_den b).symm]
      push_cast; field_simp [Nat.cast_ne_zero.2 a.pos.ne', Nat.cast_ne_zero.2 b.pos.ne']
    rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < a.den * b.den), le_div_iff₀ (by positivity)]
    have hden : (a.den : ℝ) * b.den ≤ 2 ^ (ratSize a + ratSize b) := by rw [pow_add]; exact mul_le_mul (hd a) (hd b) (by positivity) (by positivity)
    have hinv : ((2 : ℝ) ^ (ratSize a + ratSize b))⁻¹ * ((a.den : ℝ) * b.den) ≤ 1 := by
      rw [inv_mul_le_iff₀ (by positivity), mul_one]; exact hden
    linarith
  by_cases h1 : p.1 ≠ q.1
  · exact ((inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by unfold approxSize; omega) :
      (2 : ℝ) ^ (ratSize p.1 + ratSize q.1) ≤ 2 ^ (approxSize p + approxSize q))).trans
      ((hone p.1 q.1 h1).trans (by simpa [toC, Complex.sub_re] using Complex.abs_re_le_norm (toC p - toC q))))
  · push Not at h1
    exact ((inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by unfold approxSize; omega) :
      (2 : ℝ) ^ (ratSize p.2 + ratSize q.2) ≤ 2 ^ (approxSize p + approxSize q))).trans
      ((hone p.2 q.2 fun h => hne (Prod.ext h1 h)).trans
        (by simpa [toC, Complex.sub_im] using Complex.abs_im_le_norm (toC p - toC q))))

lemma two_pow_sum_lt_prod_sq {a b : ℕ} : (a + 3) * (2 * b + 2) + 3 * b + 16 ≤ (a + b + 8) ^ 2 + 16 := by nlinarith
lemma nat_le_two_pow (n : ℕ) : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le

private lemma poly_eval_prod_roots {R₀ : ℝ} {p : ℂ[X]} (hmon : p.Monic) (hroots : ∀ z ∈ p.rootSet ℂ, ‖z‖ ≤ R₀) :
    (∀ z : ℂ, ‖eval z p‖ ≤ (‖z‖ + R₀) ^ p.natDegree) ∧
    (∀ z : ℂ, ∀ δ : ℝ, 0 ≤ δ → (∀ r ∈ p.rootSet ℂ, δ ≤ ‖z - r‖) → δ ^ p.natDegree ≤ ‖eval z p‖) := by
  have hsp : p.Splits := IsAlgClosed.splits p
  have hpeq := hsp.eq_prod_roots_of_monic hmon
  have hdeg : p.roots.card = p.natDegree := hsp.natDegree_eq_card_roots.symm
  have hmem : ∀ r ∈ p.roots, r ∈ p.rootSet ℂ := fun r hr => (mem_rootSet_of_ne hmon.ne_zero).2 ((Polynomial.mem_roots hmon.ne_zero).1 hr)
  refine ⟨fun z => by
    rw [← hdeg]; conv_lhs => rw [hpeq]
    generalize hm : p.roots = s
    have hs : ∀ r ∈ s, ‖r‖ ≤ R₀ := fun r hr => hroots r (hmem r (hm ▸ hr))
    clear hpeq hdeg hm hmem
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      have hR₀ : 0 ≤ R₀ := (norm_nonneg r).trans (hs r (Multiset.mem_cons_self _ _))
      simp only [Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X, eval_C, norm_mul, Multiset.card_cons, pow_succ']
      exact mul_le_mul (by linarith [norm_sub_le z r, hs r (Multiset.mem_cons_self _ _)])
        (ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)) (norm_nonneg _) (add_nonneg (norm_nonneg z) hR₀),
    fun z δ hδnon hδ => by
      rw [← hdeg]; conv_rhs => rw [hpeq]
      generalize hm : p.roots = s
      have hs : ∀ r ∈ s, δ ≤ ‖z - r‖ := fun r hr => hδ r (hmem r (hm ▸ hr))
      clear hpeq hdeg hm hmem
      induction s using Multiset.induction_on with
      | empty => simp
      | cons r s ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X, eval_C, norm_mul, Multiset.card_cons, pow_succ']
        exact mul_le_mul (hs r (Multiset.mem_cons_self _ _))
          (ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)) (pow_nonneg hδnon _) (norm_nonneg _)⟩

private lemma foldl_min_snd_fst {α : Type*} (h₀ : α) (d₀ : ℚ) (acc : α × ℚ) (rest : List (α × ℚ))
    (hall : ∀ p ∈ acc :: rest, (p.1 = h₀ → p.2 = d₀) ∧ (p.1 ≠ h₀ → d₀ < p.2))
    (hex : ∃ p ∈ acc :: rest, p.1 = h₀) :
    (rest.foldl (fun a p => if p.2 ≤ a.2 then p else a) acc).1 = h₀ := by
  induction rest generalizing acc with
  | nil => rcases hex with ⟨p, hp, hpeq⟩; rw [List.mem_singleton.1 hp] at hpeq; exact hpeq
  | cons q qs ih =>
    refine ih (if q.2 ≤ acc.2 then q else acc) ?_ ?_
    · intro p hp; rcases List.mem_cons.1 hp with rfl | hp
      · split_ifs; exact hall q (List.mem_cons_of_mem _ List.mem_cons_self); exact hall acc List.mem_cons_self
      · exact hall p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
    · rcases hex with ⟨p, hp, hpeq⟩; rcases List.mem_cons.1 hp with rfl | hp
      · refine ⟨if q.2 ≤ p.2 then q else p, List.mem_cons_self, ?_⟩
        split_ifs with hle
        · by_contra hne; have := (hall q (List.mem_cons_of_mem _ List.mem_cons_self)).2 hne; linarith [(hall p List.mem_cons_self).1 hpeq]
        · exact hpeq
      · rcases List.mem_cons.1 hp with rfl | hp
        · refine ⟨if p.2 ≤ acc.2 then p else acc, List.mem_cons_self, ?_⟩
          split_ifs with hle
          · exact hpeq
          · by_contra hne; have := (hall acc List.mem_cons_self).2 hne; linarith [(hall p (List.mem_cons_of_mem _ List.mem_cons_self)).1 hpeq]
        · exact ⟨p, List.mem_cons_of_mem _ hp, hpeq⟩

private lemma join_heval_err {O : GOracle} (hO : Level0Spec O) {K₁ K₂ : NFData} (hK₁ : K₁.Valid)
    (P₂ : ℕ) (z₂ : ℚ × ℚ) {R : ℝ} (hR_ge : 1 ≤ R) (hR_K1 : (2 : ℝ) ^ polySize K₁.μ + 1 ≤ R)
    (hK₁_bd : ‖K₁.gen‖ ≤ R) (hz₂_bd : ‖toC z₂‖ ≤ R) (hR_pow : R ≤ (2 : ℝ) ^ (K₁.size + K₂.size + 2)) (h : NFPoly) :
    ‖toC ((nfPolyEvalAtP K₁ h z₂ (P₂ + (K₁.size + K₂.size + h.size + 8) ^ 2 + 16)).run O) - eval (toC z₂) (h.toC K₁)‖ ≤
      (2 : ℝ) ^ (-(P₂ : ℤ) - 8) := by
  let prec : ℕ := P₂ + (K₁.size + K₂.size + h.size + 8) ^ 2 + 16
  have hθ := approxNFGen_spec hO hK₁ prec
  have hθbd : ‖toC ((approxNFGenP K₁ prec).run O)‖ ≤ R := by
    have h2 : (2 : ℝ) ^ (-(prec : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    calc ‖toC ((approxNFGenP K₁ prec).run O)‖ = ‖(toC ((approxNFGenP K₁ prec).run O) - K₁.gen) + K₁.gen‖ := by ring_nf
      _ ≤ ‖toC ((approxNFGenP K₁ prec).run O) - K₁.gen‖ + ‖K₁.gen‖ := norm_add_le _ _
      _ ≤ 2 ^ polySize K₁.μ + 1 := by linarith [hθ, norm_root_le hK₁.1 (K₁.gen_isRoot hK₁)]
      _ ≤ R := hR_K1
  have hb := nfPolyEvalAtP_err_bound hO K₁ h z₂ (toC z₂) prec hR_ge (by positivity) le_rfl hK₁_bd hθbd hθ.le hz₂_bd hz₂_bd (by simp)
  simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Algebra.algebraMap_self, Polynomial.map_id] at hb
  refine hb.trans ?_
  have hsz : ((h.size : ℝ) + 1) ^ 3 ≤ (2 : ℝ) ^ (3 * (h.size + 1)) := by
    have h1 : (h.size : ℝ) + 1 ≤ (2 : ℝ) ^ (h.size + 1) := by exact_mod_cast nat_le_two_pow (h.size + 1)
    calc ((h.size : ℝ) + 1) ^ 3 ≤ ((2 : ℝ) ^ (h.size + 1)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
      _ = (2 : ℝ) ^ (3 * (h.size + 1)) := by rw [← pow_mul, mul_comm]
  have h2R : (2 * R) ^ (2 * h.size + 2) ≤ (2 : ℝ) ^ ((K₁.size + K₂.size + 3) * (2 * h.size + 2)) := by
    have h1 : 2 * R ≤ (2 : ℝ) ^ (K₁.size + K₂.size + 3) := by rw [pow_succ']; linarith [hR_pow]
    calc (2 * R) ^ (2 * h.size + 2) ≤ ((2 : ℝ) ^ (K₁.size + K₂.size + 3)) ^ (2 * h.size + 2) :=
        pow_le_pow_left₀ (by linarith) h1 _
      _ = (2 : ℝ) ^ ((K₁.size + K₂.size + 3) * (2 * h.size + 2)) := by rw [← pow_mul]
  let E₁ := 3 * (h.size + 1)
  let E₂ := (K₁.size + K₂.size + 3) * (2 * h.size + 2)
  have hexp : P₂ + 8 + (E₁ + E₂) ≤ prec := by
    have := two_pow_sum_lt_prod_sq (a := K₁.size + K₂.size) (b := h.size); dsimp only [prec, E₁, E₂]; omega
  have hpow_le : (2 : ℝ) ^ E₁ * (2 : ℝ) ^ E₂ * (2 : ℝ) ^ (-(prec : ℤ)) ≤ (2 : ℝ) ^ (-(P₂ : ℤ) - 8) := by
    rw [← pow_add, ← zpow_natCast, ← zpow_add₀ (by norm_num), zpow_le_zpow_iff_right₀ (by norm_num)]; omega
  have h12 : (h.size + 1 : ℝ) ^ 3 * (2 * R) ^ (2 * h.size + 2) ≤ (2 : ℝ) ^ E₁ * (2 : ℝ) ^ E₂ :=
    mul_le_mul hsz h2R (pow_nonneg (by linarith) _) (pow_nonneg (by norm_num) _)
  calc (h.size + 1 : ℝ) ^ 3 * (2 * R) ^ (2 * h.size + 2) * ((2 : ℝ) ^ (-(prec : ℤ)) + 0)
      = ((h.size + 1 : ℝ) ^ 3 * (2 * R) ^ (2 * h.size + 2)) * (2 : ℝ) ^ (-(prec : ℤ)) := by ring
    _ ≤ ((2 : ℝ) ^ E₁ * (2 : ℝ) ^ E₂) * (2 : ℝ) ^ (-(prec : ℤ)) :=
        mul_le_mul_of_nonneg_right h12 (zpow_nonneg (by norm_num) _)
    _ ≤ _ := hpow_le

private lemma join_hh0_lt {O : GOracle} (hO : Level0Spec O) {K₁ K₂ : NFData} (hK₁ : K₁.Valid) (hK₂ : K₂.Valid)
    (M₂ P₂ : ℕ) (hP₂_ge : (M₂ + 1) * K₂.μ.natDegree + (polySize K₂.μ + 2) * K₂.μ.natDegree + 5 ≤ P₂)
    (z₂ : ℚ × ℚ) (hz₂ : ‖toC z₂ - K₂.gen‖ < (2 : ℝ) ^ (-(P₂ : ℤ)))
    (hsep_other : ∀ {β : ℂ}, β ∈ (fQ K₂.μ).rootSet ℂ → β ≠ K₂.gen → ((2 : ℝ) ^ M₂)⁻¹ ≤ ‖β - K₂.gen‖)
    (μEmb : NFPoly) (hμ_sep : ((fQ K₂.μ).map (algebraMap ℚ ℂ)).Separable) (fs : List NFPoly)
    (hfs_spec : (∀ h ∈ fs, (h.toK K₁).Monic ∧ Irreducible (h.toK K₁)) ∧ (fs.map (NFPoly.toK K₁)).prod = μEmb.toK K₁)
    (hfs_prodC : (fs.map (NFPoly.toC K₁)).prod = (fQ K₂.μ).map (algebraMap ℚ ℂ))
    {R : ℝ} (hR_ge : 1 ≤ R) (hR_K1 : (2 : ℝ) ^ polySize K₁.μ + 1 ≤ R) (hK₁_bd : ‖K₁.gen‖ ≤ R) (hz₂_bd : ‖toC z₂‖ ≤ R)
    (hR_pow : R ≤ (2 : ℝ) ^ (K₁.size + K₂.size + 2)) {h₀ : NFPoly} (hh₀_mem : h₀ ∈ fs)
    (hh₀_root : eval K₂.gen (h₀.toC K₁) = 0) {h : NFPoly} (hh : h ∈ fs) (hne : h ≠ h₀) :
    distSq ((nfPolyEvalAtP K₁ h₀ z₂ (P₂ + (K₁.size + K₂.size + h₀.size + 8) ^ 2 + 16)).run O) (0, 0) <
    distSq ((nfPolyEvalAtP K₁ h z₂ (P₂ + (K₁.size + K₂.size + h.size + 8) ^ 2 + 16)).run O) (0, 0) := by
  have hμQ_mon : (fQ K₂.μ).Monic := hK₂.1.map (algebraMap ℤ ℚ)
  have hmon0 : (h₀.toC K₁).Monic := by rw [← NFPoly.map_toK]; exact (hfs_spec.1 h₀ hh₀_mem).1.map _
  have hmonh : (h.toC K₁).Monic := by rw [← NFPoly.map_toK]; exact (hfs_spec.1 h hh).1.map _
  have hdegh : (h.toC K₁).natDegree ≤ K₂.μ.natDegree := by
    have hdvd : h.toC K₁ ∣ (fQ K₂.μ).map (algebraMap ℚ ℂ) := by rw [← hfs_prodC]; exact List.dvd_prod (List.mem_map_of_mem hh)
    simpa [fQ, hK₂.1.natDegree_map] using Polynomial.natDegree_le_of_dvd hdvd (hμQ_mon.map (algebraMap ℚ ℂ)).ne_zero
  have hroots_sub : ∀ g ∈ fs, ∀ r ∈ (g.toC K₁).rootSet ℂ, r ∈ (fQ K₂.μ).rootSet ℂ := fun g hg r hr => by
    obtain ⟨q, hq⟩ : g.toC K₁ ∣ (fQ K₂.μ).map (algebraMap ℚ ℂ) := by rw [← hfs_prodC]; exact List.dvd_prod (List.mem_map_of_mem hg)
    have hr0 : eval r (g.toC K₁) = 0 := by
      have := (mem_rootSet_of_ne (by rw [← NFPoly.map_toK]; exact ((hfs_spec.1 g hg).1.map _).ne_zero)).1 hr
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using this
    rw [mem_rootSet_of_ne (fQ_ne_zero hK₂.1.ne_zero), Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; simp [hq, hr0]
  have hnot_root : eval K₂.gen (h.toC K₁) ≠ 0 := fun hr => by
    obtain ⟨l₁, l₂, hfs_eq⟩ := List.append_of_mem hh₀_mem
    have hmem12 : h ∈ l₁ ++ l₂ := by
      have hh' := hh; rw [hfs_eq] at hh'; rcases List.mem_append.1 hh' with hl1 | hl2
      · exact List.mem_append_left _ hl1
      · rcases List.mem_cons.1 hl2 with rfl | hl2'; exact absurd rfl hne; exact List.mem_append_right _ hl2'
    have hd1 : X - C K₂.gen ∣ h₀.toC K₁ := Polynomial.dvd_iff_isRoot.2 hh₀_root
    have hd2 : X - C K₂.gen ∣ ((l₁ ++ l₂).map (NFPoly.toC K₁)).prod :=
      dvd_trans (Polynomial.dvd_iff_isRoot.2 hr) (List.dvd_prod (List.mem_map_of_mem hmem12))
    have hprod_eq : h₀.toC K₁ * ((l₁ ++ l₂).map (NFPoly.toC K₁)).prod = (fQ K₂.μ).map (algebraMap ℚ ℂ) := by
      rw [← hfs_prodC, hfs_eq]; simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]; ring
    have hd12 : (X - C K₂.gen) * (X - C K₂.gen) ∣ (fQ K₂.μ).map (algebraMap ℚ ℂ) := by
      rw [← hprod_eq]; exact mul_dvd_mul hd1 hd2
    exact Polynomial.not_isUnit_X_sub_C K₂.gen (hμ_sep.squarefree _ hd12)
  have hbd0 : ‖eval (toC z₂) (h₀.toC K₁)‖ ≤ (2 : ℝ) ^ (-(M₂ + 1 : ℤ) * K₂.μ.natDegree - 5) := by
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.2 hh₀_root
    have hq_mon : q.Monic := Polynomial.Monic.of_mul_monic_left (Polynomial.monic_X_sub_C K₂.gen) (hq ▸ hmon0)
    have hq_roots : ∀ r ∈ q.rootSet ℂ, ‖r‖ ≤ 2 ^ polySize K₂.μ := fun r hr =>
      norm_root_le hK₂.1 (hroots_sub h₀ hh₀_mem r (by rw [mem_rootSet_of_ne hmon0.ne_zero, hq, Polynomial.aeval_mul,
        (mem_rootSet_of_ne hq_mon.ne_zero).1 hr, mul_zero]))
    have hq_deg : q.natDegree ≤ K₂.μ.natDegree := by
      have hdeg0 : (h₀.toC K₁).natDegree ≤ K₂.μ.natDegree := by
        have hdvd : h₀.toC K₁ ∣ (fQ K₂.μ).map (algebraMap ℚ ℂ) := by rw [← hfs_prodC]; exact List.dvd_prod (List.mem_map_of_mem hh₀_mem)
        simpa [fQ, hK₂.1.natDegree_map] using Polynomial.natDegree_le_of_dvd hdvd (hμQ_mon.map (algebraMap ℚ ℂ)).ne_zero
      have : (h₀.toC K₁).natDegree = 1 + q.natDegree := by
        rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hq_mon.ne_zero, Polynomial.natDegree_X_sub_C]
      omega
    have hsum_le : ‖toC z₂‖ + 2 ^ polySize K₂.μ ≤ 2 ^ (polySize K₂.μ + 2) := by
      have h21 : (2 : ℝ) ^ (-(P₂ : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      have hz1 : ‖toC z₂‖ ≤ 2 ^ polySize K₂.μ + 1 := by
        calc ‖toC z₂‖ = ‖(toC z₂ - K₂.gen) + K₂.gen‖ := by ring_nf
          _ ≤ ‖toC z₂ - K₂.gen‖ + ‖K₂.gen‖ := norm_add_le _ _
          _ ≤ 2 ^ polySize K₂.μ + 1 := by linarith [hz₂, norm_root_le hK₂.1 (K₂.gen_isRoot hK₂)]
      have : (1 : ℝ) ≤ 2 ^ polySize K₂.μ := one_le_pow₀ (by norm_num); rw [pow_add, pow_two]; linarith
    have hq_pow : (‖toC z₂‖ + 2 ^ polySize K₂.μ) ^ q.natDegree ≤ 2 ^ ((polySize K₂.μ + 2) * K₂.μ.natDegree) :=
      (pow_le_pow_left₀ (by positivity) hsum_le _).trans (by
        rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hq_deg))
    calc ‖eval (toC z₂) (h₀.toC K₁)‖ = ‖toC z₂ - K₂.gen‖ * ‖eval (toC z₂) q‖ := by rw [hq, eval_mul, eval_sub, eval_X, eval_C, norm_mul]
      _ ≤ (2 : ℝ) ^ (-(P₂ : ℤ)) * (2 : ℝ) ^ ((polySize K₂.μ + 2) * K₂.μ.natDegree) :=
          mul_le_mul hz₂.le ((poly_eval_prod_roots hq_mon hq_roots).1 (toC z₂) |>.trans hq_pow) (norm_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (-(P₂ : ℤ) + ((polySize K₂.μ + 2) * K₂.μ.natDegree : ℕ)) := by
          rw [← zpow_natCast (2 : ℝ) ((polySize K₂.μ + 2) * K₂.μ.natDegree), ← zpow_add₀ (by norm_num)]
      _ ≤ (2 : ℝ) ^ (-(M₂ + 1 : ℤ) * K₂.μ.natDegree - 5) := by
          rw [zpow_le_zpow_iff_right₀ (by norm_num)]
          have hP : (↑M₂ + 1 : ℤ) * ↑K₂.μ.natDegree + ↑((polySize K₂.μ + 2) * K₂.μ.natDegree) + 5 ≤ ↑P₂ := by
            exact_mod_cast hP₂_ge
          linarith
  have hbdh : (2 : ℝ) ^ (-(M₂ + 1 : ℤ) * K₂.μ.natDegree) ≤ ‖eval (toC z₂) (h.toC K₁)‖ := by
    have hhr : ∀ r ∈ (h.toC K₁).rootSet ℂ, ((2 : ℝ) ^ (M₂ + 1))⁻¹ ≤ ‖toC z₂ - r‖ := fun r hr => by
      have hm := hsep_other (hroots_sub h hh r hr) fun heq => hnot_root (heq ▸ (mem_rootSet_of_ne hmonh.ne_zero).1 hr)
      have hp2m : (2 : ℝ) ^ (-(P₂ : ℤ)) ≤ ((2 : ℝ) ^ (M₂ + 1))⁻¹ := by
        have hpos : 0 < K₂.μ.natDegree := by
          simpa [fQ, hK₂.1.natDegree_map] using (irreducible_map_rat hK₂.1.isPrimitive hK₂.2.1).natDegree_pos
        have hle : M₂ + 1 ≤ P₂ :=
          le_trans (Nat.le_mul_of_pos_right _ hpos) (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hP₂_ge))
        rw [zpow_neg, zpow_natCast]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hle)
      have hm2 : ((2 : ℝ) ^ M₂)⁻¹ = 2 * ((2 : ℝ) ^ (M₂ + 1))⁻¹ := by rw [pow_succ, mul_inv]; ring
      have hsub1 : ‖toC z₂ - K₂.gen‖ ≤ ((2 : ℝ) ^ (M₂ + 1))⁻¹ := hz₂.le.trans hp2m
      have hsub2 : ((2 : ℝ) ^ (M₂ + 1))⁻¹ ≤ ‖r - K₂.gen‖ - ‖toC z₂ - K₂.gen‖ := by linarith
      calc ((2 : ℝ) ^ (M₂ + 1))⁻¹ ≤ ‖r - K₂.gen‖ - ‖toC z₂ - K₂.gen‖ := hsub2
        _ ≤ ‖r - toC z₂‖ := sub_le_iff_le_add.2 (norm_sub_le_norm_sub_add_norm_sub r (toC z₂) K₂.gen)
        _ = ‖toC z₂ - r‖ := norm_sub_rev r (toC z₂)
    refine le_trans ?_ ((poly_eval_prod_roots hmonh (fun r hr => norm_root_le hK₂.1 (hroots_sub h hh r hr))).2
      (toC z₂) ((2 : ℝ) ^ (M₂ + 1))⁻¹ (by positivity) hhr)
    have h1_eq : (((2 : ℝ) ^ (M₂ + 1))⁻¹) ^ (h.toC K₁).natDegree = (2 : ℝ) ^ (-(M₂ + 1 : ℤ) * (h.toC K₁).natDegree) := by
      rw [inv_pow, ← pow_mul, ← zpow_natCast (2 : ℝ), ← zpow_neg]; push_cast; ring_nf
    rw [h1_eq, zpow_le_zpow_iff_right₀ (by norm_num)]
    have hd_z : ((h.toC K₁).natDegree : ℤ) ≤ K₂.μ.natDegree := by exact_mod_cast hdegh
    nlinarith
  set E : ℝ := (2 : ℝ) ^ (-(M₂ + 1 : ℤ) * K₂.μ.natDegree)
  have hEpos : 0 < E := by positivity
  have hp_cmp : (2 : ℝ) ^ (-(P₂ : ℤ) - 8) ≤ (2 : ℝ) ^ (-(M₂ + 1 : ℤ) * K₂.μ.natDegree - 5) := by
    have hp_nat : (M₂ + 1) * K₂.μ.natDegree ≤ P₂ := by omega
    rw [zpow_le_zpow_iff_right₀ (by norm_num)]; zify at hp_nat; linarith
  have hE32 : (2 : ℝ) ^ (-(M₂ + 1 : ℤ) * K₂.μ.natDegree - 5) = E / 32 := by rw [zpow_sub₀ (by norm_num)]; norm_num [E]
  set v₀ := (nfPolyEvalAtP K₁ h₀ z₂ (P₂ + (K₁.size + K₂.size + h₀.size + 8) ^ 2 + 16)).run O
  set vh := (nfPolyEvalAtP K₁ h z₂ (P₂ + (K₁.size + K₂.size + h.size + 8) ^ 2 + 16)).run O
  have hv0 : ‖toC v₀‖ ≤ E / 16 := by
    have he := join_heval_err hO hK₁ P₂ z₂ hR_ge hR_K1 hK₁_bd hz₂_bd hR_pow h₀
    calc ‖toC v₀‖ = ‖(toC v₀ - eval (toC z₂) (h₀.toC K₁)) + eval (toC z₂) (h₀.toC K₁)‖ := by ring_nf
      _ ≤ ‖toC v₀ - eval (toC z₂) (h₀.toC K₁)‖ + ‖eval (toC z₂) (h₀.toC K₁)‖ := norm_add_le _ _
      _ ≤ E / 32 + E / 32 := by linarith
      _ = E / 16 := by ring
  have hvh : (31 / 32) * E ≤ ‖toC vh‖ := by
    have he := join_heval_err hO hK₁ P₂ z₂ hR_ge hR_K1 hK₁_bd hz₂_bd hR_pow h
    have he' : E ≤ ‖eval (toC z₂) (h.toC K₁)‖ := hbdh
    have hsub := norm_add_le (eval (toC z₂) (h.toC K₁) - toC vh) (toC vh)
    simp only [sub_add_cancel] at hsub
    rw [norm_sub_rev] at hsub; linarith
  have hnorm_lt : ‖toC (0, 0) - toC v₀‖ < ‖toC (0, 0) - toC vh‖ := by
    have h00 : toC (0, 0) = (0 : ℂ) := by apply Complex.ext <;> simp [toC]
    simp only [h00, zero_sub, norm_neg]; linarith
  have hd_symm : ∀ w : ℚ × ℚ, distSq w (0, 0) = distSq (0, 0) w := fun w => by unfold distSq; ring
  rw [hd_symm v₀, hd_symm vh]; exact not_le.1 (fun h => hnorm_lt.not_ge ((distSq_le_iff (0, 0) vh v₀).1 h))

private lemma join_hp_ge (M₂ D p : ℕ) : M₂ + 2 ≤ (D + 1) * (M₂ + p + 6) + 8 := by nlinarith

private lemma joinBaseFieldsRefP_aux {O : GOracle} (hO : Level0Spec O) {nf : NFSubProg} (hnf : CitedNFSubAlg nf)
    {K₁ K₂ : NFData} (hK₁ : K₁.Valid) (hK₂ : K₂.Valid) {g₁ g₂ : NFPoly}
    (hg₁ : (g₁.toK K₁).Monic) (hg₂ : (g₂.toK K₂).Monic) (M₂ P₂ : ℕ)
    (hM₂ : M₂ = matchExp K₂.μ.natDegree (polySize K₂.μ + 1 + approxSize K₂.approx + 2))
    (hP₂ : P₂ = (K₂.μ.natDegree + 1) * (M₂ + polySize K₂.μ + 6) + 8) :
    let res := (nf.primElt K₁
      (match (List.mapM (fun h : NFPoly => do
          let v ← nfPolyEvalAtP K₁ h ((approxNFGenP K₂ P₂).run O)
            (P₂ + (K₁.size + K₂.size + h.size + 8) ^ 2 + 16)
          let d ← distSqP v (0, 0)
          pure (h, d)) ((askFactorNF K₁ (qlistToNF (polyToQList K₂.μ))).run O)).run O with
        | [] => qlistToNF (polyToQList K₂.μ)
        | (p0 : NFPoly × ℚ) :: rest =>
          (rest.foldl (fun (acc : NFPoly × ℚ) (p : NFPoly × ℚ) => if p.2 ≤ acc.2 then p else acc) p0).1)
      ((approxNFGenP K₂ P₂).run O)).run O
    let out := (res.1, nfPolyLift res.2.1 g₁, nfPolyLift res.2.2 g₂)
    out.1.Valid ∧ out.1.field = (K₁.field ⊔ K₂.field).restrictScalars ℚ ∧
    (out.2.1.toK out.1).Monic ∧ (out.2.2.toK out.1).Monic ∧
    out.2.1.toC out.1 = g₁.toC K₁ ∧ out.2.2.toC out.1 = g₂.toC K₂ := by
  set z₂ := (approxNFGenP K₂ P₂).run O
  set μEmb := qlistToNF (polyToQList K₂.μ)
  set fs := (askFactorNF K₁ μEmb).run O
  have hz₂ : ‖toC z₂ - K₂.gen‖ < (2 : ℝ) ^ (-(P₂ : ℤ)) := approxNFGen_spec hO hK₂ P₂
  have hμC : μEmb.toC K₁ = (fQ K₂.μ).map (algebraMap ℚ ℂ) := by
    rw [toC_qlistToNF]; congr 1; ext k; rw [coeff_listToPoly, polyToQList]
    by_cases hk : k < K₂.μ.natDegree + 1
    · simp [List.getD_eq_getElem?_getD, hk, fQ]
    · simp [List.getD_eq_getElem?_getD, hk, fQ, Polynomial.coeff_eq_zero_of_natDegree_lt (show K₂.μ.natDegree < k by omega)]
  have hμQ_mon : (fQ K₂.μ).Monic := hK₂.1.map (algebraMap ℤ ℚ)
  have hμ_mon : (μEmb.toK K₁).Monic := by
    rw [← Polynomial.monic_map_iff (f := algebraMap K₁.field ℂ), NFPoly.map_toK, hμC]; exact hμQ_mon.map _
  have hμ_irrQ : Irreducible (fQ K₂.μ) := irreducible_map_rat hK₂.1.isPrimitive hK₂.2.1
  have hμ_sep : ((fQ K₂.μ).map (algebraMap ℚ ℂ)).Separable := hμ_irrQ.separable.map
  have hfs_spec : (∀ h ∈ fs, (h.toK K₁).Monic ∧ Irreducible (h.toK K₁)) ∧
      (fs.map (NFPoly.toK K₁)).prod = μEmb.toK K₁ := by simpa [fs, run_askFactorNF] using hO.nfFactor K₁ μEmb hK₁ hμ_mon
  have hfs_prodC : (fs.map (NFPoly.toC K₁)).prod = (fQ K₂.μ).map (algebraMap ℚ ℂ) := by
    rw [← hμC, ← NFPoly.map_toK, ← hfs_spec.2, Polynomial.map_list_prod]
    simp only [List.map_map, Function.comp_def, NFPoly.map_toK]
  have hK₂_root : aeval K₂.gen (fQ K₂.μ) = 0 := (Polynomial.mem_rootSet_of_ne (fQ_ne_zero hK₂.1.ne_zero)).1 (K₂.gen_isRoot hK₂)
  obtain ⟨h₀, hh₀_mem, hh₀_root⟩ : ∃ h₀ ∈ fs, eval K₂.gen (h₀.toC K₁) = 0 := by
    have hev : (fs.map (fun h => eval K₂.gen (h.toC K₁))).prod = 0 := by
      have h1 := congrArg (eval K₂.gen) hfs_prodC; rw [Polynomial.eval_list_prod, List.map_map] at h1
      simpa [Function.comp_def, Polynomial.eval_map, ← Polynomial.aeval_def, hK₂_root] using h1
    rcases List.mem_map.1 (List.prod_eq_zero_iff.1 hev) with ⟨h₀, hh₀, heq⟩; exact ⟨h₀, hh₀, heq⟩
  have hsep_other : ∀ {β : ℂ}, β ∈ (fQ K₂.μ).rootSet ℂ → β ≠ K₂.gen → ((2 : ℝ) ^ M₂)⁻¹ ≤ ‖β - K₂.gen‖ := fun {β} hβ hne => by
    have hnear := (K₂.gen_mem_nearRoots hK₂).2
    have hfar : (2 : ℝ) ^ (-(K₂.radius : ℤ)) ≤ ‖β - toC K₂.approx‖ := by
      by_contra hlt; push Not at hlt; exact hne (hK₂.2.2.unique ⟨hβ, hlt⟩ (K₂.gen_mem_nearRoots hK₂))
    have hm := dist_margin (T := polySize K₂.μ + 1 + approxSize K₂.approx + 2) hK₂.1 hμ_irrQ.separable K₂.approx
      (K₂.gen_isRoot hK₂) hβ (by rw [norm_sub_rev _ K₂.gen, norm_sub_rev _ β]; linarith) (by omega)
    rw [hM₂]; linarith [norm_sub_le_norm_sub_add_norm_sub (toC K₂.approx) K₂.gen β, norm_sub_rev β K₂.gen]
  set R : ℝ := max (2 ^ polySize K₁.μ + 1) (2 ^ polySize K₂.μ + 1)
  have hR_ge : (1 : ℝ) ≤ R := le_max_of_le_left (by have : (1 : ℝ) ≤ 2 ^ polySize K₁.μ := one_le_pow₀ (by norm_num); linarith)
  have hR_K1 : (2 : ℝ) ^ polySize K₁.μ + 1 ≤ R := le_max_left _ _
  have hK₁_bd : ‖K₁.gen‖ ≤ R := (norm_root_le hK₁.1 (K₁.gen_isRoot hK₁)).trans (le_trans (by linarith) hR_K1)
  have hz₂_bd : ‖toC z₂‖ ≤ R := by
    have h2 : (2 : ℝ) ^ (-(P₂ : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    calc ‖toC z₂‖ = ‖(toC z₂ - K₂.gen) + K₂.gen‖ := by ring_nf
      _ ≤ ‖toC z₂ - K₂.gen‖ + ‖K₂.gen‖ := norm_add_le _ _
      _ ≤ 2 ^ polySize K₂.μ + 1 := by linarith [hz₂, norm_root_le hK₂.1 (K₂.gen_isRoot hK₂)]
      _ ≤ R := le_max_right _ _
  have hR_pow : R ≤ (2 : ℝ) ^ (K₁.size + K₂.size + 2) := max_le
    (by have : (2 : ℝ) ^ polySize K₁.μ ≤ 2 ^ (K₁.size + K₂.size + 1) := pow_le_pow_right₀ (by norm_num) (by unfold NFData.size; omega)
        have : (1 : ℝ) ≤ 2 ^ (K₁.size + K₂.size + 1) := one_le_pow₀ (by norm_num); rw [pow_succ]; linarith)
    (by have : (2 : ℝ) ^ polySize K₂.μ ≤ 2 ^ (K₁.size + K₂.size + 1) := pow_le_pow_right₀ (by norm_num) (by unfold NFData.size; omega)
        have : (1 : ℝ) ≤ 2 ^ (K₁.size + K₂.size + 1) := one_le_pow₀ (by norm_num); rw [pow_succ]; linarith)
  have hh0_lt : ∀ h ∈ fs, h ≠ h₀ →
      distSq ((nfPolyEvalAtP K₁ h₀ z₂ (P₂ + (K₁.size + K₂.size + h₀.size + 8) ^ 2 + 16)).run O) (0, 0) <
      distSq ((nfPolyEvalAtP K₁ h z₂ (P₂ + (K₁.size + K₂.size + h.size + 8) ^ 2 + 16)).run O) (0, 0) := fun h hh hne =>
    join_hh0_lt hO hK₁ hK₂ M₂ P₂ (by rw [hP₂]; nlinarith) z₂ hz₂ hsep_other μEmb hμ_sep fs hfs_spec hfs_prodC
      hR_ge hR_K1 hK₁_bd hz₂_bd hR_pow hh₀_mem hh₀_root hh hne
  have hroots_sub : ∀ g ∈ fs, ∀ r ∈ (g.toC K₁).rootSet ℂ, r ∈ (fQ K₂.μ).rootSet ℂ := fun g hg r hr => by
    obtain ⟨q, hq⟩ : g.toC K₁ ∣ (fQ K₂.μ).map (algebraMap ℚ ℂ) := by rw [← hfs_prodC]; exact List.dvd_prod (List.mem_map_of_mem hg)
    have hr0 : eval r (g.toC K₁) = 0 := by
      have := (mem_rootSet_of_ne (by rw [← NFPoly.map_toK]; exact ((hfs_spec.1 g hg).1.map _).ne_zero)).1 hr
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using this
    rw [mem_rootSet_of_ne (fQ_ne_zero hK₂.1.ne_zero), Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; simp [hq, hr0]
  set d_eval : NFPoly → ℚ := fun h =>
    distSq ((nfPolyEvalAtP K₁ h z₂ (P₂ + (K₁.size + K₂.size + h.size + 8) ^ 2 + 16)).run O) (0, 0)
  have hscored : (fs.mapM fun h : NFPoly => do
      let prec := P₂ + (K₁.size + K₂.size + h.size + 8) ^ 2 + 16
      let v ← nfPolyEvalAtP K₁ h z₂ prec; let d ← distSqP v (0, 0); pure (h, d)).run O =
      fs.map fun h => (h, d_eval h) := by
    rw [Prog.run_mapM]; exact List.map_congr_left fun h _ => by simp only [Prog.run_bind, run_distSqP hO, Prog.run_pure', d_eval]
  have hbest_eq : (match fs.map fun h => (h, d_eval h) with
      | [] => μEmb | p0 :: rest => (rest.foldl (fun acc p => if p.2 ≤ acc.2 then p else acc) p0).1) = h₀ := by
    cases hfs_eq : fs with
    | nil => simp [hfs_eq] at hh₀_mem
    | cons f0 fs' =>
      simp only [List.map_cons]
      refine foldl_min_snd_fst h₀ (d_eval h₀) (f0, d_eval f0) (fs'.map fun h => (h, d_eval h)) ?_ ?_
      · intro p hp; rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨fun h => by subst h; rfl, fun hne => hh0_lt f0 (hfs_eq ▸ List.mem_cons_self) hne⟩
        · rcases List.mem_map.1 hp with ⟨h, hh, rfl⟩
          exact ⟨fun heq => by subst heq; rfl, fun hne => hh0_lt h (hfs_eq ▸ List.mem_cons_of_mem _ hh) hne⟩
      · have hm : (h₀, d_eval h₀) ∈ fs.map fun h => (h, d_eval h) := List.mem_map_of_mem hh₀_mem
        rw [hfs_eq, List.map_cons] at hm; exact ⟨(h₀, d_eval h₀), hm, rfl⟩
  have hsep_prim : ∀ β ∈ (h₀.toK K₁).rootSet ℂ, β ≠ K₂.gen → 3 * ‖toC z₂ - K₂.gen‖ < ‖K₂.gen - β‖ := fun β hβ hne => by
    have hβ' : β ∈ (h₀.toC K₁).rootSet ℂ := by
      have hm0 := (hfs_spec.1 h₀ hh₀_mem).1
      have h1 := (Polynomial.mem_rootSet_of_ne hm0.ne_zero).1 hβ
      rw [Polynomial.mem_rootSet_of_ne (by rw [← NFPoly.map_toK]; exact (hm0.map _).ne_zero),
        ← NFPoly.map_toK, Polynomial.aeval_def, Polynomial.eval₂_map]
      exact h1
    have hm := hsep_other (hroots_sub h₀ hh₀_mem β hβ') hne
    have hp_ge : M₂ + 2 ≤ P₂ := by rw [hP₂]; exact join_hp_ge M₂ K₂.μ.natDegree (polySize K₂.μ)
    have h1 : (2 : ℝ) ^ (-(P₂ : ℤ)) ≤ (2 : ℝ) ^ (-(M₂ + 2 : ℤ)) := by
      rw [zpow_le_zpow_iff_right₀ (by norm_num)]
      have : (M₂ + 2 : ℤ) ≤ P₂ := by exact_mod_cast hp_ge
      linarith
    have h2 : (2 : ℝ) ^ (-(M₂ + 2 : ℤ)) = ((2 : ℝ) ^ M₂)⁻¹ / 4 := by
      rw [show -(M₂ + 2 : ℤ) = -((M₂ + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, pow_add, pow_two, mul_inv]; ring
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ M₂)⁻¹ := by positivity
    rw [norm_sub_rev K₂.gen β]; linarith
  have hk2_mem : K₂.gen ∈ (h₀.toK K₁).rootSet ℂ := by
    rw [mem_rootSet_of_ne (hfs_spec.1 h₀ hh₀_mem).1.ne_zero,
      Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, NFPoly.map_toK]
    exact hh₀_root
  have hprim := (hnf O hO).1 K₁ h₀ z₂ K₂.gen hK₁ (hfs_spec.1 h₀ hh₀_mem).1 (hfs_spec.1 h₀ hh₀_mem).2 hk2_mem hsep_prim
  dsimp only
  have hsc_run : (List.mapM (fun h : NFPoly => do
      let prec := P₂ + (K₁.size + K₂.size + h.size + 8) ^ 2 + 16
      let v ← nfPolyEvalAtP K₁ h ((approxNFGenP K₂ P₂).run O) prec; let d ← distSqP v (0, 0); pure (h, d))
      ((askFactorNF K₁ (qlistToNF (polyToQList K₂.μ))).run O)).run O =
      fs.map fun h => (h, d_eval h) := hscored
  rw [hsc_run, hbest_eq]
  set res := (nf.primElt K₁ h₀ z₂).run O
  refine ⟨hprim.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hprim.2.1, IntermediateField.restrictScalars_adjoin_eq_sup]
    rfl
  · rw [← Polynomial.monic_map_iff (f := algebraMap res.1.field ℂ), NFPoly.map_toK,
      toC_nfPolyLift res.1 K₁ res.2.1 hprim.2.2.1 g₁, ← NFPoly.map_toK]; exact hg₁.map _
  · rw [← Polynomial.monic_map_iff (f := algebraMap res.1.field ℂ), NFPoly.map_toK,
      toC_nfPolyLift res.1 K₂ res.2.2 hprim.2.2.2 g₂, ← NFPoly.map_toK]; exact hg₂.map _
  · exact toC_nfPolyLift res.1 K₁ res.2.1 hprim.2.2.1 g₁
  · exact toC_nfPolyLift res.1 K₂ res.2.2 hprim.2.2.2 g₂

/-- Run equation of `joinBaseFieldsRefP`, in the form proved by `joinBaseFieldsRefP_aux`. -/
private lemma joinBaseFieldsRefP_run {O : GOracle} {nf : NFSubProg}
    (K₁ K₂ : NFData) (g₁ g₂ : NFPoly) :
    (joinBaseFieldsRefP nf K₁ K₂ g₁ g₂).run O =
      (let res := (nf.primElt K₁
        (match (List.mapM (fun h : NFPoly => do
            let v ← nfPolyEvalAtP K₁ h ((approxNFGenP K₂
              ((K₂.μ.natDegree + 1) * (matchExp K₂.μ.natDegree
                (polySize K₂.μ + 1 + approxSize K₂.approx + 2) + polySize K₂.μ + 6) + 8)).run O)
              (((K₂.μ.natDegree + 1) * (matchExp K₂.μ.natDegree
                (polySize K₂.μ + 1 + approxSize K₂.approx + 2) + polySize K₂.μ + 6) + 8) +
                (K₁.size + K₂.size + h.size + 8) ^ 2 + 16)
            let d ← distSqP v (0, 0)
            pure (h, d)) ((askFactorNF K₁ (qlistToNF (polyToQList K₂.μ))).run O)).run O with
          | [] => qlistToNF (polyToQList K₂.μ)
          | (p0 : NFPoly × ℚ) :: rest =>
            (rest.foldl (fun (acc : NFPoly × ℚ) (p : NFPoly × ℚ) => if p.2 ≤ acc.2 then p else acc) p0).1)
        ((approxNFGenP K₂ ((K₂.μ.natDegree + 1) * (matchExp K₂.μ.natDegree
          (polySize K₂.μ + 1 + approxSize K₂.approx + 2) + polySize K₂.μ + 6) + 8)).run O)).run O
       (res.1, nfPolyLift res.2.1 g₁, nfPolyLift res.2.2 g₂)) := by
  simp only [joinBaseFieldsRefP, Prog.run_bind, run_stepsLinP, Prog.run_pure']
  rfl

/-- Exact specification of `joinBaseFieldsRefP`. -/
lemma joinBaseFieldsRefP_spec {O : GOracle} (hO : Level0Spec O) {nf : NFSubProg} (hnf : CitedNFSubAlg nf)
    {K₁ K₂ : NFData} (hK₁ : K₁.Valid) (hK₂ : K₂.Valid) {g₁ g₂ : NFPoly}
    (hg₁ : (g₁.toK K₁).Monic) (hg₂ : (g₂.toK K₂).Monic) :
    let out := (joinBaseFieldsRefP nf K₁ K₂ g₁ g₂).run O
    out.1.Valid ∧ out.1.field = (K₁.field ⊔ K₂.field).restrictScalars ℚ ∧
    (out.2.1.toK out.1).Monic ∧ (out.2.2.toK out.1).Monic ∧
    out.2.1.toC out.1 = g₁.toC K₁ ∧ out.2.2.toC out.1 = g₂.toC K₂ := by
  rw [joinBaseFieldsRefP_run]
  exact joinBaseFieldsRefP_aux hO hnf hK₁ hK₂ hg₁ hg₂ _ _ rfl rfl

lemma approxSize_nfPolyEvalAtP_le {O : GOracle} (hO : Level0Spec O)
    (K : NFData) (h : NFPoly) (z : ℚ × ℚ) (prec : ℕ) :
    let θ := (approxNFGenP K prec).run O
    approxSize ((nfPolyEvalAtP K h z prec).run O) ≤
      128 * (h.size + 1) ^ 2 * (approxSize z + approxSize θ + h.size + 4) ^ 2 + 16 := by
  intro θ
  have hrun : (nfPolyEvalAtP K h z prec).run O =
      (h.map fun c => qevalC c θ).foldr (fun c acc => cadd c (cmul z acc)) (0, 0) := by
    simp only [nfPolyEvalAtP, Prog.run_bind]
    have hc : (h.mapM fun c => qevalCP c θ).run O = h.map fun c => qevalC c θ := by
      rw [Prog.run_mapM]; congr 1; funext c; exact run_qevalCP hO c θ
    rw [hc]; induction (h.map fun c => qevalC c θ) with
    | nil => rfl
    | cons c cs ih => simp only [List.foldrM_cons, Prog.run_bind, ih, run_cmulP hO, run_caddP hO, List.foldr_cons]
  rw [hrun]
  have hfl : (h.flatten.map ratSize).sum ≤ h.size := by
    clear hrun; induction h with | nil => simp [NFPoly.size] | cons c cs ih =>
      calc ((c :: cs).flatten.map ratSize).sum = (c.map ratSize).sum + (cs.flatten.map ratSize).sum := by simp
        _ ≤ (c.map ratSize).sum + NFPoly.size cs := Nat.add_le_add_left ih _
        _ ≤ NFPoly.size (c :: cs) := by unfold NFPoly.size listSize; simp only [List.map_cons, List.sum_cons]; omega
  set ls : List (ℚ × ℚ) := z :: θ :: h.flatten.map fun q => (q, 0)
  set W := approxSize z + approxSize θ + h.size + 4
  have hlsW : ∀ w ∈ ls, approxSize w ≤ W := fun w hw => by
    rcases List.mem_cons.1 hw with rfl | hw; omega
    rcases List.mem_cons.1 hw with rfl | hw; omega
    rcases List.mem_map.1 hw with ⟨q, hq, rfl⟩
    have hqr : ratSize q ≤ h.size := (List.le_sum_of_mem (List.mem_map_of_mem hq : ratSize q ∈ h.flatten.map ratSize)).trans hfl
    have hr0 : ratSize 0 = 3 := by decide
    simp only [approxSize, hr0]; omega
  set D := listDen ls
  have hDpos : 0 < D := listDen_pos ls
  have hDle : D ≤ 2 ^ (2 * ls.length * W) := listDen_le ls hlsW
  have hz_cs : CSmall D 1 W z := cSmall_of_mem_listDen ls hlsW List.mem_cons_self
  have hθ_cs : CSmall D 1 W θ := cSmall_of_mem_listDen ls hlsW (List.mem_cons_of_mem _ List.mem_cons_self)
  have hqev : ∀ c ∈ h, CSmall D (h.size + 1) ((h.size + 1) * (W + 2)) (qevalC c θ) := fun c hc => by
    have hcsz : listSize c ≤ h.size := (List.le_sum_of_mem (List.mem_map_of_mem hc : listSize c ∈ h.map listSize)).trans (by unfold NFPoly.size; omega)
    have hclen : c.length ≤ h.size := (listSize_ge_length c).trans hcsz
    have hsub : ∀ cs : List ℚ, (∀ q ∈ cs, q ∈ c) → CSmall D (cs.length + 1) ((cs.length + 1) * (W + 2)) (qevalC cs θ) := fun cs => by
      induction cs with
      | nil => intro _; exact ⟨small_zero _ _ _, small_zero _ _ _⟩
      | cons a cs ih =>
        intro hcs; have ihc := ih fun x hx => hcs x (List.mem_cons_of_mem _ hx)
        have ha : CSmall D 1 W (a, 0) := cSmall_of_mem_listDen ls hlsW
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_flatten.2 ⟨c, hc, hcs a List.mem_cons_self⟩))))
        have hp := hθ_cs.cmul ihc
        have hle : max (W + (cs.length + 1) * (W + 2) + 1) W + 1 ≤ (cs.length + 2) * (W + 2) := by
          have h2 : (cs.length + 2) * (W + 2) = (cs.length + 1) * (W + 2) + W + 2 := by ring
          have := max_le (show W + (cs.length + 1) * (W + 2) + 1 ≤ (cs.length + 1) * (W + 2) + W + 1 by omega)
            (show W ≤ (cs.length + 1) * (W + 2) + W + 1 by omega)
          omega
        simpa [qevalC, List.length_cons, Nat.add_assoc] using
          ((ha.mono (by omega) (le_max_right _ _)).cadd (hp.mono le_rfl (le_max_left _ _))).mono (by omega) hle
    exact (hsub c fun _ hx => hx).mono (Nat.add_le_add_right hclen 1) (Nat.mul_le_mul_right _ (Nat.add_le_add_right hclen 1))
  have hfold : ∀ l : List (List ℚ), (∀ c ∈ l, c ∈ h) →
      CSmall D (l.length * (h.size + 1) + 1) ((l.length + 1) * ((h.size + 1) * (W + 2) + 2))
        ((l.map fun c => qevalC c θ).foldr (fun c acc => cadd c (cmul z acc)) (0, 0)) := fun l => by
    induction l with
    | nil => intro _; exact ⟨small_zero _ _ _, small_zero _ _ _⟩
    | cons c cs ih =>
      intro hl; have hm := hz_cs.cmul (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
      have hc := (hqev c (hl c List.mem_cons_self)).mono
        (Nat.le_trans (Nat.le_mul_of_pos_left (h.size + 1) (Nat.succ_pos cs.length)) (Nat.le_succ _))
        (le_max_right (W + (cs.length + 1) * ((h.size + 1) * (W + 2) + 2) + 1) _)
      have hle : max (W + (cs.length + 1) * ((h.size + 1) * (W + 2) + 2) + 1) ((h.size + 1) * (W + 2)) + 1 ≤
          (cs.length + 2) * ((h.size + 1) * (W + 2) + 2) := by
        have h2 : (cs.length + 2) * ((h.size + 1) * (W + 2) + 2) =
            (cs.length + 1) * ((h.size + 1) * (W + 2) + 2) + ((h.size + 1) * (W + 2) + 2) := by ring
        have h1 : W + (cs.length + 1) * ((h.size + 1) * (W + 2) + 2) + 1 ≤
            (cs.length + 1) * ((h.size + 1) * (W + 2) + 2) + ((h.size + 1) * (W + 2) + 1) := by
          have : W + 1 ≤ (h.size + 1) * (W + 2) + 1 := by nlinarith
          omega
        have := max_le h1 (show (h.size + 1) * (W + 2) ≤ (cs.length + 1) * ((h.size + 1) * (W + 2) + 2) + ((h.size + 1) * (W + 2) + 1) by omega)
        omega
      simpa [List.map_cons, List.foldr_cons, List.length_cons, Nat.succ_mul, Nat.add_assoc] using
        (hc.cadd (hm.mono (by simp only [Nat.succ_mul]; omega) (le_max_left _ _))).mono (by simp only [Nat.succ_mul]; omega) hle
  have hlen : h.length ≤ h.size := nfPoly_len_le_size h
  have hfl_len : h.flatten.length ≤ h.size := by
    clear hrun hfl ls W hlsW D hDpos hDle hz_cs hθ_cs hqev hfold hlen; induction h with
    | nil => simp [NFPoly.size]
    | cons c cs ih => have := listSize_ge_length c; unfold NFPoly.size at ih ⊢; simp only [List.flatten_cons, List.length_append, List.map_cons, List.sum_cons] at ih ⊢; omega
  have hls_len : ls.length ≤ h.size + 2 := by simp only [ls, List.length_cons, List.length_map]; omega
  have hap := approxSize_of_cSmall hDpos hDle (hfold h fun _ hx => hx)
  have hW4 : 4 ≤ W := by dsimp only [W]; omega
  have hWh : h.size + 2 ≤ W := by dsimp only [W]; omega
  have hb1 : (h.length + 1) * ((h.size + 1) * (W + 2) + 2) ≤ 4 * (h.size + 1) ^ 2 * W ^ 2 := by
    calc (h.length + 1) * ((h.size + 1) * (W + 2) + 2)
        ≤ (h.size + 1) * ((h.size + 1) * (2 * W) + 2 * (h.size + 1)) := by gcongr; omega; exact Nat.le_mul_of_pos_right 2 (by omega)
      _ ≤ (h.size + 1) * ((h.size + 1) * (4 * W)) := by have : 2 * (h.size + 1) ≤ 2 * (h.size + 1) * W := Nat.le_mul_of_pos_right _ (by omega); nlinarith
      _ = 4 * (h.size + 1) ^ 2 * W := by ring
      _ ≤ 4 * (h.size + 1) ^ 2 * W ^ 2 := by gcongr; exact Nat.le_self_pow (by omega) W
  have hb2 : 2 * ((h.length * (h.size + 1) + 1) * (2 * ls.length * W)) ≤ 32 * (h.size + 1) ^ 2 * W ^ 2 := by
    have hl1 : h.length * (h.size + 1) + 1 ≤ 2 * (h.size + 1) ^ 2 := by nlinarith
    have hl2 : 2 * ls.length ≤ 4 * W := by omega
    calc 2 * ((h.length * (h.size + 1) + 1) * (2 * ls.length * W))
        = (h.length * (h.size + 1) + 1) * (2 * ls.length) * (2 * W) := by ring
      _ ≤ (2 * (h.size + 1) ^ 2) * (4 * W) * (2 * W) := by gcongr
      _ = 16 * (h.size + 1) ^ 2 * W ^ 2 := by ring
      _ ≤ 32 * (h.size + 1) ^ 2 * W ^ 2 := by gcongr; omega
  have h1sq : 1 ≤ (h.size + 1) ^ 2 * W ^ 2 := Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.pow_pos (by omega))
  refine hap.trans ?_
  calc 2 * ((h.length + 1) * ((h.size + 1) * (W + 2) + 2) + 2 * ((h.length * (h.size + 1) + 1) * (2 * ls.length * W)) + 4)
      ≤ 2 * (4 * (h.size + 1) ^ 2 * W ^ 2 + 32 * (h.size + 1) ^ 2 * W ^ 2 + 4 * ((h.size + 1) ^ 2 * W ^ 2)) := by gcongr; omega
    _ = 80 * ((h.size + 1) ^ 2 * W ^ 2) := by ring
    _ ≤ 128 * (h.size + 1) ^ 2 * W ^ 2 + 16 := by
        rw [mul_assoc 128]; exact Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 80 ≤ 128)) (Nat.le_add_right _ 16)

/-- Polynomial cost and output size bound of `joinBaseFieldsRefP`. -/
lemma joinBaseFieldsRefP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {nf : NFSubProg} (hnf : CitedNFSubAlg nf) :
    ∃ K : ℕ, ∀ K₁ K₂ g₁ g₂,
      let out := (joinBaseFieldsRefP nf K₁ K₂ g₁ g₂).run O
      (joinBaseFieldsRefP nf K₁ K₂ g₁ g₂).cost O ≤ K * (K₁.size + K₂.size + g₁.size + g₂.size + 2) ^ K ∧
      out.1.size + out.2.1.size + out.2.2.size ≤ K * (K₁.size + K₂.size + g₁.size + g₂.size + 2) ^ K := by
  obtain ⟨Ka, hKa⟩ := approxNFGen_size_cost hO hA
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨Ke, hKe⟩ := cost_nfPolyEvalAtP hO hA
  obtain ⟨Cn, hCn_pe, _, _⟩ := (hnf O hO).2.2.2 hA
  obtain ⟨KA, hKA⟩ := hA
  let P₂_b : ℕ → ℕ := fun X => (X + 1) * (matchExp (X + 1) (X + 3) + X + 6) + 8
  let z₂_b : ℕ → ℕ := fun X => Ka * (X + P₂_b X + 2) ^ Ka
  let fs_b : ℕ → ℕ := fun X => KA * (6 * X + 3) ^ KA
  let prec_b : ℕ → ℕ := fun X => P₂_b X + (X + fs_b X + 8) ^ 2 + 16
  let v_b : ℕ → ℕ := fun X => 128 * (fs_b X + 1) ^ 2 * (z₂_b X + Ka * (X + prec_b X + 2) ^ Ka + fs_b X + 4) ^ 2 + 16
  let f_b : ℕ → ℕ := fun X => Cn * (X + max (5 * X + 1) (fs_b X) + z₂_b X + 2) ^ Cn
  let lift_b : ℕ → ℕ := fun X => X * (256 * (X + 1) ^ 2 * (f_b X + 1) * (X + f_b X + 4) ^ 2) + 1
  have hP₂ : PolyB P₂_b := polyB_add (polyB_mul (polyB_add polyB_id (polyB_const 1))
    (polyB_add (polyB_add (@polyB_comp_le (fun n => matchExp n (n + 2)) (fun X => X + 1) (fun X => X + 1)
      polyB_matchExp (polyB_add polyB_id (polyB_const 1)) fun _ => le_rfl) polyB_id) (polyB_const 6))) (polyB_const 8)
  have hz₂ : PolyB z₂_b := polyB_cbd (polyB_add polyB_id hP₂) Ka
  have hfs : PolyB fs_b := polyB_mul (polyB_const KA) (polyB_pow (polyB_add (polyB_mul (polyB_const 6) polyB_id) (polyB_const 3)) KA)
  have hpr : PolyB prec_b := polyB_add (polyB_add hP₂ (polyB_pow (polyB_add (polyB_add polyB_id hfs) (polyB_const 8)) 2)) (polyB_const 16)
  have hv : PolyB v_b := polyB_add (polyB_mul (polyB_mul (polyB_const 128) (polyB_pow (polyB_add hfs (polyB_const 1)) 2))
    (polyB_pow (polyB_add (polyB_add (polyB_add hz₂ (polyB_cbd (polyB_add polyB_id hpr) Ka)) hfs) (polyB_const 4)) 2)) (polyB_const 16)
  have hf : PolyB f_b := polyB_cbd (polyB_add (polyB_add polyB_id (polyB_max (polyB_add (polyB_mul (polyB_const 5) polyB_id) (polyB_const 1)) hfs)) hz₂) Cn
  have hlf : PolyB lift_b := polyB_add (polyB_mul polyB_id (polyB_mul (polyB_mul
    (polyB_mul (polyB_const 256) (polyB_pow (polyB_add polyB_id (polyB_const 1)) 2)) (polyB_add hf (polyB_const 1)))
    (polyB_pow (polyB_add (polyB_add polyB_id hf) (polyB_const 4)) 2))) (polyB_const 1)
  have htot : PolyB fun X => z₂_b X + K₀ * (6 * X + 3) ^ K₀ +
      fs_b X * (Ke * (X + fs_b X + z₂_b X + prec_b X + 2) ^ Ke + 5 * (K₀ * (8 * (v_b X + 6) + 2) ^ K₀)) +
      f_b X + (X + f_b X + 1) * (K₀ * 3 ^ K₀) + 2 * lift_b X :=
    polyB_add (polyB_add (polyB_add (polyB_add (polyB_add hz₂
      (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add (polyB_mul (polyB_const 6) polyB_id) (polyB_const 3)) K₀)))
      (polyB_mul hfs (polyB_add (polyB_cbd (polyB_add (polyB_add (polyB_add polyB_id hfs) hz₂) hpr) Ke)
        (polyB_mul (polyB_const 5) (polyB_cbd (polyB_mul (polyB_const 8) (polyB_add hv (polyB_const 6))) K₀)))))
      hf) (polyB_mul (polyB_add (polyB_add polyB_id hf) (polyB_const 1)) (polyB_const (K₀ * 3 ^ K₀)))) (polyB_mul (polyB_const 2) hlf)
  obtain ⟨K, hK⟩ := htot; refine ⟨K, fun K₁ K₂ g₁ g₂ => ?_⟩
  let X := K₁.size + K₂.size + g₁.size + g₂.size
  have hK2s : polySize K₂.μ + approxSize K₂.approx ≤ K₂.size := by unfold NFData.size; omega
  have hK2d : K₂.μ.natDegree + 1 ≤ polySize K₂.μ := by
    have : ∑ _i ∈ Finset.range (K₂.μ.natDegree + 1), 1 ≤ polySize K₂.μ := Finset.sum_le_sum fun _ _ => by unfold bitLen; omega
    simpa using this
  have hμ_sz : (qlistToNF (polyToQList K₂.μ)).size ≤ 5 * X + 1 := by
    have h1 : ∀ l : List ℚ, (qlistToNF l).size ≤ (l.map fun q => ratSize q + 2).sum + 1 := fun l => by
      induction l with | nil => simp [qlistToNF, NFPoly.size] | cons q l ih => simp [qlistToNF, NFPoly.size, listSize] at ih ⊢; omega
    have h2 : ((polyToQList K₂.μ).map fun q => ratSize q + 2).sum ≤ 5 * polySize K₂.μ := by
      have hsr : ∀ (n : ℕ) (f : ℕ → ℕ), ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := fun n f => by
        induction n with | zero => simp | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
      rw [polyToQList, List.map_map]; simp only [Function.comp_def]; rw [hsr]
      calc ∑ i ∈ Finset.range (K₂.μ.natDegree + 1), (ratSize ((K₂.μ.coeff i : ℤ) : ℚ) + 2)
          = ∑ i ∈ Finset.range (K₂.μ.natDegree + 1), (bitLen (K₂.μ.coeff i) + 4) :=
            Finset.sum_congr rfl fun i _ => by simp [ratSize, bitLen]
        _ ≤ ∑ i ∈ Finset.range (K₂.μ.natDegree + 1), (5 * bitLen (K₂.μ.coeff i)) :=
            Finset.sum_le_sum fun i _ => by unfold bitLen; omega
        _ = 5 * polySize K₂.μ := by rw [← Finset.mul_sum]; rfl
    exact (h1 _).trans (by dsimp only [X]; omega)
  set μEmb := qlistToNF (polyToQList K₂.μ)
  set M₂ := matchExp K₂.μ.natDegree (polySize K₂.μ + 1 + approxSize K₂.approx + 2)
  set P₂ := (K₂.μ.natDegree + 1) * (M₂ + polySize K₂.μ + 6) + 8
  have hM₂_le : M₂ ≤ matchExp (X + 1) (X + 3) :=
    matchExp_mono (by dsimp only [X]; omega) (by dsimp only [X]; omega)
  have hP₂_le : P₂ ≤ P₂_b X := by
    have hd : K₂.μ.natDegree ≤ X := by dsimp only [X]; omega
    have hp : polySize K₂.μ ≤ X := by dsimp only [X]; omega
    dsimp only [P₂, P₂_b]; gcongr
  set z₂ := (approxNFGenP K₂ P₂).run O
  have hz₂_sc := hKa K₂ P₂
  have hz₂_arg : K₂.size + P₂ + 2 ≤ X + P₂_b X + 2 :=
    Nat.add_le_add_right (Nat.add_le_add (by dsimp only [X]; omega) hP₂_le) 2
  have hz₂_sz : approxSize z₂ ≤ z₂_b X := hz₂_sc.1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz₂_arg _))
  have hz₂_cost : (approxNFGenP K₂ P₂).cost O ≤ z₂_b X := hz₂_sc.2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz₂_arg _))
  set fs := (askFactorNF K₁ μEmb).run O
  have hfs_ans : ansSize (.factorNF K₁ μEmb) fs ≤ fs_b X :=
    (hKA (.factorNF K₁ μEmb)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp [Query.size]; dsimp only [X]; omega) _))
  have hfs_len : fs.length ≤ fs_b X := (by
    clear hfs_ans; induction fs with | nil => simp | cons h hs ih => simp [NFPoly.size] at ih ⊢; omega : fs.length ≤ (fs.map NFPoly.size).sum + 1).trans (by simpa [ansSize] using hfs_ans)
  have hfs_mem : ∀ h : NFPoly, h ∈ fs → h.size ≤ fs_b X := fun h hh =>
    (List.le_sum_of_mem (List.mem_map_of_mem hh : h.size ∈ fs.map NFPoly.size) |>.trans (Nat.le_succ _)).trans (by simpa [ansSize] using hfs_ans)
  have hfs_cost : (askFactorNF K₁ μEmb).cost O ≤ K₀ * (6 * X + 3) ^ K₀ := by
    rw [cost_askFactorNF]; exact (hK₀ (.factorNF K₁ μEmb)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp [Query.size]; dsimp only [X]; omega) _))
  have hsc_cost : (fs.mapM fun h : NFPoly => do
      let prec := P₂ + (K₁.size + K₂.size + h.size + 8) ^ 2 + 16
      let v ← nfPolyEvalAtP K₁ h z₂ prec; let d ← distSqP v (0, 0); pure (h, d)).cost O ≤
      fs_b X * (Ke * (X + fs_b X + z₂_b X + prec_b X + 2) ^ Ke + 5 * (K₀ * (8 * (v_b X + 6) + 2) ^ K₀)) := by
    refine (cost_mapM_le O _ fs fun h hh => ?_).trans (Nat.mul_le_mul_right _ hfs_len)
    set prec := P₂ + (K₁.size + K₂.size + h.size + 8) ^ 2 + 16
    have hhsz := hfs_mem h hh
    have hprec : prec ≤ prec_b X := by
      have hk : K₁.size + K₂.size + h.size + 8 ≤ X + fs_b X + 8 :=
        Nat.add_le_add_right (Nat.add_le_add (by dsimp only [X]; omega) hhsz) 8
      dsimp only [prec, prec_b]; exact Nat.add_le_add_right (Nat.add_le_add hP₂_le (Nat.pow_le_pow_left hk 2)) 16
    simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
    have hc1 : (nfPolyEvalAtP K₁ h z₂ prec).cost O ≤ Ke * (X + fs_b X + z₂_b X + prec_b X + 2) ^ Ke :=
      (hKe K₁ h z₂ prec).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (by dsimp only [X]; omega) hhsz) hz₂_sz) hprec) 2) _))
    set v := (nfPolyEvalAtP K₁ h z₂ prec).run O
    have hv : approxSize v ≤ v_b X := by
      have hθsz : approxSize ((approxNFGenP K₁ prec).run O) ≤ Ka * (X + prec_b X + 2) ^ Ka :=
        (hKa K₁ prec).1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add (by dsimp only [X]; omega) hprec) 2) _))
      have hsum : approxSize z₂ + approxSize ((approxNFGenP K₁ prec).run O) + h.size + 4 ≤
          z₂_b X + Ka * (X + prec_b X + 2) ^ Ka + fs_b X + 4 :=
        Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hz₂_sz hθsz) hhsz) 4
      exact (approxSize_nfPolyEvalAtP_le hO K₁ h z₂ prec).trans (Nat.add_le_add_right
        (Nat.mul_le_mul (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left (Nat.add_le_add_right hhsz 1) 2)) (Nat.pow_le_pow_left hsum 2)) 16)
    have hq0 : approxSize (0, 0) ≤ 6 := by decide
    have hc2 : (distSqP v (0, 0)).cost O ≤ 5 * (K₀ * (8 * (v_b X + 6) + 2) ^ K₀) := by
      have hcost := (cost_le_of_allQ_size O hK₀ _ (allQ_distSqP hO v (0, 0))).trans (Nat.mul_le_mul_right _ (by rw [queries_distSqP]))
      exact hcost.trans (Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left K₀ (Nat.pow_le_pow_left
        (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (Nat.add_le_add hv hq0)) 2) K₀)))
    exact Nat.add_le_add hc1 hc2
  set scoredP := fs.mapM fun h : NFPoly => do
    let prec := P₂ + (K₁.size + K₂.size + h.size + 8) ^ 2 + 16
    let v ← nfPolyEvalAtP K₁ h z₂ prec; let d ← distSqP v (0, 0); pure (h, d)
  set best := match scoredP.run O with
    | [] => μEmb | (p0 : NFPoly × ℚ) :: rest => (rest.foldl (fun (acc : NFPoly × ℚ) (p : NFPoly × ℚ) => if p.2 ≤ acc.2 then p else acc) p0).1
  have hbest_sz : best.size ≤ max (5 * X + 1) (fs_b X) := by
    have hscored' : (scoredP.run O).map Prod.fst = fs := by
      dsimp only [scoredP]; rw [Prog.run_mapM, List.map_map]
      exact (List.map_congr_left fun h _ => by simp only [Function.comp_def, Prog.run_bind, Prog.run_pure', id_eq]).trans (List.map_id fs)
    have hbest_def : best = match scoredP.run O with
        | [] => μEmb | (p0 : NFPoly × ℚ) :: rest => (rest.foldl (fun (acc : NFPoly × ℚ) (p : NFPoly × ℚ) => if p.2 ≤ acc.2 then p else acc) p0).1 := rfl
    cases hs : scoredP.run O with
    | nil => have hnil : best = μEmb := by rw [hbest_def, hs]
             rw [hnil]; exact hμ_sz.trans (le_max_left _ _)
    | cons p0 rest =>
      have hmem : best ∈ (p0 :: rest).map Prod.fst := by
        rw [hbest_def, hs]
        have : ∀ (acc : NFPoly × ℚ) (l : List (NFPoly × ℚ)),
            (l.foldl (fun a p => if p.2 ≤ a.2 then p else a) acc).1 ∈ (acc :: l).map Prod.fst := fun acc l => by
          induction l generalizing acc with | nil => simp | cons q qs ih =>
            have ih' := ih (if q.2 ≤ acc.2 then q else acc)
            simp only [List.foldl_cons, List.map_cons, List.mem_cons]
            rcases List.mem_cons.1 ih' with h | h
            · split_ifs with hc
              · simp only [hc, ↓reduceIte] at h; exact Or.inr (Or.inl h)
              · simp only [hc, ↓reduceIte] at h; exact Or.inl h
            · exact Or.inr (Or.inr h)
        exact this p0 rest
      rw [← hs, hscored'] at hmem; exact (hfs_mem best hmem).trans (le_max_right _ _)
  have hpe := hCn_pe K₁ best z₂
  have hpe_arg : K₁.size + best.size + approxSize z₂ + 2 ≤ X + max (5 * X + 1) (fs_b X) + z₂_b X + 2 :=
    Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (by dsimp only [X]; omega) hbest_sz) hz₂_sz) 2
  have hpe_bd : (nf.primElt K₁ best z₂).cost O ≤ f_b X ∧
      ((nf.primElt K₁ best z₂).run O).1.size + listSize ((nf.primElt K₁ best z₂).run O).2.1 +
        listSize ((nf.primElt K₁ best z₂).run O).2.2 ≤ f_b X :=
    ⟨hpe.1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpe_arg _)),
     hpe.2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpe_arg _))⟩
  have hstep_cost : (stepsLinP (g₁.size + g₂.size + ((nf.primElt K₁ best z₂).run O).1.size + 1)).cost O ≤
      (X + f_b X + 1) * (K₀ * 3 ^ K₀) :=
    (cost_stepsLinP_le O _).trans (Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add (by dsimp only [X]; omega) (by omega)) 1) (hK₀ (.prim .step)))
  have hlift_bd : ∀ (coord : List ℚ) (g : NFPoly), listSize coord ≤ f_b X → g.size ≤ X →
      (nfPolyLift coord g).size ≤ lift_b X := fun coord g hco hg => by
    have h2 : ∀ c ∈ g, listSize (qpolyHorner c coord) ≤ 256 * (X + 1) ^ 2 * (f_b X + 1) * (X + f_b X + 4) ^ 2 := fun c hc => by
      have hcsz : listSize c ≤ g.size := (List.le_sum_of_mem (List.mem_map_of_mem hc : listSize c ∈ g.map listSize)).trans (by unfold NFPoly.size; omega)
      have hclen : c.length ≤ X := (listSize_ge_length c).trans (hcsz.trans hg)
      have hcolen : coord.length ≤ f_b X := (listSize_ge_length coord).trans hco
      refine (listSize_qpolyHorner_le c coord).trans ?_
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left (Nat.add_le_add_right hclen 1) 2))
        (Nat.add_le_add_right hcolen 1)) (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add (hcsz.trans hg) hco) 4) 2)
    have hlen : g.length ≤ X := (nfPoly_len_le_size g).trans hg
    have hsum : (g.map fun c => listSize (qpolyHorner c coord)).sum ≤
        g.length * (256 * (X + 1) ^ 2 * (f_b X + 1) * (X + f_b X + 4) ^ 2) := by
      clear hlen hg; induction g with | nil => simp | cons c cs ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm (cs.length * _)]
        exact Nat.add_le_add (h2 c List.mem_cons_self) (ih fun x hx => h2 x (List.mem_cons_of_mem _ hx))
    have hsz_eq : (nfPolyLift coord g).size = (g.map fun c => listSize (qpolyHorner c coord)).sum + 1 := by
      rw [nfPolyLift, NFPoly.size, List.map_map]; rfl
    rw [hsz_eq]; dsimp only [lift_b]
    exact Nat.add_le_add_right (hsum.trans (Nat.mul_le_mul_right _ hlen)) 1
  have hout := hK X; refine ⟨?_, ?_⟩
  · simp only [joinBaseFieldsRefP, Prog.cost_bind, Prog.cost_pure', add_zero]
    change (approxNFGenP K₂ P₂).cost O + ((askFactorNF K₁ μEmb).cost O + (scoredP.cost O +
      ((nf.primElt K₁ best z₂).cost O + (stepsLinP (g₁.size + g₂.size + ((nf.primElt K₁ best z₂).run O).1.size + 1)).cost O))) ≤ _
    refine (Nat.add_le_add hz₂_cost (Nat.add_le_add hfs_cost (Nat.add_le_add hsc_cost (Nat.add_le_add hpe_bd.1 hstep_cost)))).trans ?_
    refine le_trans ?_ hout
    exact le_trans (by simp only [Nat.add_assoc]; exact le_rfl) (Nat.le_add_right _ (2 * lift_b X))
  · simp only [joinBaseFieldsRefP, Prog.run_bind, Prog.run_pure']
    have hres_s : ((nf.primElt K₁ best z₂).run O).1.size ≤ f_b X := by omega
    have hl1 := hlift_bd ((nf.primElt K₁ best z₂).run O).2.1 g₁ (by omega) (by dsimp only [X]; omega)
    have hl2 := hlift_bd ((nf.primElt K₁ best z₂).run O).2.2 g₂ (by omega) (by dsimp only [X]; omega)
    change ((nf.primElt K₁ best z₂).run O).1.size + (nfPolyLift ((nf.primElt K₁ best z₂).run O).2.1 g₁).size +
      (nfPolyLift ((nf.primElt K₁ best z₂).run O).2.2 g₂).size ≤ _
    refine (Nat.add_le_add (Nat.add_le_add hres_s hl1) hl2).trans ?_
    refine le_trans ?_ hout
    have h2l : lift_b X + lift_b X = 2 * lift_b X := by ring
    rw [Nat.add_assoc, h2l]
    exact Nat.add_le_add_right ((Nat.le_add_left (f_b X) _).trans (Nat.le_add_right _ _)) (2 * lift_b X)

end GiantLinkingSpecs

end GaloisGroups.E2E.Primitive
