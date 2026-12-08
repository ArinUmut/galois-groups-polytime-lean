import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingM6
import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingCost
import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingPartition
import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingSocle

/-!
# Soundness and completeness of `testPairLinkP` (general `m ≥ 5`) and `giantLinkingP_sound`

Closes `LinkTestSound` and `SocleLinkInput` for `giantLinkingP`:
1. `testPairLinkP_not_hm6_linked_eq`: when `m ≠ 6` and `c₁ ≠ c₂` are linked in `commOfAlt G`
   via an inner automorphism `π`, `testPairLinkP` returns `some (.inner π)`.
2. `testPairLinkP_not_hm6_sound`: when `m ≠ 6` and `testPairLinkP` returns `some iso`, `c₁, c₂`
   are linked via `iso`.
3. Combined `testPairLinkP_sound` and `testPairLinkP_complete` (for all `5 ≤ m`).
4. `giantLinkingP_fold_inv`: fold invariant for `giantLinkStep` recording block partition,
   `blocks.Nodup`, `linkIso` soundness, and mutual unlinkedness of distinct-block heads.
5. `giantLinkingP_sound_proved`: discharges `SocleLinkInput` and proves `giantLinkingP_sound`.
-/

set_option autoImplicit false
set_option maxErrors 500

namespace GaloisGroups.E2E.Primitive

open Polynomial IntermediateField Equiv MulAction Finset
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

section PairLinkingNotM6

set_option maxHeartbeats 800000

/-- Setup data for `pairLift` at coordinate `c₁` (root `x`) and `c₂`, shared between `linkBody`
and the `K₀` irreducibility check. -/
private lemma testPairLinkP_pair_setup {O : GOracle} (hO : Level0Spec O) {nf : NFSubProg}
    (hnf : CitedNFSubAlg nf) {m r : ℕ} {baseNF : Fin r → NFData}
    {relPolys : Fin r → NFPoly} {relApprox : Fin r → List (ℚ × ℚ)} {G : Subgroup (Wr m r)}
    (hs : GiantRelSystem m r baseNF relPolys relApprox G)
    (c₁ c₂ : Fin r) (x : Fin m) :
    (relApprox c₁).length = m ∧ (relApprox c₂).length = m ∧
    ∃ (F₁₂ Kx : NFData) (h₁' h₂' : NFPoly) (emb coord : List ℚ),
      (joinBaseFieldsRefP nf (baseNF c₁) (baseNF c₂) (relPolys c₁) (relPolys c₂)).run O = (F₁₂, h₁', h₂') ∧
      (nf.primElt F₁₂ h₁' ((relApprox c₁).getD x.1 (0, 0))).run O = (Kx, emb, coord) ∧
      F₁₂.Valid ∧ F₁₂.field = ((baseNF c₁).field ⊔ (baseNF c₂).field).restrictScalars ℚ ∧
      (h₁'.toK F₁₂).Monic ∧ (h₂'.toK F₁₂).Monic ∧
      h₁'.toC F₁₂ = ∏ y : Fin m, (X - C (hs.θ c₁ y)) ∧
      h₂'.toC F₁₂ = ∏ y : Fin m, (X - C (hs.θ c₂ y)) ∧
      Kx.Valid ∧ Kx.field = (IntermediateField.adjoin F₁₂.field ({hs.θ c₁ x} : Set ℂ)).restrictScalars ℚ ∧
      eltVal Kx emb = F₁₂.gen ∧ eltVal Kx coord = hs.θ c₁ x ∧
      ((nfPolyLift emb h₂').toK Kx).Monic ∧ ((nfPolyLift emb h₂').toK Kx).Separable ∧
      (nfPolyLift emb h₂').toC Kx = ∏ y : Fin m, (X - C (hs.θ c₂ y)) ∧
      ∃ e₂ : Fin m ≃ ((nfPolyLift emb h₂').toK Kx).rootSet ℂ, ∀ y : Fin m, (e₂ y : ℂ) = hs.θ c₂ y := by
  obtain ⟨e₁, _, hlab₁, hsep₁⟩ := hs.rel_approx c₁
  obtain ⟨e₂', _, hlab₂', _⟩ := hs.rel_approx c₂
  have hlen1 : (relApprox c₁).length = m := hlab₁.1
  have hlen2 : (relApprox c₂).length = m := hlab₂'.1
  have hj := joinBaseFieldsRefP_spec hO hnf (hs.base_valid c₁) (hs.base_valid c₂)
    (hs.rel_monic c₁) (hs.rel_monic c₂)
  obtain ⟨F₁₂, h₁', h₂', hJ⟩ : ∃ (F₁₂ : NFData) (h₁' h₂' : NFPoly),
      (joinBaseFieldsRefP nf (baseNF c₁) (baseNF c₂) (relPolys c₁) (relPolys c₂)).run O =
        (F₁₂, h₁', h₂') := ⟨_, _, _, rfl⟩
  rw [hJ] at hj
  dsimp only at hj
  rcases hj with ⟨hF₁₂_val, hF₁₂_fld, hh₁_mon, hh₂_mon, hh₁_C_raw, hh₂_C_raw⟩
  have hh₁_C : h₁'.toC F₁₂ = ∏ y : Fin m, (X - C (hs.θ c₁ y)) := hh₁_C_raw.trans (hs.rel_splits c₁)
  have hh₂_C : h₂'.toC F₁₂ = ∏ y : Fin m, (X - C (hs.θ c₂ y)) := hh₂_C_raw.trans (hs.rel_splits c₂)
  have hh₁_irred : Irreducible (h₁'.toK F₁₂) :=
    irred_rel_over_F12 hs c₁ c₂ c₁ hF₁₂_fld hh₁_mon hh₁_C (Or.inl rfl)
  have hroot1 : ∀ β : ℂ, β ∈ (h₁'.toK F₁₂).rootSet ℂ ↔ ∃ y : Fin m, β = hs.θ c₁ y := by
    intro β
    rw [mem_rootSet_of_ne hh₁_mon.ne_zero, aeval_def, eval₂_eq_eval_map,
      NFPoly.map_toK, hh₁_C, eval_prod, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨y, _, hy⟩
      exact ⟨y, by simpa [sub_eq_zero] using hy⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, Finset.mem_univ _, by simp⟩
  have hx_mem : hs.θ c₁ x ∈ (h₁'.toK F₁₂).rootSet ℂ := (hroot1 _).2 ⟨x, rfl⟩
  have hx_iso : ∀ β ∈ (h₁'.toK F₁₂).rootSet ℂ, β ≠ hs.θ c₁ x →
      3 * ‖toC ((relApprox c₁).getD x.1 (0, 0)) - hs.θ c₁ x‖ < ‖hs.θ c₁ x - β‖ := by
    intro β hβ hne
    obtain ⟨y, rfl⟩ := (hroot1 β).1 hβ
    have hxy : (c₁, x) ≠ (c₁, y) := fun h => hne (congrArg (hs.θ c₁) (Prod.ext_iff.1 h).2.symm)
    exact hsep₁ c₁ x y hxy
  have hprim := (hnf O hO).1 F₁₂ h₁' ((relApprox c₁).getD x.1 (0, 0)) (hs.θ c₁ x)
    hF₁₂_val hh₁_mon hh₁_irred hx_mem hx_iso
  obtain ⟨Kx, emb, coord, hP⟩ : ∃ (Kx : NFData) (emb coord : List ℚ),
      (nf.primElt F₁₂ h₁' ((relApprox c₁).getD x.1 (0, 0))).run O = (Kx, emb, coord) :=
    ⟨_, _, _, rfl⟩
  rw [hP] at hprim
  dsimp only at hprim
  rcases hprim with ⟨hKx_val, hKx_fld, hemb, hcoord⟩
  set h₂x := nfPolyLift emb h₂'
  have hh₂x_C : h₂x.toC Kx = ∏ y : Fin m, (X - C (hs.θ c₂ y)) :=
    (toC_nfPolyLift Kx F₁₂ emb hemb h₂').trans hh₂_C
  have hh₂x_mon : (h₂x.toK Kx).Monic := by
    rw [← Polynomial.monic_map_iff (f := algebraMap Kx.field ℂ), NFPoly.map_toK, hh₂x_C]
    exact Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hθ2_inj : Function.Injective (hs.θ c₂) := fun y₁ y₂ h =>
    (Prod.ext_iff.1 (hs.θ_inj (a₁ := (c₂, y₁)) (a₂ := (c₂, y₂)) h)).2
  have hh₂x_sep : (h₂x.toK Kx).Separable := separable_of_toC_prod hθ2_inj hh₂x_C
  have hroot2 : ∀ β : ℂ, β ∈ (h₂x.toK Kx).rootSet ℂ ↔ ∃ y : Fin m, β = hs.θ c₂ y := by
    intro β
    rw [mem_rootSet_of_ne hh₂x_mon.ne_zero, aeval_def, eval₂_eq_eval_map,
      NFPoly.map_toK, hh₂x_C, eval_prod, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨y, _, hy⟩
      exact ⟨y, by simpa [sub_eq_zero] using hy⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, Finset.mem_univ _, by simp⟩
  let e₂ : Fin m ≃ (h₂x.toK Kx).rootSet ℂ :=
    Equiv.ofBijective (fun y => ⟨hs.θ c₂ y, (hroot2 _).2 ⟨y, rfl⟩⟩)
      ⟨fun y₁ y₂ h => hθ2_inj (congrArg Subtype.val h),
       fun z => by obtain ⟨y, hy⟩ := (hroot2 z.1).1 z.2; exact ⟨y, Subtype.ext hy.symm⟩⟩
  have he₂_ex : ∃ e₂ : Fin m ≃ (h₂x.toK Kx).rootSet ℂ, ∀ y : Fin m, (e₂ y : ℂ) = hs.θ c₂ y :=
    ⟨e₂, fun _ => rfl⟩
  exact ⟨hlen1, hlen2, F₁₂, Kx, h₁', h₂', emb, coord, hJ, hP, hF₁₂_val, hF₁₂_fld,
    hh₁_mon, hh₂_mon, hh₁_C, hh₂_C, hKx_val, hKx_fld, hemb, hcoord,
    hh₂x_mon, hh₂x_sep, hh₂x_C, he₂_ex⟩

/-- Conjugation relation along a link `x c₂ = φ (x c₁)` for `w ∈ G` fixing `c₁, c₂` when
`(φ t : Perm (Fin m)) = π * t.1 * π⁻¹`. -/
private lemma link_conj_perm {m r : ℕ} {G : Subgroup (Wr m r)}
    (hm : 5 ≤ m) (htop : TopTransitive G) (hA : CondA G) (hC : CondC G)
    {c₁ c₂ : Fin r} {φ : alternatingGroup (Fin m) ≃* alternatingGroup (Fin m)}
    (hφ : ∀ n ∈ commOfAlt G, n c₂ = φ (n c₁)) {π : Perm (Fin m)}
    (hπ : ∀ t : alternatingGroup (Fin m), (φ t : Perm (Fin m)) = π * t.1 * π⁻¹)
    {w : Wr m r} (hw : w ∈ G) (hw1 : w.right c₁ = c₁) (hw2 : w.right c₂ = c₂) :
    ∀ t ∈ alternatingGroup (Fin m),
      w.left c₂ * (π * t * π⁻¹) * (w.left c₂)⁻¹ = π * (w.left c₁ * t * (w.left c₁)⁻¹) * π⁻¹ := by
  intro t ht
  have hrel := link_relation hφ (commOfAlt_proj_surjective hm htop hA hC c₁) hw hw1 hw2 ⟨t, ht⟩
  simpa [hπ ⟨t, ht⟩, hπ _] using hrel

/-- Size of `[qpolyNeg (lin.getD 0 [])]` is at most `lin.size` whenever `2 ≤ lin.length`. -/
private lemma size_neg_const_le {lin : NFPoly} (hlen : 2 ≤ lin.length) :
    NFPoly.size [qpolyNeg (lin.getD 0 [])] ≤ lin.size := by
  rcases lin with _ | ⟨c₀, _ | ⟨c₁, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · simp only [NFPoly.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, List.getD_cons_zero, listSize_qpolyNeg]
    have h1 : 1 ≤ listSize c₁ := by simp [listSize]
    omega

/-- Error bound for `nfPolyEvalAtP` inside `linkBody`. -/
private lemma linkBody_eval_err {O : GOracle} (hO : Level0Spec O)
    {Kx : NFData} (hKx : Kx.Valid) {lin : NFPoly} (hlen : 2 ≤ lin.length)
    (a₂ : List (ℚ × ℚ)) :
    let prec := (Kx.size + lin.size + approxListSize a₂ + 8) ^ 2 + 16
    let g : NFPoly := [qpolyNeg (lin.getD 0 [])]
    let v := (nfPolyEvalAtP Kx g (0, 0) prec).run O
    ‖toC v - eltVal Kx (qpolyNeg (lin.getD 0 []))‖ ≤ (2 : ℝ) ^ (-(approxListSize a₂ : ℤ) - 8) := by
  intro prec g v
  have hg_sz : g.size ≤ lin.size := size_neg_const_le hlen
  let R : ℝ := (2 : ℝ) ^ (Kx.size + 1)
  have hR1 : 1 ≤ R := by
    dsimp [R]
    exact one_le_pow₀ (by norm_num)
  have hKbd : ‖Kx.gen‖ ≤ R := by
    have hnr : ‖Kx.gen‖ ≤ (2 : ℝ) ^ polySize Kx.μ := norm_root_le hKx.1 (Kx.gen_isRoot hKx)
    have hps : polySize Kx.μ ≤ Kx.size + 1 := by simp [NFData.size]; omega
    exact hnr.trans (pow_le_pow_right₀ (by norm_num) hps)
  have hθ := approxNFGen_spec hO hKx prec
  have hθbd : ‖toC ((approxNFGenP Kx prec).run O)‖ ≤ R := by
    have h2 : (2 : ℝ) ^ (-(prec : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have hpow : (2 : ℝ) ^ (Kx.size + 1) = (2 : ℝ) ^ Kx.size + (2 : ℝ) ^ Kx.size := by
      rw [pow_succ', two_mul]
    have h1K : (1 : ℝ) ≤ (2 : ℝ) ^ Kx.size := one_le_pow₀ (by norm_num)
    have hnr : ‖Kx.gen‖ ≤ (2 : ℝ) ^ Kx.size := by
      have hps : polySize Kx.μ ≤ Kx.size := by simp [NFData.size]; omega
      exact (norm_root_le hKx.1 (Kx.gen_isRoot hKx)).trans (pow_le_pow_right₀ (by norm_num) hps)
    calc ‖toC ((approxNFGenP Kx prec).run O)‖
        = ‖(toC ((approxNFGenP Kx prec).run O) - Kx.gen) + Kx.gen‖ := by ring_nf
      _ ≤ ‖toC ((approxNFGenP Kx prec).run O) - Kx.gen‖ + ‖Kx.gen‖ := norm_add_le _ _
      _ ≤ (2 : ℝ) ^ (-(prec : ℤ)) + ‖Kx.gen‖ := by linarith
      _ ≤ R := by linarith
  have hz0 : toC (0, 0) = (0 : ℂ) := Complex.ext (by simp [toC]) (by simp [toC])
  have hwbd : ‖(0 : ℂ)‖ ≤ R := by simpa using le_trans (by norm_num) hR1
  have hzbd : ‖toC (0, 0)‖ ≤ R := by rw [hz0]; simpa using le_trans (by norm_num) hR1
  have hb := nfPolyEvalAtP_err_bound hO Kx g (0, 0) (0 : ℂ) prec hR1
    (zpow_nonneg (by norm_num) _) le_rfl hKbd hθbd hθ.le hwbd hzbd (by rw [hz0]; simp)
  have hae : aeval (0 : ℂ) (g.toC Kx) = eltVal Kx (qpolyNeg (lin.getD 0 [])) := by
    simp [g, NFPoly.toC]
  rw [hae, add_zero] at hb
  refine hb.trans ?_
  have hsz : ((g.size : ℝ) + 1) ^ 3 ≤ (2 : ℝ) ^ (3 * (g.size + 1)) := by
    have h1 : (g.size : ℝ) + 1 ≤ (2 : ℝ) ^ (g.size + 1) := by
      exact_mod_cast nat_le_two_pow (g.size + 1)
    calc ((g.size : ℝ) + 1) ^ 3 ≤ ((2 : ℝ) ^ (g.size + 1)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
      _ = (2 : ℝ) ^ (3 * (g.size + 1)) := by rw [← pow_mul, mul_comm]
  have h2R : (2 * R) ^ (2 * g.size + 2) = (2 : ℝ) ^ ((Kx.size + 2) * (2 * g.size + 2)) := by
    have h2 : (2 : ℝ) * R = (2 : ℝ) ^ (Kx.size + 2) := by
      dsimp [R]; exact (pow_succ' (2 : ℝ) (Kx.size + 1)).symm
    rw [h2, ← pow_mul]
  let E₁ := 3 * (g.size + 1)
  let E₂ := (Kx.size + 2) * (2 * g.size + 2)
  have hE₁ : E₁ ≤ 3 * (lin.size + 1) := by dsimp [E₁]; omega
  have hE₂ : E₂ ≤ (Kx.size + 2) * (2 * lin.size + 2) := by
    dsimp [E₂]
    exact Nat.mul_le_mul_left _ (by omega)
  have hexp : approxListSize a₂ + 8 + (E₁ + E₂) ≤ prec := by
    dsimp [prec]
    nlinarith
  have hpow_le : (2 : ℝ) ^ E₁ * (2 : ℝ) ^ E₂ * (2 : ℝ) ^ (-(prec : ℤ)) ≤
      (2 : ℝ) ^ (-(approxListSize a₂ : ℤ) - 8) := by
    rw [← pow_add, ← zpow_natCast, ← zpow_add₀ (by norm_num), zpow_le_zpow_iff_right₀ (by norm_num)]
    omega
  have h12 : ((g.size : ℝ) + 1) ^ 3 * (2 * R) ^ (2 * g.size + 2) ≤ (2 : ℝ) ^ E₁ * (2 : ℝ) ^ E₂ := by
    rw [h2R]
    exact mul_le_mul_of_nonneg_right hsz (pow_nonneg (by norm_num) _)
  calc ((g.size : ℝ) + 1) ^ 3 * (2 * R) ^ (2 * g.size + 2) * (2 : ℝ) ^ (-(prec : ℤ))
      ≤ ((2 : ℝ) ^ E₁ * (2 : ℝ) ^ E₂) * (2 : ℝ) ^ (-(prec : ℤ)) :=
        mul_le_mul_of_nonneg_right h12 (zpow_nonneg (by norm_num) _)
    _ ≤ _ := hpow_le

/-- Distinct indices `r₀ ≠ k` in `a₂` give `approxSize (a₂.getD r₀ (0,0)) + approxSize (a₂.getD k (0,0)) ≤ approxListSize a₂`. -/
private lemma approxSize_pair_le_approxListSize (a : List (ℚ × ℚ)) {i j : ℕ}
    (hi : i < a.length) (hj : j < a.length) (hne : i ≠ j) :
    approxSize (a.getD i (0, 0)) + approxSize (a.getD j (0, 0)) ≤ approxListSize a := by
  have hmem_sum : ∀ (l : List ℕ) (k : ℕ) (hk : k < l.length), l[k]'hk ≤ l.sum := by
    intro l
    induction l with
    | nil => intro k hk; simp at hk
    | cons x xs ih =>
      intro k hk
      rcases k with _ | k
      · simp
      · have := ih k (by simpa using hk)
        simp only [List.getElem_cons_succ, List.sum_cons]
        omega
  have hsum : ∀ (l : List ℕ) (p q : ℕ) (hp : p < l.length) (hq : q < l.length), p ≠ q →
      l[p]'hp + l[q]'hq ≤ l.sum := by
    intro l
    induction l with
    | nil => intro p q hp; simp at hp
    | cons x xs ih =>
      intro p q hp hq hpq
      rcases p with _ | p <;> rcases q with _ | q
      · exact absurd rfl hpq
      · have := hmem_sum xs q (by simpa using hq)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons]
        omega
      · have := hmem_sum xs p (by simpa using hp)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons]
        omega
      · have hpq' : p ≠ q := by omega
        have := ih p q (by simpa using hp) (by simpa using hq) hpq'
        simp only [List.getElem_cons_succ, List.sum_cons]
        omega
  have hi' : i < (a.map approxSize).length := by simpa using hi
  have hj' : j < (a.map approxSize).length := by simpa using hj
  have hs := hsum (a.map approxSize) i j hi' hj' hne
  simp only [List.getElem_map] at hs
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  simp only [approxListSize]
  omega

private lemma testPairLinkP_linkBody_eq {O : GOracle} (hO : Level0Spec O) {nf : NFSubProg}
    (hnf : CitedNFSubAlg nf) {m r : ℕ} {baseNF : Fin r → NFData}
    {relPolys : Fin r → NFPoly} {relApprox : Fin r → List (ℚ × ℚ)} {G : Subgroup (Wr m r)}
    (hs : GiantRelSystem m r baseNF relPolys relApprox G)
    {c₁ c₂ : Fin r}
    {φ : alternatingGroup (Fin m) ≃* alternatingGroup (Fin m)}
    (hφ : ∀ n ∈ commOfAlt G, n c₂ = φ (n c₁)) {π : Perm (Fin m)}
    (hπ : ∀ t : alternatingGroup (Fin m), (φ t : Perm (Fin m)) = π * t.1 * π⁻¹)
    {F₁₂ : NFData} {h₁' h₂' : NFPoly}
    (hJ₀ : (joinBaseFieldsRefP nf (baseNF c₁) (baseNF c₂) (relPolys c₁) (relPolys c₂)).run O =
      (F₁₂, h₁', h₂'))
    (hF₁₂_fld : F₁₂.field = ((baseNF c₁).field ⊔ (baseNF c₂).field).restrictScalars ℚ)
    (hlen2 : (relApprox c₂).length = m)
    (hθ_mem_Kx : ∀ (x : Fin m) {Kx : NFData},
      Kx.field = (IntermediateField.adjoin F₁₂.field ({hs.θ c₁ x} : Set ℂ)).restrictScalars ℚ →
      hs.θ c₂ (π x) ∈ Kx.field)
    (x : Fin m) :
    (linkBody nf m F₁₂ h₁' h₂' (relApprox c₁) (relApprox c₂) x).run O = some (π x) := by
  have hm := hs.hm
  obtain ⟨_, _, F₁₂x, Kx, h₁'x, h₂'x, emb, coord, hJx, hPx, -, -, -, -, -, -,
    hKx_val, hKx_fld, -, -, hh₂x_mon, -, hh₂x_C, -⟩ :=
    testPairLinkP_pair_setup hO hnf hs c₁ c₂ x
  have hJ_eq : (F₁₂x, h₁'x, h₂'x) = (F₁₂, h₁', h₂') := hJx.symm.trans hJ₀
  injection hJ_eq with hF_eq hrest
  injection hrest with hh1_eq hh2_eq
  subst F₁₂x h₁'x h₂'x
  set h₂x := nfPolyLift emb h₂'
  have hmem_πx : hs.θ c₂ (π x) ∈ Kx.field := hθ_mem_Kx x hKx_fld
  have hnotmem_other : ∀ y : Fin m, y ≠ π x → hs.θ c₂ y ∉ Kx.field := by
    intro y hy hmem_y
    let x' : Fin m := π⁻¹ y
    have hx'ne : x' ≠ x := fun h => hy (by simp [x', ← h])
    have hcard : 1 < ((Finset.univ.erase x).erase x').card := by
      have hmem_x' : x' ∈ Finset.univ.erase x := Finset.mem_erase.2 ⟨hx'ne, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hmem_x', Finset.card_erase_of_mem (Finset.mem_univ x),
        Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 hcard
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hu hv
    let τ : Perm (Fin m) := swap x' u * swap x' v
    have hτA : τ ∈ alternatingGroup (Fin m) := by
      rw [Perm.mem_alternatingGroup, Perm.sign_mul, Perm.sign_swap hu.1.symm,
        Perm.sign_swap hv.1.symm]
      decide
    have hτx : τ x = x := by
      simp [τ, Perm.mul_apply, Equiv.swap_apply_def, hx'ne.symm, hu.2.symm, hv.2.symm]
    have hτx' : τ x' ≠ x' := by
      dsimp only [τ]
      rw [Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hv.1 huv.symm]
      exact hv.1
    obtain ⟨n, hn, hnc1⟩ := commOfAlt_proj_surjective hs.hm hs.htop hs.hA hs.hC c₁ ⟨τ, hτA⟩
    let w : Wr m r := SemidirectProduct.inl (altIncl m r n)
    have hwG : w ∈ G := commOf_le hn
    have hwr : w ∈ hs.ρ.range :=
      Eq.mp (congrArg (fun S : Subgroup (Wr m r) => w ∈ S) hs.ρ_range.symm) hwG
    obtain ⟨σ, hσ⟩ := hwr
    have hσr1 : (hs.ρ σ).right c₁ = c₁ := by rw [hσ]; rfl
    have hσr2 : (hs.ρ σ).right c₂ = c₂ := by rw [hσ]; rfl
    have hσx : (hs.ρ σ).left c₁ x = x := by
      rw [hσ]; simpa [w, altIncl_apply, hnc1] using hτx
    have hfix_Kx := (mem_adjoin_F₁₂_of_fixed hs c₁ c₂ x hF₁₂_fld hKx_fld).2.1 σ
    have hσ_fixes_y : (σ ⟨hs.θ c₂ y, hs.θ_mem_L c₂ y⟩ : ℂ) = hs.θ c₂ y :=
      (hfix_Kx.2 ⟨hσr1, hσr2, hσx⟩) (hs.θ c₂ y) hmem_y
    have hσ_moves_y : (σ ⟨hs.θ c₂ y, hs.θ_mem_L c₂ y⟩ : ℂ) = hs.θ c₂ (π (τ x')) := by
      have hrt := hs.ρ_θ σ c₂ y
      rw [hσr2, hσ] at hrt
      have hlc2 : w.left c₂ = (n c₂ : Perm (Fin m)) := by simp [w, altIncl_apply]
      rw [hrt, hlc2, hφ n hn, hnc1, hπ ⟨τ, hτA⟩]
      simp [x', Perm.mul_apply]
    have heqθ : hs.θ c₂ y = hs.θ c₂ (π (τ x')) := hσ_fixes_y.symm.trans hσ_moves_y
    have heq_y := congrArg Prod.snd (hs.θ_inj (a₁ := (c₂, y)) (a₂ := (c₂, π (τ x'))) heqθ)
    exact hτx' (π.injective (by simpa [x'] using heq_y.symm))
  let fs := (askFactorNF Kx h₂x).run O
  obtain ⟨hfs_fac, hfs_prod⟩ := hO.nfFactor Kx h₂x hKx_val hh₂x_mon
  have hlin_exists : ∃ lin ∈ fs, nfIsDegOne Kx lin = true := by
    have hisRoot : (h₂x.toK Kx).IsRoot ⟨hs.θ c₂ (π x), hmem_πx⟩ := by
      rw [IsRoot, ← (algebraMap Kx.field ℂ).injective.eq_iff, map_zero]
      change (algebraMap Kx.field ℂ)
        ((h₂x.toK Kx).eval₂ (RingHom.id _) ⟨hs.θ c₂ (π x), hmem_πx⟩) = 0
      rw [hom_eval₂]
      simp only [RingHom.comp_id]
      rw [eval₂_eq_eval_map, NFPoly.map_toK, hh₂x_C, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (π x)) (by simp)
    have hdvd : X - C ⟨hs.θ c₂ (π x), hmem_πx⟩ ∣ (fs.map (NFPoly.toK Kx)).prod := by
      have hfs_eq : fs = ansFactorNF O Kx h₂x := run_askFactorNF O Kx h₂x
      rw [hfs_eq, hfs_prod]
      exact dvd_iff_isRoot.2 hisRoot
    have hirr_X : Irreducible (X - C (⟨hs.θ c₂ (π x), hmem_πx⟩ : Kx.field)) :=
      irreducible_X_sub_C _
    have hdvd_elem : ∀ {l : List (Kx.field[X])},
        X - C (⟨hs.θ c₂ (π x), hmem_πx⟩ : Kx.field) ∣ l.prod →
        ∃ p ∈ l, X - C (⟨hs.θ c₂ (π x), hmem_πx⟩ : Kx.field) ∣ p := by
      intro l hl
      induction l with
      | nil =>
        rw [List.prod_nil] at hl
        exact absurd (isUnit_of_dvd_one hl) hirr_X.not_isUnit
      | cons q qs ih =>
        rw [List.prod_cons, dvd_iff_isRoot, IsRoot.def, eval_mul, mul_eq_zero] at hl
        rcases hl with hq | hqs
        · exact ⟨q, List.mem_cons_self, dvd_iff_isRoot.2 hq⟩
        · obtain ⟨p, hp, hpd⟩ := ih (dvd_iff_isRoot.2 hqs)
          exact ⟨p, List.mem_cons_of_mem _ hp, hpd⟩
    obtain ⟨p, hp_mem, hp_dvd⟩ := hdvd_elem hdvd
    obtain ⟨lin, hlin_fs, rfl⟩ := List.mem_map.1 hp_mem
    obtain ⟨hlin_mon, hlin_irr⟩ := hfs_fac lin hlin_fs
    have hdeg1 : (lin.toK Kx).natDegree = 1 := by
      rcases hp_dvd with ⟨q, hq⟩
      have hne_q : q ≠ 0 := by
        intro hq0
        rw [hq0, mul_zero] at hq
        exact hlin_irr.ne_zero hq
      have hunit_q : IsUnit q := by
        rcases hlin_irr.isUnit_or_isUnit hq with h1 | h2
        · exact absurd h1 hirr_X.not_isUnit
        · exact h2
      have hdeg_q : q.natDegree = 0 := natDegree_eq_zero_of_isUnit hunit_q
      rw [hq, natDegree_mul hirr_X.ne_zero hne_q, natDegree_X_sub_C, hdeg_q, add_zero]
    exact ⟨lin, hlin_fs, (nfIsDegOne_spec hKx_val hlin_mon hlin_irr).2 hdeg1⟩
  have hfind_ne : fs.find? (nfIsDegOne Kx) ≠ none := by
    intro hno
    obtain ⟨lin, hlin_fs, hlin_deg⟩ := hlin_exists
    have hnf := List.find?_eq_none.1 hno lin hlin_fs
    rw [hlin_deg] at hnf
    simp at hnf
  obtain ⟨lin, hfind⟩ := Option.ne_none_iff_exists'.1 hfind_ne
  have hlin_fs : lin ∈ fs := List.mem_of_find?_eq_some hfind
  have hlin_deg1 : nfIsDegOne Kx lin = true := List.find?_some (p := nfIsDegOne Kx) hfind
  obtain ⟨hlin_mon, hlin_irr⟩ := hfs_fac lin hlin_fs
  have hlin_len : 2 ≤ lin.length := by
    have h := hlin_deg1
    unfold nfIsDegOne at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1
  obtain ⟨_, hroot_lin⟩ := nfIsDegOne_root hKx_val hlin_mon hlin_irr hlin_deg1
  set z_neg := eltVal Kx (qpolyNeg (lin.getD 0 []))
  have hz_in_lin : z_neg ∈ (lin.toK Kx).rootSet ℂ := (hroot_lin z_neg).2 rfl
  have hz_dvd : lin.toK Kx ∣ h₂x.toK Kx := by
    rw [← hfs_prod]
    exact List.dvd_prod (List.mem_map_of_mem hlin_fs)
  have hz_in_h₂x : z_neg ∈ (h₂x.toK Kx).rootSet ℂ := by
    rw [mem_rootSet_of_ne hh₂x_mon.ne_zero]
    obtain ⟨q, hq⟩ := hz_dvd
    have h0 : Polynomial.aeval z_neg (lin.toK Kx) = 0 :=
      (mem_rootSet_of_ne hlin_mon.ne_zero).1 hz_in_lin
    rw [hq, map_mul, h0, zero_mul]
  have hz_y : ∃ y : Fin m, z_neg = hs.θ c₂ y := by
    rw [mem_rootSet_of_ne hh₂x_mon.ne_zero, aeval_def, eval₂_eq_eval_map,
      NFPoly.map_toK, hh₂x_C, eval_prod, Finset.prod_eq_zero_iff] at hz_in_h₂x
    obtain ⟨y, _, hy⟩ := hz_in_h₂x
    exact ⟨y, by simpa [sub_eq_zero] using hy⟩
  obtain ⟨y_found, hy_eq⟩ := hz_y
  have hy_πx : y_found = π x := by
    by_contra hne_y
    exact hnotmem_other y_found hne_y (hy_eq ▸ eltVal_mem Kx _)
  have hz_val : z_neg = hs.θ c₂ (π x) := hy_eq.trans (congrArg (hs.θ c₂) hy_πx)
  set prec := (Kx.size + lin.size + approxListSize (relApprox c₂) + 8) ^ 2 + 16
  set v := (nfPolyEvalAtP Kx [qpolyNeg (lin.getD 0 [])] (0, 0) prec).run O
  have herr_v : ‖toC v - hs.θ c₂ (π x)‖ ≤ (2 : ℝ) ^ (-(approxListSize (relApprox c₂) : ℤ) - 8) := by
    have herr := linkBody_eval_err hO hKx_val hlin_len (relApprox c₂)
    dsimp only at herr
    change ‖toC v - z_neg‖ ≤ _ at herr
    rwa [hz_val] at herr
  obtain ⟨_, _, _, hsep₂⟩ := hs.rel_approx c₂
  have ha₂_ne : relApprox c₂ ≠ [] := by
    intro hnil
    rw [hnil, List.length_nil] at hlen2
    omega
  have hnear : nearestIdx v (relApprox c₂) = (π x).1 := by
    refine nearestIdx_unique ha₂_ne (by rw [hlen2]; exact (π x).2) fun k hk hne_k => ?_
    let yk : Fin m := ⟨k, by omega⟩
    have hyk_ne : yk ≠ π x := fun h => hne_k (by rw [← h])
    have hsep_x := hsep₂ c₂ (π x) yk (fun h => hyk_ne (Prod.ext_iff.1 h).2.symm)
    have hsep_k := hsep₂ c₂ yk (π x) (fun h => hyk_ne (Prod.ext_iff.1 h).2)
    set z₀ := (relApprox c₂).getD (π x).1 (0, 0)
    set zk := (relApprox c₂).getD k (0, 0)
    have htri_zk : ‖toC z₀ - toC zk‖ ≤
        ‖toC z₀ - hs.θ c₂ (π x)‖ + ‖hs.θ c₂ (π x) - hs.θ c₂ yk‖ + ‖toC zk - hs.θ c₂ yk‖ := by
      have heq : toC z₀ - toC zk =
          (toC z₀ - hs.θ c₂ (π x)) + (hs.θ c₂ (π x) - hs.θ c₂ yk) - (toC zk - hs.θ c₂ yk) := by ring
      rw [heq]
      calc ‖(toC z₀ - hs.θ c₂ (π x)) + (hs.θ c₂ (π x) - hs.θ c₂ yk) - (toC zk - hs.θ c₂ yk)‖
          ≤ ‖(toC z₀ - hs.θ c₂ (π x)) + (hs.θ c₂ (π x) - hs.θ c₂ yk)‖ + ‖toC zk - hs.θ c₂ yk‖ :=
            norm_sub_le _ _
        _ ≤ ‖toC z₀ - hs.θ c₂ (π x)‖ + ‖hs.θ c₂ (π x) - hs.θ c₂ yk‖ + ‖toC zk - hs.θ c₂ yk‖ := by
            gcongr; exact norm_add_le _ _
    have hz_diff_norm : ‖hs.θ c₂ (π x) - hs.θ c₂ yk‖ < 3 * ‖toC z₀ - toC zk‖ := by
      have htri : ‖hs.θ c₂ (π x) - hs.θ c₂ yk‖ ≤
          ‖toC z₀ - hs.θ c₂ (π x)‖ + ‖toC z₀ - toC zk‖ + ‖toC zk - hs.θ c₂ yk‖ := by
        have heq : hs.θ c₂ (π x) - hs.θ c₂ yk =
            -(toC z₀ - hs.θ c₂ (π x)) + (toC z₀ - toC zk) + (toC zk - hs.θ c₂ yk) := by ring
        rw [heq]
        calc ‖-(toC z₀ - hs.θ c₂ (π x)) + (toC z₀ - toC zk) + (toC zk - hs.θ c₂ yk)‖
            ≤ ‖-(toC z₀ - hs.θ c₂ (π x)) + (toC z₀ - toC zk)‖ + ‖toC zk - hs.θ c₂ yk‖ :=
              norm_add_le _ _
          _ ≤ ‖-(toC z₀ - hs.θ c₂ (π x))‖ + ‖toC z₀ - toC zk‖ + ‖toC zk - hs.θ c₂ yk‖ := by
              gcongr; exact norm_add_le _ _
          _ = ‖toC z₀ - hs.θ c₂ (π x)‖ + ‖toC z₀ - toC zk‖ + ‖toC zk - hs.θ c₂ yk‖ := by
              rw [norm_neg]
      have hsk' : 3 * ‖toC zk - hs.θ c₂ yk‖ < ‖hs.θ c₂ (π x) - hs.θ c₂ yk‖ := by
        simpa [norm_sub_rev] using hsep_k
      linarith
    have hzne : z₀ ≠ zk := by
      intro heq
      rw [heq, sub_self, norm_zero, mul_zero] at hz_diff_norm
      exact absurd hz_diff_norm (not_lt.2 (norm_nonneg _))
    have hlow : (2 : ℝ) ^ (-(approxListSize (relApprox c₂) : ℤ)) ≤ ‖toC z₀ - toC zk‖ := by
      have had := approx_dist_lower hzne
      have hasz := approxSize_pair_le_approxListSize (relApprox c₂) (by rw [hlen2]; exact (π x).2) hk hne_k.symm
      have hpow_le : (2 : ℝ) ^ (-(approxListSize (relApprox c₂) : ℤ)) ≤
          ((2 : ℝ) ^ (approxSize z₀ + approxSize zk))⁻¹ := by
        rw [← zpow_natCast, ← zpow_neg, zpow_le_zpow_iff_right₀ (by norm_num)]
        exact Int.neg_le_neg (Int.ofNat_le.2 hasz)
      exact hpow_le.trans had
    have htri0 : ‖toC v - toC z₀‖ ≤ ‖toC v - hs.θ c₂ (π x)‖ + ‖toC z₀ - hs.θ c₂ (π x)‖ := by
      have heq : toC v - toC z₀ = (toC v - hs.θ c₂ (π x)) - (toC z₀ - hs.θ c₂ (π x)) := by ring
      rw [heq]; exact norm_sub_le _ _
    have htrik : ‖hs.θ c₂ (π x) - hs.θ c₂ yk‖ - ‖toC v - hs.θ c₂ (π x)‖ -
        ‖toC zk - hs.θ c₂ yk‖ ≤ ‖toC v - toC zk‖ := by
      have heq : hs.θ c₂ (π x) - hs.θ c₂ yk =
          (toC v - toC zk) - (toC v - hs.θ c₂ (π x)) + (toC zk - hs.θ c₂ yk) := by ring
      have h1 : ‖hs.θ c₂ (π x) - hs.θ c₂ yk‖ ≤
          ‖toC v - toC zk‖ + ‖toC v - hs.θ c₂ (π x)‖ + ‖toC zk - hs.θ c₂ yk‖ := by
        rw [heq]
        calc ‖(toC v - toC zk) - (toC v - hs.θ c₂ (π x)) + (toC zk - hs.θ c₂ yk)‖
            ≤ ‖(toC v - toC zk) - (toC v - hs.θ c₂ (π x))‖ + ‖toC zk - hs.θ c₂ yk‖ :=
              norm_add_le _ _
          _ ≤ ‖toC v - toC zk‖ + ‖toC v - hs.θ c₂ (π x)‖ + ‖toC zk - hs.θ c₂ yk‖ := by
              gcongr; exact norm_sub_le _ _
      linarith
    have h256 : (2 : ℝ) * (2 : ℝ) ^ (-(approxListSize (relApprox c₂) : ℤ) - 8) =
        (1 / 128 : ℝ) * (2 : ℝ) ^ (-(approxListSize (relApprox c₂) : ℤ)) := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num)]
      norm_num
      ring
    have hsep_k' : 3 * ‖toC zk - hs.θ c₂ yk‖ < ‖hs.θ c₂ (π x) - hs.θ c₂ yk‖ := by
      simpa [norm_sub_rev] using hsep_k
    have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ (-(approxListSize (relApprox c₂) : ℤ)) :=
      zpow_pos (by norm_num) _
    have hnorm_lt : ‖toC v - toC z₀‖ < ‖toC v - toC zk‖ := by linarith
    rw [← not_le, distSq_le_iff]
    exact not_le.2 hnorm_lt
  unfold linkBody
  rw [Prog.run_bind, hPx]
  dsimp only
  rw [Prog.run_bind]
  change Prog.run O (match fs.find? (nfIsDegOne Kx) with
    | none => pure none
    | some lin => do
      let v ← nfPolyEvalAtP Kx [qpolyNeg (lin.getD 0 [])] (0, 0)
        ((Kx.size + lin.size + approxListSize (relApprox c₂) + 8) ^ 2 + 16)
      let y ← nearestIdxP v (relApprox c₂)
      if hy : y < m then pure (some ⟨y, hy⟩) else pure none) = some (π x)
  rw [hfind]
  rw [Prog.run_bind]
  rw [Prog.run_bind, run_nearestIdxP hO]
  rw [hnear]
  simp only [(π x).2, ↓reduceDIte, Prog.run_pure']

/-- When `m ≠ 6` and `c₁ ≠ c₂` are linked in `commOfAlt G` via inner automorphism `π`,
`testPairLinkP` returns `some (.inner π)`. -/
theorem testPairLinkP_not_hm6_linked_eq {O : GOracle} (hO : Level0Spec O) {nf : NFSubProg}
    (hnf : CitedNFSubAlg nf) {m r : ℕ} {baseNF : Fin r → NFData}
    {relPolys : Fin r → NFPoly} {relApprox : Fin r → List (ℚ × ℚ)} {G : Subgroup (Wr m r)}
    (hs : GiantRelSystem m r baseNF relPolys relApprox G)
    {c₁ c₂ : Fin r} (hne : c₁ ≠ c₂) (hm6 : m ≠ 6)
    {φ : alternatingGroup (Fin m) ≃* alternatingGroup (Fin m)}
    (hφ : ∀ n ∈ commOfAlt G, n c₂ = φ (n c₁)) {π : Perm (Fin m)}
    (hπ : ∀ t : alternatingGroup (Fin m), (φ t : Perm (Fin m)) = π * t.1 * π⁻¹) :
    (testPairLinkP nf m r baseNF relPolys relApprox c₁ c₂).run O = some (.inner π) := by
  have hm := hs.hm
  let x₀ : Fin m := ⟨0, by omega⟩
  obtain ⟨hlen1, hlen2, F₁₂, K₀, h₁', h₂', emb₀, coord₀, hJ₀, hP₀, hF₁₂_val, hF₁₂_fld,
    _, _, _, _, hK₀_val, hK₀_fld, _, _, hh₂₀_mon, _, hh₂₀_C, _⟩ :=
    testPairLinkP_pair_setup hO hnf hs c₁ c₂ x₀
  set h₂₀ := nfPolyLift emb₀ h₂'
  have hθ_mem_Kx : ∀ (x : Fin m) {Kx : NFData},
      Kx.field = (IntermediateField.adjoin F₁₂.field ({hs.θ c₁ x} : Set ℂ)).restrictScalars ℚ →
      hs.θ c₂ (π x) ∈ Kx.field := by
    intro x Kx hKx_fld
    refine (mem_adjoin_F₁₂_of_fixed hs c₁ c₂ x hF₁₂_fld hKx_fld).2.2 (hs.θ c₂ (π x))
      (hs.θ_mem_L c₂ (π x)) fun σ hr₁ hr₂ hx₁ => ?_
    have hconj := link_conj_perm hs.hm hs.htop hs.hA hs.hC hφ hπ
      (Eq.mp (congrArg (fun S : Subgroup (Wr m r) => hs.ρ σ ∈ S) hs.ρ_range) ⟨σ, rfl⟩)
      hr₁ hr₂
    have hfix2 := linked_fixes (by rw [Fintype.card_fin]; omega) hconj hx₁
    have hrt := hs.ρ_θ σ c₂ (π x)
    rw [hr₂, hfix2] at hrt
    exact hrt
  have hh₂₀_not_irred : ¬ Irreducible (h₂₀.toK K₀) := by
    have hmem0 : hs.θ c₂ (π x₀) ∈ K₀.field := hθ_mem_Kx x₀ hK₀_fld
    have hisRoot : (h₂₀.toK K₀).IsRoot ⟨hs.θ c₂ (π x₀), hmem0⟩ := by
      rw [IsRoot, ← (algebraMap K₀.field ℂ).injective.eq_iff, map_zero]
      change (algebraMap K₀.field ℂ)
        ((h₂₀.toK K₀).eval₂ (RingHom.id _) ⟨hs.θ c₂ (π x₀), hmem0⟩) = 0
      rw [hom_eval₂]
      simp only [RingHom.comp_id]
      rw [eval₂_eq_eval_map, NFPoly.map_toK, hh₂₀_C, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (π x₀)) (by simp)
    have hdvd : X - C ⟨hs.θ c₂ (π x₀), hmem0⟩ ∣ h₂₀.toK K₀ := dvd_iff_isRoot.2 hisRoot
    have hdeg : (h₂₀.toK K₀).natDegree = m := by
      rw [← natDegree_map_eq_of_injective (algebraMap K₀.field ℂ).injective,
        NFPoly.map_toK, hh₂₀_C, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
      simp
    intro hirr
    obtain ⟨q, hq⟩ := hdvd
    rcases hirr.isUnit_or_isUnit hq with hu | hu
    · exact (irreducible_X_sub_C _).not_isUnit hu
    · have hq0 : q ≠ 0 := fun h0 => hh₂₀_mon.ne_zero (by rw [hq, h0, mul_zero])
      have hdeg_q : q.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
      have hdm := congrArg natDegree hq
      rw [natDegree_mul (X_sub_C_ne_zero _) hq0, natDegree_X_sub_C, hdeg_q, add_zero] at hdm
      omega
  have hirr_false : (isIrredNFP K₀ h₂₀).run O = false := by
    cases hb : (isIrredNFP K₀ h₂₀).run O
    · rfl
    · exact absurd ((isIrredNFP_spec hO hK₀_val hh₂₀_mon).1 hb) hh₂₀_not_irred
  have hbody : ∀ x : Fin m, (linkBody nf m F₁₂ h₁' h₂' (relApprox c₁) (relApprox c₂) x).run O =
      some (π x) :=
    fun x => testPairLinkP_linkBody_eq hO hnf hs hφ hπ hJ₀ hF₁₂_fld hlen2 hθ_mem_Kx x
  unfold testPairLinkP
  simp only [hne, hs.hm, hlen1, hlen2, and_self, ↓reduceIte, ↓reduceDIte]
  rw [Prog.run_bind, hJ₀]
  dsimp only
  rw [Prog.run_bind, hP₀]
  dsimp only
  simp only [hm6, ↓reduceDIte]
  rw [Prog.run_bind, hirr_false]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Prog.run_bind, Prog.run_mapM]
  have hmap : List.map (fun x => (linkBody nf m F₁₂ h₁' h₂' (relApprox c₁) (relApprox c₂) x).run O)
      (List.finRange m) = (List.finRange m).map fun x => some (π x) :=
    List.map_congr_left fun x _ => hbody x
  rw [hmap]
  have hall_some : (((List.finRange m).map fun x => some (π x)).all Option.isSome &&
      ((List.finRange m).map fun x => some (π x)).length == m) = true := by
    simp
  rw [hall_some]
  simp only [↓reduceIte, List.map_map]
  have hgetD : List.map ((fun o : Option (Fin m) => o.getD ⟨0, by omega⟩) ∘ fun x => some (π x))
      (List.finRange m) = (List.finRange m).map π := by
    refine List.map_congr_left fun x _ => rfl
  rw [hgetD]
  have harr_sz : ((List.finRange m).map π).toArray.size = m := by simp
  have harr_idx : ∀ i : Fin m, ((List.finRange m).map π).toArray[i.1] = π i := by
    intro i; simp
  rw [permOfArr_eq_some_of_perm (by omega) harr_sz π harr_idx, Prog.run_pure']
  rfl

/-- Soundness of `testPairLinkP` in the `m ≠ 6` branch. -/
theorem testPairLinkP_not_hm6_sound {O : GOracle} (hO : Level0Spec O) {nf : NFSubProg}
    (hnf : CitedNFSubAlg nf) (hAut : AutAlternating) {m r : ℕ} {baseNF : Fin r → NFData}
    {relPolys : Fin r → NFPoly} {relApprox : Fin r → List (ℚ × ℚ)} {G : Subgroup (Wr m r)}
    (hs : GiantRelSystem m r baseNF relPolys relApprox G)
    {c₁ c₂ : Fin r} (hne : c₁ ≠ c₂) (hm6 : m ≠ 6)
    {iso : LinkAut m}
    (hrun : (testPairLinkP nf m r baseNF relPolys relApprox c₁ c₂).run O = some iso) :
    Linked (commOfAlt G) c₁ c₂ ∧ LinkAutValid iso ∧
      ∀ n ∈ commOf G, (n c₂ : Perm (Fin m)) = linkApply iso (n c₁) := by
  let x₀ : Fin m := ⟨0, by have := hs.hm; omega⟩
  obtain ⟨hlen1, hlen2, F₁₂, K₀, h₁', h₂', emb₀, coord₀, hJ₀, hP₀, hF₁₂_val, hF₁₂_fld,
    _, _, _, _, hK₀_val, hK₀_fld, _, _, hh₂₀_mon, hh₂₀_sep, hh₂₀_C, he₂_ex⟩ :=
    testPairLinkP_pair_setup hO hnf hs c₁ c₂ x₀
  set h₂₀ := nfPolyLift emb₀ h₂'
  obtain ⟨e₂, he₂⟩ := he₂_ex
  have hirr_false : ¬ Irreducible (h₂₀.toK K₀) := by
    unfold testPairLinkP at hrun
    simp only [hne, hs.hm, hlen1, hlen2, and_self, ↓reduceIte, ↓reduceDIte] at hrun
    rw [Prog.run_bind, hJ₀] at hrun
    dsimp only at hrun
    rw [Prog.run_bind, hP₀] at hrun
    dsimp only at hrun
    simp only [hm6, ↓reduceDIte] at hrun
    rw [Prog.run_bind] at hrun
    cases hb : (isIrredNFP K₀ h₂₀).run O
    · exact fun hirr => by have := (isIrredNFP_spec hO hK₀_val hh₂₀_mon).2 hirr; rw [this] at hb; cases hb
    · rw [show (isIrredNFP K₀ (nfPolyLift emb₀ h₂')).run O = true from hb] at hrun
      simp only [↓reduceIte, Prog.run_pure'] at hrun
      cases hrun
  have hlnk : Linked (commOfAlt G) c₁ c₂ := by
    by_contra hnot
    have : IsSimpleGroup (alternatingGroup (Fin m)) :=
      alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; exact hs.hm)
    let pairHom : (Fin r → alternatingGroup (Fin m)) →*
        alternatingGroup (Fin m) × alternatingGroup (Fin m) :=
      { toFun := fun f => (f c₁, f c₂)
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    let P := (commOfAlt G).map pairHom
    have hsurj : ∀ c a, ∃ x ∈ commOfAlt G, x c = a := fun c a =>
      commOfAlt_proj_surjective hs.hm hs.htop hs.hA hs.hC c a
    have h1 : ∀ a, ∃ b, (a, b) ∈ P := by
      intro a; obtain ⟨x, hx, hxa⟩ := hsurj c₁ a; exact ⟨x c₂, x, hx, hxa ▸ rfl⟩
    have h2 : ∀ b, ∃ a, (a, b) ∈ P := by
      intro b; obtain ⟨x, hx, hxb⟩ := hsurj c₂ b; exact ⟨x c₁, x, hx, hxb ▸ rfl⟩
    have hPtop : P = ⊤ := by
      rcases prod_eq_top_or_graph P h1 h2 with h | ⟨φ, hφ⟩
      · exact h
      · exfalso
        exact hnot ⟨φ, fun x hx => (hφ (x c₁) (x c₂)).1 ⟨x, hx, rfl⟩⟩
    have hAle : alternatingGroup (Fin m) ≤ galPermGroup (h₂₀.toK K₀) ℂ e₂ := by
      intro b hb
      have hmemP : ((1 : alternatingGroup (Fin m)), (⟨b, hb⟩ : alternatingGroup (Fin m))) ∈ P :=
        hPtop ▸ Subgroup.mem_top _
      obtain ⟨x, hx, hxeq⟩ := hmemP
      have hxc1 : x c₁ = 1 := (Prod.ext_iff.1 hxeq).1
      have hxc2 : x c₂ = ⟨b, hb⟩ := (Prod.ext_iff.1 hxeq).2
      have hn : altIncl m r x ∈ commOf G := hx
      have hxc1_coe : ((SemidirectProduct.inl (altIncl m r x) : Wr m r).left c₁) x₀ = x₀ := by
        have h1' : (altIncl m r x c₁ : Perm (Fin m)) = (1 : Perm (Fin m)) :=
          congrArg (fun t : alternatingGroup (Fin m) => (t : Perm (Fin m))) hxc1
        simp [h1']
      refine (mem_galPermGroup_Kx_h2 hs c₁ c₂ x₀ hF₁₂_fld hK₀_fld hh₂₀_C e₂ he₂ b).2 ?_
      refine ⟨SemidirectProduct.inl (altIncl m r x), commOf_le hn, rfl, rfl, hxc1_coe, ?_⟩
      change (x c₂ : Perm (Fin m)) = b; rw [hxc2]
    have htr : IsPretransitive (galPermGroup (h₂₀.toK K₀) ℂ e₂) (Fin m) := by
      have hAm := alternatingGroup.isPretransitive_of_three_le_card (Fin m)
        (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; have := hs.hm; omega)
      refine ⟨fun x y => ?_⟩
      obtain ⟨t, ht⟩ := hAm.exists_smul_eq x y
      exact ⟨⟨t.1, hAle t.2⟩, ht⟩
    have : Nonempty (Fin m) := ⟨x₀⟩
    exact hirr_false (irred_of_galPermGroup_isPretransitive hh₂₀_mon hh₂₀_sep e₂ htr)
  obtain ⟨φ, hφ⟩ := hlnk
  obtain ⟨π, hπ⟩ := hAut m hs.hm hm6 φ
  have heq := testPairLinkP_not_hm6_linked_eq hO hnf hs hne hm6 hφ hπ
  have hiso : iso = .inner π := by
    rw [heq] at hrun
    exact (Option.some.inj hrun).symm
  subst hiso
  refine ⟨⟨φ, hφ⟩, ⟨φ, hπ⟩, fun n hn => ?_⟩
  obtain ⟨x, hx, hxeq⟩ := exists_lift (G := G) hn
  have h1 : (n c₁ : Perm (Fin m)) = (x c₁ : Perm (Fin m)) := by
    have := congrFun hxeq c₁; simpa [altIncl_apply] using this.symm
  have h2 : (n c₂ : Perm (Fin m)) = (x c₂ : Perm (Fin m)) := by
    have := congrFun hxeq c₂; simpa [altIncl_apply] using this.symm
  rw [h2, hφ x hx, h1]
  exact hπ (x c₁)

end PairLinkingNotM6

section PairLinkingCombined

/-- Unified soundness of `testPairLinkP` for all `5 ≤ m` and any `c₁ c₂ : Fin r`. -/
theorem testPairLinkP_sound {O : GOracle} (hO : Level0Spec O) {nf : NFSubProg}
    (hnf : CitedNFSubAlg nf) (hAut : AutAlternating) {m r : ℕ} {baseNF : Fin r → NFData}
    {relPolys : Fin r → NFPoly} {relApprox : Fin r → List (ℚ × ℚ)} {G : Subgroup (Wr m r)}
    (hs : GiantRelSystem m r baseNF relPolys relApprox G)
    (c₁ c₂ : Fin r) {iso : LinkAut m}
    (hrun : (testPairLinkP nf m r baseNF relPolys relApprox c₁ c₂).run O = some iso) :
    Linked (commOfAlt G) c₁ c₂ ∧ LinkAutValid iso ∧
      ∀ n ∈ commOf G, (n c₂ : Perm (Fin m)) = linkApply iso (n c₁) := by
  by_cases hne : c₁ = c₂
  · subst hne
    have hiso : iso = .inner 1 := by
      unfold testPairLinkP at hrun
      simp only [↓reduceIte, Prog.run_pure'] at hrun
      exact (Option.some.inj hrun).symm
    subst hiso
    exact ⟨linked_refl (commOfAlt G) c₁,
      ⟨MulEquiv.refl _, fun t => by simp [linkApply]⟩,
      fun n _ => by simp [linkApply]⟩
  · by_cases hm6 : m = 6
    · exact testPairLinkP_m6_sound hO hnf hs hne hm6 hrun
    · exact testPairLinkP_not_hm6_sound hO hnf hAut hs hne hm6 hrun

/-- Unified completeness of `testPairLinkP` for all `5 ≤ m`. -/
theorem testPairLinkP_complete {O : GOracle} (hO : Level0Spec O) {nf : NFSubProg}
    (hnf : CitedNFSubAlg nf) (hAut : AutAlternating) {m r : ℕ} {baseNF : Fin r → NFData}
    {relPolys : Fin r → NFPoly} {relApprox : Fin r → List (ℚ × ℚ)} {G : Subgroup (Wr m r)}
    (hs : GiantRelSystem m r baseNF relPolys relApprox G)
    {c₁ c₂ : Fin r} (hlnk : Linked (commOfAlt G) c₁ c₂) :
    ∃ iso, (testPairLinkP nf m r baseNF relPolys relApprox c₁ c₂).run O = some iso := by
  by_cases hne : c₁ = c₂
  · subst hne
    exact ⟨.inner 1, by unfold testPairLinkP; simp [Prog.run_pure']⟩
  · by_cases hm6 : m = 6
    · exact testPairLinkP_m6_complete hO hnf hs hne hm6 hlnk
    · obtain ⟨φ, hφ⟩ := hlnk
      obtain ⟨π, hπ⟩ := hAut m hs.hm hm6 φ
      exact ⟨.inner π, testPairLinkP_not_hm6_linked_eq hO hnf hs hne hm6 hφ hπ⟩

end PairLinkingCombined

section FoldAndSocle

private lemma findSomeM?_link_some {m r : ℕ} {nf : NFSubProg} {baseNF : Fin r → NFData}
    {relPolys : Fin r → NFPoly} {relApprox : Fin r → List (ℚ × ℚ)} {O : GOracle}
    {l : List (List (Fin r))} {a c : Fin r} {iso : LinkAut m}
    (h : (l.findSomeM? (fun (B : List (Fin r)) => do
      match B.head? with
      | none => pure none
      | some c₀ =>
        match ← testPairLinkP nf m r baseNF relPolys relApprox c₀ a with
        | none => pure none
        | some iso => pure (some (c₀, iso)))).run O = some (c, iso)) :
    ∃ B ∈ l, B.head? = some c ∧
      (testPairLinkP nf m r baseNF relPolys relApprox c a).run O = some iso := by
  induction l with
  | nil =>
    rw [List.findSomeM?_nil] at h; simp at h
  | cons B l ih =>
    rw [List.findSomeM?_cons, Prog.run_bind] at h
    cases hB : B.head? with
    | none =>
      simp only [hB, Prog.run_bind, Prog.run_pure'] at h
      obtain ⟨B', hB', hhead, htest⟩ := ih h
      exact ⟨B', List.mem_cons_of_mem B hB', hhead, htest⟩
    | some c₀ =>
      cases ht : (testPairLinkP nf m r baseNF relPolys relApprox c₀ a).run O with
      | none =>
        simp only [hB, ht, Prog.run_bind, Prog.run_pure'] at h
        obtain ⟨B', hB', hhead, htest⟩ := ih h
        exact ⟨B', List.mem_cons_of_mem B hB', hhead, htest⟩
      | some iso' =>
        simp only [hB, ht, Prog.run_bind, Prog.run_pure', Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨B, List.mem_cons_self, by rw [hB, h.1], by rw [← h.1, ← h.2, ht]⟩

private lemma findSomeM?_link_none {m r : ℕ} {nf : NFSubProg} {baseNF : Fin r → NFData}
    {relPolys : Fin r → NFPoly} {relApprox : Fin r → List (ℚ × ℚ)} {O : GOracle}
    {l : List (List (Fin r))} {a : Fin r}
    (h : (l.findSomeM? (fun (B : List (Fin r)) => do
      match B.head? with
      | none => pure none
      | some c₀ =>
        match ← testPairLinkP nf m r baseNF relPolys relApprox c₀ a with
        | none => pure none
        | some iso => pure (some (c₀, iso)))).run O = none) :
    ∀ B ∈ l, ∀ c₀ ∈ B.head?.toList,
      (testPairLinkP nf m r baseNF relPolys relApprox c₀ a).run O = none := by
  induction l with
  | nil => intro B hB; simp at hB
  | cons B l ih =>
    rw [List.findSomeM?_cons, Prog.run_bind] at h
    cases hB : B.head? with
    | none =>
      simp only [hB, Prog.run_bind, Prog.run_pure'] at h
      intro B' hB' c₀ hc₀
      rcases List.mem_cons.1 hB' with rfl | hmem
      · simp [hB] at hc₀
      · exact ih h B' hmem c₀ hc₀
    | some c₁ =>
      cases ht : (testPairLinkP nf m r baseNF relPolys relApprox c₁ a).run O with
      | none =>
        simp only [hB, ht, Prog.run_bind, Prog.run_pure'] at h
        intro B' hB' c₀ hc₀
        rcases List.mem_cons.1 hB' with rfl | hmem
        · simp only [hB, Option.mem_toList, Option.some.injEq] at hc₀
          rw [← hc₀, ht]
        · exact ih h B' hmem c₀ hc₀
      | some iso' =>
        simp only [hB, ht, Prog.run_bind, Prog.run_pure'] at h
        simp at h

private structure LinkFoldInv {m r : ℕ} (G : Subgroup (Wr m r))
    (blocks : List (List (Fin r))) (iso : Fin r → Fin r → LinkAut m)
    (p : List (Fin r)) : Prop where
  blocks_nd : blocks.Nodup
  ne : ∀ B ∈ blocks, B ≠ []
  mem_nd : ∀ B ∈ blocks, B.Nodup
  disj : ∀ B₁ ∈ blocks, ∀ B₂ ∈ blocks, B₁ ≠ B₂ → ∀ x, x ∈ B₁ → x ∈ B₂ → False
  cov : ∀ x, (∃ B ∈ blocks, x ∈ B) ↔ x ∈ p
  link : ∀ B ∈ blocks, ∀ c₀ ∈ B.head?.toList, ∀ c ∈ B,
    LinkAutValid (iso c₀ c) ∧
    ∀ n ∈ commOf G, (n c : Perm (Fin m)) = linkApply (iso c₀ c) (n c₀)
  unlinked : ∀ B₁ ∈ blocks, ∀ B₂ ∈ blocks, B₁ ≠ B₂ →
    ∀ h₁ ∈ B₁.head?.toList, ∀ h₂ ∈ B₂.head?.toList, ¬ Linked (commOfAlt G) h₁ h₂

private lemma giantLinkStep_linkFoldInv {O : GOracle} (hO : Level0Spec O) {nf : NFSubProg}
    (hnf : CitedNFSubAlg nf) (hAut : AutAlternating) {m r : ℕ} {baseNF : Fin r → NFData}
    {relPolys : Fin r → NFPoly} {relApprox : Fin r → List (ℚ × ℚ)} {G : Subgroup (Wr m r)}
    (hs : GiantRelSystem m r baseNF relPolys relApprox G)
    {blocks : List (List (Fin r))} {iso : Fin r → Fin r → LinkAut m}
    {p : List (Fin r)} {c : Fin r}
    (hinv : LinkFoldInv G blocks iso p) (hc : c ∉ p) :
    let st := (giantLinkStep nf m r baseNF relPolys relApprox (blocks, iso) c).run O
    LinkFoldInv G st.1 st.2 (p ++ [c]) := by
  intro st
  let step : List (Fin r) → GProg (Option (Fin r × LinkAut m)) := fun B => do
    match B.head? with
    | none => pure none
    | some c₀ =>
      match ← testPairLinkP nf m r baseNF relPolys relApprox c₀ c with
      | none => pure none
      | some iso => pure (some (c₀, iso))
  have hc_not_in : ∀ B ∈ blocks, c ∉ B := fun B hB hcB => hc ((hinv.cov c).1 ⟨B, hB, hcB⟩)
  cases hfind : (blocks.findSomeM? step).run O with
  | none =>
    have hfind' : (blocks.findSomeM? fun (B : List (Fin r)) => do
      match B.head? with
      | none => pure none
      | some c₀ =>
        match ← testPairLinkP nf m r baseNF relPolys relApprox c₀ c with
        | none => pure none
        | some iso => pure (some (c₀, iso))).run O = none := hfind
    have hst1 : st.1 = blocks ++ [[c]] := by
      dsimp only [st, giantLinkStep]
      rw [Prog.run_bind]
      erw [hfind]
      simp [Prog.run_pure']
    have hst2 : st.2 = fun a b => if a == c && b == c then .inner 1 else iso a b := by
      dsimp only [st, giantLinkStep]
      rw [Prog.run_bind]
      erw [hfind]
      simp [Prog.run_pure']
    have hnone := findSomeM?_link_none hfind'
    rw [hst1, hst2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hinv.blocks_nd, List.nodup_singleton _, fun B hB B' hB' => ?_⟩
      simp only [List.mem_singleton] at hB'
      intro hBB
      subst hB'
      rw [hBB] at hB
      exact hc_not_in [c] hB List.mem_cons_self
    · intro B hB
      rcases List.mem_append.1 hB with hB | hB
      · exact hinv.ne B hB
      · simp only [List.mem_singleton] at hB; simp [hB]
    · intro B hB
      rcases List.mem_append.1 hB with hB | hB
      · exact hinv.mem_nd B hB
      · simp only [List.mem_singleton] at hB; simp [hB]
    · intro B₁ hB₁ B₂ hB₂ hne x hx₁ hx₂
      rcases List.mem_append.1 hB₁ with h₁ | h₁ <;> rcases List.mem_append.1 hB₂ with h₂ | h₂
      · exact hinv.disj B₁ h₁ B₂ h₂ hne x hx₁ hx₂
      · simp only [List.mem_singleton] at h₂; subst h₂
        simp only [List.mem_singleton] at hx₂; subst hx₂
        exact hc_not_in B₁ h₁ hx₁
      · simp only [List.mem_singleton] at h₁; subst h₁
        simp only [List.mem_singleton] at hx₁; subst hx₁
        exact hc_not_in B₂ h₂ hx₂
      · simp only [List.mem_singleton] at h₁ h₂
        exact absurd (h₁.trans h₂.symm) hne
    · intro x
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨B, hB | rfl, hxB⟩
        · exact Or.inl ((hinv.cov x).1 ⟨B, hB, hxB⟩)
        · simp only [List.mem_singleton] at hxB; exact Or.inr hxB
      · rintro (hxp | hxc)
        · obtain ⟨B, hB, hxB⟩ := (hinv.cov x).2 hxp
          exact ⟨B, Or.inl hB, hxB⟩
        · subst hxc; exact ⟨[x], Or.inr rfl, List.mem_singleton_self x⟩
    · intro B hB d₀ hd₀ d hd
      rcases List.mem_append.1 hB with hB | hB
      · have hd0_in : d₀ ∈ B := by
          cases B with
          | nil => exact absurd rfl (hinv.ne _ hB)
          | cons a _ => simp at hd₀; subst hd₀; exact List.mem_cons_self
        have hd_ne : d ≠ c := fun h => hc_not_in B hB (h ▸ hd)
        have hif : (d₀ == c && d == c) = false := by simp [hd_ne]
        simpa [hif] using hinv.link B hB d₀ hd₀ d hd
      · simp only [List.mem_singleton] at hB; subst hB
        simp only [List.head?_cons, Option.mem_toList, Option.some.injEq, List.mem_singleton] at hd₀ hd
        subst hd₀ hd
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
        exact ⟨⟨MulEquiv.refl _, fun _ => by simp [linkApply]⟩, fun _ _ => by simp [linkApply]⟩
    · intro B₁ hB₁ B₂ hB₂ hne h₁ hh₁ h₂ hh₂ hlnk
      rcases List.mem_append.1 hB₁ with h₁_mem | h₁_mem <;>
        rcases List.mem_append.1 hB₂ with h₂_mem | h₂_mem
      · exact hinv.unlinked B₁ h₁_mem B₂ h₂_mem hne h₁ hh₁ h₂ hh₂ hlnk
      · simp only [List.mem_singleton] at h₂_mem; subst h₂_mem
        simp only [List.head?_cons, Option.mem_toList, Option.some.injEq] at hh₂; subst hh₂
        obtain ⟨iso', hiso'⟩ := testPairLinkP_complete hO hnf hAut hs hlnk
        rw [hnone B₁ h₁_mem h₁ hh₁] at hiso'
        cases hiso'
      · simp only [List.mem_singleton] at h₁_mem; subst h₁_mem
        simp only [List.head?_cons, Option.mem_toList, Option.some.injEq] at hh₁; subst hh₁
        obtain ⟨iso', hiso'⟩ := testPairLinkP_complete hO hnf hAut hs (linked_symm hlnk)
        rw [hnone B₂ h₂_mem h₂ hh₂] at hiso'
        cases hiso'
      · simp only [List.mem_singleton] at h₁_mem h₂_mem
        exact absurd (h₁_mem.trans h₂_mem.symm) hne
  | some p_found =>
    obtain ⟨c₀, iso₀⟩ := p_found
    have hfind' : (blocks.findSomeM? fun (B : List (Fin r)) => do
      match B.head? with
      | none => pure none
      | some c₀ =>
        match ← testPairLinkP nf m r baseNF relPolys relApprox c₀ c with
        | none => pure none
        | some iso => pure (some (c₀, iso))).run O = some (c₀, iso₀) := hfind
    have hst1 : st.1 = blocks.map fun B => if B.head? == some c₀ then B ++ [c] else B := by
      dsimp only [st, giantLinkStep]
      rw [Prog.run_bind]
      erw [hfind]
      simp [Prog.run_pure']
    have hst2 : st.2 = fun a b => if a == c₀ && b == c then iso₀ else iso a b := by
      dsimp only [st, giantLinkStep]
      rw [Prog.run_bind]
      erw [hfind]
      simp [Prog.run_pure']
    obtain ⟨B₀, hB₀, hB₀_head, htest⟩ := findSomeM?_link_some hfind'
    obtain ⟨_, hval₀, hrel₀⟩ := testPairLinkP_sound hO hnf hAut hs c₀ c htest
    have hc₀_in_B₀ : c₀ ∈ B₀ := by
      cases B₀ with
      | nil => exact absurd rfl (hinv.ne _ hB₀)
      | cons a _ => simp at hB₀_head; rw [hB₀_head]; exact List.mem_cons_self
    have hc₀_ne_c : c₀ ≠ c := fun h => hc_not_in B₀ hB₀ (h ▸ hc₀_in_B₀)
    have hhead_append : ∀ B ∈ blocks, (if B.head? == some c₀ then B ++ [c] else B).head? = B.head? := by
      intro B hB
      split_ifs with hb
      · cases B with
        | nil => exact absurd rfl (hinv.ne _ hB)
        | cons a l => rfl
      · rfl
    rw [hst1, hst2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine hinv.blocks_nd.map_on fun B₁ hB₁ B₂ hB₂ heq => ?_
      split_ifs at heq with hb₁ hb₂
      · exact List.append_cancel_right heq
      · exfalso; exact hc_not_in B₂ hB₂ (heq ▸ List.mem_append.2 (Or.inr (List.mem_singleton_self _)))
      · exfalso; exact hc_not_in B₁ hB₁ (heq.symm ▸ List.mem_append.2 (Or.inr (List.mem_singleton_self _)))
      · exact heq
    · intro B' hB'
      obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hB'
      split_ifs
      · simp
      · exact hinv.ne B hB
    · intro B' hB'
      obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hB'
      split_ifs
      · rw [List.nodup_append]
        exact ⟨hinv.mem_nd B hB, List.nodup_singleton _, fun x hx y hy heq => by
          simp only [List.mem_singleton] at hy; subst hy heq; exact hc_not_in B hB hx⟩
      · exact hinv.mem_nd B hB
    · intro B₁' hB₁' B₂' hB₂' hne x hx₁ hx₂
      obtain ⟨B₁, hB₁, rfl⟩ := List.mem_map.1 hB₁'
      obtain ⟨B₂, hB₂, rfl⟩ := List.mem_map.1 hB₂'
      have hBne : B₁ ≠ B₂ := fun h => hne (by rw [h])
      have hx_old : ∀ {B} (hB : B ∈ blocks),
          x ∈ (if B.head? == some c₀ then B ++ [c] else B) → x ∈ B ∨ x = c := by
        intro B _ hx
        split_ifs at hx
        · simpa only [List.mem_append, List.mem_singleton] using hx
        · exact Or.inl hx
      rcases hx_old hB₁ hx₁ with hx₁' | hxc₁ <;> rcases hx_old hB₂ hx₂ with hx₂' | hxc₂
      · exact hinv.disj B₁ hB₁ B₂ hB₂ hBne x hx₁' hx₂'
      · rw [hxc₂] at hx₁'; exact hc_not_in B₁ hB₁ hx₁'
      · rw [hxc₁] at hx₂'; exact hc_not_in B₂ hB₂ hx₂'
      · split_ifs at hx₁ hx₂ with h₁ h₂
        · have hm₁ : c₀ ∈ B₁ := by
            cases B₁ with
            | nil => exact absurd rfl (hinv.ne _ hB₁)
            | cons a _ => simp at h₁; rw [h₁]; exact List.mem_cons_self
          have hm₂ : c₀ ∈ B₂ := by
            cases B₂ with
            | nil => exact absurd rfl (hinv.ne _ hB₂)
            | cons a _ => simp at h₂; rw [h₂]; exact List.mem_cons_self
          exact hinv.disj B₁ hB₁ B₂ hB₂ hBne c₀ hm₁ hm₂
        · exact hc_not_in B₂ hB₂ (hxc₂ ▸ hx₂)
        · exact hc_not_in B₁ hB₁ (hxc₁ ▸ hx₁)
        · exact hc_not_in B₁ hB₁ (hxc₁ ▸ hx₁)
    · intro x
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨B', hB', hx⟩
        obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hB'
        split_ifs at hx
        · rcases List.mem_append.1 hx with hx | hx
          · exact Or.inl ((hinv.cov x).1 ⟨B, hB, hx⟩)
          · simp only [List.mem_singleton] at hx; exact Or.inr hx
        · exact Or.inl ((hinv.cov x).1 ⟨B, hB, hx⟩)
      · rintro (hxp | hxc)
        · obtain ⟨B, hB, hxB⟩ := (hinv.cov x).2 hxp
          refine ⟨_, List.mem_map_of_mem hB, ?_⟩
          split_ifs
          · exact List.mem_append.2 (Or.inl hxB)
          · exact hxB
        · subst hxc
          refine ⟨B₀ ++ [x], ?_, List.mem_append.2 (Or.inr (List.mem_singleton_self _))⟩
          exact List.mem_map.2 ⟨B₀, hB₀, by simp [hB₀_head]⟩
    · intro B' hB' d₀ hd₀ d hd
      obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hB'
      rw [hhead_append B hB] at hd₀
      split_ifs at hd with hb
      · rcases List.mem_append.1 hd with hd | hd
        · have hd_ne : d ≠ c := fun h => hc_not_in B hB (h ▸ hd)
          have hif : (d₀ == c₀ && d == c) = false := by simp [hd_ne]
          simpa [hif] using hinv.link B hB d₀ hd₀ d hd
        · simp only [List.mem_singleton] at hd; subst hd
          have hd₀_eq : d₀ = c₀ := by
            simp only [beq_iff_eq] at hb
            rw [hb, Option.mem_toList, Option.some.injEq] at hd₀
            exact hd₀.symm
          subst hd₀_eq
          simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
          exact ⟨hval₀, hrel₀⟩
      · have hd_ne : d ≠ c := fun h => hc_not_in B hB (h ▸ hd)
        have hif : (d₀ == c₀ && d == c) = false := by simp [hd_ne]
        simpa [hif] using hinv.link B hB d₀ hd₀ d hd
    · intro B₁' hB₁' B₂' hB₂' hne h₁ hh₁ h₂ hh₂ hlnk
      obtain ⟨B₁, hB₁, rfl⟩ := List.mem_map.1 hB₁'
      obtain ⟨B₂, hB₂, rfl⟩ := List.mem_map.1 hB₂'
      have hBne : B₁ ≠ B₂ := fun h => hne (by rw [h])
      rw [hhead_append B₁ hB₁] at hh₁
      rw [hhead_append B₂ hB₂] at hh₂
      exact hinv.unlinked B₁ hB₁ B₂ hB₂ hBne h₁ hh₁ h₂ hh₂ hlnk

private lemma foldlM_linkFoldInv {O : GOracle} (hO : Level0Spec O) {nf : NFSubProg}
    (hnf : CitedNFSubAlg nf) (hAut : AutAlternating) {m r : ℕ} {baseNF : Fin r → NFData}
    {relPolys : Fin r → NFPoly} {relApprox : Fin r → List (ℚ × ℚ)} {G : Subgroup (Wr m r)}
    (hs : GiantRelSystem m r baseNF relPolys relApprox G)
    (l p : List (Fin r)) (acc : List (List (Fin r)) × (Fin r → Fin r → LinkAut m))
    (hinv : LinkFoldInv G acc.1 acc.2 p) (hnd : (p ++ l).Nodup) :
    let st := (l.foldlM (giantLinkStep nf m r baseNF relPolys relApprox) acc).run O
    LinkFoldInv G st.1 st.2 (p ++ l) := by
  induction l generalizing p acc with
  | nil => simpa [run_foldlM] using hinv
  | cons c l ih =>
    simp only [List.foldlM_cons, Prog.run_bind]
    have hc : c ∉ p := by
      have hsub : (p ++ c :: l).Nodup := hnd
      rw [List.nodup_append] at hsub
      exact fun h => hsub.2.2 c h c List.mem_cons_self rfl
    have hinv' := giantLinkStep_linkFoldInv hO hnf hAut hs hinv hc
    have hnd' : ((p ++ [c]) ++ l).Nodup := by
      simpa [List.append_assoc, List.singleton_append] using hnd
    simpa [List.append_assoc, List.singleton_append] using ih (p ++ [c]) _ hinv' hnd'

/-- **Proved soundness of `giantLinkingP`**, closing `LinkTestSound` and `SocleLinkInput`. -/
theorem giantLinkingP_sound_proved {O : GOracle} (hO : Level0Spec O) {nf : NFSubProg}
    (hnf : CitedNFSubAlg nf) (hAut : AutAlternating) {m r : ℕ} {baseNF : Fin r → NFData}
    {relPolys : Fin r → NFPoly} {relApprox : Fin r → List (ℚ × ℚ)} {G : Subgroup (Wr m r)}
    (hs : GiantRelSystem m r baseNF relPolys relApprox G) {ld : GiantLinkData m r}
    (hrun : (giantLinkingP nf m r baseNF relPolys relApprox).run O = some ld) :
    (∀ B ∈ ld.blocks, B ≠ [] ∧ B.Nodup) ∧
    (∀ c : Fin r, ∃! B ∈ ld.blocks, c ∈ B) ∧
    (∀ B ∈ ld.blocks, ∀ c₀ ∈ B.head?.toList, ∀ c ∈ B, LinkAutValid (ld.linkIso c₀ c) ∧
      ∀ n ∈ commOf G, (n c : Perm (Fin m)) = linkApply (ld.linkIso c₀ c) (n c₀)) ∧
    Subgroup.closure {x | x ∈ ld.coreGens} = (commOf G).map SemidirectProduct.inl ∧
    Subgroup.closure {x | x ∈ ld.coreGens} ≤ G ⊓ Wr.altBase m r := by
  unfold giantLinkingP at hrun
  simp only [hs.hm, ↓reduceDIte, Prog.run_bind, run_foldlM, Prog.run_pure'] at hrun
  injection hrun with hld
  subst hld
  set st := (List.finRange r).foldl
    (fun s x => (giantLinkStep nf m r baseNF relPolys relApprox s x).run O)
    ([], fun _ _ => .inner 1)
  have hinv0 : LinkFoldInv G ([] : List (List (Fin r))) (fun _ _ => .inner 1) [] :=
    ⟨List.nodup_nil, fun _ h => by simp at h, fun _ h => by simp at h,
      fun _ h => by simp at h, fun _ => by simp, fun _ h => by simp at h,
      fun _ h => by simp at h⟩
  have hinv : LinkFoldInv G st.1 st.2 (List.finRange r) := by
    have h := foldlM_linkFoldInv hO hnf hAut hs (List.finRange r) []
      ([], fun _ _ => .inner 1) hinv0 (by simpa using List.nodup_finRange r)
    rw [run_foldlM] at h
    simpa [List.nil_append, st] using h
  have hpart1 : ∀ B ∈ st.1, B ≠ [] ∧ B.Nodup := fun B hB => ⟨hinv.ne B hB, hinv.mem_nd B hB⟩
  have hpart2 : ∀ c : Fin r, ∃! B ∈ st.1, c ∈ B := fun c => by
    obtain ⟨B, hB, hc⟩ := (hinv.cov c).2 (List.mem_finRange c)
    exact ⟨B, ⟨hB, hc⟩, fun B' hB' => by
      by_contra hne
      exact hinv.disj B' hB'.1 B hB hne c hB'.2 hc⟩
  let default : Fin r := ⟨0, hs.hr⟩
  have hval : ∀ B ∈ st.1, ∀ c ∈ B, LinkAutValid (st.2 (headOf default B) c) := fun B hB c hc => by
    have hh : headOf default B ∈ B.head?.toList := by
      rw [head?_eq_some_headOf (default := default) (hinv.ne B hB)]
      simp
    exact (hinv.link B hB (headOf default B) hh c hc).1
  have hrel : ∀ B ∈ st.1, ∀ c ∈ B, ∀ n ∈ commOf G,
      (n c : Perm (Fin m)) = linkApply (st.2 (headOf default B) c) (n (headOf default B)) :=
    fun B hB c hc => by
      have hh : headOf default B ∈ B.head?.toList := by
        rw [head?_eq_some_headOf (default := default) (hinv.ne B hB)]
        simp
      exact (hinv.link B hB (headOf default B) hh c hc).2
  have hconv : ∀ B ∈ st.1, ∀ t : alternatingGroup (Fin m),
      blockElt st.2 B (headOf default B) t.1 ∈ commOf G := by
    have hsurj : ∀ c (a : alternatingGroup (Fin m)), ∃ x ∈ commOfAlt G, x c = a :=
      commOfAlt_proj_surjective hs.hm hs.htop hs.hA hs.hC
    obtain ⟨rep, φ, hrep, hrep_idem, hmem_sub⟩ := commOfAlt_subdirect_structure hs.hm hsurj
    intro B hB t
    let c₀ := headOf default B
    have hc₀_head : B.head? = some c₀ := head?_eq_some_headOf (hinv.ne B hB)
    have hc₀_mem : c₀ ∈ B := by
      cases B with
      | nil => exact absurd rfl (hinv.ne _ hB)
      | cons a _ => simp only [List.head?_cons, Option.some.injEq] at hc₀_head; rw [hc₀_head]; exact List.mem_cons_self
    obtain ⟨x, hx, hxc₀⟩ := hsurj c₀ t
    let belt : Fin r → alternatingGroup (Fin m) := fun c =>
      if hc : c ∈ B then ⟨linkApply (st.2 c₀ c) t.1, (hval B hB c hc).linkApply_mem_alternating t.2⟩
      else 1
    have hlnk_blk : ∀ {B'} (hB' : B' ∈ st.1) {c} (hc : c ∈ B'),
        Linked (commOfAlt G) (headOf default B') c := fun {B'} hB' {c} hc => by
      obtain ⟨ψ, hψ⟩ := hval B' hB' c hc
      refine ⟨ψ, fun y hy => Subtype.ext ?_⟩
      have hn : altIncl m r y ∈ commOf G := hy
      have hrel' := hrel B' hB' c hc (altIncl m r y) hn
      simpa [altIncl_apply, hψ (y (headOf default B'))] using hrel'
    have hrep_mem : ∀ c, c ∈ B ↔ rep c ∈ B := fun c => by
      obtain ⟨B', ⟨hB', hmem_rc⟩, _⟩ := hpart2 (rep c)
      let c₁ := headOf default B'
      have hlnk_c₁_rc : Linked (commOfAlt G) c₁ (rep c) := hlnk_blk hB' hmem_rc
      have hlnk_c_rc : Linked (commOfAlt G) c (rep c) :=
        (hrep c (rep c)).1 (hrep_idem c).symm
      constructor
      · intro hcB
        have hlnk_c₀_c : Linked (commOfAlt G) c₀ c := hlnk_blk hB hcB
        have hlnk_c₀_c₁ : Linked (commOfAlt G) c₀ c₁ :=
          linked_trans (linked_trans hlnk_c₀_c hlnk_c_rc) (linked_symm hlnk_c₁_rc)
        have hB_eq : B = B' := by
          by_contra hne
          exact hinv.unlinked B hB B' hB' hne c₀ (by simp [hc₀_head]) c₁
            (by dsimp [c₁]; rw [head?_eq_some_headOf (default := default) (hinv.ne B' hB')]; simp) hlnk_c₀_c₁
        exact hB_eq ▸ hmem_rc
      · intro hrcB
        obtain ⟨B'', ⟨hB'', hmem_c⟩, _⟩ := hpart2 c
        have hlnk_c₂_c : Linked (commOfAlt G) (headOf default B'') c := hlnk_blk hB'' hmem_c
        have hlnk_c₀_rc : Linked (commOfAlt G) c₀ (rep c) := hlnk_blk hB hrcB
        have hlnk_c₀_c₂ : Linked (commOfAlt G) c₀ (headOf default B'') :=
          linked_trans (linked_trans hlnk_c₀_rc (linked_symm hlnk_c_rc)) (linked_symm hlnk_c₂_c)
        have hB_eq : B = B'' := by
          by_contra hne
          exact hinv.unlinked B hB B'' hB'' hne c₀ (by simp [hc₀_head]) (headOf default B'')
            (by rw [head?_eq_some_headOf (default := default) (hinv.ne B'' hB'')]; simp) hlnk_c₀_c₂
        exact hB_eq ▸ hmem_c
    have hbelt_x : ∀ c (hc : c ∈ B), belt c = x c := fun c hc => Subtype.ext <| by
      have hn : altIncl m r x ∈ commOf G := hx
      have heq := (hrel B hB c hc (altIncl m r x) hn).symm
      simpa [belt, hc, c₀, altIncl_apply, hxc₀] using heq
    have hbelt_mem : belt ∈ commOfAlt G := by
      rw [hmem_sub]
      intro c
      by_cases hc : c ∈ B
      · have hrc : rep c ∈ B := (hrep_mem c).1 hc
        rw [hbelt_x c hc, hbelt_x (rep c) hrc]
        exact (hmem_sub x).1 hx c
      · have hnrc : rep c ∉ B := fun h => hc ((hrep_mem c).2 h)
        simp [belt, hc, hnrc, map_one]
    have hbelt_eq : altIncl m r belt = blockElt st.2 B c₀ t.1 := by
      funext c
      by_cases hc : c ∈ B <;> simp [altIncl_apply, belt, blockElt, hc]
    rw [← hbelt_eq]
    exact hbelt_mem
  have hsoc := giantLinkSocle_of_socleLinkInput (G := G) (ld := ⟨st.1, st.2, coreGensFromLink m r st.1 st.2⟩)
    (default := default) rfl hinv.blocks_nd ⟨hpart1, hpart2⟩ ⟨hval, hrel, hconv⟩
  exact ⟨hpart1, hpart2, hinv.link, hsoc.1, hsoc.2⟩

end FoldAndSocle

end GaloisGroups.E2E.Primitive

