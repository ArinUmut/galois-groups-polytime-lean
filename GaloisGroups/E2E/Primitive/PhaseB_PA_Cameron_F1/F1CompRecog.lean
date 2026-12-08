import GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.F1CompRecogA

set_option autoImplicit false
namespace GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CartProdCore GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD
open scoped Polynomial

local macro "polyB_auto" : tactic => `(tactic| repeat first | assumption | exact polyB_id | exact polyB_const _ | apply polyB_add | apply polyB_mul | apply polyB_pow | apply polyB_cbd)

noncomputable section Proofs
section MainTheorems
private theorem paF1_complete_checkParams {n : ℕ} (cand : CartProdCand n) (st : SliceTowerData n cand)
    (O_at : Fin cand.l → List (Fin 3 ↪ Fin cand.m)) (parts_at : Fin cand.l → List (List (Fin 3 ↪ Fin cand.m))) (dc : ℕ) (hdc_eq : ∀ c, (parts_at c).length = dc)
    {a_p b_p : ℕ} (ha : 3 ≤ a_p) (hb : 2 ≤ b_p) (hdc : dc = a_p * b_p) (e₀ : Fin cand.m ≃ Equipartition a_p b_p (a_p * b_p))
    (w_c : Fin cand.l → Wr cand.m cand.l) (blockPt : Fin cand.l → Fin dc ≃ Fin (a_p * b_p)) (O₁ : List (Fin cand.l × Fin cand.m × Fin dc × Fin dc))
    (hO1_char : ∀ c x j₁ j₂, (c, x, j₁, j₂) ∈ O₁ ↔ j₁ ≠ j₂ ∧ ∃ B ∈ (e₀ (((w_c c).left c)⁻¹ x)).1, blockPt c j₁ ∈ B ∧ blockPt c j₂ ∈ B) :
    ∃ fc, f1CheckParams cand st O_at parts_at dc hdc_eq O₁ = some fc := by
  let d := a_p * b_p
  let rel : Fin cand.l → Fin cand.m → Fin (a_p * b_p) → Fin (a_p * b_p) → Bool := fun c x j₁ j₂ => (j₁ == j₂) || decide ((c, x, Fin.cast hdc.symm j₁, Fin.cast hdc.symm j₂) ∈ O₁)
  have hrel_iff : ∀ c x j₁ j₂, rel c x j₁ j₂ = true ↔ ∃ B ∈ (e₀ (((w_c c).left c)⁻¹ x)).1, blockPt c (Fin.cast hdc.symm j₁) ∈ B ∧ blockPt c (Fin.cast hdc.symm j₂) ∈ B := fun c x j₁ j₂ => by
    dsimp [rel]; rw [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, hO1_char]; constructor
    · rintro (rfl | ⟨-, h⟩)
      · obtain ⟨B, hB, hm⟩ := (Finset.mem_sup (f := id)).1 ((e₀ (((w_c c).left c)⁻¹ x)).2.2.2.2 ▸ Finset.mem_univ (blockPt c (Fin.cast hdc.symm j₁)))
        exact ⟨B, hB, hm, hm⟩
      · exact h
    · intro ⟨B, hB, h1, h2⟩; by_cases hj : j₁ = j₂; exact Or.inl hj; exact Or.inr ⟨fun h => hj (Fin.cast_injective _ h), B, hB, h1, h2⟩
  have hrel_eq : ∀ c x, isEquivPartitionAB (rel c x) a_p b_p = true := fun c x => by
    let P := e₀ (((w_c c).left c)⁻¹ x); let π : Fin (a_p * b_p) ≃ Fin d := (⟨Fin.cast hdc.symm, Fin.cast hdc, fun _ => Fin.ext rfl, fun _ => Fin.ext rfl⟩ : Fin (a_p * b_p) ≃ Fin dc).trans (blockPt c)
    have hdisjP : ∀ B₁ ∈ P.1, ∀ B₂ ∈ P.1, B₁ ≠ B₂ → Disjoint B₁ B₂ := P.2.2.2.1; have hex_B : ∀ u : Fin (a_p * b_p), ∃ B ∈ P.1, π u ∈ B := fun u => (Finset.mem_sup (f := id)).1 (P.2.2.2.2 ▸ Finset.mem_univ (π u))
    simp only [isEquivPartitionAB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
    have hrefl : ∀ u, rel c x u u = true := fun u => (hrel_iff c x u u).2 (by obtain ⟨B, hB, hm⟩ := hex_B u; exact ⟨B, hB, hm, hm⟩)
    have hsymm : ∀ u v, rel c x u v = true → rel c x v u = true := fun u v h => by rw [hrel_iff] at h ⊢; obtain ⟨B, hB, h1, h2⟩ := h; exact ⟨B, hB, h2, h1⟩
    have htrans : ∀ u v w, rel c x u v = true → rel c x v w = true → rel c x u w = true := fun u v w h1 h2 => by rw [hrel_iff] at h1 h2 ⊢; obtain ⟨B1, hB1, hu1, hv1⟩ := h1; obtain ⟨B2, hB2, hv2, hw2⟩ := h2; have hbeq : B1 = B2 := (by by_contra hne; exact Finset.disjoint_left.1 (hdisjP _ hB1 _ hB2 hne) hv1 hv2); subst hbeq; exact ⟨B1, hB1, hu1, hw2⟩
    have hblk_card : ∀ B ∈ canonClasses (rel c x), B.length = a_p := fun B hB => by
      rw [canonClasses, List.mem_mergeSort, List.mem_eraseDups, List.mem_map] at hB; obtain ⟨u, -, rfl⟩ := hB; obtain ⟨Bu, hBu, huB⟩ := hex_B u
      have hndF : ((List.finRange (a_p * b_p)).filter fun w => rel c x u w).Nodup := (List.nodup_finRange _).filter _
      calc ((List.finRange (a_p * b_p)).filter fun w => rel c x u w).length = ((List.finRange (a_p * b_p)).filter fun w => rel c x u w).toFinset.card := (List.toFinset_card_of_nodup hndF).symm
        _ = Bu.card := by
          refine Finset.card_bij (fun w _ => π w) (fun w hw => ?_) (fun _ _ _ _ h => π.injective h) (fun z hz => ?_)
          · simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, hrel_iff] at hw; obtain ⟨B', hB', h1', h2'⟩ := hw; have hbeq : Bu = B' := (by by_contra hne; exact Finset.disjoint_left.1 (hdisjP _ hBu _ hB' hne) huB h1'); exact hbeq ▸ h2'
          · refine ⟨π.symm z, List.mem_toFinset.2 (List.mem_filter.2 ⟨List.mem_finRange _, (hrel_iff _ _ _ _).2 ⟨Bu, hBu, huB, (by change π (π.symm z) ∈ Bu; rw [π.apply_symm_apply]; exact hz)⟩⟩), π.apply_symm_apply z⟩
        _ = a_p := P.2.2.1 Bu hBu
    have hcc_len : (canonClasses (rel c x)).length = b_p := by
      have hndC : (canonClasses (rel c x)).Nodup := by rw [canonClasses, List.nodup_mergeSort]; exact f1_nodup_eraseDups _ _ le_rfl
      calc (canonClasses (rel c x)).length = (canonClasses (rel c x)).toFinset.card := (List.toFinset_card_of_nodup hndC).symm
        _ = P.1.card := by
          refine Finset.card_bij (fun B _ => (B.map π).toFinset) (fun B hB => ?_) ?_ ?_
          · obtain ⟨u, -, rfl⟩ := (by simpa [canonClasses, List.mem_mergeSort, List.mem_eraseDups] using List.mem_toFinset.1 hB); obtain ⟨Bu, hBu, huB⟩ := hex_B u; convert hBu using 1; ext z; simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_finRange, true_and, hrel_iff]; exact ⟨fun ⟨w, ⟨B', hB', h1', h2'⟩, hyw⟩ => (by subst hyw; have hbeq : Bu = B' := (by by_contra hne; exact Finset.disjoint_left.1 (hdisjP _ hBu _ hB' hne) huB h1'); exact hbeq ▸ h2'), fun hz => ⟨π.symm z, ⟨Bu, hBu, huB, (by change π (π.symm z) ∈ Bu; rw [π.apply_symm_apply]; exact hz)⟩, π.apply_symm_apply z⟩⟩
          · intro B₁ hB1 B₂ hB2 heq; obtain ⟨u₁, -, rfl⟩ := (by simpa [canonClasses, List.mem_mergeSort, List.mem_eraseDups] using List.mem_toFinset.1 hB1); obtain ⟨u₂, -, rfl⟩ := (by simpa [canonClasses, List.mem_mergeSort, List.mem_eraseDups] using List.mem_toFinset.1 hB2); refine List.filter_congr fun w _ => Bool.eq_iff_iff.2 ?_; have hmem1 : ∀ z, z ∈ ((List.finRange _).filter fun w => rel c x u₁ w).map π ↔ ∃ B' ∈ P.1, π u₁ ∈ B' ∧ z ∈ B' := fun z => ⟨fun hz => (by obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz; exact (hrel_iff c x u₁ w).1 (List.mem_filter.1 hw).2), fun ⟨B', hB', h1, h2⟩ => List.mem_map.2 ⟨π.symm z, List.mem_filter.2 ⟨List.mem_finRange _, (hrel_iff _ _ _ _).2 ⟨B', hB', h1, (by change π (π.symm z) ∈ B'; rw [π.apply_symm_apply]; exact h2)⟩⟩, π.apply_symm_apply z⟩⟩; obtain ⟨B', hB', hu1, hu2⟩ := (hmem1 (π u₂)).1 (List.mem_toFinset.1 (heq ▸ List.mem_toFinset.2 (List.mem_map.2 ⟨u₂, List.mem_filter.2 ⟨List.mem_finRange _, hrefl u₂⟩, rfl⟩))); rw [hrel_iff, hrel_iff]; exact ⟨fun ⟨B'', hB'', h1', hw'⟩ => ⟨B', hB', hu2, (by by_contra hne; exact Finset.disjoint_left.1 (hdisjP _ hB'' _ hB' hne) h1' hu1 : B'' = B') ▸ hw'⟩, fun ⟨B'', hB'', h2', hw'⟩ => ⟨B', hB', hu1, (by by_contra hne; exact Finset.disjoint_left.1 (hdisjP _ hB'' _ hB' hne) h2' hu2 : B'' = B') ▸ hw'⟩⟩
          · intro Bu hBu; obtain ⟨z, hz⟩ := Finset.card_pos.1 (by rw [P.2.2.1 Bu hBu]; omega); refine ⟨(List.finRange (a_p * b_p)).filter fun w => rel c x (π.symm z) w, List.mem_toFinset.2 (by rw [canonClasses, List.mem_mergeSort, List.mem_eraseDups, List.mem_map]; exact ⟨π.symm z, List.mem_finRange _, rfl⟩), by ext w; simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_finRange, true_and, hrel_iff]; exact ⟨fun ⟨y, ⟨B', hB', h1', h2'⟩, hyw⟩ => (by subst hyw; change π (π.symm z) ∈ B' at h1'; rw [π.apply_symm_apply] at h1'; have hbeq : Bu = B' := (by by_contra hne; exact Finset.disjoint_left.1 (hdisjP _ hBu _ hB' hne) hz h1'); exact hbeq ▸ h2'), fun hw => ⟨π.symm w, ⟨Bu, hBu, (by change π (π.symm z) ∈ Bu; rw [π.apply_symm_apply]; exact hz), (by change π (π.symm w) ∈ Bu; rw [π.apply_symm_apply]; exact hw)⟩, π.apply_symm_apply w⟩⟩⟩
        _ = b_p := P.2.1
    refine ⟨⟨⟨⟨hrefl, fun u v => ?_⟩, fun u v w => ?_⟩, hcc_len⟩, fun B hB => hblk_card B hB⟩
    · by_cases h12 : rel c x u v = true
      · exact Or.inr (hsymm u v h12)
      · exact Or.inl (Bool.eq_false_iff.2 h12)
    · by_cases h13 : (rel c x u v && rel c x v w) = true
      · rw [Bool.and_eq_true] at h13; exact Or.inr (htrans u v w h13.1 h13.2)
      · exact Or.inl (Bool.eq_false_iff.2 h13)
  have hchk_all : ((List.finRange cand.l).all fun c => ((List.finRange cand.m).all fun x => isEquivPartitionAB (rel c x) a_p b_p) && ((List.finRange cand.m).map fun x => canonClasses (rel c x)).Nodup) = true := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true]
    refine fun c => ⟨fun x => hrel_eq c x, decide_eq_true (List.nodup_map_iff_inj_on (List.nodup_finRange _) |>.2 fun x₁ _ x₂ _ he => ?_)⟩
    have heq_rel : ∀ j₁ j₂, rel c x₁ j₁ j₂ = rel c x₂ j₁ j₂ := fun j₁ j₂ => Bool.eq_iff_iff.2 (by
      have hv1 := hrel_eq c x₁; have hv2 := hrel_eq c x₂
      simp only [isEquivPartitionAB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true'] at hv1 hv2
      have hr1 : ∀ u v, rel c x₁ u v = true → rel c x₁ v u = true := fun u v h => (hv1.1.1.1.2 u v).resolve_left (by simp [h])
      have ht1 : ∀ u v w, rel c x₁ u v = true → rel c x₁ v w = true → rel c x₁ u w = true := fun u v w h1 h2 => (hv1.1.1.2 u v w).resolve_left (by simp [h1, h2])
      have hr2 : ∀ u v, rel c x₂ u v = true → rel c x₂ v u = true := fun u v h => (hv2.1.1.1.2 u v).resolve_left (by simp [h])
      have ht2 : ∀ u v w, rel c x₂ u v = true → rel c x₂ v w = true → rel c x₂ u w = true := fun u v w h1 h2 => (hv2.1.1.2 u v w).resolve_left (by simp [h1, h2])
      rw [← mem_canonClasses_iff _ hv1.1.1.1.1 hr1 ht1 j₁ j₂, he, mem_canonClasses_iff _ hv2.1.1.1.1 hr2 ht2 j₁ j₂])
    let πc : Fin (a_p * b_p) ≃ Fin d := (⟨Fin.cast hdc.symm, Fin.cast hdc, fun _ => Fin.ext rfl, fun _ => Fin.ext rfl⟩ : Fin (a_p * b_p) ≃ Fin dc).trans (blockPt c)
    have hPe := equivar_same_of_rel (by omega : 1 ≤ a_p) (P₁ := e₀ (((w_c c).left c)⁻¹ x₁)) (P₂ := e₀ (((w_c c).left c)⁻¹ x₂)) fun u v => by
      have h1 := hrel_iff c x₁ (πc.symm u) (πc.symm v); have h2 := hrel_iff c x₂ (πc.symm u) (πc.symm v)
      change rel c x₁ (πc.symm u) (πc.symm v) = true ↔ ∃ B ∈ (e₀ (((w_c c).left c)⁻¹ x₁)).1, πc (πc.symm u) ∈ B ∧ πc (πc.symm v) ∈ B at h1
      change rel c x₂ (πc.symm u) (πc.symm v) = true ↔ ∃ B ∈ (e₀ (((w_c c).left c)⁻¹ x₂)).1, πc (πc.symm u) ∈ B ∧ πc (πc.symm v) ∈ B at h2
      simp only [Equiv.apply_symm_apply] at h1 h2; rw [← h1, heq_rel, h2]
    exact ((w_c c).left c).symm.injective (e₀.injective hPe)
  have hcard_fac : dc.factorial = cand.m * (a_p.factorial ^ b_p * b_p.factorial) := by rw [hdc]; have hc := card_equipartition_mul (by omega : 1 ≤ a_p) (by omega : 1 ≤ b_p); rw [Nat.card_congr e₀.symm, Nat.card_eq_fintype_card, Fintype.card_fin] at hc; exact hc.symm
  cases hfs : (((List.range (dc + 1)).flatMap fun a => (List.range (dc + 1)).map fun b => (a, b)).findSome? fun p : ℕ × ℕ =>
    if h : 3 ≤ p.1 ∧ 2 ≤ p.2 ∧ p.1 * p.2 = dc ∧ dc.factorial = cand.m * (p.1.factorial ^ p.2 * p.2.factorial) then
      let rel : Fin cand.l → Fin cand.m → Fin (p.1 * p.2) → Fin (p.1 * p.2) → Bool := fun c x j₁ j₂ => (j₁ == j₂) || decide ((c, x, Fin.cast h.2.2.1 j₁, Fin.cast h.2.2.1 j₂) ∈ O₁)
      if (List.finRange cand.l).all fun c => ((List.finRange cand.m).all fun x => isEquivPartitionAB (rel c x) p.1 p.2) && ((List.finRange cand.m).map fun x => canonClasses (rel c x)).Nodup
      then (some ⟨st, p.1, p.2, h.1, h.2.1, O_at, parts_at, fun c => (hdc_eq c).trans h.2.2.1.symm, rel⟩ : Option (F1CompData n cand)) else none
    else none) with
  | some fc => exact ⟨fc, hfs⟩
  | none =>
    exfalso
    have hmemp : (a_p, b_p) ∈ (List.range (dc + 1)).flatMap fun a => (List.range (dc + 1)).map fun b => (a, b) := List.mem_flatMap.2 ⟨a_p, List.mem_range.2 (by rw [hdc]; nlinarith), List.mem_map.2 ⟨b_p, List.mem_range.2 (by rw [hdc]; nlinarith), rfl⟩⟩
    have hnone := List.findSome?_eq_none_iff.1 hfs (a_p, b_p) hmemp
    dsimp only at hnone; rw [dite_eq_left ⟨ha, hb, hdc.symm, hcard_fac⟩, ite_eq_left hchk_all] at hnone
    exact absurd hnone (by simp)

private theorem paF1_complete_hP_ne {a_p b_p : ℕ} (ha : 3 ≤ a_p) (hb : 2 ≤ b_p) :
    let d := a_p * b_p; let P₀ := baseEquipartitionAB a_p b_p (by omega) (by omega)
    let x₀ : Fin d := ⟨0, by dsimp [d]; nlinarith⟩; let y₁ : Fin d := ⟨a_p, by dsimp [d]; nlinarith⟩; let y₂ : Fin d := ⟨a_p + 1, by dsimp [d]; nlinarith⟩
    let P₁ := partAct (Equiv.swap x₀ y₁) P₀; let P₂ := partAct (Equiv.swap x₀ y₂) P₀
    P₀ ≠ P₁ ∧ P₀ ≠ P₂ ∧ P₁ ≠ P₂ := by
  intro d P₀ x₀ y₁ y₂ P₁ P₂
  have h1d_lt : 1 < d := by dsimp [d]; nlinarith
  have hval_1 : (⟨1, h1d_lt⟩ : Fin d).1 = 1 := rfl
  have hs0 : ∀ u v : Fin d, (∃ B ∈ P₀.1, u ∈ B ∧ v ∈ B) ↔ u.1 / a_p = v.1 / a_p := fun u v => ⟨fun ⟨_, hB, hu, hv⟩ => by obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hB; simp only [Finset.mem_filter] at hu hv; exact hu.2.trans hv.2.symm, fun huv => ⟨_, Finset.mem_image.2 ⟨⟨u.1 / a_p, Nat.div_lt_of_lt_mul (by dsimp [d] at u; exact u.2)⟩, Finset.mem_univ _, rfl⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, huv.symm⟩⟩⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 : (∃ B ∈ P₀.1, x₀ ∈ B ∧ ⟨1, h1d_lt⟩ ∈ B) := (hs0 _ _).2 (by simp [x₀, Nat.div_eq_of_lt (by omega : 1 < a_p)])
    have h2 : ¬ (∃ B ∈ P₁.1, x₀ ∈ B ∧ ⟨1, h1d_lt⟩ ∈ B) := fun ⟨B, hB, hx, h1'⟩ => by
      change B ∈ (partAct (Equiv.swap x₀ y₁) P₀).1 at hB; rw [partAct_swap_mem_iff] at hB
      obtain ⟨B', hB', rfl⟩ := hB; obtain ⟨u, hu, hue⟩ := Finset.mem_map.1 hx; obtain ⟨v, hv, hve⟩ := Finset.mem_map.1 h1'
      have hdiv := (hs0 u v).1 ⟨B', hB', hu, hv⟩
      have hu' : u = y₁ := (Equiv.swap x₀ y₁).injective (hue.trans (Equiv.swap_apply_right x₀ y₁).symm)
      have hv' : v = ⟨1, h1d_lt⟩ := (Equiv.swap x₀ y₁).injective (hve.trans (Equiv.swap_apply_of_ne_of_ne (by simp [x₀, Fin.ext_iff]) (by simp [y₁, Fin.ext_iff]; omega)).symm)
      have h1div : (⟨1, h1d_lt⟩ : Fin d).1 / a_p = 0 := by rw [hval_1]; exact Nat.div_eq_of_lt (by omega)
      have hy1div : y₁.1 / a_p = 1 := by change a_p / a_p = 1; exact Nat.div_self (by omega)
      rw [hu', hv', hy1div, h1div] at hdiv; omega
    rw [← h] at h2; exact h2 h1
  · have h1 : (∃ B ∈ P₀.1, x₀ ∈ B ∧ ⟨1, h1d_lt⟩ ∈ B) := (hs0 _ _).2 (by simp [x₀, Nat.div_eq_of_lt (by omega : 1 < a_p)])
    have h2 : ¬ (∃ B ∈ P₂.1, x₀ ∈ B ∧ ⟨1, h1d_lt⟩ ∈ B) := fun ⟨B, hB, hx, h1'⟩ => by
      change B ∈ (partAct (Equiv.swap x₀ y₂) P₀).1 at hB; rw [partAct_swap_mem_iff] at hB
      obtain ⟨B', hB', rfl⟩ := hB; obtain ⟨u, hu, hue⟩ := Finset.mem_map.1 hx; obtain ⟨v, hv, hve⟩ := Finset.mem_map.1 h1'
      have hdiv := (hs0 u v).1 ⟨B', hB', hu, hv⟩
      have hu' : u = y₂ := (Equiv.swap x₀ y₂).injective (hue.trans (Equiv.swap_apply_right x₀ y₂).symm)
      have hv' : v = ⟨1, h1d_lt⟩ := (Equiv.swap x₀ y₂).injective (hve.trans (Equiv.swap_apply_of_ne_of_ne (by simp [x₀, Fin.ext_iff]) (by simp [y₂, Fin.ext_iff]; omega)).symm)
      have h1div : (⟨1, h1d_lt⟩ : Fin d).1 / a_p = 0 := by rw [hval_1]; exact Nat.div_eq_of_lt (by omega)
      have hy2div : y₂.1 / a_p = 1 := by
        change (a_p + 1) / a_p = 1
        rw [show a_p + 1 = 1 + 1 * a_p by omega, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
      rw [hu', hv', hy2div, h1div] at hdiv; omega
    rw [← h] at h2; exact h2 h1
  · have hy21 : y₂.1 / a_p = y₁.1 / a_p := by
      simp only [y₁, y₂]; rw [show a_p + 1 = 1 + 1 * a_p by omega, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.div_self (by omega)]
    obtain ⟨B₀, hB₀, hy2B, hy1B⟩ := (hs0 y₂ y₁).2 hy21
    have h2 : ∃ B ∈ P₂.1, x₀ ∈ B ∧ y₁ ∈ B := by
      dsimp only [P₂]
      refine ⟨B₀.map (Equiv.swap x₀ y₂).toEmbedding, (partAct_swap_mem_iff P₀ (Equiv.swap x₀ y₂) _).2 ⟨B₀, hB₀, rfl⟩, Finset.mem_map.2 ⟨y₂, hy2B, Equiv.swap_apply_right _ _⟩, Finset.mem_map.2 ⟨y₁, hy1B, Equiv.swap_apply_of_ne_of_ne (by simp [x₀, y₁, Fin.ext_iff]; omega) (by simp [y₁, y₂, Fin.ext_iff])⟩⟩
    rw [← h] at h2; obtain ⟨B, hB, hx, hy⟩ := h2; dsimp only [P₁] at hB; rw [partAct_swap_mem_iff (P := P₀)] at hB
    obtain ⟨B', hB', rfl⟩ := hB; obtain ⟨u, hu, hue⟩ := Finset.mem_map.1 hx; obtain ⟨v, hv, hve⟩ := Finset.mem_map.1 hy
    have hdiv := (hs0 u v).1 ⟨B', hB', hu, hv⟩
    have hu' : u = y₁ := (Equiv.swap x₀ y₁).injective (hue.trans (Equiv.swap_apply_right x₀ y₁).symm)
    have hv' : v = x₀ := (Equiv.swap x₀ y₁).injective (hve.trans (Equiv.swap_apply_left x₀ y₁).symm)
    rw [hu', hv'] at hdiv; simp [x₀, y₁, Nat.div_self (by omega : 0 < a_p)] at hdiv

private theorem paF1_complete_finish {O : GOracle} {f : ℤ[X]} {a : List (ℚ × ℚ)} (hdeg : 0 < f.natDegree)
    {cand : CartProdCand f.natDegree} {st : SliceTowerData f.natDegree cand}
    (hst_r : (buildSliceTowerP f a cand).run O = some st)
    (hcut : (sliceLandauCompP f a cand st ⟨0, by have := cand.hl; omega⟩ (cand.m ^ 8)).run O = none)
    {lam₀' : ℕ} {R₃ : ℤ[X]} {b₃ : List (ℚ × ℚ)}
    (hres3 : (firstSomeLabResP f a (coordTupleEnum cand.l cand.m 3).length ((coordTupleEnum cand.l cand.m 3).length * 4 * (f.natDegree + 1) + 1) ((List.range ((coordTupleEnum cand.l cand.m 3).length ^ 2 * 3 + 1)).map (· + 1)) (fun lam idx => coordTupleSLP cand st.tower.c₀ 3 lam ((coordTupleEnum cand.l cand.m 3).get idx))).run O = some (lam₀', R₃, b₃))
    {O_glob : List (Fin cand.l × (Fin 3 ↪ Fin cand.m))}
    (hO_cand : O_glob ∈ (filterFinOrbs (coordTupleEnum cand.l cand.m 3).get (fun _ => true) id ((resFactorOrbitsP R₃ b₃ (coordTupleEnum cand.l cand.m 3).length).run O)).filter fun O_glob => let d0 := (f1SliceFilter (cand := cand) O_glob ⟨0, by have := cand.hl; omega⟩).length; 8 ≤ d0 && (List.finRange cand.l).all fun c => (f1SliceFilter (cand := cand) O_glob c).length == d0)
    (hN2_ne : (f1PairEnum cand O_glob).length ≠ 0)
    {pairOrbs : List (List (Fin cand.l × (Fin 3 ↪ Fin cand.m) × (Fin 3 ↪ Fin cand.m)))}
    (hpair : (firstSomeOrbitsFilterP f a (f1PairEnum cand O_glob).length ((f1PairEnum cand O_glob).length * 7 * (f.natDegree + 1) + 1) ((List.range ((f1PairEnum cand O_glob).length ^ 2 * 6 + 1)).map (· + 1)) (fun lam idx => f1PairSLP cand st.tower.c₀ lam ((f1PairEnum cand O_glob).get idx)) (f1PairEnum cand O_glob).get (fun _ => true) id).run O = some pairOrbs)
    {blk : List (Fin cand.l × (Fin 3 ↪ Fin cand.m) × (Fin 3 ↪ Fin cand.m))} (hblk_mem : blk ∈ pairOrbs)
    {dc : ℕ}
    (hhd_chk : ¬ !((8 ≤ (f1PartsAt O_glob (graphComponents (f1GraphOfPairOrb cand O_glob blk)) ⟨0, by have := cand.hl; omega⟩).length ∧ (f1PartsAt O_glob (graphComponents (f1GraphOfPairOrb cand O_glob blk)) ⟨0, by have := cand.hl; omega⟩).length ≤ Nat.sqrt (2 * cand.m) ∧ (List.finRange cand.l).all (fun c => decide ((f1PartsAt O_glob (graphComponents (f1GraphOfPairOrb cand O_glob blk)) c).length = (f1PartsAt O_glob (graphComponents (f1GraphOfPairOrb cand O_glob blk)) ⟨0, by have := cand.hl; omega⟩).length) && validBlockPartsB (f1SliceFilter (cand := cand) O_glob c) (f1PartsAt O_glob (graphComponents (f1GraphOfPairOrb cand O_glob blk)) c)))))
    (hdc_eq : ∀ c, (f1PartsAt O_glob (graphComponents (f1GraphOfPairOrb cand O_glob blk)) c).length = (f1PartsAt O_glob (graphComponents (f1GraphOfPairOrb cand O_glob blk)) ⟨0, by have := cand.hl; omega⟩).length)
    (hdc : (f1PartsAt O_glob (graphComponents (f1GraphOfPairOrb cand O_glob blk)) ⟨0, by have := cand.hl; omega⟩).length = dc)
    {c₁' : ℕ} {R_b : ℤ[X]} {b_b : List (ℚ × ℚ)}
    (hblkRes : (firstSomeLabResP f a ((List.finRange cand.l).flatMap fun c => (List.finRange dc).map fun j => (c, j)).length (((List.finRange cand.l).flatMap fun c => (List.finRange dc).map fun j => (c, j)).length * (O_glob.length * 4 + 1) * (f.natDegree + 1) + 1) ((((List.range (((List.finRange cand.l).flatMap fun c => (List.finRange dc).map fun j => (c, j)).length ^ 2 * (cand.m ^ 3 + 1) + 1))).map (· + 1))) (fun c₁ idx => let cj := ((List.finRange cand.l).flatMap fun c => (List.finRange dc).map fun j => (c, j)).get idx; (f1BlockSymFiberE cand st.tower.c₀ lam₀' c₁ cj.1 ((f1PartsAt O_glob (graphComponents (f1GraphOfPairOrb cand O_glob blk)) cj.1).get (Fin.cast (hdc_eq cj.1 |>.trans hdc).symm cj.2))).toSLP)).run O = some (c₁', R_b, b_b))
    {tripOrbs : List (List (Fin cand.l × Fin cand.m × Fin dc × Fin dc))}
    (htrip : (firstSomeOrbitsFilterP f a ((List.finRange cand.l).flatMap fun c => (List.finRange cand.m).flatMap fun x => (List.finRange dc).flatMap fun j₁ => (List.finRange dc).map fun j₂ => (c, x, j₁, j₂)).length (((List.finRange cand.l).flatMap fun c => (List.finRange cand.m).flatMap fun x => (List.finRange dc).flatMap fun j₁ => (List.finRange dc).map fun j₂ => (c, x, j₁, j₂)).length * (O_glob.length * 4 + 2) * (f.natDegree + 1) + 1) ((List.range (((List.finRange cand.l).flatMap fun c => (List.finRange cand.m).flatMap fun x => (List.finRange dc).flatMap fun j₁ => (List.finRange dc).map fun j₂ => (c, x, j₁, j₂)).length ^ 2 * 3 + 1)).map (· + 1)) (fun lam idx => f1TripSLP cand st.tower.c₀ lam₀' c₁' (f1PartsAt O_glob (graphComponents (f1GraphOfPairOrb cand O_glob blk))) dc lam (fun c => hdc_eq c |>.trans hdc) (((List.finRange cand.l).flatMap fun c => (List.finRange cand.m).flatMap fun x => (List.finRange dc).flatMap fun j₁ => (List.finRange dc).map fun j₂ => (c, x, j₁, j₂)).get idx)) ((List.finRange cand.l).flatMap fun c => (List.finRange cand.m).flatMap fun x => (List.finRange dc).flatMap fun j₁ => (List.finRange dc).map fun j₂ => (c, x, j₁, j₂)).get (fun _ => true) id).run O = some tripOrbs)
    {O₁ : List (Fin cand.l × Fin cand.m × Fin dc × Fin dc)} (hO1_mem : O₁ ∈ tripOrbs) {fc : F1CompData f.natDegree cand}
    (hfc : f1CheckParams cand st (f1SliceFilter (cand := cand) O_glob) (f1PartsAt O_glob (graphComponents (f1GraphOfPairOrb cand O_glob blk))) dc (fun c => hdc_eq c |>.trans hdc) O₁ = some fc) :
    ∃ fc', (paF1CompRecogP f a cand).run O = some fc' := by
  subst hdc
  let stepBlkAt : List (Fin cand.l × (Fin 3 ↪ Fin cand.m)) → List (Fin cand.l × (Fin 3 ↪ Fin cand.m) × (Fin 3 ↪ Fin cand.m)) → GProg (Option (F1CompData f.natDegree cand)) := fun O_glob blk => do
    let comps ← graphComponentsP (f1GraphOfPairOrb cand O_glob blk); let parts_at := f1PartsAt O_glob comps; let d := (parts_at ⟨0, by have := cand.hl; omega⟩).length
    if hd : !(8 ≤ d ∧ d ≤ Nat.sqrt (2 * cand.m) ∧ (List.finRange cand.l).all (fun c => decide ((parts_at c).length = d) && validBlockPartsB (f1SliceFilter (cand := cand) O_glob c) (parts_at c))) then pure none
    else have hd' : 8 ≤ d ∧ d ≤ Nat.sqrt (2 * cand.m) ∧ ∀ c : Fin cand.l, (parts_at c).length = d ∧ validBlockPartsB (f1SliceFilter (cand := cand) O_glob c) (parts_at c) = true := (by simpa using hd)
         have hd_eq : ∀ c, (parts_at c).length = d := fun c => (hd'.2.2 c).1
         let P_all := (List.finRange cand.l).flatMap fun c => (List.finRange d).map fun j => (c, j); let Np := P_all.length
         match ← firstSomeLabResP f a Np (Np * (O_glob.length * 4 + 1) * (f.natDegree + 1) + 1) ((List.range (Np ^ 2 * (cand.m ^ 3 + 1) + 1)).map (· + 1)) (fun c₁ idx => let cj := P_all.get idx; (f1BlockSymFiberE cand st.tower.c₀ lam₀' c₁ cj.1 ((parts_at cj.1).get (Fin.cast (hd_eq cj.1).symm cj.2))).toSLP) with
         | none => pure none
         | some (c₁, _, _) =>
           let T_all := (List.finRange cand.l).flatMap fun c => (List.finRange cand.m).flatMap fun x => (List.finRange d).flatMap fun j₁ => (List.finRange d).map fun j₂ => (c, x, j₁, j₂); let Nt := T_all.length
           match ← firstSomeOrbitsFilterP f a Nt (Nt * (O_glob.length * 4 + 2) * (f.natDegree + 1) + 1) ((List.range (Nt ^ 2 * 3 + 1)).map (· + 1)) (fun lam idx => f1TripSLP cand st.tower.c₀ lam₀' c₁ parts_at d lam hd_eq (T_all.get idx)) T_all.get (fun _ => true) id with
           | none => pure none
           | some tripOrbs => do stepsLinP (tripOrbs.length * (cand.l * cand.m * d * d + 1) + 1); pure (tripOrbs.findSome? fun O₁ => f1CheckParams cand st (f1SliceFilter (cand := cand) O_glob) parts_at d hd_eq O₁)
  let stepBlk : List (Fin cand.l × (Fin 3 ↪ Fin cand.m) × (Fin 3 ↪ Fin cand.m)) → GProg (Option (F1CompData f.natDegree cand)) := fun blk => stepBlkAt O_glob blk
  let stepO : List (Fin cand.l × (Fin 3 ↪ Fin cand.m)) → GProg (Option (F1CompData f.natDegree cand)) := fun O_glob => do
    let P_glob := f1PairEnum cand O_glob
    let N₂ := P_glob.length
    if N₂ == 0 then pure none else
    match ← firstSomeOrbitsFilterP f a N₂ (N₂ * 7 * (f.natDegree + 1) + 1) ((List.range (N₂ ^ 2 * 6 + 1)).map (· + 1)) (fun lam idx => f1PairSLP cand st.tower.c₀ lam (P_glob.get idx)) P_glob.get (fun _ => true) id with
    | none => pure none
    | some pairOrbs => firstSomeM (stepBlkAt O_glob) pairOrbs
  have hblk_some : ∃ fc₁, (stepBlk blk).run O = some fc₁ := by
    dsimp only [stepBlk, stepBlkAt]
    erw [Prog.run_bind, run_graphComponentsP]
    rw [dite_eq_right hhd_chk, Prog.run_bind, hblkRes]
    dsimp only
    rw [Prog.run_bind, htrip]
    dsimp only
    rw [Prog.run_bind, Prog.run_pure']
    cases hfs : tripOrbs.findSome? (fun O₁ => f1CheckParams cand st (f1SliceFilter (cand := cand) O_glob) (f1PartsAt O_glob (graphComponents (f1GraphOfPairOrb cand O_glob blk))) _ hdc_eq O₁) with
    | none =>
      exfalso
      have := List.findSome?_eq_none_iff.1 hfs O₁ hO1_mem
      rw [hfc] at this
      cases this
    | some fc₁ => exact ⟨fc₁, rfl⟩
  obtain ⟨_, hblk1⟩ := hblk_some; obtain ⟨fc2, hfc2⟩ := firstSomeM_isSome (O := O) (g := stepBlk) hblk_mem hblk1
  unfold paF1CompRecogP
  rw [ite_eq_right (by simp [hdeg]), Prog.run_bind, hst_r]
  dsimp only
  rw [Prog.run_bind, hcut]
  dsimp only
  rw [Prog.run_bind, hres3]
  dsimp only
  rw [Prog.run_bind]
  exact firstSomeM_isSome (O := O) hO_cand (b := fc2) (by
    change (stepO O_glob).run O = some fc2
    dsimp only [stepO]
    rw [ite_eq_right (by simp [hN2_ne]), Prog.run_bind, hpair]
    dsimp only
    simpa only [stepBlk, stepBlkAt] using hfc2)

private theorem paF1_complete_swap_u01_fix {a_p b_p : ℕ} (ha : 3 ≤ a_p) (hb : 2 ≤ b_p) {x₀ y₁ y₂ u₀ u₁ : Fin (a_p * b_p)}
    (hu01 : u₀ ≠ u₁) (hu_div : u₀.1 / a_p = u₁.1 / a_p) (hux : u₀ ≠ x₀) (hu1x : u₁ ≠ x₀) (huy1 : u₀ ≠ y₁) (hu1y1 : u₁ ≠ y₁) (huy2 : u₀ ≠ y₂) (hu1y2 : u₁ ≠ y₂) :
    let P₀ := baseEquipartitionAB a_p b_p (by omega) (by omega)
    let P₁ := partAct (Equiv.swap x₀ y₁) P₀; let P₂ := partAct (Equiv.swap x₀ y₂) P₀
    ∀ k : Fin 3, partAct (Equiv.swap u₀ u₁) (![P₀, P₁, P₂] k) = ![P₀, P₁, P₂] k := by
  intro P₀ P₁ P₂ k
  have hP0_sw : partAct (Equiv.swap u₀ u₁) P₀ = P₀ := Subtype.ext <| by
    ext B; rw [partAct_swap_mem_iff]; simp only [P₀, baseEquipartitionAB, Finset.mem_image, Finset.mem_univ, true_and]
    have hB : ∀ q : Fin b_p, ((Finset.univ : Finset (Fin (a_p * b_p))).filter fun z => z.1 / a_p = q.1).map (Equiv.swap u₀ u₁).toEmbedding = Finset.univ.filter fun z => z.1 / a_p = q.1 := fun q => by
      ext z; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rintro ⟨w, hw, rfl⟩
        by_cases h1 : w = u₀; · rw [h1, Equiv.swap_apply_left]; exact hu_div.symm.trans (h1 ▸ hw)
        · by_cases h2 : w = u₁; · rw [h2, Equiv.swap_apply_right]; exact hu_div.trans (h2 ▸ hw)
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hw
      · intro hz; refine ⟨Equiv.swap u₀ u₁ z, ?_, by simp⟩
        by_cases h1 : z = u₀; · rw [h1, Equiv.swap_apply_left]; exact hu_div.symm.trans (h1 ▸ hz)
        · by_cases h2 : z = u₁; · rw [h2, Equiv.swap_apply_right]; exact hu_div.trans (h2 ▸ hz)
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hz
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩; exact ⟨q, (hB q).symm⟩
    · rintro ⟨q, rfl⟩; exact ⟨_, ⟨q, rfl⟩, (hB q).symm⟩
  have hcomm : ∀ y, u₀ ≠ y → u₁ ≠ y → Equiv.swap u₀ u₁ * Equiv.swap x₀ y = Equiv.swap x₀ y * Equiv.swap u₀ u₁ := fun y hy0 hy1 => Perm.ext fun z => by
    by_cases h1 : z = x₀ <;> by_cases h2 : z = y <;> by_cases h3 : z = u₀ <;> by_cases h4 : z = u₁ <;> simp [Equiv.swap_apply_def, hux, hux.symm, hu1x, hu1x.symm, hy0, hy0.symm, hy1, hy1.symm, h1, h2, h3, h4]
  fin_cases k
  · exact hP0_sw
  · change partActHom a_p b_p (a_p * b_p) (Equiv.swap u₀ u₁) (partActHom a_p b_p (a_p * b_p) (Equiv.swap x₀ y₁) P₀) = P₁
    rw [← Perm.mul_apply, ← map_mul, hcomm y₁ huy1 hu1y1, map_mul, Perm.mul_apply]; change partAct (Equiv.swap x₀ y₁) (partAct (Equiv.swap u₀ u₁) P₀) = P₁; rw [hP0_sw]
  · change partActHom a_p b_p (a_p * b_p) (Equiv.swap u₀ u₁) (partActHom a_p b_p (a_p * b_p) (Equiv.swap x₀ y₂) P₀) = P₂
    rw [← Perm.mul_apply, ← map_mul, hcomm y₂ huy2 hu1y2, map_mul, Perm.mul_apply]; change partAct (Equiv.swap x₀ y₂) (partAct (Equiv.swap u₀ u₁) P₀) = P₂; rw [hP0_sw]

private theorem paF1_tuple_sep {f : ℤ[X]} {ℓ : Labelling f} {cand : CartProdCand f.natDegree} {c₀ : ℤ}
    (hinj : Function.Injective fun p : Fin cand.l × Fin cand.m => slpVal ℓ (coordFiberSLP cand c₀ p.1 p.2))
    (a b : Fin cand.l × (Fin 3 ↪ Fin cand.m)) (hne : a ≠ b) :
    ∃ j : Fin 3, slpVal ℓ (coordFiberSLP cand c₀ a.1 (a.2 j)) ≠ slpVal ℓ (coordFiberSLP cand c₀ b.1 (b.2 j)) := by
  by_contra hall
  push Not at hall
  have hj : ∀ j : Fin 3, (a.1, a.2 j) = (b.1, b.2 j) := fun j => hinj (hall j)
  exact hne (Prod.ext (Prod.mk.inj (hj 0)).1 (DFunLike.ext _ _ fun j => (Prod.mk.inj (hj j)).2))

private theorem paF1_right_eq_of_prodForm {m l : ℕ} (hm : 2 ≤ m) (π : Fin l → Perm (Fin m)) (w : Wr m l)
    (τ : Perm (Fin l)) (σ : Fin l → Perm (Fin m))
    (hf : ∀ (z : Fin l → Fin m) (i : Fin l),
      ((Equiv.piCongrRight fun k => (π k).symm).permCongr (vecHom m l w)) z (τ i) = σ i (z i)) (i : Fin l) :
    w.right i = τ i := by
  by_contra hne
  have hk : w.right⁻¹ (τ i) ≠ i := fun h => hne (by simpa using (congrArg w.right h).symm)
  let z0 : Fin l → Fin m := fun _ => ⟨0, by omega⟩
  let z1 : Fin l → Fin m := Function.update z0 i ⟨1, by omega⟩
  have hlhs : ((Equiv.piCongrRight fun k => (π k).symm).permCongr (vecHom m l w)) z0 (τ i) =
      ((Equiv.piCongrRight fun k => (π k).symm).permCongr (vecHom m l w)) z1 (τ i) := by
    have hk0 : z1 (w.right⁻¹ (τ i)) = z0 (w.right⁻¹ (τ i)) := Function.update_of_ne hk _ _
    have hk0' : z0 (w.right.symm (τ i)) = z1 (w.right.symm (τ i)) := hk0.symm
    simp [vecHom_apply, vecAct, hk0']
  have h01 := (σ i).injective ((hf z0 i).symm.trans (hlhs.trans (hf z1 i)))
  simp [z0, z1, Function.update_self] at h01

private theorem paF1_slice_right {f : ℤ[X]} {ℓ : Labelling f} {cand : CartProdCand f.natDegree}
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range) (π_c : Fin cand.l → Perm (Fin cand.m)) (c₀ c : Fin cand.l)
    (htr : ∃ g ∈ Subgroup.map (cand.coordVecEquiv.trans (Equiv.piCongrRight fun c => (π_c c).symm)).permCongrHom.toMonoidHom (GalLab f ℓ),
      ∃ (τ : Perm (Fin cand.l)) (σ : Fin cand.l → Perm (Fin cand.m)), (∀ z l, g z (τ l) = σ l (z l)) ∧ τ c₀ = c) :
    ∃ w : Wr cand.m cand.l, cand.wrToPerm w ∈ GalLab f ℓ ∧ w.right c₀ = c := by
  obtain ⟨_, ⟨g, hg, rfl⟩, τ, σ, hf, hτ⟩ := htr
  obtain ⟨w, rfl⟩ := hle hg
  refine ⟨w, hg, ?_⟩
  rw [← hτ]
  have hconj : (cand.coordVecEquiv.trans (Equiv.piCongrRight fun c => (π_c c).symm)).permCongr (cand.wrToPerm w) =
      (Equiv.piCongrRight fun k => (π_c k).symm).permCongr (vecHom cand.m cand.l w) := by
    refine Equiv.ext fun z => ?_
    simp [CartProdCand.wrToPerm, Equiv.permCongr_apply]
  exact paF1_right_eq_of_prodForm cand.hm π_c w τ σ (fun z i => by rw [← hconj]; exact hf z i) c₀

private theorem paF1_pair_sep {f : ℤ[X]} {ℓ : Labelling f} {cand : CartProdCand f.natDegree} {c₀ : ℤ}
    (hinj : Function.Injective fun p : Fin cand.l × Fin cand.m => slpVal ℓ (coordFiberSLP cand c₀ p.1 p.2))
    (a b : Fin cand.l × (Fin 3 ↪ Fin cand.m) × (Fin 3 ↪ Fin cand.m)) (hne : a ≠ b) :
    ∃ j : Fin 6, slpVal ℓ (coordFiberSLP cand c₀ a.1 (if h : j.1 < 3 then a.2.1 ⟨j.1, h⟩ else a.2.2 ⟨j.1 - 3, by omega⟩)) ≠
      slpVal ℓ (coordFiberSLP cand c₀ b.1 (if h : j.1 < 3 then b.2.1 ⟨j.1, h⟩ else b.2.2 ⟨j.1 - 3, by omega⟩)) := by
  by_contra hall
  push Not at hall
  have h1 : ∀ j : Fin 3, (a.1, a.2.1 j) = (b.1, b.2.1 j) := fun j => by
    have h := hall ⟨j.1, by omega⟩
    simp only [j.2, dite_true] at h
    exact hinj h
  have h2 : ∀ j : Fin 3, (a.1, a.2.2 j) = (b.1, b.2.2 j) := fun j => by
    have h := hall ⟨j.1 + 3, by omega⟩
    simp only [show ¬ j.1 + 3 < 3 by omega, dif_neg, not_false_eq_true, Nat.add_sub_cancel] at h
    exact hinj h
  exact hne (Prod.ext (Prod.mk.inj (h1 0)).1 (Prod.ext (DFunLike.ext _ _ fun j => (Prod.mk.inj (h1 j)).2)
    (DFunLike.ext _ _ fun j => (Prod.mk.inj (h2 j)).2)))

private theorem paF1_exists_gx {d : ℕ} (hd : 3 ≤ d) (x₀ : Fin d) (h0 : x₀.1 = 0) :
    ∃ gx : Fin d → Perm (Fin d), (∀ x, gx x ∈ alternatingGroup (Fin d)) ∧ ∀ x, gx x x₀ = x := by
  let u₁ : Fin d := ⟨1, by omega⟩
  let u₂ : Fin d := ⟨2, by omega⟩
  let zz : Fin d → Fin d := fun x => if x = u₁ then u₂ else u₁
  have hzz : ∀ x, x ≠ x₀ → x₀ ≠ x ∧ x₀ ≠ zz x ∧ x ≠ zz x := by
    intro x hx
    refine ⟨Ne.symm hx, ?_, ?_⟩
    · dsimp only [zz]; split_ifs <;> simp [Fin.ext_iff, h0, u₁, u₂]
    · dsimp only [zz]
      split_ifs with h
      · rw [h]; simp [Fin.ext_iff, u₁, u₂]
      · exact h
  refine ⟨fun x => if x = x₀ then 1 else List.formPerm [x₀, x, zz x], fun x => ?_, fun x => ?_⟩
  · by_cases hx : x = x₀
    · simp only [hx, ↓reduceIte]; exact Subgroup.one_mem _
    · simp only [hx, ↓reduceIte]
      obtain ⟨h1, h2, h3⟩ := hzz x hx
      exact (isThreeCycle_formPerm h1 h2 h3).mem_alternatingGroup
  · by_cases hx : x = x₀
    · simp only [hx, ↓reduceIte]; rfl
    · simp only [hx, ↓reduceIte]
      obtain ⟨h1, h2, h3⟩ := hzz x hx
      simp [List.formPerm_cons_cons, List.formPerm_singleton, Equiv.swap_apply_def, h1, h2]

private theorem paF1_orbsFilter_run {α γ β : Type} {f : ℤ[X]} {a : List (ℚ × ℚ)} {N sb : ℕ} {cands : List α}
    {E : α → Fin N → SLP f.natDegree} (elem : Fin N → γ) (keep : γ → Bool) (proj : γ → β) {O : GOracle}
    {lam : α} {R : ℤ[X]} {b : List (ℚ × ℚ)}
    (h : (firstSomeLabResP f a N sb cands E).run O = some (lam, R, b)) :
    (firstSomeOrbitsFilterP f a N sb cands E elem keep proj).run O =
      some (filterFinOrbs elem keep proj ((resFactorOrbitsP R b N).run O)) := by
  unfold firstSomeOrbitsFilterP
  simp [h]

private theorem paF1_graph_adj_iff {n : ℕ} {cand : CartProdCand n} (O : List (Fin cand.l × (Fin 3 ↪ Fin cand.m)))
    (blk : List (Fin cand.l × (Fin 3 ↪ Fin cand.m) × (Fin 3 ↪ Fin cand.m))) (i j : Fin O.length) :
    (f1GraphOfPairOrb cand O blk).toGraph.Adj i j ↔
      i ≠ j ∧ (O.get i).1 = (O.get j).1 ∧
        (((O.get i).1, (O.get i).2, (O.get j).2) ∈ blk ∨ ((O.get i).1, (O.get j).2, (O.get i).2) ∈ blk) := by
  show (i ≠ j ∧ _) ↔ _
  simp only [f1GraphOfPairOrb, decide_eq_true_eq]
  constructor
  · rintro ⟨hij, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨hij, h1, h2⟩
    · rw [h1] at h2
      exact ⟨hij, h1.symm, h2.symm⟩
  · rintro ⟨hij, h1, h2⟩
    exact ⟨hij, Or.inl ⟨h1, h2⟩⟩

private theorem f1PartsAt_mem_iff {n : ℕ} {cand : CartProdCand n} (O : List (Fin cand.l × (Fin 3 ↪ Fin cand.m)))
    (comps : List (List (Fin O.length))) (c : Fin cand.l) (B : List (Fin 3 ↪ Fin cand.m)) :
    B ∈ f1PartsAt O comps c ↔ ∃ C ∈ comps, ∃ idx, C.head? = some idx ∧ (O.get idx).1 = c ∧
      C.map (fun j => (O.get j).2) = B := by
  unfold f1PartsAt
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨C, hC, h⟩
    cases hh : C.head? with
    | none => rw [hh] at h; cases h
    | some idx =>
      rw [hh] at h
      by_cases hc : (O.get idx).1 = c
      · simp only [hc, beq_self_eq_true, ↓reduceIte] at h
        exact ⟨C, hC, idx, hh, hc, Option.some.inj h⟩
      · simp only [beq_iff_eq, hc, ↓reduceIte] at h
        cases h
  · rintro ⟨C, hC, idx, hh, hc, rfl⟩
    refine ⟨C, hC, ?_⟩
    rw [hh]
    simp only [beq_iff_eq, hc, ↓reduceIte]

private theorem paF1_graphComponents_nodup (Γ : GraphData) : (graphComponents Γ).Nodup := by
  rw [graphComponents_eq]
  refine List.Nodup.map_on (fun i hi j hj h => ?_) ?_
  · have hi' := (mem_compReps_iff Γ i).1 hi
    have hj' := (mem_compReps_iff Γ j).1 hj
    have hjmem : j ∈ compBlock Γ i := by
      rw [h]; exact (mem_compBlock_iff Γ j j).2 (SimpleGraph.Reachable.refl j)
    have hreach := (mem_compBlock_iff Γ i j).1 hjmem
    exact Fin.ext (le_antisymm (hi' j hreach) (hj' i hreach.symm))
  · exact (List.nodup_finRange _).filter _

private theorem paF1_nodup_filterMap {α β : Type} (f : α → Option β) (l : List α) (hl : l.Nodup)
    (hinj : ∀ a ∈ l, ∀ a' ∈ l, ∀ b, f a = some b → f a' = some b → a = a') : (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have ih' := ih hl.2 (fun x hx y hy b => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) b)
    rw [List.filterMap_cons]
    cases hfa : f a with
    | none => simpa using ih'
    | some b =>
      refine List.nodup_cons.2 ⟨fun hb => ?_, ih'⟩
      obtain ⟨a', ha', hfa'⟩ := List.mem_filterMap.1 hb
      have := hinj a (List.mem_cons_self ..) a' (List.mem_cons_of_mem _ ha') b hfa hfa'
      exact hl.1 (this ▸ ha')

private theorem paF1_partsAt_nodup {n : ℕ} {cand : CartProdCand n} (O : List (Fin cand.l × (Fin 3 ↪ Fin cand.m)))
    (hO : O.Nodup) (blk : List (Fin cand.l × (Fin 3 ↪ Fin cand.m) × (Fin 3 ↪ Fin cand.m))) (c : Fin cand.l) :
    (f1PartsAt O (graphComponents (f1GraphOfPairOrb cand O blk)) c).Nodup := by
  unfold f1PartsAt
  refine paF1_nodup_filterMap _ _ (paF1_graphComponents_nodup _) ?_
  intro C₁ hC₁ C₂ hC₂ B h1 h2
  cases hh1 : C₁.head? with
  | none => rw [hh1] at h1; cases h1
  | some idx1 =>
    cases hh2 : C₂.head? with
    | none => rw [hh2] at h2; cases h2
    | some idx2 =>
      rw [hh1] at h1
      rw [hh2] at h2
      by_cases hc1 : (O.get idx1).1 = c
      · by_cases hc2 : (O.get idx2).1 = c
        · simp only [beq_iff_eq, hc1, hc2, ↓reduceIte] at h1 h2
          have hB := (Option.some.inj h1).trans (Option.some.inj h2).symm
          obtain ⟨x1, rest1, rfl⟩ : ∃ x1 rest1, C₁ = x1 :: rest1 := by
            cases C₁ with
            | nil => simp at hh1
            | cons x r => exact ⟨x, r, rfl⟩
          obtain ⟨x2, rest2, rfl⟩ : ∃ x2 rest2, C₂ = x2 :: rest2 := by
            cases C₂ with
            | nil => simp at hh2
            | cons x r => exact ⟨x, r, rfl⟩
          simp only [List.head?_cons, Option.some.injEq] at hh1 hh2
          subst hh1; subst hh2
          simp only [List.map_cons, List.cons.injEq] at hB
          have hxy : O.get x1 = O.get x2 := Prod.ext (hc1.trans hc2.symm) hB.1
          have hxy' : x1 = x2 := hO.get_inj_iff.1 hxy
          subst hxy'
          exact graphComponents_disjoint _ _ hC₁ _ hC₂ x1 (List.mem_cons_self ..) (List.mem_cons_self ..)
        · simp only [beq_iff_eq, hc2, ↓reduceIte] at h2; cases h2
      · simp only [beq_iff_eq, hc1, ↓reduceIte] at h1; cases h1

private theorem paF1_complete_reach_iff {f : ℤ[X]} {ℓ : Labelling f} (cand : CartProdCand f.natDegree)
    (c₀ : Fin cand.l)
    (O_glob : List (Fin cand.l × (Fin 3 ↪ Fin cand.m))) (hO_nd : O_glob.Nodup)
    (blk : List (Fin cand.l × (Fin 3 ↪ Fin cand.m) × (Fin 3 ↪ Fin cand.m)))
    {a_p b_p : ℕ} (ha : 3 ≤ a_p) (hb : 2 ≤ b_p) (e₀ : Fin cand.m ≃ Equipartition a_p b_p (a_p * b_p))
    {x₀ y₁ y₂ u₀ u₁ : Fin (a_p * b_p)} (ω₀ : Fin 3 ↪ Fin cand.m)
    (toH₀ : Perm (Fin (a_p * b_p)) →* Perm (Fin cand.m))
    (htoH₀_e : ∀ g, permCongrHom e₀ (toH₀ g) = partActHom a_p b_p (a_p * b_p) g)
    (htoH₀_mem : ∀ g ∈ alternatingGroup (Fin (a_p * b_p)), toH₀ g ∈ PhaseA_TW_HC_CD.coordCompGroup cand (GalLab f ℓ) c₀)
    (hperm_of_H0 : ∀ σ ∈ PhaseA_TW_HC_CD.coordCompGroup cand (GalLab f ℓ) c₀, ∃! g : Perm (Fin (a_p * b_p)),
      partActHom a_p b_p (a_p * b_p) g = permCongrHom e₀ σ)
    (hω_app : ∀ i : Fin 3, e₀ (ω₀ i) = ![baseEquipartitionAB a_p b_p (by omega) (by omega),
      partAct (Equiv.swap x₀ y₁) (baseEquipartitionAB a_p b_p (by omega) (by omega)),
      partAct (Equiv.swap x₀ y₂) (baseEquipartitionAB a_p b_p (by omega) (by omega))] i)
    (hσ_of_g : ∀ g (i : Fin 3), e₀ (toH₀ g (ω₀ i)) = partAct g (![baseEquipartitionAB a_p b_p (by omega) (by omega),
      partAct (Equiv.swap x₀ y₁) (baseEquipartitionAB a_p b_p (by omega) (by omega)),
      partAct (Equiv.swap x₀ y₂) (baseEquipartitionAB a_p b_p (by omega) (by omega))] i))
    (hstab_g : ∀ g, ω₀.trans (toH₀ g).toEmbedding = ω₀ → g x₀ = x₀)
    (w_c : Fin cand.l → Wr cand.m cand.l) (hw_c : ∀ c, cand.wrToPerm (w_c c) ∈ GalLab f ℓ)
    (hwc_r : ∀ c, (w_c c).right c₀ = c) (hsymm_c : ∀ c, (w_c c).right.symm c = c₀)
    (σ₀ h_m : Perm (Fin (a_p * b_p)))
    (hu01 : u₀ ≠ u₁) (hu_div : u₀.1 / a_p = u₁.1 / a_p) (hux : u₀ ≠ x₀) (hu1x : u₁ ≠ x₀)
    (huy1 : u₀ ≠ y₁) (hu1y1 : u₁ ≠ y₁) (huy2 : u₀ ≠ y₂) (hu1y2 : u₁ ≠ y₂)
    (hσ0A : σ₀ ∈ alternatingGroup (Fin (a_p * b_p))) (hhmA : h_m ∈ alternatingGroup (Fin (a_p * b_p)))
    (hhm_x0 : h_m x₀ = x₀)
    (hσ0_fix : ∀ i : Fin 3, partAct σ₀ (![baseEquipartitionAB a_p b_p (by omega) (by omega),
      partAct (Equiv.swap x₀ y₁) (baseEquipartitionAB a_p b_p (by omega) (by omega)),
      partAct (Equiv.swap x₀ y₂) (baseEquipartitionAB a_p b_p (by omega) (by omega))] i) =
      ![baseEquipartitionAB a_p b_p (by omega) (by omega),
      partAct (Equiv.swap x₀ y₁) (baseEquipartitionAB a_p b_p (by omega) (by omega)),
      partAct (Equiv.swap x₀ y₂) (baseEquipartitionAB a_p b_p (by omega) (by omega))] i)
    (hgen_hm : ∀ g ∈ alternatingGroup (Fin (a_p * b_p)), g x₀ = x₀ →
      g ∈ Subgroup.closure ({σ₀, h_m} : Set (Perm (Fin (a_p * b_p)))))
    (hO_iff : ∀ q, q ∈ O_glob ↔ ∃ w : Wr cand.m cand.l, cand.wrToPerm w ∈ GalLab f ℓ ∧
      (w.right c₀, ω₀.trans (w.left (w.right c₀)).toEmbedding) = q)
    (hblk_iff : ∀ q, q ∈ blk ↔ ∃ w : Wr cand.m cand.l, cand.wrToPerm w ∈ GalLab f ℓ ∧
      (w.right c₀, ω₀.trans (w.left (w.right c₀)).toEmbedding,
        (ω₀.trans (toH₀ h_m).toEmbedding).trans (w.left (w.right c₀)).toEmbedding) = q)
    (hω_hm_ne : ω₀.trans (toH₀ h_m).toEmbedding ≠ ω₀)
    (hp0_blk : (c₀, ω₀, ω₀.trans (toH₀ h_m).toEmbedding) ∈ blk)
    (baseVal : Fin cand.l → (Fin 3 ↪ Fin cand.m) → Fin (a_p * b_p))
    (hbaseVal_w : ∀ c w (hw : cand.wrToPerm w ∈ GalLab f ℓ) (hrc : w.right c₀ = c) g,
      partActHom a_p b_p (a_p * b_p) g = permCongrHom e₀ (((w_c c)⁻¹ * w).left c₀) →
      baseVal c (ω₀.trans (w.left c).toEmbedding) = g x₀)
    (hgV_w : ∀ w (hw : cand.wrToPerm w ∈ GalLab f ℓ), ∃ g_V : Perm (Fin O_glob.length),
      (∀ u, O_glob.get (g_V u) = (w.right (O_glob.get u).1, (O_glob.get u).2.trans (w.left (w.right (O_glob.get u).1)).toEmbedding)) ∧
      ∀ i j, (f1GraphOfPairOrb cand O_glob blk).toGraph.Adj (g_V i) (g_V j) ↔
        (f1GraphOfPairOrb cand O_glob blk).toGraph.Adj i j)
    (hstep_eq : ∀ c (ωu ωv : Fin 3 ↪ Fin cand.m), (c, ωu, ωv) ∈ blk → baseVal c ωu = baseVal c ωv) :
    ∀ i j : Fin O_glob.length, (f1GraphOfPairOrb cand O_glob blk).toGraph.Reachable i j ↔
      (O_glob.get i).1 = (O_glob.get j).1 ∧ baseVal (O_glob.get i).1 (O_glob.get i).2 = baseVal (O_glob.get j).1 (O_glob.get j).2 := by
  let d := a_p * b_p
  let H₀ := PhaseA_TW_HC_CD.coordCompGroup cand (GalLab f ℓ) c₀
  let P₀ := baseEquipartitionAB a_p b_p (by omega) (by omega)
  let P₁ := partAct (Equiv.swap x₀ y₁) P₀
  let P₂ := partAct (Equiv.swap x₀ y₂) P₀
  let Γ := f1GraphOfPairOrb cand O_glob blk
  have hreach_aut : ∀ (gV : Perm (Fin O_glob.length)),
      (∀ i j, Γ.toGraph.Adj (gV i) (gV j) ↔ Γ.toGraph.Adj i j) →
      ∀ u v : Fin O_glob.length, Γ.toGraph.Reachable u v → Γ.toGraph.Reachable (gV u) (gV v) :=
    fun gV hgV u v ⟨wk⟩ => (SimpleGraph.Walk.map ⟨gV, fun hab => (hgV _ _).2 hab⟩ wk).reachable
  intro i j
  classical
  constructor
  · intro hr
    obtain ⟨wk⟩ := hr
    induction wk with
    | nil => exact ⟨rfl, rfl⟩
    | @cons u v _ hadj _ ih =>
      have hadj := (paF1_graph_adj_iff O_glob blk _ _).1 hadj
      refine ⟨hadj.2.1.trans ih.1, ?_⟩
      have hbase : baseVal (O_glob.get u).1 (O_glob.get u).2 = baseVal (O_glob.get v).1 (O_glob.get v).2 := by
        rw [← hadj.2.1]
        rcases hadj.2.2 with h | h
        · exact hstep_eq _ _ _ h
        · exact (hstep_eq _ _ _ h).symm
      exact hbase.trans ih.2
  · rintro ⟨hc, hbv⟩
    have hreach_c0 : ∀ g ∈ Subgroup.closure ({σ₀, h_m} : Set (Perm (Fin d))), ∀ jg : Fin O_glob.length,
        O_glob.get jg = (c₀, ω₀.trans (toH₀ g).toEmbedding) →
        ∃ i0 : Fin O_glob.length, O_glob.get i0 = (c₀, ω₀) ∧ Γ.toGraph.Reachable i0 jg := by
      obtain ⟨i0, hi0⟩ : ∃ i0 : Fin O_glob.length, O_glob.get i0 = (c₀, ω₀) :=
        let ⟨k, hk, hget⟩ := List.mem_iff_getElem.1 ((hO_iff _).2 ⟨1, (by rw [map_one]; exact (GalLab f ℓ).one_mem), Prod.ext rfl (by ext; rfl)⟩)
        ⟨⟨k, hk⟩, hget⟩
      have hcl_alt : ∀ g ∈ Subgroup.closure ({σ₀, h_m} : Set (Perm (Fin d))), g ∈ alternatingGroup (Fin d) := fun g hg =>
        (Subgroup.closure_le _).2 (by
          intro x hx
          rcases hx with hx | hx
          · exact hx ▸ hσ0A
          · exact (Set.mem_singleton_iff.1 hx) ▸ hhmA) hg
      intro g hg
      refine fun jg hjg => ⟨i0, hi0, ?_⟩
      revert jg hjg
      induction hg using Subgroup.closure_induction with
      | mem s hs =>
        intro jg hjg
        rcases hs with hs | hs
        · rw [hs] at hjg
          have hfix : ω₀.trans (toH₀ σ₀).toEmbedding = ω₀ := DFunLike.ext _ _ fun k => by
            apply e₀.injective
            show e₀ (toH₀ σ₀ (ω₀ k)) = e₀ (ω₀ k)
            rw [hσ_of_g σ₀ k, hω_app k]
            exact hσ0_fix k
          rw [hfix, ← hi0] at hjg
          rw [hO_nd.get_inj_iff.1 hjg]
          exact SimpleGraph.Reachable.refl _
        · rw [hs] at hjg
          have hne : jg ≠ i0 := fun h => hω_hm_ne (by rw [h, hi0] at hjg; exact (Prod.mk.inj hjg).2.symm)
          exact SimpleGraph.Adj.reachable ((paF1_graph_adj_iff O_glob blk i0 jg).2 ⟨hne.symm, by rw [hi0, hjg], Or.inl (by rw [hi0, hjg]; exact hp0_blk)⟩)
      | one =>
        intro jg hjg
        rw [map_one] at hjg
        have hω1 : ω₀.trans (1 : Perm (Fin cand.m)).toEmbedding = ω₀ := by ext; rfl
        rw [hω1, ← hi0] at hjg
        rw [hO_nd.get_inj_iff.1 hjg]
        exact SimpleGraph.Reachable.refl _
      | mul a1 a2 ha1 ha2 ih1 ih2 =>
        intro jg hjg
        obtain ⟨w1, hw1, hw1r, hw1l⟩ := (f1_mem_coordCompGroup cand (GalLab f ℓ) c₀ (toH₀ a1)).1 (htoH₀_mem a1 (hcl_alt a1 ha1))
        obtain ⟨w2, hw2, hw2r, hw2l⟩ := (f1_mem_coordCompGroup cand (GalLab f ℓ) c₀ (toH₀ a2)).1 (htoH₀_mem a2 (hcl_alt a2 ha2))
        obtain ⟨ja, hja_mem, hja_eq⟩ := List.mem_iff_getElem.1 ((hO_iff (c₀, ω₀.trans (toH₀ a1).toEmbedding)).2 ⟨w1, hw1, Prod.ext hw1r (by dsimp only; rw [hw1r, hw1l])⟩)
        obtain ⟨jb, hjb_mem, hjb_eq⟩ := List.mem_iff_getElem.1 ((hO_iff (c₀, ω₀.trans (toH₀ a2).toEmbedding)).2 ⟨w2, hw2, Prod.ext hw2r (by dsimp only; rw [hw2r, hw2l])⟩)
        have hja_eq' : O_glob.get ⟨ja, hja_mem⟩ = (c₀, ω₀.trans (toH₀ a1).toEmbedding) := hja_eq
        have hjb_eq' : O_glob.get ⟨jb, hjb_mem⟩ = (c₀, ω₀.trans (toH₀ a2).toEmbedding) := hjb_eq
        have hr1 := ih1 ⟨ja, hja_mem⟩ hja_eq'
        obtain ⟨gV, hgV1, hgV2⟩ := hgV_w w1 hw1
        have hr2 := hreach_aut gV hgV2 i0 ⟨jb, hjb_mem⟩ (ih2 ⟨jb, hjb_mem⟩ hjb_eq')
        have hgv1 : gV i0 = ⟨ja, hja_mem⟩ := hO_nd.get_inj_iff.1 (by rw [hgV1, hi0]; dsimp only; rw [hw1r, hw1l, hja_eq'])
        have hgv2 : gV ⟨jb, hjb_mem⟩ = jg := hO_nd.get_inj_iff.1 (by
          rw [hgV1, hjb_eq']; dsimp only; rw [hw1r, hw1l, hjg]; congr 1; ext k; simp [map_mul, Perm.mul_apply])
        rw [hgv1, hgv2] at hr2
        exact hr1.trans hr2
      | inv a1 ha1 ih =>
        intro jg hjg
        obtain ⟨w1, hw1, hw1r, hw1l⟩ := (f1_mem_coordCompGroup cand (GalLab f ℓ) c₀ (toH₀ a1⁻¹)).1 (htoH₀_mem a1⁻¹ (Subgroup.inv_mem _ (hcl_alt a1 ha1)))
        have hinv0 : w1.right.symm c₀ = c₀ := w1.right.symm_apply_eq.2 hw1r.symm
        obtain ⟨ja, hja_mem, hja_eq⟩ := List.mem_iff_getElem.1 ((hO_iff (c₀, ω₀.trans (toH₀ a1).toEmbedding)).2 ⟨w1⁻¹, by rw [map_inv]; exact (GalLab f ℓ).inv_mem hw1, Prod.ext (by simp [hinv0]) (by simp [hw1r, hinv0, hw1l, Wr.inv_left_apply, map_inv])⟩)
        have hja_eq' : O_glob.get ⟨ja, hja_mem⟩ = (c₀, ω₀.trans (toH₀ a1).toEmbedding) := hja_eq
        obtain ⟨gV, hgV1, hgV2⟩ := hgV_w w1 hw1
        have hra := hreach_aut gV hgV2 i0 ⟨ja, hja_mem⟩ (ih ⟨ja, hja_mem⟩ hja_eq')
        have hgv1 : gV i0 = jg := hO_nd.get_inj_iff.1 (by rw [hgV1, hi0]; dsimp only; rw [hw1r, hw1l, hjg])
        have hgv2 : gV ⟨ja, hja_mem⟩ = i0 := hO_nd.get_inj_iff.1 (by
          rw [hgV1, hja_eq']; dsimp only; rw [hw1r, hw1l, hi0]; congr 1; ext k; simp [map_inv])
        rw [hgv1, hgv2] at hra
        exact hra.symm
    obtain ⟨w1, hw1, hwe1⟩ := (hO_iff _).1 (List.get_mem O_glob i)
    obtain ⟨w2, hw2, hwe2⟩ := (hO_iff _).1 (List.get_mem O_glob j)
    have h1r : w1.right c₀ = (O_glob.get i).1 := (Prod.mk.inj hwe1).1
    have h2r : w2.right c₀ = (O_glob.get i).1 := (Prod.mk.inj hwe2).1.trans hc.symm
    have hmem1 : ((w_c (O_glob.get i).1)⁻¹ * w1).left c₀ ∈ H₀ := (f1_mem_coordCompGroup cand (GalLab f ℓ) c₀ _).2 ⟨_, by rw [map_mul, map_inv]; exact (GalLab f ℓ).mul_mem ((GalLab f ℓ).inv_mem (hw_c _)) hw1, by simp [hsymm_c, h1r], rfl⟩
    have hmem2 : ((w_c (O_glob.get i).1)⁻¹ * w2).left c₀ ∈ H₀ := (f1_mem_coordCompGroup cand (GalLab f ℓ) c₀ _).2 ⟨_, by rw [map_mul, map_inv]; exact (GalLab f ℓ).mul_mem ((GalLab f ℓ).inv_mem (hw_c _)) hw2, by simp [hsymm_c, h2r], rfl⟩
    obtain ⟨g1, hg1, -⟩ := hperm_of_H0 _ hmem1
    obtain ⟨g2, hg2, -⟩ := hperm_of_H0 _ hmem2
    have hωi : ω₀.trans (w1.left (O_glob.get i).1).toEmbedding = (O_glob.get i).2 := by
      have h := (Prod.mk.inj hwe1).2; rw [h1r] at h; exact h
    have hωj : ω₀.trans (w2.left (O_glob.get i).1).toEmbedding = (O_glob.get j).2 := by
      have h := (Prod.mk.inj hwe2).2; rw [h2r] at h; exact h
    have hbx1 : baseVal (O_glob.get i).1 (O_glob.get i).2 = g1 x₀ := by rw [← hωi]; exact hbaseVal_w _ w1 hw1 h1r g1 hg1
    have hbx2 : baseVal (O_glob.get j).1 (O_glob.get j).2 = g2 x₀ := by rw [← hc, ← hωj]; exact hbaseVal_w _ w2 hw2 h2r g2 hg2
    have hgx0' : (g1⁻¹ * g2) x₀ = x₀ := by rw [Perm.mul_apply, Perm.inv_eq_iff_eq]; exact ((hbx1.symm.trans hbv).trans hbx2).symm
    let g' := g1⁻¹ * g2
    let g'' := if g' ∈ alternatingGroup (Fin d) then g' else g' * Equiv.swap u₀ u₁
    have hg''A : g'' ∈ alternatingGroup (Fin d) := by
      dsimp only [g'']; split_ifs with hg'A
      · exact hg'A
      · rcases Int.units_eq_one_or (Equiv.Perm.sign g') with h1 | h1
        · exact absurd (Perm.mem_alternatingGroup.2 h1) hg'A
        · rw [Perm.mem_alternatingGroup, map_mul, Perm.sign_swap hu01, h1]; rfl
    have hg''0 : g'' x₀ = x₀ := by
      dsimp only [g'']; split_ifs
      · exact hgx0'
      · rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hux.symm hu1x.symm, hgx0']
    have hto_sw : ∀ k : Fin 3, partAct (Equiv.swap u₀ u₁) (![P₀, P₁, P₂] k) = ![P₀, P₁, P₂] k :=
      paF1_complete_swap_u01_fix ha hb hu01 hu_div hux hu1x huy1 hu1y1 huy2 hu1y2
    have hω_eq : ω₀.trans (toH₀ g'').toEmbedding = ω₀.trans (toH₀ g').toEmbedding := by
      refine DFunLike.ext _ _ fun k => ?_; apply e₀.injective; dsimp only [g'']; split_ifs
      · rfl
      · show e₀ (toH₀ (g' * Equiv.swap u₀ u₁) (ω₀ k)) = e₀ (toH₀ g' (ω₀ k))
        rw [hσ_of_g, hσ_of_g]
        change partActHom a_p b_p d (g' * Equiv.swap u₀ u₁) (![P₀, P₁, P₂] k) = partActHom a_p b_p d g' (![P₀, P₁, P₂] k)
        rw [map_mul, Perm.mul_apply]; exact congrArg (partActHom a_p b_p d g') (hto_sw k)
    have heq : (w1.left (O_glob.get i).1)⁻¹ * w2.left (O_glob.get i).1 = toH₀ g' := by
      apply (permCongrHom e₀).injective
      have heq' : (w1.left (O_glob.get i).1)⁻¹ * w2.left (O_glob.get i).1 =
          (((w_c (O_glob.get i).1)⁻¹ * w1).left c₀)⁻¹ * ((w_c (O_glob.get i).1)⁻¹ * w2).left c₀ := by
        simp [Wr.mul_left_apply, Wr.inv_left_apply, hwc_r, mul_assoc]
      rw [heq', htoH₀_e, map_mul, map_inv, map_mul, map_inv, hg1, hg2]
    have hr0 : (w1⁻¹ * w2).right c₀ = c₀ := by
      have hinv : w1.right.symm (O_glob.get i).1 = c₀ := w1.right.symm_apply_eq.2 h1r.symm
      rw [Wr.mul_right', Wr.inv_right', Perm.mul_apply, h2r]; exact hinv
    have hl0 : (w1⁻¹ * w2).left c₀ = toH₀ g' := by rw [← heq]; simp [Wr.mul_left_apply, Wr.inv_left_apply, h1r]
    have hw12 : cand.wrToPerm (w1⁻¹ * w2) ∈ GalLab f ℓ := by
      rw [map_mul, map_inv]; exact (GalLab f ℓ).mul_mem ((GalLab f ℓ).inv_mem hw1) hw2
    obtain ⟨j', hj'_mem, hj'_eq⟩ := List.mem_iff_getElem.1 ((hO_iff (c₀, ω₀.trans (toH₀ g').toEmbedding)).2 ⟨w1⁻¹ * w2, hw12, Prod.ext hr0 (by dsimp only; rw [hr0, hl0])⟩)
    have hj'O : O_glob.get ⟨j', hj'_mem⟩ = (c₀, ω₀.trans (toH₀ g').toEmbedding) := hj'_eq
    obtain ⟨i0, hi0', hreach0⟩ := hreach_c0 g'' (hgen_hm g'' hg''A hg''0) ⟨j', hj'_mem⟩ (by rw [hj'O, hω_eq])
    obtain ⟨gV, hgV1, hgV2⟩ := hgV_w w1 hw1
    have hr := hreach_aut gV hgV2 i0 ⟨j', hj'_mem⟩ hreach0
    have hgv1 : gV i0 = i := hO_nd.get_inj_iff.1 (by rw [hgV1, hi0']; exact hwe1)
    have hgv2 : gV ⟨j', hj'_mem⟩ = j := hO_nd.get_inj_iff.1 (by
      rw [hgV1, hj'O]; refine Prod.ext (by dsimp only; exact h1r.trans hc) ?_
      dsimp only; rw [h1r, ← hωj, ← heq]; ext k; simp)
    rw [hgv1, hgv2] at hr
    exact hr

private theorem paF1_complete_parts_props {f : ℤ[X]} {ℓ : Labelling f} (cand : CartProdCand f.natDegree)
    (c₀ : Fin cand.l)
    (O_glob : List (Fin cand.l × (Fin 3 ↪ Fin cand.m))) (hO_nd : O_glob.Nodup)
    (blk : List (Fin cand.l × (Fin 3 ↪ Fin cand.m) × (Fin 3 ↪ Fin cand.m)))
    (O_at : Fin cand.l → List (Fin 3 ↪ Fin cand.m)) (hO_at_iff : ∀ c ω, ω ∈ O_at c ↔ (c, ω) ∈ O_glob)
    {a_p b_p : ℕ} (e₀ : Fin cand.m ≃ Equipartition a_p b_p (a_p * b_p)) {x₀ : Fin (a_p * b_p)} (ω₀ : Fin 3 ↪ Fin cand.m)
    (toH₀ : Perm (Fin (a_p * b_p)) →* Perm (Fin cand.m))
    (htoH₀_e : ∀ g, permCongrHom e₀ (toH₀ g) = partActHom a_p b_p (a_p * b_p) g)
    (htoH₀_mem : ∀ g ∈ alternatingGroup (Fin (a_p * b_p)), toH₀ g ∈ PhaseA_TW_HC_CD.coordCompGroup cand (GalLab f ℓ) c₀)
    (w_c : Fin cand.l → Wr cand.m cand.l) (hw_c : ∀ c, cand.wrToPerm (w_c c) ∈ GalLab f ℓ)
    (hwc_r : ∀ c, (w_c c).right c₀ = c)
    (gx : Fin (a_p * b_p) → Perm (Fin (a_p * b_p))) (hgxA : ∀ x, gx x ∈ alternatingGroup (Fin (a_p * b_p))) (hgx0 : ∀ x, gx x x₀ = x)
    (hO_iff : ∀ q, q ∈ O_glob ↔ ∃ w : Wr cand.m cand.l, cand.wrToPerm w ∈ GalLab f ℓ ∧
      (w.right c₀, ω₀.trans (w.left (w.right c₀)).toEmbedding) = q)
    (baseVal : Fin cand.l → (Fin 3 ↪ Fin cand.m) → Fin (a_p * b_p))
    (hbaseVal_w : ∀ c w (hw : cand.wrToPerm w ∈ GalLab f ℓ) (hrc : w.right c₀ = c) g,
      partActHom a_p b_p (a_p * b_p) g = permCongrHom e₀ (((w_c c)⁻¹ * w).left c₀) →
      baseVal c (ω₀.trans (w.left c).toEmbedding) = g x₀)
    (hgV_w : ∀ w (hw : cand.wrToPerm w ∈ GalLab f ℓ), ∃ g_V : Perm (Fin O_glob.length),
      (∀ u, O_glob.get (g_V u) = (w.right (O_glob.get u).1, (O_glob.get u).2.trans (w.left (w.right (O_glob.get u).1)).toEmbedding)) ∧
      ∀ i j, (f1GraphOfPairOrb cand O_glob blk).toGraph.Adj (g_V i) (g_V j) ↔
        (f1GraphOfPairOrb cand O_glob blk).toGraph.Adj i j)
    (hΓ_reach : ∀ i j : Fin O_glob.length, (f1GraphOfPairOrb cand O_glob blk).toGraph.Reachable i j ↔
      (O_glob.get i).1 = (O_glob.get j).1 ∧ baseVal (O_glob.get i).1 (O_glob.get i).2 = baseVal (O_glob.get j).1 (O_glob.get j).2) :
    let Γ := f1GraphOfPairOrb cand O_glob blk
    let comps := graphComponents Γ
    let parts_at := f1PartsAt O_glob comps
    (∀ c B, B ∈ parts_at c → B ≠ [] ∧ B.Nodup ∧ (∀ ω ∈ B, ω ∈ O_at c) ∧ ∃ x : Fin (a_p * b_p), ∀ ω ∈ B, baseVal c ω = x) ∧
    (∀ c, (∀ B₁ ∈ parts_at c, ∀ B₂ ∈ parts_at c, ∀ h1 h2, baseVal c (B₁.head h1) = baseVal c (B₂.head h2) → B₁ = B₂) ∧
      (parts_at c).length = a_p * b_p) ∧
    (∀ c ω, ω ∈ O_at c → ∃ B ∈ parts_at c, ω ∈ B) ∧
    (∀ c, ∀ B₁ ∈ parts_at c, ∀ B₂ ∈ parts_at c, ∀ ω, ω ∈ B₁ → ω ∈ B₂ → B₁ = B₂) ∧
    (∀ (w : Wr cand.m cand.l), cand.wrToPerm w ∈ GalLab f ℓ → ∀ c B, B ∈ parts_at c →
      ∃ B' ∈ parts_at (w.right c), B'.Nodup ∧ B.Nodup ∧ ∀ ω', ω' ∈ B' ↔ ∃ ω₀ ∈ B, ω' = ω₀.trans (w.left (w.right c)).toEmbedding) := by
  let d := a_p * b_p
  let Γ := f1GraphOfPairOrb cand O_glob blk
  let comps := graphComponents Γ
  let parts_at := f1PartsAt O_glob comps
  have hcomp_c : ∀ c B, B ∈ parts_at c → B ≠ [] ∧ B.Nodup ∧ (∀ ω ∈ B, ω ∈ O_at c) ∧ ∃ x : Fin d, ∀ ω ∈ B, baseVal c ω = x := fun c B hB => by
    obtain ⟨C, hC, idx, hhd, hcidx, rfl⟩ := (f1PartsAt_mem_iff O_glob comps c B).1 hB
    have hidx_mem : idx ∈ C := List.mem_of_mem_head? (Option.mem_def.2 hhd)
    have hCsame : ∀ u ∈ C, (O_glob.get u).1 = c ∧ baseVal c (O_glob.get u).2 = baseVal c (O_glob.get idx).2 := fun u hu => by
      have hr := (hΓ_reach idx u).1 ((graphComponents_same_iff Γ idx u).1 ⟨C, hC, hidx_mem, hu⟩)
      have hu1 : (O_glob.get u).1 = c := hr.1.symm.trans hcidx
      refine ⟨hu1, ?_⟩; have h2 := hr.2; rw [hcidx, hu1] at h2; exact h2.symm
    refine ⟨fun h => graphComponents_nonempty Γ C hC (List.map_eq_nil_iff.1 h),
      (graphComponents_nodup Γ C hC).map_on (fun u hu v hv he => hO_nd.get_inj_iff.1 (Prod.ext ((hCsame u hu).1.trans (hCsame v hv).1.symm) he)),
      fun ω hω => ?_, ⟨baseVal c (O_glob.get idx).2, fun ω hω => ?_⟩⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hω; refine (hO_at_iff c _).2 ?_
      have hu' : O_glob.get u = (c, (O_glob.get u).2) := Prod.ext (hCsame u hu).1 rfl; rw [← hu']; exact List.get_mem _ u
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hω; exact (hCsame u hu).2
  have hparts_nd : ∀ c, (parts_at c).Nodup := fun c => paF1_partsAt_nodup O_glob hO_nd blk c
  have h_bij_B : ∀ c, (∀ B₁ ∈ parts_at c, ∀ B₂ ∈ parts_at c, ∀ h1 h2, baseVal c (B₁.head h1) = baseVal c (B₂.head h2) → B₁ = B₂) ∧ (parts_at c).length = d := fun c => by
    have hex_x : ∀ x : Fin d, ∃ B, ∃ hB : B ∈ parts_at c, baseVal c (B.head (hcomp_c c B hB).1) = x := fun x => by
      obtain ⟨wx, hwx, hwxr, hwxl⟩ := (f1_mem_coordCompGroup cand (GalLab f ℓ) c₀ (toH₀ (gx x))).1 (htoH₀_mem _ (hgxA x))
      have hwcx : cand.wrToPerm (w_c c * wx) ∈ GalLab f ℓ := by rw [map_mul]; exact (GalLab f ℓ).mul_mem (hw_c c) hwx
      have hr1 : (w_c c * wx).right c₀ = c := by simp [hwc_r c, hwxr]
      obtain ⟨ix, hix, hix_eq⟩ := List.mem_iff_getElem.1 ((hO_iff (c, ω₀.trans ((w_c c * wx).left c).toEmbedding)).2 ⟨w_c c * wx, hwcx, Prod.ext hr1 (by dsimp only; rw [hr1])⟩)
      have hix_eq' : O_glob.get ⟨ix, hix⟩ = (c, ω₀.trans ((w_c c * wx).left c).toEmbedding) := hix_eq
      obtain ⟨C, hC, hCix⟩ := graphComponents_cover Γ ⟨ix, hix⟩
      obtain ⟨idx, rest, hCeq⟩ : ∃ idx rest, C = idx :: rest := by
        cases C with | nil => exact absurd rfl (graphComponents_nonempty Γ [] hC) | cons x r => exact ⟨x, r, rfl⟩
      subst hCeq
      have hr := (hΓ_reach idx ⟨ix, hix⟩).1 ((graphComponents_same_iff Γ idx ⟨ix, hix⟩).1 ⟨idx :: rest, hC, List.mem_cons_self .., hCix⟩)
      have hrc : (O_glob.get idx).1 = c := by rw [hr.1, hix_eq']
      have hB : (idx :: rest).map (fun j => (O_glob.get j).2) ∈ parts_at c := (f1PartsAt_mem_iff O_glob comps c _).2 ⟨idx :: rest, hC, idx, rfl, hrc, rfl⟩
      refine ⟨_, hB, ?_⟩; show baseVal c (O_glob.get idx).2 = x
      have hbase := hr.2; rw [hrc, hix_eq'] at hbase
      have hg : partActHom a_p b_p d (gx x) = permCongrHom e₀ (((w_c c)⁻¹ * (w_c c * wx)).left c₀) := by rw [← htoH₀_e, ← hwxl]; simp
      have hbv := hbaseVal_w c (w_c c * wx) hwcx hr1 (gx x) hg
      rw [hgx0] at hbv; rw [hbase]; exact hbv
    have hinj_B : ∀ B₁ ∈ parts_at c, ∀ B₂ ∈ parts_at c, ∀ h1 h2, baseVal c (B₁.head h1) = baseVal c (B₂.head h2) → B₁ = B₂ := fun B₁ hB1 B₂ hB2 h1 h2 he => by
      obtain ⟨C₁, hC1, idx1, hh1, hc1, rfl⟩ := (f1PartsAt_mem_iff O_glob comps c B₁).1 hB1
      obtain ⟨C₂, hC2, idx2, hh2, hc2, rfl⟩ := (f1PartsAt_mem_iff O_glob comps c B₂).1 hB2
      obtain ⟨r1, rfl⟩ := List.head?_eq_some_iff.1 hh1; obtain ⟨r2, rfl⟩ := List.head?_eq_some_iff.1 hh2
      change baseVal c (O_glob.get idx1).2 = baseVal c (O_glob.get idx2).2 at he
      have hreach : Γ.toGraph.Reachable idx1 idx2 := (hΓ_reach idx1 idx2).2 ⟨hc1.trans hc2.symm, by rw [hc1, hc2]; exact he⟩
      obtain ⟨C', hC', hm1, hm2⟩ := (graphComponents_same_iff Γ idx1 idx2).2 hreach
      have e1 : idx1 :: r1 = C' := graphComponents_disjoint Γ _ hC1 C' hC' idx1 (List.mem_cons_self ..) hm1
      have e2 : idx2 :: r2 = C' := graphComponents_disjoint Γ _ hC2 C' hC' idx2 (List.mem_cons_self ..) hm2
      rw [e1, e2]
    have hlen : (parts_at c).length = d := by
      rw [← List.toFinset_card_of_nodup (hparts_nd c)]
      have hsame : ∀ (B₁ B₂ : List (Fin 3 ↪ Fin cand.m)) (e : B₁ = B₂) (h1 : B₁ ≠ []) (h2 : B₂ ≠ []), baseVal c (B₁.head h1) = baseVal c (B₂.head h2) := fun B₁ B₂ e => by subst e; intro _ _; rfl
      have hcard := Finset.card_bij (s := (Finset.univ : Finset (Fin d))) (t := (parts_at c).toFinset)
        (fun x _ => (hex_x x).choose) (fun x _ => List.mem_toFinset.2 (hex_x x).choose_spec.choose)
        (fun x _ y _ hxy => by have hx := (hex_x x).choose_spec.choose_spec; have hy := (hex_x y).choose_spec.choose_spec; rw [← hx, ← hy]; exact hsame _ _ hxy _ _)
        (fun B hB => ⟨baseVal c (B.head (hcomp_c c B (List.mem_toFinset.1 hB)).1), Finset.mem_univ _, hinj_B _ (hex_x _).choose_spec.choose _ (List.mem_toFinset.1 hB) _ _ (hex_x _).choose_spec.choose_spec⟩)
      rw [← hcard]; simp
    exact ⟨hinj_B, hlen⟩
  have hcsame : ∀ c C idx, C ∈ comps → C.head? = some idx → (O_glob.get idx).1 = c → ∀ u ∈ C, (O_glob.get u).1 = c := fun c C idx hC hhd hcidx u hu => by
    have hidx_mem : idx ∈ C := List.mem_of_mem_head? (Option.mem_def.2 hhd)
    have hr := (hΓ_reach idx u).1 ((graphComponents_same_iff Γ idx u).1 ⟨C, hC, hidx_mem, hu⟩)
    exact hr.1.symm.trans hcidx
  have hcover : ∀ c ω, ω ∈ O_at c → ∃ B ∈ parts_at c, ω ∈ B := fun c ω hω => by
    obtain ⟨u, hu, hueq⟩ := List.mem_iff_getElem.1 ((hO_at_iff c ω).1 hω)
    obtain ⟨C, hC, hCu⟩ := graphComponents_cover Γ ⟨u, hu⟩
    obtain ⟨idx, rest, hCeq⟩ : ∃ idx rest, C = idx :: rest := by
      cases C with | nil => exact absurd rfl (graphComponents_nonempty Γ [] hC) | cons x r => exact ⟨x, r, rfl⟩
    subst hCeq
    have hr := (hΓ_reach idx ⟨u, hu⟩).1 ((graphComponents_same_iff Γ idx ⟨u, hu⟩).1 ⟨idx :: rest, hC, List.mem_cons_self .., hCu⟩)
    have hrc : (O_glob.get idx).1 = c := hr.1.trans (congrArg Prod.fst hueq)
    exact ⟨_, (f1PartsAt_mem_iff O_glob comps c _).2 ⟨idx :: rest, hC, idx, rfl, hrc, rfl⟩, List.mem_map.2 ⟨⟨u, hu⟩, hCu, congrArg Prod.snd hueq⟩⟩
  have hdisj_gen : ∀ c, ∀ B₁ ∈ parts_at c, ∀ B₂ ∈ parts_at c, ∀ ω, ω ∈ B₁ → ω ∈ B₂ → B₁ = B₂ := fun c B₁ hB1 B₂ hB2 ω hω1 hω2 => by
    obtain ⟨C₁, hC1, idx1, hh1, hc1, rfl⟩ := (f1PartsAt_mem_iff O_glob comps c B₁).1 hB1
    obtain ⟨C₂, hC2, idx2, hh2, hc2, rfl⟩ := (f1PartsAt_mem_iff O_glob comps c B₂).1 hB2
    obtain ⟨u1, hu1, rfl⟩ := List.mem_map.1 hω1; obtain ⟨u2, hu2, hue⟩ := List.mem_map.1 hω2
    have hu12 : O_glob.get u2 = O_glob.get u1 := Prod.ext ((hcsame c C₂ idx2 hC2 hh2 hc2 u2 hu2).trans (hcsame c C₁ idx1 hC1 hh1 hc1 u1 hu1).symm) hue
    have hu12' : u2 = u1 := hO_nd.get_inj_iff.1 hu12; subst hu12'; rw [graphComponents_disjoint Γ C₁ hC1 C₂ hC2 u2 hu1 hu2]
  have hcomp_inv : ∀ (w : Wr cand.m cand.l), cand.wrToPerm w ∈ GalLab f ℓ → ∀ c B, B ∈ parts_at c →
      ∃ B' ∈ parts_at (w.right c), B'.Nodup ∧ B.Nodup ∧ ∀ ω', ω' ∈ B' ↔ ∃ ω₀ ∈ B, ω' = ω₀.trans (w.left (w.right c)).toEmbedding := fun w hw c B hB => by
    obtain ⟨gV, hgV1, hgV2⟩ := hgV_w w hw
    obtain ⟨C, hC, idx, hhd, hcidx, rfl⟩ := (f1PartsAt_mem_iff O_glob comps c B).1 hB
    have hCsame := hcsame c C idx hC hhd hcidx
    have hgraph_inv : ∀ g ∈ Subgroup.closure ({gV} : Set (Perm (Fin O_glob.length))), ∀ u v : Fin O_glob.length, Γ.toGraph.Adj (g u) (g v) ↔ Γ.toGraph.Adj u v := fun g hg => by
      induction hg using Subgroup.closure_induction with
      | mem s hs => rw [Set.mem_singleton_iff] at hs; subst hs; exact hgV2
      | one => intro u v; simp
      | mul a b ha hb iha ihb => intro u v; simpa only [Perm.mul_apply] using (iha (b u) (b v)).trans (ihb u v)
      | inv a ha iha => intro u v; simpa using (iha (a⁻¹ u) (a⁻¹ v)).symm
    obtain ⟨C', hC', hC'_inv⟩ := graphComponents_invariant (Γ := Γ) (G := Subgroup.closure ({gV} : Set (Perm (Fin O_glob.length)))) hgraph_inv gV (Subgroup.subset_closure rfl) C hC
    have hC'same : ∀ v ∈ C', (O_glob.get v).1 = w.right c := fun v hv => by
      have hv2 : (O_glob.get v).1 = (O_glob.get (gV (gV⁻¹ v))).1 := by rw [show gV (gV⁻¹ v) = v from gV.apply_symm_apply v]
      rw [hv2, hgV1]; exact congrArg w.right (hCsame _ ((hC'_inv v).1 hv))
    obtain ⟨idx', rest', hC'eq⟩ : ∃ idx' rest', C' = idx' :: rest' := by
      cases C' with | nil => exact absurd rfl (graphComponents_nonempty Γ [] hC') | cons x r => exact ⟨x, r, rfl⟩
    have hmemC' : idx' ∈ C' := hC'eq ▸ List.mem_cons_self ..
    refine ⟨C'.map (fun j => (O_glob.get j).2), (f1PartsAt_mem_iff O_glob comps (w.right c) _).2 ⟨C', hC', idx', by rw [hC'eq]; rfl, hC'same idx' hmemC', rfl⟩,
      (graphComponents_nodup Γ C' hC').map_on (fun u hu v hv he => hO_nd.get_inj_iff.1 (Prod.ext ((hC'same u hu).trans (hC'same v hv).symm) he)),
      (graphComponents_nodup Γ C hC).map_on (fun u hu v hv he => hO_nd.get_inj_iff.1 (Prod.ext ((hCsame u hu).trans (hCsame v hv).symm) he)),
      fun ω' => ⟨fun hω' => ?_, fun hω' => ?_⟩⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hω'
      refine ⟨(O_glob.get (gV⁻¹ v)).2, List.mem_map.2 ⟨_, (hC'_inv v).1 hv, rfl⟩, ?_⟩
      have hgv := hgV1 (gV⁻¹ v); rw [show gV (gV⁻¹ v) = v from gV.apply_symm_apply v] at hgv
      have hf1 : (O_glob.get (gV⁻¹ v)).1 = c := hCsame _ ((hC'_inv v).1 hv); rw [hgv, hf1]
    · obtain ⟨ω₀, hω₀, rfl⟩ := hω'; obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hω₀
      refine List.mem_map.2 ⟨gV u, ((show ∀ v : Fin O_glob.length, v ∈ C' ↔ gV.symm v ∈ C from hC'_inv) (gV u)).2 (by rw [gV.symm_apply_apply]; exact hu), ?_⟩
      rw [hgV1, hCsame u hu]
  exact ⟨hcomp_c, h_bij_B, hcover, hdisj_gen, hcomp_inv⟩

private theorem paF1_complete_actB_wr {f : ℤ[X]} {ℓ : Labelling f} (cand : CartProdCand f.natDegree)
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    (parts_at : Fin cand.l → List (List (Fin 3 ↪ Fin cand.m))) (dc : ℕ) (hdc_eq : ∀ c, (parts_at c).length = dc)
    (hparts_nd_mem : ∀ c B, B ∈ parts_at c → B.Nodup)
    (actB : Wr cand.m cand.l → Fin cand.l × Fin dc → Fin cand.l × Fin dc)
    (hactB_spec : ∀ w (hw : cand.wrToPerm w ∈ GalLab f ℓ) cj, (actB w cj).1 = w.right cj.1 ∧
      ∀ ω', ω' ∈ (parts_at (actB w cj).1).get (Fin.cast (hdc_eq _).symm (actB w cj).2) ↔
        ∃ ω₀ ∈ (parts_at cj.1).get (Fin.cast (hdc_eq cj.1).symm cj.2), ω' = ω₀.trans (w.left (w.right cj.1)).toEmbedding)
    (hactB_uniq : ∀ w (hw : cand.wrToPerm w ∈ GalLab f ℓ) c j j',
      (∀ ω', ω' ∈ (parts_at (w.right c)).get (Fin.cast (hdc_eq (w.right c)).symm j') ↔
        ∃ ω₀ ∈ (parts_at c).get (Fin.cast (hdc_eq c).symm j), ω' = ω₀.trans (w.left (w.right c)).toEmbedding) →
      (actB w (c, j)).2 = j')
    (c₀_t : ℤ) (lam₀' : ℕ) :
    let P_all := (List.finRange cand.l).flatMap fun c => (List.finRange dc).map fun j => (c, j)
    ∀ c₁' : ℕ,
      let E : Fin P_all.length → SLP f.natDegree := fun idx =>
        (f1BlockSymFiberE cand c₀_t lam₀' c₁' (P_all.get idx).1
          ((parts_at (P_all.get idx).1).get (Fin.cast (hdc_eq (P_all.get idx).1).symm (P_all.get idx).2))).toSLP
      ∀ π ∈ GalLab f ℓ, (Finset.univ.val.map fun j => slpVal ℓ ((E j).relabel π)) = Finset.univ.val.map fun j => slpVal ℓ (E j) := by
  intro P_all c₁' E
  have hP_all_nd : P_all.Nodup := List.nodup_flatMap.2 ⟨fun _ _ => (List.nodup_finRange _).map fun _ _ h => congrArg Prod.snd h,
    (List.nodup_finRange cand.l).imp fun {a b} hne _ h1 h2 => hne <| by simp only [List.mem_map, List.mem_finRange, true_and] at h1 h2; obtain ⟨_, rfl⟩ := h1; obtain ⟨_, he⟩ := h2; exact ((Prod.ext_iff.1 he).1).symm⟩
  have hone_mem : cand.wrToPerm 1 ∈ GalLab f ℓ := by rw [map_one]; exact (GalLab f ℓ).one_mem
  have hcast_c : ∀ (c' c'' : Fin cand.l) (h : c' = c'') (j : Fin dc) (ω : Fin 3 ↪ Fin cand.m),
      ω ∈ (parts_at c').get (Fin.cast (hdc_eq c').symm j) → ω ∈ (parts_at c'').get (Fin.cast (hdc_eq c'').symm j) := by
    rintro _ _ rfl _ _ h; exact h
  have hP_act1 : ∀ x ∈ P_all, actB 1 x = x := by
    rintro ⟨c, j⟩ -
    refine Prod.ext (hactB_spec 1 hone_mem (c, j)).1 (hactB_uniq 1 hone_mem c j j fun ω' => ?_)
    have hid : ∀ ω : Fin 3 ↪ Fin cand.m, ω.trans ((1 : Wr cand.m cand.l).left ((1 : Wr cand.m cand.l).right c)).toEmbedding = ω := fun ω => by ext; rfl
    exact ⟨fun h => ⟨ω', h, (hid ω').symm⟩, fun ⟨ω₀, hω₀, he⟩ => he ▸ hid ω₀ ▸ hω₀⟩
  have hP_actmul : ∀ w₁ w₂ : Wr cand.m cand.l, cand.wrToPerm w₁ ∈ GalLab f ℓ → cand.wrToPerm w₂ ∈ GalLab f ℓ →
      ∀ x ∈ P_all, actB (w₁ * w₂) x = actB w₁ (actB w₂ x) := by
    rintro w₁ w₂ hw₁ hw₂ ⟨c, j⟩ -
    have hm : cand.wrToPerm (w₁ * w₂) ∈ GalLab f ℓ := by rw [map_mul]; exact (GalLab f ℓ).mul_mem hw₁ hw₂
    have e2 := hactB_spec w₂ hw₂ (c, j)
    have e1 := hactB_spec w₁ hw₁ (actB w₂ (c, j))
    have em := hactB_spec (w₁ * w₂) hm (c, j)
    have hyc : (actB w₁ (actB w₂ (c, j))).1 = (w₁ * w₂).right c := by rw [e1.1, e2.1]; rfl
    refine Prod.ext (em.1.trans hyc.symm) (hactB_uniq (w₁ * w₂) hm c j _ fun ω' => ?_)
    refine (Iff.intro (hcast_c _ _ hyc.symm _ ω') (hcast_c _ _ hyc _ ω')).trans ((e1.2 ω').trans ?_)
    constructor
    · rintro ⟨ω₁, hω₁, rfl⟩; obtain ⟨ω₀, hω₀, rfl⟩ := (e2.2 ω₁).1 hω₁
      refine ⟨ω₀, hω₀, ?_⟩; ext i; simp [Wr.mul_left_apply, e2.1]
    · rintro ⟨ω₀, hω₀, rfl⟩
      refine ⟨ω₀.trans ((w₂.left (w₂.right c))).toEmbedding, (e2.2 _).2 ⟨ω₀, hω₀, rfl⟩, ?_⟩
      ext i; simp [Wr.mul_left_apply, e2.1]
  have hmemP : ∀ w : Wr cand.m cand.l, cand.wrToPerm w ∈ GalLab f ℓ → ∀ x ∈ P_all, actB w x ∈ P_all :=
    fun _ _ _ _ => List.mem_flatMap.2 ⟨_, List.mem_finRange _, List.mem_map.2 ⟨_, List.mem_finRange _, rfl⟩⟩
  have htr_blk : ∀ (c' c'' : Fin cand.l), c' = c'' → ∀ j : Fin dc,
      SExpr.eval (fun i => (ℓ i : ℂ)) (f1BlockSymFiberE cand c₀_t lam₀' c₁' c' ((parts_at c').get (Fin.cast (hdc_eq c').symm j))) =
      SExpr.eval (fun i => (ℓ i : ℂ)) (f1BlockSymFiberE cand c₀_t lam₀' c₁' c'' ((parts_at c'').get (Fin.cast (hdc_eq c'').symm j))) := by
    rintro _ _ rfl _; rfl
  exact (f1_wr_equivar_stable hle P_all hP_all_nd actB hP_act1 hP_actmul hmemP E fun w hw i => by
    simp only [slpVal, eval_relabel_eq, SExpr.eval_toSLP, E]
    have hx := hactB_spec w hw (P_all.get i)
    have hrel := (f1_slpVal_relabel_blockSym ℓ cand c₀_t lam₀' c₁' w (P_all.get i).1
      (hparts_nd_mem _ _ (List.get_mem _ _)) (hparts_nd_mem _ _ (List.get_mem _ _))
      (fun ω' => (Iff.intro (hcast_c _ _ hx.1.symm _ ω') (hcast_c _ _ hx.1 _ ω')).trans (hx.2 ω'))).trans
      (htr_blk _ _ hx.1.symm _)
    refine hrel.trans ?_
    have hgi : P_all.get ⟨P_all.idxOf (actB w (P_all.get i)), List.idxOf_lt_length_of_mem (hmemP w hw _ (List.get_mem _ _))⟩ = actB w (P_all.get i) := List.getElem_idxOf _
    rw [hgi]).choose_spec.1

private theorem paF1_complete_sep_T_aux {f : ℤ[X]} {ℓ : Labelling f} (cand : CartProdCand f.natDegree)
    (c₀_t : ℤ) (htheta_inj : Function.Injective fun p : Fin cand.l × Fin cand.m => slpVal ℓ (coordFiberSLP cand c₀_t p.1 p.2))
    (parts_at : Fin cand.l → List (List (Fin 3 ↪ Fin cand.m))) (dc : ℕ) (hdc_eq : ∀ c, (parts_at c).length = dc)
    (lam₀' c₁' : ℕ)
    (hinjB : ∀ i j : Fin (((List.finRange cand.l).flatMap fun c => (List.finRange dc).map fun j => (c, j)).length),
      let P_all := (List.finRange cand.l).flatMap fun c => (List.finRange dc).map fun j => (c, j)
      slpVal ℓ (f1BlockSymFiberE cand c₀_t lam₀' c₁' (P_all.get i).1 ((parts_at (P_all.get i).1).get (Fin.cast (hdc_eq (P_all.get i).1).symm (P_all.get i).2))).toSLP =
      slpVal ℓ (f1BlockSymFiberE cand c₀_t lam₀' c₁' (P_all.get j).1 ((parts_at (P_all.get j).1).get (Fin.cast (hdc_eq (P_all.get j).1).symm (P_all.get j).2))).toSLP → i = j)
    (q₁ q₂ : Fin cand.l × Fin cand.m × Fin dc × Fin dc) (hne : q₁ ≠ q₂) :
    ∃ j : Fin 3,
      ![slpVal ℓ (coordFiberSLP cand c₀_t q₁.1 q₁.2.1),
        slpVal ℓ (f1BlockSymFiberE cand c₀_t lam₀' c₁' q₁.1 ((parts_at q₁.1).get (Fin.cast (hdc_eq q₁.1).symm q₁.2.2.1))).toSLP,
        slpVal ℓ (f1BlockSymFiberE cand c₀_t lam₀' c₁' q₁.1 ((parts_at q₁.1).get (Fin.cast (hdc_eq q₁.1).symm q₁.2.2.2))).toSLP] j ≠
      ![slpVal ℓ (coordFiberSLP cand c₀_t q₂.1 q₂.2.1),
        slpVal ℓ (f1BlockSymFiberE cand c₀_t lam₀' c₁' q₂.1 ((parts_at q₂.1).get (Fin.cast (hdc_eq q₂.1).symm q₂.2.2.1))).toSLP,
        slpVal ℓ (f1BlockSymFiberE cand c₀_t lam₀' c₁' q₂.1 ((parts_at q₂.1).get (Fin.cast (hdc_eq q₂.1).symm q₂.2.2.2))).toSLP] j := by
  by_contra hall; push Not at hall
  have h0 := Prod.ext_iff.1 (htheta_inj (a₁ := (q₁.1, q₁.2.1)) (a₂ := (q₂.1, q₂.2.1)) (hall 0))
  set P_all := (List.finRange cand.l).flatMap fun c => (List.finRange dc).map fun j => (c, j)
  have hP_get : ∀ c j, ∃ idx : Fin P_all.length, P_all.get idx = (c, j) := fun c j =>
    let ⟨k, hk, he⟩ := List.mem_iff_getElem.1 (List.mem_flatMap.2 ⟨c, List.mem_finRange c, List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩⟩)
    ⟨⟨k, hk⟩, he⟩
  have hcongr : ∀ (p : Fin cand.l × Fin dc) (c : Fin cand.l) (j : Fin dc), p = (c, j) →
      slpVal ℓ (f1BlockSymFiberE cand c₀_t lam₀' c₁' p.1 ((parts_at p.1).get (Fin.cast (hdc_eq p.1).symm p.2))).toSLP =
      slpVal ℓ (f1BlockSymFiberE cand c₀_t lam₀' c₁' c ((parts_at c).get (Fin.cast (hdc_eq c).symm j))).toSLP := by
    rintro _ _ _ rfl; rfl
  obtain ⟨i1, hi1⟩ := hP_get q₁.1 q₁.2.2.1; obtain ⟨i2, hi2⟩ := hP_get q₂.1 q₂.2.2.1
  have h1 : P_all.get i1 = P_all.get i2 := congrArg P_all.get (hinjB i1 i2 ((hcongr _ _ _ hi1).trans ((hall 1).trans (hcongr _ _ _ hi2).symm)))
  rw [hi1, hi2] at h1
  obtain ⟨j1, hj1⟩ := hP_get q₁.1 q₁.2.2.2; obtain ⟨j2, hj2⟩ := hP_get q₂.1 q₂.2.2.2
  have h2 : P_all.get j1 = P_all.get j2 := congrArg P_all.get (hinjB j1 j2 ((hcongr _ _ _ hj1).trans ((hall 2).trans (hcongr _ _ _ hj2).symm)))
  rw [hj1, hj2] at h2
  exact hne (Prod.ext h0.1 (Prod.ext h0.2 (Prod.ext (Prod.ext_iff.1 h1).2 (Prod.ext_iff.1 h2).2)))

/-- **Completeness of `paF1CompRecogP`**. -/
theorem paF1CompRecogP_complete {O : GOracle} (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f)
    {cand : CartProdCand f.natDegree} (hle : GalLab f ℓ ≤ cand.wrToPerm.range) (hF1 : IsF1PartitionAS (PhaseA_TW_HC_CD.coordCompGroup cand (GalLab f ℓ) ⟨0, by have := cand.hl; omega⟩))
    (hord : cand.m ^ 8 < Nat.card (PhaseA_TW_HC_CD.coordCompGroup cand (GalLab f ℓ) ⟨0, by have := cand.hl; omega⟩)) : ∃ fc, (paF1CompRecogP f a cand).run O = some fc := by
  classical
  have hdeg : 0 < f.natDegree := (by have := (irreducible_map_rat hg.1.isPrimitive hg.2.1).natDegree_pos; rwa [hg.1.natDegree_map (Int.castRingHom ℚ)] at this)
  let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩; obtain ⟨st, hst_r⟩ := buildSliceTowerP_complete_of_prim hO hg hprim cand hle; have hst_sp := buildSliceTowerP_sound hO hg hle hst_r
  have hcut : (sliceLandauCompP f a cand st c₀ (cand.m ^ 8)).run O = none := (sliceLandauCompP_complete hO hst_sp c₀ (Nat.one_le_pow 8 _ (by have := cand.hm; omega))).2 hord
  obtain ⟨a_p, b_p, e₀, ha, hb, hd8, hAlt, hTop⟩ := hF1; let d := a_p * b_p; let H₀ := PhaseA_TW_HC_CD.coordCompGroup cand (GalLab f ℓ) c₀; have hph_inj := partActHom_injective ha hb (rfl : d = a_p * b_p)
  let P₀ := baseEquipartitionAB a_p b_p (by omega) (by omega); let x₀ : Fin d := ⟨0, by dsimp [d]; omega⟩; let y₁ : Fin d := ⟨a_p, by dsimp [d]; nlinarith⟩; let y₂ : Fin d := ⟨a_p + 1, by dsimp [d]; nlinarith⟩; let P₁ := partAct (Equiv.swap x₀ y₁) P₀; let P₂ := partAct (Equiv.swap x₀ y₂) P₀
  have hP_ne : P₀ ≠ P₁ ∧ P₀ ≠ P₂ ∧ P₁ ≠ P₂ := paF1_complete_hP_ne ha hb
  let ω₀ : Fin 3 ↪ Fin cand.m := ⟨fun i => e₀.symm (![P₀, P₁, P₂] i), fun i j hij => by have := e₀.symm.injective hij; fin_cases i <;> fin_cases j <;> simp_all [hP_ne.1.symm, hP_ne.2.1.symm, hP_ne.2.2.symm]⟩
  set Ω₃ := coordTupleEnum cand.l cand.m 3; set N₃ := Ω₃.length
  have hwr3 := fun lam => f1_wr_equivar_stable hle Ω₃ (nodup_coordTupleEnum cand.l cand.m 3) (fun w cp => (w.right cp.1, cp.2.trans (w.left (w.right cp.1)).toEmbedding)) (fun _ _ => Prod.ext rfl (by ext; rfl)) (fun _ _ _ _ _ _ => Prod.ext rfl (by ext; simp [Wr.mul_left_apply])) (fun _ _ _ _ => mem_coordTupleEnum _) (fun idx => coordTupleSLP cand st.tower.c₀ 3 lam (Ω₃.get idx)) (fun w _ i => by simp [slpVal_relabel_coordTupleSLP, List.getElem_idxOf])
  obtain ⟨lam₀, hlam0_mem, hlam0_inj⟩ := lin_sep_exists Ω₃ 3 (fun cp j => slpVal ℓ (coordFiberSLP cand st.tower.c₀ cp.1 (cp.2 j))) fun a _ b _ hne => paF1_tuple_sep hst_sp.tower_spec.theta_inj a b hne
  have hinj3 : Function.Injective fun idx : Fin N₃ => slpVal ℓ (coordTupleSLP cand st.tower.c₀ 3 lam₀ (Ω₃.get idx)) := fun i j hij => (List.nodup_iff_injective_get.mp (nodup_coordTupleEnum cand.l cand.m 3)).eq_iff.1 (hlam0_inj _ (List.get_mem _ _) _ (List.get_mem _ _) (by simpa [slpVal_coordTupleSLP] using hij))
  obtain ⟨lam₀', R₃, b₃, hres3⟩ := firstSomeLabResP_complete hO hg (stepBudget := N₃ * 4 * (f.natDegree + 1) + 1) (E := fun lam idx => coordTupleSLP cand st.tower.c₀ 3 lam (Ω₃.get idx)) hlam0_mem (hwr3 lam₀).choose_spec.1 hinj3
  have hglob3 := firstSomeLabResP_sound hO hg (fun lam _ => (hwr3 lam).choose_spec.1) hres3; obtain ⟨act3, -, heq3, hact3_iff⟩ := hwr3 lam₀'; have hspec3 := resFactorOrbitsP_spec hO (fun idx => coordTupleSLP cand st.tower.c₀ 3 lam₀' (Ω₃.get idx)) act3 heq3 hglob3.2.1 hglob3.2.2.1 hglob3.2.2.2
  obtain ⟨idx₀, hidx0, hget0⟩ := List.mem_iff_getElem.1 (mem_coordTupleEnum (c₀, ω₀)); obtain ⟨B₃, hB3, hi0⟩ := hspec3.2.1 ⟨idx₀, hidx0⟩; let O_glob := B₃.map Ω₃.get; have hO_nd : O_glob.Nodup := (hspec3.1 B₃ hB3).map (List.nodup_iff_injective_get.mp (nodup_coordTupleEnum cand.l cand.m 3))
  have hO_iff : ∀ q, q ∈ O_glob ↔ ∃ w : Wr cand.m cand.l, cand.wrToPerm w ∈ GalLab f ℓ ∧ (w.right c₀, ω₀.trans (w.left (w.right c₀)).toEmbedding) = q := fun q => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 (mem_coordTupleEnum q); rw [List.mem_map]; refine ⟨fun ⟨i, hi, he⟩ => ?_, fun hw => ⟨⟨j, hj⟩, (hspec3.2.2 B₃ hB3 ⟨idx₀, hidx0⟩ hi0 ⟨j, hj⟩).2 ((hact3_iff ⟨idx₀, hidx0⟩ ⟨j, hj⟩).2 (by simpa [hget0, Ω₃] using hw)), rfl⟩⟩; obtain ⟨w, hw, hwe⟩ := (hact3_iff ⟨idx₀, hidx0⟩ i).1 ((hspec3.2.2 B₃ hB3 ⟨idx₀, hidx0⟩ hi0 i).1 hi); exact ⟨w, hw, by simpa [hget0, Ω₃] using hwe.trans he⟩
  let toH₀ : Perm (Fin d) →* Perm (Fin cand.m) := (permCongrHom e₀.symm).toMonoidHom.comp (partActHom a_p b_p d)
  have htoH₀_e : ∀ g, permCongrHom e₀ (toH₀ g) = partActHom a_p b_p d g := fun g => by ext P; simp [toH₀, permCongrHom]
  have htoH₀_mem : ∀ g ∈ alternatingGroup (Fin d), toH₀ g ∈ H₀ := fun g hg => by
    obtain ⟨σ, hσ, he⟩ := hAlt (Subgroup.mem_map.2 ⟨g, hg, rfl⟩)
    have heq : toH₀ g = σ := by
      rw [show toH₀ g = e₀.symm.permCongr (partActHom a_p b_p d g) from rfl, he.symm]
      ext x
      simp [Equiv.permCongr_apply]
    exact heq ▸ hσ
  have hperm_of_H0 : ∀ σ ∈ H₀, ∃! g : Perm (Fin d), partActHom a_p b_p d g = permCongrHom e₀ σ := fun σ hσ => by obtain ⟨g, hg⟩ := hTop (Subgroup.mem_map.2 ⟨σ, hσ, rfl⟩); exact ⟨g, hg, fun g' hg' => hph_inj (hg'.trans hg.symm)⟩
  have hω_app : ∀ i, e₀ (ω₀ i) = ![P₀, P₁, P₂] i := fun i => e₀.apply_symm_apply _
  have hσ_of_g : ∀ g (i : Fin 3), e₀ (toH₀ g (ω₀ i)) = partAct g (![P₀, P₁, P₂] i) := fun g i => by
    show e₀ (e₀.symm (partActHom a_p b_p d g (e₀ (ω₀ i)))) = _
    rw [Equiv.apply_symm_apply, hω_app]; rfl
  have hstab_g : ∀ g, ω₀.trans (toH₀ g).toEmbedding = ω₀ → g x₀ = x₀ := fun g hω => by
    have hfix : ∀ i, partAct g (![P₀, P₁, P₂] i) = ![P₀, P₁, P₂] i := fun i => by
      have h := congrArg e₀ (congrFun (congrArg DFunLike.coe hω) i)
      rw [← hσ_of_g g i, ← hω_app i]
      exact h
    exact paF1_stab_x0_of_omega0 ha hb g (hfix 0) (hfix 1) (hfix 2)
  obtain ⟨π_c, _, _, _, htr_slice⟩ := paF1_glob_top_of_slice0 ((isPrimitiveGal_iff ℓ).1 hprim) hle c₀
  have hslice_w : ∀ c : Fin cand.l, ∃ w : Wr cand.m cand.l, cand.wrToPerm w ∈ GalLab f ℓ ∧ w.right c₀ = c ∧ (c = c₀ → w.left c₀ = 1) := fun c => by
    by_cases hc : c = c₀
    · rw [hc]; exact ⟨1, by rw [map_one]; exact (GalLab f ℓ).one_mem, by simp, fun _ => by simp⟩
    · obtain ⟨w, hw, hwc⟩ := paF1_slice_right hle π_c c₀ c (htr_slice c₀ c); exact ⟨w, hw, hwc, fun h => absurd h hc⟩
  choose w_c hw_c hwc_r hwc_l using hslice_w
  have hsymm_c : ∀ c, (w_c c).right.symm c = c₀ := fun c => (w_c c).right.symm_apply_eq.2 (hwc_r c).symm
  let O_at := f1SliceFilter (cand := cand) O_glob; have hO_at_iff : ∀ c ω, ω ∈ O_at c ↔ (c, ω) ∈ O_glob := fun c ω => by
    simp only [O_at, f1SliceFilter, List.mem_filterMap]
    constructor
    · rintro ⟨p, hp, heq⟩
      by_cases h : (p.1 == c) = true
      · rw [ite_eq_left h] at heq
        have hp1 : p.1 = c := eq_of_beq h
        have hp2 : p.2 = ω := Option.some.inj (by simpa using heq)
        rw [← hp1, ← hp2]
        exact hp
      · rw [ite_eq_right h] at heq
        cases heq
    · intro h
      exact ⟨(c, ω), h, by simp⟩
  have hO_at_nd : ∀ c, (O_at c).Nodup := fun c => by
    show (O_glob.filterMap (fun p => if p.1 == c then some p.2 else none)).Nodup
    refine hO_nd.filterMap (fun a a' b hb hb' => ?_)
    simp only [Option.mem_def] at hb hb'
    split_ifs at hb hb' with h1 h2
    · refine Prod.ext ?_ ?_
      · rw [eq_of_beq h1, eq_of_beq h2]
      · rw [Option.some.inj hb, Option.some.inj hb']
  have hO_at_bij : ∀ c ω', ω' ∈ O_at c ↔ ∃ ω ∈ O_at c₀, ω' = ω.trans ((w_c c).left c).toEmbedding := fun c ω' => by
    rw [hO_at_iff, hO_iff]
    constructor
    · rintro ⟨w, hw, hwe⟩
      have h1 : w.right c₀ = c := (Prod.mk.inj hwe).1
      have hsymm : (w_c c).right.symm c = c₀ := (w_c c).right.symm_apply_eq.2 (hwc_r c).symm
      have hw' : cand.wrToPerm ((w_c c)⁻¹ * w) ∈ GalLab f ℓ := by
        rw [map_mul, map_inv]; exact (GalLab f ℓ).mul_mem ((GalLab f ℓ).inv_mem (hw_c c)) hw
      have hr' : ((w_c c)⁻¹ * w).right c₀ = c₀ := by simp [hwc_r c, hsymm_c c, h1, hsymm]
      refine ⟨ω₀.trans (((w_c c)⁻¹ * w).left c₀).toEmbedding, (hO_at_iff c₀ _).2 ((hO_iff _).2 ⟨_, hw', Prod.ext hr' (by rw [hr'])⟩), ?_⟩
      have h2 : ω₀.trans (w.left (w.right c₀)).toEmbedding = ω' := (Prod.mk.inj hwe).2
      rw [← h2]; ext i; simp [Wr.mul_left_apply, Wr.inv_left_apply, hwc_r c, hsymm_c c, h1, hsymm]
    · rintro ⟨ω, hω, rfl⟩
      obtain ⟨w, hw, hwe⟩ := (hO_iff _).1 ((hO_at_iff c₀ ω).1 hω)
      have hrc : w.right c₀ = c₀ := (Prod.mk.inj hwe).1
      have h2 : ω₀.trans (w.left (w.right c₀)).toEmbedding = ω := (Prod.mk.inj hwe).2
      refine ⟨w_c c * w, by rw [map_mul]; exact (GalLab f ℓ).mul_mem (hw_c c) hw, Prod.ext (by simp [hrc, hwc_r c, hsymm_c c]) ?_⟩
      show ω₀.trans ((w_c c * w).left ((w_c c * w).right c₀)).toEmbedding = ω.trans ((w_c c).left c).toEmbedding
      have hsymm : (w_c c).right.symm c = c₀ := (w_c c).right.symm_apply_eq.2 (hwc_r c).symm
      rw [← h2]; ext i; simp [Wr.mul_left_apply, hwc_r c, hsymm_c c, hrc, hsymm]
  obtain ⟨gx, hgxA, hgx0⟩ := paF1_exists_gx (d := d) (by dsimp [d]; omega) x₀ rfl
  have hd_le_O : 8 ≤ (O_at c₀).length := by
    let fO : Fin d → Fin 3 ↪ Fin cand.m := fun x => ω₀.trans (toH₀ (gx x)).toEmbedding
    have hfO_inj : Function.Injective fO := fun x y hxy => by
      have he : ω₀.trans (toH₀ ((gx y)⁻¹ * gx x)).toEmbedding = ω₀ := by
        refine DFunLike.ext _ _ fun i => ?_
        have h1 : toH₀ (gx x) (ω₀ i) = toH₀ (gx y) (ω₀ i) := congrFun (congrArg DFunLike.coe hxy) i
        show toH₀ ((gx y)⁻¹ * gx x) (ω₀ i) = ω₀ i
        rw [map_mul, map_inv, Perm.mul_apply, h1]
        exact Equiv.symm_apply_apply _ _
      have hstab := hstab_g ((gx y)⁻¹ * gx x) he
      rw [Perm.mul_apply, Perm.inv_eq_iff_eq, hgx0, hgx0] at hstab
      exact hstab
    have hcard_le : Fintype.card (Fin d) ≤ (O_at c₀).length := by rw [← List.toFinset_card_of_nodup (hO_at_nd c₀)]; exact Finset.card_le_card_of_injOn fO (fun x _ => List.mem_toFinset.2 ((hO_at_iff _ _).2 ((hO_iff _).2 (let ⟨w, hw, hrc, hlc⟩ := (f1_mem_coordCompGroup cand (GalLab f ℓ) c₀ _).1 (htoH₀_mem _ (hgxA x)); ⟨w, hw, Prod.ext hrc (by simp [hlc, hrc, fO])⟩)))) (fun _ _ _ _ h => hfO_inj h)
    rw [Fintype.card_fin] at hcard_le; exact hd8.trans hcard_le
  have hO_len_eq : ∀ c, (O_at c).length = (O_at c₀).length := fun c => by rw [← List.toFinset_card_of_nodup (hO_at_nd c), ← List.toFinset_card_of_nodup (hO_at_nd c₀)]; exact (Finset.card_bij (fun ω _ => ω.trans ((w_c c).left c).toEmbedding) (fun ω hω => List.mem_toFinset.2 ((hO_at_bij c _).2 ⟨ω, List.mem_toFinset.1 hω, rfl⟩)) (fun _ _ _ _ h => DFunLike.ext _ _ fun i => ((w_c c).left c).injective (congrFun (congrArg DFunLike.coe h) i)) (fun ω' hω' => by obtain ⟨ω, hω, rfl⟩ := (hO_at_bij c ω').1 (List.mem_toFinset.1 hω'); exact ⟨ω, List.mem_toFinset.2 hω, rfl⟩)).symm
  have hO_cand : O_glob ∈ (filterFinOrbs Ω₃.get (fun _ => true) id ((resFactorOrbitsP R₃ b₃ N₃).run O)).filter fun O_glob => let d0 := (f1SliceFilter (cand := cand) O_glob c₀).length; 8 ≤ d0 && (List.finRange cand.l).all fun c => (f1SliceFilter (cand := cand) O_glob c).length == d0 := List.mem_filter.2 ⟨List.mem_filter.2 ⟨List.mem_map.2 ⟨B₃, hB3, by simp [O_glob]⟩, by simp; exact List.ne_nil_of_mem (a := (c₀, ω₀)) ((hO_iff _).2 ⟨1, (by rw [map_one]; exact (GalLab f ℓ).one_mem), Prod.ext rfl (by ext; rfl)⟩)⟩, by simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]; exact ⟨hd_le_O, hO_len_eq⟩⟩
  obtain ⟨σ₀, h_m, u₀, u₁, hu01, hu_div, hux, hu1x, huy1, hu1y1, huy2, hu1y2, hσ0A, hhmA, hhm_x0, hhm_nfix, hσ0_fix, hgen_hm⟩ := paF1_star_alt ha hb hd8
  have hω_hm_ne : ω₀.trans (toH₀ h_m).toEmbedding ≠ ω₀ := fun he => hhm_nfix fun i => by have h := congrArg e₀ (congrFun (congrArg DFunLike.coe he) i); change e₀ (toH₀ h_m (ω₀ i)) = e₀ (ω₀ i) at h; rwa [hσ_of_g h_m i, hω_app i] at h
  have hp0_mem : (c₀, ω₀, ω₀.trans (toH₀ h_m).toEmbedding) ∈ f1PairEnum cand O_glob := List.mem_flatMap.2 ⟨(c₀, ω₀), (hO_iff _).2 ⟨1, (by rw [map_one]; exact (GalLab f ℓ).one_mem), Prod.ext rfl (by ext; rfl)⟩, List.mem_filterMap.2 ⟨(c₀, ω₀.trans (toH₀ h_m).toEmbedding), (let ⟨w, hw, hrc, hlc⟩ := (f1_mem_coordCompGroup cand (GalLab f ℓ) c₀ _).1 (htoH₀_mem h_m hhmA); (hO_iff _).2 ⟨w, hw, Prod.ext hrc (by simp [hrc, hlc])⟩), by simp [hω_hm_ne.symm]⟩⟩
  let P_glob := f1PairEnum cand O_glob; have hN2_ne : P_glob.length ≠ 0 := List.length_pos_of_mem hp0_mem |>.ne'
  obtain ⟨hP_nd, hP_mem, hwr2⟩ := f1_pair_setup hle O_glob hO_nd (fun w hw cp hcp => by obtain ⟨w1, hw1, rfl⟩ := (hO_iff cp).1 hcp; exact (hO_iff _).2 ⟨w * w1, by rw [map_mul]; exact (GalLab f ℓ).mul_mem hw hw1, Prod.ext rfl (by ext i; simp [Wr.mul_left_apply])⟩) st.tower.c₀
  obtain ⟨lam2, hlam2_mem, hlam2_inj⟩ := lin_sep_exists P_glob 6 (fun p j => slpVal ℓ (coordFiberSLP cand st.tower.c₀ p.1 (if h : j.1 < 3 then p.2.1 ⟨j.1, h⟩ else p.2.2 ⟨j.1 - 3, by omega⟩))) fun p₁ _ p₂ _ hne => paF1_pair_sep hst_sp.tower_spec.theta_inj p₁ p₂ hne
  have hinj2 : Function.Injective fun idx : Fin P_glob.length => slpVal ℓ (f1PairSLP cand st.tower.c₀ lam2 (P_glob.get idx)) := fun i j hij => hP_nd.get_inj_iff.1 (hlam2_inj _ (List.get_mem _ _) _ (List.get_mem _ _) (by simpa [f1_slpVal_pairSLP] using hij))
  obtain ⟨lam2', R2, b2, hres2⟩ := firstSomeLabResP_complete hO hg (stepBudget := P_glob.length * 7 * (f.natDegree + 1) + 1) (E := fun lam idx => f1PairSLP cand st.tower.c₀ lam (P_glob.get idx)) hlam2_mem (hwr2 lam2).choose_spec.1 hinj2
  have hglob2 := firstSomeLabResP_sound hO hg (fun lam _ => (hwr2 lam).choose_spec.1) hres2; obtain ⟨act2, -, heq2, hact2_iff⟩ := hwr2 lam2'; have hspec2 := resFactorOrbitsP_spec hO (fun idx => f1PairSLP cand st.tower.c₀ lam2' (P_glob.get idx)) act2 heq2 hglob2.2.1 hglob2.2.2.1 hglob2.2.2.2
  have hpairS : ∃ pairOrbs, (firstSomeOrbitsFilterP f a P_glob.length (P_glob.length * 7 * (f.natDegree + 1) + 1) ((List.range (P_glob.length ^ 2 * 6 + 1)).map (· + 1)) (fun lam idx => f1PairSLP cand st.tower.c₀ lam (P_glob.get idx)) P_glob.get (fun _ => true) id).run O = some pairOrbs := ⟨_, paF1_orbsFilter_run _ _ _ hres2⟩
  obtain ⟨pairOrbs, hpair⟩ := hpairS; obtain ⟨ip0, hip0, hgetp0⟩ := List.mem_iff_getElem.1 hp0_mem; obtain ⟨B₂, hB2, hip0_mem⟩ := hspec2.2.1 ⟨ip0, hip0⟩
  let blk := B₂.map P_glob.get; have hblk_mem : blk ∈ pairOrbs := by obtain rfl := Option.some.inj ((paF1_orbsFilter_run P_glob.get (fun _ => true) id hres2).symm.trans hpair); exact List.mem_filter.2 ⟨List.mem_map.2 ⟨B₂, hB2, by simp [blk]⟩, by simp; exact List.ne_nil_of_mem (List.mem_map.2 ⟨⟨ip0, hip0⟩, hip0_mem, rfl⟩)⟩
  have hp0_blk : (c₀, ω₀, ω₀.trans (toH₀ h_m).toEmbedding) ∈ blk := List.mem_map.2 ⟨⟨ip0, hip0⟩, hip0_mem, hgetp0⟩
  have hblk_iff : ∀ q, q ∈ blk ↔ ∃ w : Wr cand.m cand.l, cand.wrToPerm w ∈ GalLab f ℓ ∧ (w.right c₀, ω₀.trans (w.left (w.right c₀)).toEmbedding, (ω₀.trans (toH₀ h_m).toEmbedding).trans (w.left (w.right c₀)).toEmbedding) = q := fun q => by
    by_cases hq : q ∈ P_glob
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hq
      rw [List.mem_map]
      refine ⟨fun ⟨i, hi, he⟩ => ?_, fun hw => ⟨⟨j, hj⟩, (hspec2.2.2 B₂ hB2 ⟨ip0, hip0⟩ hip0_mem ⟨j, hj⟩).2 ((hact2_iff ⟨ip0, hip0⟩ ⟨j, hj⟩).2 (by simpa [hgetp0, P_glob] using hw)), rfl⟩⟩
      obtain ⟨w, hw, hwe⟩ := (hact2_iff ⟨ip0, hip0⟩ i).1 ((hspec2.2.2 B₂ hB2 ⟨ip0, hip0⟩ hip0_mem i).1 hi)
      exact ⟨w, hw, by simpa [hgetp0, P_glob] using hwe.trans he⟩
    · refine ⟨fun hm => absurd (by obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hm; exact List.get_mem _ _) hq, fun ⟨w, hw, hwe⟩ => absurd (hwe ▸ hP_mem w _ hw hp0_mem) hq⟩
  let Γ := f1GraphOfPairOrb cand O_glob blk; let comps := graphComponents Γ; let parts_at := f1PartsAt O_glob comps
  let baseVal : (c : Fin cand.l) → (ω : Fin 3 ↪ Fin cand.m) → Fin d := fun c ω => if h : (c, ω) ∈ O_glob then let w := ((hO_iff _).1 h).choose; let hw := ((hO_iff _).1 h).choose_spec; have hmem : ((w_c c)⁻¹ * w).left c₀ ∈ H₀ := (f1_mem_coordCompGroup cand (GalLab f ℓ) c₀ _).2 ⟨(w_c c)⁻¹ * w, by rw [map_mul, map_inv]; exact (GalLab f ℓ).mul_mem ((GalLab f ℓ).inv_mem (hw_c c)) hw.1, by have hrc0 : w.right c₀ = c := (Prod.mk.inj hw.2).1; simp [hwc_r c, hsymm_c c, hrc0], rfl⟩; (hperm_of_H0 _ hmem).choose x₀ else x₀
  have hbaseVal_w : ∀ c w (hw : cand.wrToPerm w ∈ GalLab f ℓ) (hrc : w.right c₀ = c) g, partActHom a_p b_p d g = permCongrHom e₀ (((w_c c)⁻¹ * w).left c₀) → baseVal c (ω₀.trans (w.left c).toEmbedding) = g x₀ := fun c w hw hrc g hg => by
    have hmem : (c, ω₀.trans (w.left c).toEmbedding) ∈ O_glob := (hO_iff _).2 ⟨w, hw, Prod.ext hrc (by rw [hrc])⟩; dsimp only [baseVal]; rw [dif_pos hmem]; let w' := ((hO_iff _).1 hmem).choose; have hw' := ((hO_iff _).1 hmem).choose_spec; have hrc' : w'.right c₀ = c := (Prod.ext_iff.1 hw'.2).1
    have hmem' : ((w_c c)⁻¹ * w').left c₀ ∈ H₀ := (f1_mem_coordCompGroup cand (GalLab f ℓ) c₀ _).2 ⟨(w_c c)⁻¹ * w', by rw [map_mul, map_inv]; exact (GalLab f ℓ).mul_mem ((GalLab f ℓ).inv_mem (hw_c c)) hw'.1, by simp [hwc_r c, hsymm_c c, hrc'], rfl⟩; let g' := (hperm_of_H0 _ hmem').choose; have hg' := (hperm_of_H0 _ hmem').choose_spec.1
    have heq_left : (((w_c c)⁻¹ * w').left c₀)⁻¹ * ((w_c c)⁻¹ * w).left c₀ = (w'.left c)⁻¹ * w.left c := by simp [Wr.mul_left_apply, Wr.inv_left_apply, hwc_r c, hsymm_c c, mul_assoc]
    have hstab_ω : ω₀.trans ((w'.left c)⁻¹ * w.left c).toEmbedding = ω₀ := DFunLike.ext _ _ fun i => by
      have hwe : (w'.left c) (ω₀ i) = (w.left c) (ω₀ i) := by
        have h := congrFun (congrArg DFunLike.coe (Prod.mk.inj hw'.2).2) i
        rw [hrc'] at h
        exact h
      show ((w'.left c)⁻¹ * w.left c) (ω₀ i) = ω₀ i
      rw [Perm.mul_apply, ← hwe]
      exact Equiv.symm_apply_apply _ _
    have hto_eq : toH₀ (g'⁻¹ * g) = (w'.left c)⁻¹ * w.left c := by
      apply (permCongrHom e₀).injective
      rw [htoH₀_e, map_mul, map_inv, hg', hg, ← heq_left, map_mul, map_inv]
    have hfix0 := hstab_g (g'⁻¹ * g) (by rwa [hto_eq])
    rw [Perm.mul_apply, Perm.inv_eq_iff_eq] at hfix0
    exact hfix0.symm
  have hgV_w : ∀ w (hw : cand.wrToPerm w ∈ GalLab f ℓ), ∃ g_V : Perm (Fin O_glob.length), (∀ u, O_glob.get (g_V u) = (w.right (O_glob.get u).1, (O_glob.get u).2.trans (w.left (w.right (O_glob.get u).1)).toEmbedding)) ∧ ∀ i j, Γ.toGraph.Adj (g_V i) (g_V j) ↔ Γ.toGraph.Adj i j := fun w hw => f1_graph_aut_of_wr cand O_glob hO_nd blk w (fun cp hcp => by
      obtain ⟨w1, hw1, rfl⟩ := (hO_iff cp).1 hcp
      exact (hO_iff _).2 ⟨w * w1, by rw [map_mul]; exact (GalLab f ℓ).mul_mem hw hw1, Prod.ext rfl (by ext i; simp [Wr.mul_left_apply])⟩) fun p hp => by
    simp only [hblk_iff]
    constructor <;> rintro ⟨w1, hw1, hwe1⟩
    · exact ⟨w * w1, by rw [map_mul]; exact (GalLab f ℓ).mul_mem hw hw1, by rw [← hwe1]; exact Prod.ext rfl (Prod.ext (by ext i; simp [Wr.mul_left_apply]) (by ext i; simp [Wr.mul_left_apply]))⟩
    · refine ⟨w⁻¹ * w1, by rw [map_mul, map_inv]; exact (GalLab f ℓ).mul_mem ((GalLab f ℓ).inv_mem hw) hw1, ?_⟩
      have hr1 : w1.right c₀ = w.right p.1 := (Prod.mk.inj hwe1).1
      have h2 := Prod.mk.inj (Prod.mk.inj hwe1).2
      refine Prod.ext (by simp [hr1]) (Prod.ext (DFunLike.ext _ _ fun i => by simpa [Wr.mul_left_apply, Wr.inv_left_apply, hr1] using congrArg (fun t => (w.left (w.right p.1))⁻¹ t) (congrFun (congrArg DFunLike.coe h2.1) i)) (DFunLike.ext _ _ fun i => by simpa [Wr.mul_left_apply, Wr.inv_left_apply, hr1] using congrArg (fun t => (w.left (w.right p.1))⁻¹ t) (congrFun (congrArg DFunLike.coe h2.2) i)))
  have hreach_aut : ∀ (gV : Perm (Fin O_glob.length)), (∀ i j, Γ.toGraph.Adj (gV i) (gV j) ↔ Γ.toGraph.Adj i j) → ∀ u v : Fin O_glob.length, Γ.toGraph.Reachable u v → Γ.toGraph.Reachable (gV u) (gV v) := fun gV hgV u v ⟨wk⟩ => (SimpleGraph.Walk.map ⟨gV, fun hab => (hgV _ _).2 hab⟩ wk).reachable
  have hstep_eq : ∀ c (ωu ωv : Fin 3 ↪ Fin cand.m), (c, ωu, ωv) ∈ blk → baseVal c ωu = baseVal c ωv := fun c ωu ωv hmem => by
    obtain ⟨w, hw, hwe⟩ := (hblk_iff _).1 hmem
    have h1 : w.right c₀ = c := (Prod.mk.inj hwe).1
    have h2 := Prod.mk.inj (Prod.mk.inj hwe).2
    have hwinv : w.right.symm c = c₀ := w.right.symm_apply_eq.2 h1.symm
    have hmem_w : ((w_c c)⁻¹ * w).left c₀ ∈ H₀ := (f1_mem_coordCompGroup cand (GalLab f ℓ) c₀ _).2 ⟨(w_c c)⁻¹ * w, by rw [map_mul, map_inv]; exact (GalLab f ℓ).mul_mem ((GalLab f ℓ).inv_mem (hw_c c)) hw, by simp [hwc_r c, hsymm_c c, h1], rfl⟩
    obtain ⟨gw, hgw, -⟩ := hperm_of_H0 _ hmem_w
    obtain ⟨whm, hwhm, hwhm_r, hwhm_l⟩ := (f1_mem_coordCompGroup cand (GalLab f ℓ) c₀ (toH₀ h_m)).1 (htoH₀_mem h_m hhmA)
    have hmem_whm : ((w_c c)⁻¹ * (w * whm)).left c₀ = ((w_c c)⁻¹ * w).left c₀ * whm.left c₀ := by
      simp [Wr.mul_left_apply, Wr.inv_left_apply, hwc_r c, hsymm_c c, h1, hwinv, mul_assoc]
    have hgw_hm : partActHom a_p b_p d (gw * h_m) = permCongrHom e₀ (((w_c c)⁻¹ * (w * whm)).left c₀) := by
      rw [map_mul, hmem_whm, map_mul, hgw, hwhm_l]
      exact congrArg _ (htoH₀_e h_m).symm
    have hbu : baseVal c ωu = gw x₀ := by
      rw [← h2.1, h1]; exact hbaseVal_w c w hw h1 gw hgw
    have hωv : ω₀.trans ((w * whm).left c).toEmbedding = ωv := by
      rw [← h2.2]; ext i; simp [Wr.mul_left_apply, hwinv, hwhm_r, hwhm_l, h1]
    have hbv : baseVal c ωv = (gw * h_m) x₀ := by
      rw [← hωv]; exact hbaseVal_w c (w * whm) (by rw [map_mul]; exact (GalLab f ℓ).mul_mem hw hwhm) (by simp [h1, hwhm_r]) (gw * h_m) hgw_hm
    rw [hbu, hbv, Perm.mul_apply, hhm_x0]
  have hΓ_reach : ∀ i j : Fin O_glob.length, Γ.toGraph.Reachable i j ↔ (O_glob.get i).1 = (O_glob.get j).1 ∧ baseVal (O_glob.get i).1 (O_glob.get i).2 = baseVal (O_glob.get j).1 (O_glob.get j).2 :=
    paF1_complete_reach_iff cand c₀ O_glob hO_nd blk ha hb e₀ ω₀ toH₀ htoH₀_e htoH₀_mem hperm_of_H0
      hω_app hσ_of_g hstab_g w_c hw_c hwc_r hsymm_c σ₀ h_m hu01 hu_div hux hu1x huy1 hu1y1 huy2 hu1y2
      hσ0A hhmA hhm_x0 hσ0_fix hgen_hm hO_iff hblk_iff hω_hm_ne hp0_blk baseVal hbaseVal_w hgV_w hstep_eq
  obtain ⟨hcomp_c, h_bij_B, hcover, hdisj_gen, hcomp_inv⟩ :=
    paF1_complete_parts_props cand c₀ O_glob hO_nd blk O_at hO_at_iff e₀ ω₀ toH₀ htoH₀_e htoH₀_mem
      w_c hw_c hwc_r gx hgxA hgx0 hO_iff baseVal hbaseVal_w hgV_w hΓ_reach
  have hparts_nd : ∀ c, (parts_at c).Nodup := fun c => paF1_partsAt_nodup O_glob hO_nd blk c
  have hd_eq : ∀ c, (parts_at c).length = d := fun c => (h_bij_B c).2; let dc := (parts_at c₀).length; have hdc : dc = d := hd_eq c₀
  have hord_e0 : Nat.card (Equipartition a_p b_p d) ^ 8 < Nat.card (H₀.map (permCongrHom e₀).toMonoidHom) := by rw [Subgroup.card_map_of_injective (permCongrHom e₀).injective, Nat.card_congr e₀.symm, Nat.card_eq_fintype_card, Fintype.card_fin]; exact hord
  obtain ⟨_, hsq, _⟩ := f1_d_ge_eight_and_four_pow_lt ha hb hTop hord_e0; rw [Nat.card_congr e₀.symm, Nat.card_eq_fintype_card, Fintype.card_fin] at hsq
  have hdc_eq : ∀ c, (parts_at c).length = dc := fun c => (hd_eq c).trans hdc.symm
  have hdle : d ≤ cand.m := by
    by_contra hcon
    have h3 : (cand.m + 1) ^ 2 ≤ (a_p * b_p) ^ 2 := Nat.pow_le_pow_left (Nat.succ_le_of_lt (not_le.1 hcon)) 2
    have h1 := Nat.pow_le_pow_left hsq 2
    have h2 := Nat.sqrt_le' (2 * cand.m)
    have hm2 := cand.hm
    nlinarith
  have hvalid : ∀ c, validBlockPartsB (O_at c) (parts_at c) = true := fun c => by
    simp only [validBlockPartsB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true']
    refine ⟨⟨⟨⟨⟨hO_at_nd c, ?_⟩, ?_⟩, fun B hB => ?_⟩, fun ω hω => ?_⟩, fun i j => ?_⟩
    · rw [hd_eq c]; omega
    · rw [hd_eq c]; exact hdle
    · obtain ⟨hne, hnd, hsub, -⟩ := hcomp_c c B hB
      refine ⟨⟨?_, hnd⟩, fun ω hω => ?_⟩
      · rw [Bool.eq_false_iff]; intro hemp; exact hne (List.isEmpty_iff.1 hemp)
      · exact hsub ω hω
    · exact hcover c ω hω
    · by_cases hij : i = j
      · exact Or.inl hij
      · right
        intro ω hωi
        rw [Bool.eq_false_iff]; intro hωj
        have hωj' : ω ∈ (parts_at c).get j := by simpa using hωj
        exact hij ((hparts_nd c).get_inj_iff.1 (hdisj_gen c _ (List.get_mem _ i) _ (List.get_mem _ j) ω (by simpa using hωi) hωj'))
  have hhd_chk : ¬ !(8 ≤ dc ∧ dc ≤ Nat.sqrt (2 * cand.m) ∧ (List.finRange cand.l).all (fun c => decide ((parts_at c).length = dc) && validBlockPartsB (O_at c) (parts_at c))) := by
    have hall : ((List.finRange cand.l).all fun c => decide ((parts_at c).length = dc) && validBlockPartsB (O_at c) (parts_at c)) = true := by
      simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true, decide_eq_true_eq]
      exact fun c => ⟨hdc_eq c, hvalid c⟩
    have hP : 8 ≤ dc ∧ dc ≤ Nat.sqrt (2 * cand.m) ∧ ((List.finRange cand.l).all fun c => decide ((parts_at c).length = dc) && validBlockPartsB (O_at c) (parts_at c)) = true := ⟨hdc ▸ hd8, hdc ▸ hsq, hall⟩
    simp [hP]
  have hsys : ∀ c : Fin cand.l, IsTupleBlockSystem (O_at c) (parts_at c) (PhaseA_TW_HC_CD.coordCompGroup cand (GalLab f ℓ) c) := fun c => (validBlockPartsB_spec (hvalid c) fun σ hσ B hB => by
    obtain ⟨w, hw, hwc, rfl⟩ := (f1_mem_coordCompGroup cand (GalLab f ℓ) c σ).1 hσ
    obtain ⟨B', hB', -, -, hbij⟩ := hcomp_inv w hw c B hB
    exact ⟨B', hwc ▸ hB', fun ω => by simpa [hwc] using hbij ω⟩).1
  let actB : Wr cand.m cand.l → Fin cand.l × Fin dc → Fin cand.l × Fin dc := fun w cj => if hw : cand.wrToPerm w ∈ GalLab f ℓ then (w.right cj.1, Fin.cast (hdc_eq (w.right cj.1)) (List.get_of_mem (hcomp_inv w hw cj.1 ((parts_at cj.1).get (Fin.cast (hdc_eq cj.1).symm cj.2)) (List.get_mem _ _)).choose_spec.1).choose) else cj
  have hcast_c : ∀ (c' c'' : Fin cand.l) (h : c' = c'') (j : Fin dc) (ω : Fin 3 ↪ Fin cand.m), ω ∈ (parts_at c').get (Fin.cast (hdc_eq c').symm j) → ω ∈ (parts_at c'').get (Fin.cast (hdc_eq c'').symm j) := by
    rintro _ _ rfl _ _ h; exact h
  have hactB_spec : ∀ w (hw : cand.wrToPerm w ∈ GalLab f ℓ) cj, (actB w cj).1 = w.right cj.1 ∧ ∀ ω', ω' ∈ (parts_at (actB w cj).1).get (Fin.cast (hdc_eq _).symm (actB w cj).2) ↔ ∃ ω₀ ∈ (parts_at cj.1).get (Fin.cast (hdc_eq cj.1).symm cj.2), ω' = ω₀.trans (w.left (w.right cj.1)).toEmbedding := fun w hw cj => by
    have e : actB w cj = (w.right cj.1, Fin.cast (hdc_eq (w.right cj.1)) (List.get_of_mem (hcomp_inv w hw cj.1 ((parts_at cj.1).get (Fin.cast (hdc_eq cj.1).symm cj.2)) (List.get_mem _ _)).choose_spec.1).choose) := dif_pos hw
    have h1 : (actB w cj).1 = w.right cj.1 := by rw [e]
    refine ⟨h1, fun ω' => ?_⟩
    have hsp := (hcomp_inv w hw cj.1 ((parts_at cj.1).get (Fin.cast (hdc_eq cj.1).symm cj.2)) (List.get_mem _ _)).choose_spec
    have hge := (List.get_of_mem hsp.1).choose_spec
    have h2 : (actB w cj).2 = Fin.cast (hdc_eq (w.right cj.1)) (List.get_of_mem hsp.1).choose := by rw [e]
    refine (Iff.intro (hcast_c _ _ h1 _ ω') (hcast_c _ _ h1.symm _ ω')).trans ?_
    rw [h2]
    have hgg : (parts_at (w.right cj.1)).get (Fin.cast (hdc_eq (w.right cj.1)).symm (Fin.cast (hdc_eq (w.right cj.1)) (List.get_of_mem hsp.1).choose)) = _ := hge
    rw [hgg]; exact hsp.2.2.2 ω'
  have hactB_uniq : ∀ w (hw : cand.wrToPerm w ∈ GalLab f ℓ) c j j', (∀ ω', ω' ∈ (parts_at (w.right c)).get (Fin.cast (hdc_eq (w.right c)).symm j') ↔ ∃ ω₀ ∈ (parts_at c).get (Fin.cast (hdc_eq c).symm j), ω' = ω₀.trans (w.left (w.right c)).toEmbedding) → (actB w (c, j)).2 = j' := fun w hw c j j' h => by by_contra hne; have hsp := hactB_spec w hw (c, j); obtain ⟨ω₀, hω₀⟩ := List.exists_mem_of_ne_nil _ ((hsys c).1 _ (List.get_mem _ _)); exact (hsys (w.right c)).2.2.2.1 _ _ (Fin.cast_injective _ |>.ne hne) _ (hcast_c _ _ hsp.1 _ _ ((hsp.2 _).2 ⟨ω₀, hω₀, rfl⟩)) ((h _).2 ⟨ω₀, hω₀, rfl⟩)
  have hB_m3 : ∀ c B, B ∈ parts_at c → B.length ≤ cand.m ^ 3 := fun c B hB => by have hndB := (hcomp_c c B hB).2.1; rw [← List.toFinset_card_of_nodup hndB]; exact (Finset.card_le_univ _).trans ((Fintype.card_le_of_injective DFunLike.coe DFunLike.coe_injective).trans (by simp [Fintype.card_fun]))
  have hinj_c0 : Function.Injective fun p : Fin cand.l × (Fin 3 ↪ Fin cand.m) => slpVal ℓ (coordTupleSLP cand st.tower.c₀ 3 lam₀' p) := fun p₁ p₂ hp => by obtain ⟨i₁, hi1, rfl⟩ := List.mem_iff_getElem.1 (mem_coordTupleEnum p₁); obtain ⟨i₂, hi2, rfl⟩ := List.mem_iff_getElem.1 (mem_coordTupleEnum p₂); exact congrArg Ω₃.get (hglob3.2.1 hp)
  have hdisj_parts : ∀ c (j₁ j₂ : Fin dc), j₁ ≠ j₂ → ∀ ω, ω ∈ (parts_at c).get (Fin.cast (hdc_eq c).symm j₁) → ω ∈ (parts_at c).get (Fin.cast (hdc_eq c).symm j₂) → False := fun c j₁ j₂ hne ω h1 h2 => (hsys c).2.2.2.1 _ _ (Fin.cast_injective _ |>.ne hne) ω h1 h2
  obtain ⟨c₁, hc1_mem, hc1_inj⟩ := f1_block_sym_sep ℓ cand st.tower.c₀ lam₀' hinj_c0 parts_at hdc_eq (fun c B hB => (hcomp_c c B hB).1) hB_m3 hdisj_parts
  let P_all := (List.finRange cand.l).flatMap fun c => (List.finRange dc).map fun j => (c, j)
  have hP_all_nd : P_all.Nodup := List.nodup_flatMap.2 ⟨fun _ _ => (List.nodup_finRange _).map fun _ _ h => congrArg Prod.snd h, (List.nodup_finRange cand.l).imp fun {a b} hne _ h1 h2 => hne <| by simp only [List.mem_map, List.mem_finRange, true_and] at h1 h2; obtain ⟨_, rfl⟩ := h1; obtain ⟨_, he⟩ := h2; exact ((Prod.ext_iff.1 he).1).symm⟩
  have hwrP := paF1_complete_actB_wr cand hle parts_at dc hdc_eq (fun c B hB => (hcomp_c c B hB).2.1) actB hactB_spec hactB_uniq st.tower.c₀ lam₀'
  obtain ⟨c₁', R_b, b_b, hblkRes⟩ := firstSomeLabResP_complete hO hg (stepBudget := P_all.length * (O_glob.length * 4 + 1) * (f.natDegree + 1) + 1) (E := fun c₁' idx => (f1BlockSymFiberE cand st.tower.c₀ lam₀' c₁' (P_all.get idx).1 ((parts_at (P_all.get idx).1).get (Fin.cast (hdc_eq (P_all.get idx).1).symm (P_all.get idx).2))).toSLP) hc1_mem (hwrP c₁) hc1_inj
  have hglobB := firstSomeLabResP_sound hO hg (fun c₁' _ => hwrP c₁') hblkRes
  let T_all := (List.finRange cand.l).flatMap fun c => (List.finRange cand.m).flatMap fun x => (List.finRange dc).flatMap fun j₁ => (List.finRange dc).map fun j₂ => (c, x, j₁, j₂)
  have hwrT_full := fun lam => f1_trip_wr_stable hle O_glob hO_nd blk parts_at rfl hdc_eq hsys actB hactB_spec hactB_uniq st.tower.c₀ lam₀' c₁' lam
  have hT_nd : T_all.Nodup := (hwrT_full 0).1
  have hwrT := fun lam => (hwrT_full lam).2
  obtain ⟨lamT, hlamT_mem, hlamT_inj⟩ := lin_sep_exists T_all 3 (fun q j => ![slpVal ℓ (coordFiberSLP cand st.tower.c₀ q.1 q.2.1), slpVal ℓ (f1BlockSymFiberE cand st.tower.c₀ lam₀' c₁' q.1 ((parts_at q.1).get (Fin.cast (hdc_eq q.1).symm q.2.2.1))).toSLP, slpVal ℓ (f1BlockSymFiberE cand st.tower.c₀ lam₀' c₁' q.1 ((parts_at q.1).get (Fin.cast (hdc_eq q.1).symm q.2.2.2))).toSLP] j) fun q₁ _ q₂ _ hne =>
    paF1_complete_sep_T_aux cand st.tower.c₀ hst_sp.tower_spec.theta_inj parts_at dc hdc_eq lam₀' c₁' (fun i j h => hglobB.2.1 h) q₁ q₂ hne
  have hinjT : Function.Injective fun idx : Fin T_all.length => slpVal ℓ (f1TripSLP cand st.tower.c₀ lam₀' c₁' parts_at dc lamT hdc_eq (T_all.get idx)) := fun i j hij => hT_nd.get_inj_iff.1 (hlamT_inj _ (List.get_mem _ _) _ (List.get_mem _ _) (by simpa [f1_slpVal_tripSLP] using hij))
  obtain ⟨lamT', RT, bT, hresT⟩ := firstSomeLabResP_complete hO hg (stepBudget := T_all.length * (O_glob.length * 4 + 2) * (f.natDegree + 1) + 1) (E := fun lam idx => f1TripSLP cand st.tower.c₀ lam₀' c₁' parts_at dc lam hdc_eq (T_all.get idx)) hlamT_mem (hwrT lamT).choose_spec.1 hinjT
  have hglobT := firstSomeLabResP_sound hO hg (fun lam _ => (hwrT lam).choose_spec.1) hresT; obtain ⟨actT, -, heqT, hactT_iff⟩ := hwrT lamT'; have hspecT := resFactorOrbitsP_spec hO (fun idx => f1TripSLP cand st.tower.c₀ lam₀' c₁' parts_at dc lamT' hdc_eq (T_all.get idx)) actT heqT hglobT.2.1 hglobT.2.2.1 hglobT.2.2.2
  have htripS : ∃ tripOrbs, (firstSomeOrbitsFilterP f a T_all.length (T_all.length * (O_glob.length * 4 + 2) * (f.natDegree + 1) + 1) ((List.range (T_all.length ^ 2 * 3 + 1)).map (· + 1)) (fun lam idx => f1TripSLP cand st.tower.c₀ lam₀' c₁' parts_at dc lam hdc_eq (T_all.get idx)) T_all.get (fun _ => true) id).run O = some tripOrbs := ⟨_, paF1_orbsFilter_run _ _ _ hresT⟩
  obtain ⟨tripOrbs, htrip⟩ := htripS
  let blockPtFn : Fin cand.l → Fin dc → Fin d := fun c j => baseVal c (((parts_at c).get (Fin.cast (hdc_eq c).symm j)).head ((hsys c).1 _ (List.get_mem _ _)))
  have hblockPt_bij : ∀ c, Function.Bijective (blockPtFn c) := fun c => (Fintype.bijective_iff_injective_and_card _).2 ⟨fun j₁ j₂ hj => by have heq := (h_bij_B c).1 _ (List.get_mem _ _) _ (List.get_mem _ _) _ _ hj; exact Fin.cast_injective _ ((hparts_nd c).get_inj_iff.1 heq), by simp [dc, hdc]⟩
  let blockPt : Fin cand.l → Fin dc ≃ Fin d := fun c => Equiv.ofBijective (blockPtFn c) (hblockPt_bij c)
  have hblockPt_w : ∀ c w (hw : cand.wrToPerm w ∈ GalLab f ℓ) (hrc : w.right c₀ = c) g, partActHom a_p b_p d g = permCongrHom e₀ (((w_c c)⁻¹ * w).left c₀) → ∀ j : Fin dc, blockPt c (actB w (c₀, j)).2 = g (blockPt c₀ j) := fun c w hw hrc g hg j => by
    let B₀ := (parts_at c₀).get (Fin.cast (hdc_eq c₀).symm j); let ω_j := B₀.head ((hsys c₀).1 B₀ (List.get_mem _ _))
    have hω_mem : (c₀, ω_j) ∈ O_glob := (hO_at_iff c₀ ω_j).1 ((hsys c₀).2.2.1 B₀ (List.get_mem _ _) ω_j (List.head_mem _))
    obtain ⟨w₀, hw0, hwe0⟩ := (hO_iff (c₀, ω_j)).1 hω_mem; have h0r : w₀.right c₀ = c₀ := (Prod.ext_iff.1 hwe0).1
    have hmem0 : ((w_c c₀)⁻¹ * w₀).left c₀ ∈ H₀ := (f1_mem_coordCompGroup cand (GalLab f ℓ) c₀ _).2 ⟨_, by rw [map_mul, map_inv]; exact (GalLab f ℓ).mul_mem ((GalLab f ℓ).inv_mem (hw_c c₀)) hw0, by simp [hsymm_c c₀, h0r], rfl⟩
    obtain ⟨g₀, hg0, -⟩ := hperm_of_H0 _ hmem0
    have hωj : ω_j = ω₀.trans (w₀.left c₀).toEmbedding := by
      have h2 := (Prod.ext_iff.1 hwe0).2; rw [h0r] at h2; exact h2.symm
    have hbj : blockPt c₀ j = g₀ x₀ := by change baseVal c₀ ω_j = g₀ x₀; rw [hωj]; exact hbaseVal_w c₀ w₀ hw0 h0r g₀ hg0
    let ω' := ω_j.trans (w.left c).toEmbedding; have hω'_in : ω' ∈ (parts_at c).get (Fin.cast (hdc_eq c).symm (actB w (c₀, j)).2) := by rw [← hrc]; exact hcast_c _ _ (hactB_spec w hw (c₀, j)).1 _ ω' (((hactB_spec w hw (c₀, j)).2 ω').2 ⟨ω_j, List.head_mem _, by rw [hrc]⟩)
    obtain ⟨bx', hbx'⟩ := (hcomp_c c _ (List.get_mem _ _)).2.2.2
    have hinvw : w.right.symm c = c₀ := w.right.symm_apply_eq.2 hrc.symm
    have hmem_w' : ((w_c c)⁻¹ * (w * w₀)).left c₀ = ((w_c c)⁻¹ * w).left c₀ * ((w_c c₀)⁻¹ * w₀).left c₀ := by simp [Wr.mul_left_apply, Wr.inv_left_apply, hwc_r c, hsymm_c c, hwc_r c₀, hrc, h0r, hinvw, hwc_l c₀ rfl, mul_assoc]
    have hgg0 : partActHom a_p b_p d (g * g₀) = permCongrHom e₀ (((w_c c)⁻¹ * (w * w₀)).left c₀) := by rw [map_mul, hmem_w', map_mul, hg, hg0]
    have hinvw' : w.right⁻¹ c = c₀ := by rw [← hrc]; simp
    have hω'_eq : ω₀.trans ((w * w₀).left c).toEmbedding = ω' := DFunLike.ext _ _ fun k => by simp [ω', hωj, Wr.mul_left_apply, hinvw', Perm.mul_apply]
    have hres : blockPt c (actB w (c₀, j)).2 = baseVal c ω' := (hbx' _ (List.head_mem _)).trans (hbx' _ hω'_in).symm
    rw [hres, ← hω'_eq, hbaseVal_w c (w * w₀) (by rw [map_mul]; exact (GalLab f ℓ).mul_mem hw hw0) (by simp [hrc, h0r]) (g * g₀) hgg0, Perm.mul_apply, hbj]
  let u₁₀ : Fin d := ⟨0, by dsimp [d]; omega⟩; let u₂₀ : Fin d := ⟨1, by dsimp [d]; omega⟩; have hu12 : u₁₀ ≠ u₂₀ := by simp [u₁₀, u₂₀, Fin.ext_iff]
  let j₁₀ := (blockPt c₀).symm u₁₀; let j₂₀ := (blockPt c₀).symm u₂₀; let q₀ : Fin cand.l × Fin cand.m × Fin dc × Fin dc := (c₀, e₀.symm P₀, j₁₀, j₂₀)
  obtain ⟨it0, hit0, hgetT0⟩ := List.mem_iff_getElem.1 (show q₀ ∈ T_all from List.mem_flatMap.2 ⟨_, List.mem_finRange _, List.mem_flatMap.2 ⟨_, List.mem_finRange _, List.mem_flatMap.2 ⟨_, List.mem_finRange _, List.mem_map.2 ⟨_, List.mem_finRange _, rfl⟩⟩⟩⟩)
  obtain ⟨BT, hBT, hit0_mem⟩ := hspecT.2.1 ⟨it0, hit0⟩; let O₁ := BT.map T_all.get
  have hO1_mem : O₁ ∈ tripOrbs := by obtain rfl := Option.some.inj ((paF1_orbsFilter_run T_all.get (fun _ => true) id hresT).symm.trans htrip); exact List.mem_filter.2 ⟨List.mem_map.2 ⟨BT, hBT, by simp [O₁]⟩, by simp; exact List.ne_nil_of_mem (List.mem_map.2 ⟨⟨it0, hit0⟩, hit0_mem, rfl⟩)⟩
  have hO1_iff : ∀ q, q ∈ O₁ ↔ ∃ w : Wr cand.m cand.l, cand.wrToPerm w ∈ GalLab f ℓ ∧ (w.right q₀.1, w.left (w.right q₀.1) q₀.2.1, (actB w (q₀.1, q₀.2.2.1)).2, (actB w (q₀.1, q₀.2.2.2)).2) = q := fun q => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 (show q ∈ T_all from List.mem_flatMap.2 ⟨_, List.mem_finRange _, List.mem_flatMap.2 ⟨_, List.mem_finRange _, List.mem_flatMap.2 ⟨_, List.mem_finRange _, List.mem_map.2 ⟨_, List.mem_finRange _, rfl⟩⟩⟩⟩)
    have hq0' : T_all.get ⟨it0, hit0⟩ = q₀ := by rw [List.get_eq_getElem]; exact hgetT0
    rw [List.mem_map]
    refine ⟨fun ⟨i, hi, he⟩ => ?_, fun hw => ⟨⟨j, hj⟩, (hspecT.2.2 BT hBT ⟨it0, hit0⟩ hit0_mem ⟨j, hj⟩).2 ((hactT_iff ⟨it0, hit0⟩ ⟨j, hj⟩).2 (by rw [hq0', List.get_eq_getElem]; exact hw)), rfl⟩⟩
    obtain ⟨w, hw, hwe⟩ := (hactT_iff ⟨it0, hit0⟩ i).1 ((hspecT.2.2 BT hBT ⟨it0, hit0⟩ hit0_mem i).1 hi)
    exact ⟨w, hw, by rw [hq0'] at hwe; exact hwe.trans he⟩
  have hprim0 := (coord_prim_of_global_prim cand ((isPrimitiveGal_iff ℓ).1 hprim) hle c₀).toIsPretransitive
  have hO1_char : ∀ c x j₁ j₂, (c, x, j₁, j₂) ∈ O₁ ↔ j₁ ≠ j₂ ∧ ∃ B ∈ (e₀ (((w_c c).left c)⁻¹ x)).1, blockPt c j₁ ∈ B ∧ blockPt c j₂ ∈ B := fun c x j₁ j₂ => by
    rw [hO1_iff]; dsimp only [q₀]; constructor
    · rintro ⟨w, hw, hwe⟩
      have hc : w.right c₀ = c := (Prod.mk.inj hwe).1
      have hwe2 := (Prod.mk.inj hwe).2
      have hx : w.left (w.right c₀) (e₀.symm P₀) = x := (Prod.mk.inj hwe2).1
      have hwe3 := (Prod.mk.inj hwe2).2
      have hj1 : (actB w (c₀, j₁₀)).2 = j₁ := (Prod.mk.inj hwe3).1
      have hj2 : (actB w (c₀, j₂₀)).2 = j₂ := (Prod.mk.inj hwe3).2
      have hmem_w : ((w_c c)⁻¹ * w).left c₀ ∈ H₀ := (f1_mem_coordCompGroup cand (GalLab f ℓ) c₀ _).2 ⟨_, by rw [map_mul, map_inv]; exact (GalLab f ℓ).mul_mem ((GalLab f ℓ).inv_mem (hw_c c)) hw, by simp [hwc_r c, hsymm_c c, hc], rfl⟩; obtain ⟨g, hg, -⟩ := hperm_of_H0 _ hmem_w
      have hbl1 : blockPt c j₁ = g u₁₀ := by rw [← hj1, hblockPt_w c w hw hc g hg j₁₀]; simp [j₁₀]
      have hbl2 : blockPt c j₂ = g u₂₀ := by rw [← hj2, hblockPt_w c w hw hc g hg j₂₀]; simp [j₂₀]
      refine ⟨fun h => hu12 (g.injective (hbl1.symm.trans ((congrArg (blockPt c) h).trans hbl2))), ?_⟩
      have hact_x : e₀ (((w_c c).left c)⁻¹ x) = partAct g P₀ := by
        have hwc_c : ((w_c c)⁻¹.right)⁻¹ c₀ = c := by simp [hwc_r c]
        have hx' : ((w_c c)⁻¹ * w).left c₀ (e₀.symm P₀) = ((w_c c).left c)⁻¹ x := by
          rw [Wr.mul_left_apply, Wr.inv_left_apply, hwc_r c, hwc_c, Perm.mul_apply, ← hc, hx]
        have hp : e₀ (((w_c c)⁻¹ * w).left c₀ (e₀.symm P₀)) = partAct g P₀ := by
          have hp0 := congrArg (fun τ : Perm (Equipartition a_p b_p d) => τ P₀) hg.symm
          simpa [permCongrHom, partActHom] using hp0
        rwa [hx'] at hp
      rw [hact_x]; obtain ⟨B₀, hB₀, h0u, h0v⟩ : ∃ B ∈ P₀.1, u₁₀ ∈ B ∧ u₂₀ ∈ B := ⟨_, Finset.mem_image.2 ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [u₁₀]⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [u₂₀, Nat.div_eq_of_lt (by omega : 1 < a_p)]⟩⟩
      exact ⟨B₀.map g.toEmbedding, (partAct_swap_mem_iff P₀ g _).2 ⟨B₀, hB₀, rfl⟩, hbl1 ▸ Finset.mem_map_of_mem _ h0u, hbl2 ▸ Finset.mem_map_of_mem _ h0v⟩
    · rintro ⟨hne, B, hB, hj1B, hj2B⟩; obtain ⟨⟨σ₁, hσ1⟩, hσ1_x⟩ := hprim0.exists_smul_eq (e₀.symm P₀) (((w_c c).left c)⁻¹ x); obtain ⟨g₁, hg1, -⟩ := hperm_of_H0 σ₁ hσ1
      have hP_g1 : partAct g₁ P₀ = e₀ (((w_c c).left c)⁻¹ x) := by
        have hp := congrArg (fun τ : Perm (Equipartition a_p b_p d) => τ P₀) hg1
        simpa [permCongrHom, partActHom, show σ₁ (e₀.symm P₀) = ((w_c c).left c)⁻¹ x from hσ1_x] using hp
      have hP0_mem : ∃ B₀ ∈ P₀.1, g₁⁻¹ (blockPt c j₁) ∈ B₀ ∧ g₁⁻¹ (blockPt c j₂) ∈ B₀ := by
        rw [← hP_g1, partAct_swap_mem_iff] at hB; obtain ⟨B₀, hB₀, rfl⟩ := hB
        obtain ⟨z1, hz1, hz1e⟩ := Finset.mem_map.1 hj1B; obtain ⟨z2, hz2, hz2e⟩ := Finset.mem_map.1 hj2B
        have hz1' : g₁⁻¹ (blockPt c j₁) = z1 := by rw [← hz1e]; exact g₁.symm_apply_apply z1
        have hz2' : g₁⁻¹ (blockPt c j₂) = z2 := by rw [← hz2e]; exact g₁.symm_apply_apply z2
        exact ⟨B₀, hB₀, hz1'.symm ▸ hz1, hz2'.symm ▸ hz2⟩
      obtain ⟨B₀, hB₀, hg1_1, hg1_2⟩ := hP0_mem; obtain ⟨qb, -, rfl⟩ := Finset.mem_image.1 hB₀; simp only [Finset.mem_filter] at hg1_1 hg1_2
      obtain ⟨g₂, hg2A, hg2_P0, hg2_1, hg2_2⟩ := paF1_alt_stab_P0_pair ha hb hu12 (by simp [u₁₀, u₂₀, Nat.div_eq_of_lt (by omega : 1 < a_p)]) (fun h => hne ((blockPt c).injective (g₁⁻¹.injective h))) (hg1_1.2.trans hg1_2.2.symm)
      have hσ_mem : σ₁ * toH₀ g₂ ∈ H₀ := H₀.mul_mem hσ1 (htoH₀_mem g₂ hg2A); obtain ⟨w', hw', hrc', hlc'⟩ := (f1_mem_coordCompGroup cand (GalLab f ℓ) c₀ _).1 hσ_mem
      refine ⟨w_c c * w', by rw [map_mul]; exact (GalLab f ℓ).mul_mem (hw_c c) hw', ?_⟩
      have hrc : (w_c c * w').right c₀ = c := by simp [hwc_r c, hrc']
      have hgg : partActHom a_p b_p d (g₁ * g₂) = permCongrHom e₀ (((w_c c)⁻¹ * (w_c c * w')).left c₀) := by rw [inv_mul_cancel_left, hlc', map_mul, map_mul, hg1]; congr 1; exact (htoH₀_e g₂).symm
      have hpt1 : (actB (w_c c * w') (c₀, j₁₀)).2 = j₁ := (blockPt c).injective (by rw [hblockPt_w c (w_c c * w') (by rw [map_mul]; exact (GalLab f ℓ).mul_mem (hw_c c) hw') hrc (g₁ * g₂) hgg j₁₀]; simp [j₁₀, Perm.mul_apply, hg2_1])
      have hpt2 : (actB (w_c c * w') (c₀, j₂₀)).2 = j₂ := (blockPt c).injective (by rw [hblockPt_w c (w_c c * w') (by rw [map_mul]; exact (GalLab f ℓ).mul_mem (hw_c c) hw') hrc (g₁ * g₂) hgg j₂₀]; simp [j₂₀, Perm.mul_apply, hg2_2])
      have hwc_inv : (w_c c).right⁻¹ c = c₀ := hsymm_c c
      have hx_eq : (w_c c * w').left ((w_c c * w').right c₀) (e₀.symm P₀) = x := by
        rw [hrc, Wr.mul_left_apply, hwc_inv, hlc', Perm.mul_apply, Perm.mul_apply,
          show toH₀ g₂ (e₀.symm P₀) = e₀.symm P₀ from by change e₀.symm (partAct g₂ (e₀ (e₀.symm P₀))) = e₀.symm P₀; rw [e₀.apply_symm_apply, hg2_P0],
          show σ₁ (e₀.symm P₀) = ((w_c c).left c)⁻¹ x from hσ1_x]
        simp
      exact Prod.ext hrc (Prod.ext hx_eq (Prod.ext hpt1 hpt2))
  obtain ⟨fc, hfc⟩ := paF1_complete_checkParams cand st O_at parts_at dc hdc_eq ha hb hdc e₀ w_c blockPt O₁ hO1_char
  exact paF1_complete_finish hdeg hst_r hcut hres3 hO_cand hN2_ne hpair hblk_mem hhd_chk hdc_eq rfl hblkRes htrip hO1_mem hfc

/-- Uniform `PolyB` cost bound for `paF1CompRecogP`. -/
theorem paF1CompRecogP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) : ∃ K : ℕ, ∀ f a (cand : CartProdCand f.natDegree), (paF1CompRecogP f a cand).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kst, hKst⟩ := buildSliceTowerP_cost hO hA; let Bst : ℕ → ℕ := fun X => Kst * (X + 2) ^ Kst; have hBst : PolyB Bst := by polyB_auto
  obtain ⟨Kcut, hKcut⟩ := sliceLandauCompP_cost hO hA hBst (polyB_pow polyB_id 8)
  let BN3 : ℕ → ℕ := fun X => X ^ 4; let Bc3 : ℕ → ℕ := fun X => (BN3 X) ^ 2 * 3 + 1; let Bs3 : ℕ → ℕ := fun X => BN3 X * 4 * (X + 1) + 1; let Bm3 : ℕ → ℕ := fun X => 3 * (X * 4 + 4 + (2 + 2 * (Bc3 X + 1) + X * Bst X + 3)) + 4 + (3 * (X * 2 + 2) + 1)
  obtain ⟨K3, hK3⟩ := firstSomeLabResP_cost hO hA (show PolyB Bc3 by polyB_auto) (show PolyB BN3 by polyB_auto) (show PolyB Bs3 by polyB_auto) (show PolyB Bm3 by polyB_auto)
  obtain ⟨Kfac, hKfac⟩ := resFactorWithOrbitsP_cost hO hA; let F3 : ℕ → ℕ := fun X => cbd Kfac (cbd K3 X); have hF3 : PolyB F3 := by polyB_auto
  let BN2 : ℕ → ℕ := fun X => (F3 X) ^ 2; let Bc2 : ℕ → ℕ := fun X => (BN2 X) ^ 2 * 6 + 1; let Bs2 : ℕ → ℕ := fun X => BN2 X * 7 * (X + 1) + 1; let Bm2 : ℕ → ℕ := fun X => 2 * (3 * (X * 4 + 4) + 1) + 4 + (2 * (3 * (2 + 2 * (Bc2 X + 1) + X * Bst X + 3) + 2) + (2 + 3 * (Bc2 X + 1))) + 2 + 2 * (3 * (X * 2 + 2)) + 3
  obtain ⟨K2, hK2⟩ := firstSomeOrbitsFilterP_cost hO hA (show PolyB Bc2 by polyB_auto) (show PolyB BN2 by polyB_auto) (show PolyB Bs2 by polyB_auto) (show PolyB Bm2 by polyB_auto); let F2 : ℕ → ℕ := fun X => cbd K2 X
  obtain ⟨Kg, hKg⟩ := graphComponentsP_cost hO
  let BNp : ℕ → ℕ := fun X => 2 * X ^ 2; let Bcp : ℕ → ℕ := fun X => (BNp X) ^ 2 * (X ^ 3 + 1) + 1; let Bsp : ℕ → ℕ := fun X => BNp X * (F3 X * 4 + 1) * (X + 1) + 1; let Bmp : ℕ → ℕ := fun X => F3 X * (3 * (X * 4 + 4) + 4 + (Bcp X + 1 + 3 * (2 + 2 * (Bc3 X + 1) + X * Bst X + 3) + 4) + (3 * (X * 2 + 2) + 1)) + 4
  obtain ⟨Kb, hKb⟩ := firstSomeLabResP_cost hO hA (show PolyB Bcp by polyB_auto) (show PolyB BNp by polyB_auto) (show PolyB Bsp by polyB_auto) (show PolyB Bmp by polyB_auto)
  let BNt : ℕ → ℕ := fun X => 4 * X ^ 4; let Bct : ℕ → ℕ := fun X => (BNt X) ^ 2 * 3 + 1; let Bst' : ℕ → ℕ := fun X => BNt X * (F3 X * 4 + 2) * (X + 1) + 1; let Bmt : ℕ → ℕ := fun X => (2 * F3 X) * (3 * (X * 4 + 4) + 4 + (Bcp X + 1 + 3 * (2 + 2 * (Bc3 X + 1) + X * Bst X + 3) + 4) + (3 * (X * 2 + 2) + 1)) + X * 4 + 2 * (Bct X + 1) + ((Bct X * Bct X) + 1) + X * Bst X + X * 2 + 24
  obtain ⟨Kt, hKt⟩ := firstSomeOrbitsFilterP_cost hO hA (show PolyB Bct by polyB_auto) (show PolyB BNt by polyB_auto) (show PolyB Bst' by polyB_auto) (show PolyB Bmt by polyB_auto)
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hF2 : PolyB F2 := by polyB_auto
  let U1 : ℕ → ℕ := fun X => Kg * (F3 X + 2) ^ Kg + (cbd Kb X + (cbd Kt X + (cbd Kt X * (4 * X ^ 4 + 1) + 1) * (K₀ * 3 ^ K₀)))
  have hU1 : PolyB U1 := by polyB_auto
  let U : ℕ → ℕ := fun X => Bst X + (Kcut * (X + 2) ^ Kcut + (cbd K3 X + (F3 X + F3 X * (F2 X + F2 X * U1 X))))
  have hU : PolyB U := polyB_add hBst (polyB_add ⟨Kcut, fun _ => le_rfl⟩ (polyB_add (by apply polyB_cbd; exact polyB_id) (polyB_add hF3 (polyB_mul hF3 (polyB_add hF2 (polyB_mul hF2 hU1))))))
  obtain ⟨K, hK⟩ := hU; refine ⟨K, fun f a cand => ?_⟩; set X := inSize f a; refine le_trans ?_ (hK X); by_cases hdeg : 0 < f.natDegree
  · have hdegX : f.natDegree ≤ X := (natDegree_le_polySize f).trans (by simp [X, inSize])
    have hmX : cand.m ≤ X := (Nat.le_self_pow (by have := cand.hl; omega) cand.m).trans (cand.hpow ▸ hdegX)
    have hlX : cand.l ≤ X := (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left cand.hm cand.l)).trans (cand.hpow ▸ hdegX)
    have hbit_pow : ∀ u k : ℕ, bitLen ((u : ℤ) ^ k) ≤ 2 + k * (u + 1) := fun u k => (bitLen_pow_le u k).trans (by have := bitLen_le_natAbs_add_one (u : ℤ); simp at this; nlinarith)
    have hsum_const : ∀ {α : Type} (L : List α) (k : ℕ), (L.map fun _ => k).sum = L.length * k := fun L k => by induction L <;> simp [Nat.succ_mul, Nat.add_comm, *]
    unfold paF1CompRecogP; rw [ite_eq_right (by simp [hdeg]), Prog.cost_bind]; refine Nat.add_le_add (hKst f a cand).1 ?_
    cases hst_r : (buildSliceTowerP f a cand).run O with | none => simp | some st =>
      dsimp only; rw [Prog.cost_bind]; have hc0_st := ((hKst f a cand).2 st hst_r).1; have hsz_st := ((hKst f a cand).2 st hst_r).2.2.2.1 ⟨0, by have := cand.hl; omega⟩
      have hnc0 : f.natDegree * bitLen st.tower.c₀ ≤ X * Bst X := Nat.mul_le_mul hdegX hc0_st
      refine Nat.add_le_add (hKcut f a cand st ⟨0, by have := cand.hl; omega⟩ (cand.m ^ 8) hsz_st (Nat.pow_le_pow_left hmX 8)) ?_
      cases hcut : (sliceLandauCompP f a cand st ⟨0, by have := cand.hl; omega⟩ (cand.m ^ 8)).run O with | some _ => simp | none =>
        dsimp only; rw [Prog.cost_bind]; set Ω₃ := coordTupleEnum cand.l cand.m 3; set N₃ := Ω₃.length
        have hN3_mul : cand.l * cand.m ^ 3 ≤ X ^ 4 := by
          calc cand.l * cand.m ^ 3 ≤ X * X ^ 3 := Nat.mul_le_mul hlX (pow_le_pow_left' hmX 3)
            _ = X ^ 4 := by ring
        have hN3 : N₃ ≤ BN3 X := (length_coordTupleEnum_le cand.l cand.m 3).trans hN3_mul
        have hlam_k : ∀ (N k M B : ℕ), N ≤ M → B = M ^ 2 * k + 1 → ∀ x ∈ (List.range (N ^ 2 * k + 1)).map (· + 1), x ≤ B := fun N k M B hN hb x hx => by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx; rw [List.mem_range] at hr
          exact (by omega : r + 1 ≤ N ^ 2 * k + 1).trans (hb ▸ Nat.add_le_add_right (Nat.mul_le_mul_right k (pow_le_pow_left' hN 2)) 1)
        have hc3_lam : ∀ lam ∈ (List.range (N₃ ^ 2 * 3 + 1)).map (· + 1), lam ≤ Bc3 X := hlam_k N₃ 3 (BN3 X) (Bc3 X) hN3 rfl
        have hm3_slp : ∀ lam ∈ (List.range (N₃ ^ 2 * 3 + 1)).map (· + 1), ∀ j : Fin N₃, slpMeasure (coordTupleSLP cand st.tower.c₀ 3 lam (Ω₃.get j)) ≤ Bm3 X := fun lam hl j => (f1_slpMeasure_bounds cand st.tower.c₀).1 lam (Ω₃.get j) |>.trans (by
          have hb2 : bitLen ((lam : ℤ) ^ 2) ≤ 2 + 2 * (Bc3 X + 1) := (hbit_pow lam 2).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (hc3_lam lam hl) 1)) 2)
          dsimp [Bm3]; omega)
        have hres3_c := hK3 f a N₃ (N₃ * 4 * (f.natDegree + 1) + 1) ((List.range (N₃ ^ 2 * 3 + 1)).map (· + 1)) (fun lam idx => coordTupleSLP cand st.tower.c₀ 3 lam (Ω₃.get idx)) (by simp; exact Nat.add_le_add_right (Nat.mul_le_mul_right 3 (pow_le_pow_left' hN3 2)) 1) hN3 (Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_right 4 hN3) (Nat.add_le_add_right hdegX 1)) 1) hm3_slp
        refine Nat.add_le_add hres3_c.1 ?_; cases hres3 : (firstSomeLabResP f a N₃ _ _ _).run O with | none => simp | some t3 =>
          rcases t3 with ⟨lam₀, R₃, b₃⟩; dsimp only; rw [Prog.cost_bind]; have hlam0_bnd : lam₀ ≤ Bc3 X := hc3_lam lam₀ (firstSomeLabResP_mem hres3).1; have hR3_bnd : inSize R₃ b₃ ≤ cbd K3 X := hres3_c.2 lam₀ R₃ b₃ hres3
          have hfac := hKfac R₃ b₃ N₃
          have hresF_bnd : (resFactorOrbitsP R₃ b₃ N₃).cost O ≤ F3 X ∧ (((resFactorOrbitsP R₃ b₃ N₃).run O).map List.length).sum + ((resFactorOrbitsP R₃ b₃ N₃).run O).length ≤ F3 X := by
            refine ⟨?_, ?_⟩
            · rw [resFactorOrbitsP, Prog.cost_bind, Prog.cost_pure', add_zero]; exact hfac.1.trans (cbd_mono Kfac hR3_bnd)
            · simp only [resFactorOrbitsP, Prog.run_bind, Prog.run_pure', List.length_map, List.map_map, Function.comp_def]
              exact le_trans (Nat.le_add_right _ _) (hfac.2.trans (cbd_mono Kfac hR3_bnd))
          refine Nat.add_le_add hresF_bnd.1 ?_
          set cands₃ := (filterFinOrbs Ω₃.get (fun _ => true) id ((resFactorOrbitsP R₃ b₃ N₃).run O)).filter fun O_glob => let d0 := (f1SliceFilter (cand := cand) O_glob ⟨0, by have := cand.hl; omega⟩).length; 8 ≤ d0 && (List.finRange cand.l).all fun c => (f1SliceFilter (cand := cand) O_glob c).length == d0
          have hc3_len : cands₃.length ≤ F3 X := by
            dsimp [cands₃]; rw [filterFinOrbs]
            exact (List.length_filter_le _ _).trans ((List.length_filter_le _ _).trans (by rw [List.length_map]; exact le_trans (Nat.le_add_left _ _) hresF_bnd.2))
          have hO_len : ∀ O_glob ∈ cands₃, O_glob.length ≤ F3 X := fun O_glob hO => by obtain ⟨B, hB, rfl⟩ := mem_filterFinOrbs_all (List.mem_filter.1 hO).1; rw [List.length_map]; exact (List.le_sum_of_mem (List.mem_map.2 ⟨B, hB, rfl⟩)).trans (le_trans (Nat.le_add_right _ _) hresF_bnd.2)
          refine le_trans (CartProdCore.cost_firstSomeM_le O _ cands₃ fun O_glob hO_g => ?_) (Nat.mul_le_mul_right _ hc3_len)
          by_cases hN2 : ((f1PairEnum cand O_glob).length == 0) = true; · rw [ite_eq_left hN2, Prog.cost_pure']; omega
          rw [ite_eq_right hN2, Prog.cost_bind]; set P_glob := f1PairEnum cand O_glob; set N₂ := P_glob.length
          have hN2_bnd : N₂ ≤ BN2 X := by
            have h1 : P_glob.length ≤ O_glob.length * O_glob.length := by rw [show P_glob = O_glob.flatMap _ from rfl, List.length_flatMap]; refine le_trans (List.sum_le_sum fun x _ => List.length_filterMap_le _ _) ?_; simp
            exact (h1.trans (Nat.mul_le_mul (hO_len O_glob hO_g) (hO_len O_glob hO_g))).trans (by dsimp [BN2]; rw [sq])
          have hc2_lam : ∀ lam ∈ (List.range (N₂ ^ 2 * 6 + 1)).map (· + 1), lam ≤ Bc2 X := hlam_k N₂ 6 (BN2 X) (Bc2 X) hN2_bnd rfl
          have hm2_slp : ∀ lam ∈ (List.range (N₂ ^ 2 * 6 + 1)).map (· + 1), ∀ j : Fin N₂, slpMeasure (f1PairSLP cand st.tower.c₀ lam (P_glob.get j)) ≤ Bm2 X := fun lam hl j => (f1_slpMeasure_bounds cand st.tower.c₀).2.1 lam (P_glob.get j) |>.trans (by
            have hb2 : bitLen ((lam : ℤ) ^ 2) ≤ 2 + 2 * (Bc2 X + 1) := (hbit_pow lam 2).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (hc2_lam lam hl) 1)) 2)
            have hb3 : bitLen ((lam : ℤ) ^ 3) ≤ 2 + 3 * (Bc2 X + 1) := (hbit_pow lam 3).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 3 (Nat.add_le_add_right (hc2_lam lam hl) 1)) 2)
            dsimp [Bm2]; omega)
          have hres2_c := hK2 f a N₂ (N₂ * 7 * (f.natDegree + 1) + 1) ((List.range (N₂ ^ 2 * 6 + 1)).map (· + 1)) (fun lam idx => f1PairSLP cand st.tower.c₀ lam (P_glob.get idx)) P_glob.get (fun _ => true) id (by simp; exact Nat.add_le_add_right (Nat.mul_le_mul_right 6 (pow_le_pow_left' hN2_bnd 2)) 1) hN2_bnd (Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_right 7 hN2_bnd) (Nat.add_le_add_right hdegX 1)) 1) hm2_slp
          refine Nat.add_le_add hres2_c.1 ?_; cases hpair : (firstSomeOrbitsFilterP f a N₂ _ _ _ P_glob.get (fun _ => true) id).run O with | none => simp | some pairOrbs =>
            dsimp only; have hpo_len : pairOrbs.length ≤ F2 X := le_trans (Nat.le_add_left _ _) (hres2_c.2 pairOrbs hpair)
            refine le_trans (CartProdCore.cost_firstSomeM_le O _ pairOrbs fun blk _ => ?_) (Nat.mul_le_mul_right _ hpo_len)
            erw [Prog.cost_bind]; refine Nat.add_le_add ((hKg (f1GraphOfPairOrb cand O_glob blk)).trans (by simp only [f1GraphOfPairOrb]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (hO_len O_glob hO_g) 2) _))) ?_
            erw [run_graphComponentsP]; set comps : List (List (Fin O_glob.length)) := graphComponents (f1GraphOfPairOrb cand O_glob blk); set parts_at := f1PartsAt O_glob comps; set d := (parts_at ⟨0, by have := cand.hl; omega⟩).length
            split_ifs with hd; · simp
            have hd' : 8 ≤ d ∧ d ≤ Nat.sqrt (2 * cand.m) ∧ (List.finRange cand.l).all (fun c => decide ((parts_at c).length = d) && validBlockPartsB (f1SliceFilter O_glob c) (parts_at c)) = true := (by simpa using hd)
            have hd_bnd : d ≤ 2 * X := hd'.2.1.trans ((Nat.sqrt_le_self _).trans (by omega))
            have hd_eq : ∀ c, (parts_at c).length = d := fun c => by
              have h := List.all_eq_true.1 hd'.2.2 c (List.mem_finRange c)
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h
              exact h.1
            have hB_len : ∀ c B, B ∈ parts_at c → B.length ≤ F3 X := fun c B hB => by
              obtain ⟨C, hC, hCeq⟩ := List.mem_filterMap.1 hB
              cases hhd : C.head? with
              | none => simp [hhd] at hCeq
              | some idx =>
                simp only [hhd] at hCeq
                split_ifs at hCeq
                have hCB : B = C.map (fun j => (O_glob.get j).2) := (Option.some.inj hCeq).symm
                rw [hCB, List.length_map]
                calc C.length = C.toFinset.card := (List.toFinset_card_of_nodup (graphComponents_nodup (f1GraphOfPairOrb cand O_glob blk) C hC)).symm
                  _ ≤ Fintype.card (Fin O_glob.length) := Finset.card_le_univ _
                  _ = O_glob.length := Fintype.card_fin _
                  _ ≤ F3 X := hO_len O_glob hO_g
            set P_all := (List.finRange cand.l).flatMap fun c => (List.finRange d).map fun j => (c, j); set Np := P_all.length
            have hNp_bnd : Np ≤ BNp X := by
              dsimp [Np, P_all, BNp]; rw [List.length_flatMap]
              have hlen_l : ((List.finRange cand.l).map fun c => ((List.finRange d).map fun j => (c, j)).length).sum = cand.l * d := by
                rw [show (List.map (fun c => ((List.finRange d).map fun j => (c, j)).length) (List.finRange cand.l)) = (List.finRange cand.l).map (fun _ => d) from List.map_congr_left fun _ _ => by simp]
                rw [hsum_const, List.length_finRange]
              rw [hlen_l]
              calc cand.l * d ≤ X * (2 * X) := Nat.mul_le_mul hlX hd_bnd
                _ = 2 * X ^ 2 := by ring
            have hcp_bnd : ∀ c₁ ∈ (List.range (Np ^ 2 * (cand.m ^ 3 + 1) + 1)).map (· + 1), c₁ ≤ Bcp X := fun c₁ hc1 => by
              obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc1; rw [List.mem_range] at hr
              exact (by omega : r + 1 ≤ Np ^ 2 * (cand.m ^ 3 + 1) + 1).trans (Nat.add_le_add_right (Nat.mul_le_mul (pow_le_pow_left' hNp_bnd 2) (Nat.add_le_add_right (pow_le_pow_left' hmX 3) 1)) 1)
            have hmp_slp : ∀ c₁ ∈ (List.range (Np ^ 2 * (cand.m ^ 3 + 1) + 1)).map (· + 1), ∀ j : Fin Np, slpMeasure (f1BlockSymFiberE cand st.tower.c₀ lam₀ c₁ (P_all.get j).1 ((parts_at (P_all.get j).1).get (Fin.cast (hd_eq (P_all.get j).1).symm (P_all.get j).2))).toSLP ≤ Bmp X := fun c₁ hc1 j => (f1_slpMeasure_bounds cand st.tower.c₀).2.2.1 lam₀ c₁ (P_all.get j).1 ((parts_at (P_all.get j).1).get (Fin.cast (hd_eq (P_all.get j).1).symm (P_all.get j).2)) |>.trans (by
              have hb1 : bitLen (c₁ : ℤ) ≤ Bcp X + 1 := (bitLen_le_natAbs_add_one (c₁ : ℤ)).trans (by simp; have := hcp_bnd c₁ hc1; omega)
              have hb2 : bitLen ((lam₀ : ℤ) ^ 2) ≤ 2 + 2 * (Bc3 X + 1) := (hbit_pow lam₀ 2).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hlam0_bnd 1)) 2)
              have hbl : ((parts_at (P_all.get j).1).get (Fin.cast (hd_eq (P_all.get j).1).symm (P_all.get j).2)).length ≤ F3 X := hB_len _ _ (List.get_mem _ _)
              simp only [Bmp]
              exact Nat.add_le_add_right (Nat.mul_le_mul hbl (by omega)) 4)
            have hresB_c := hKb f a Np (Np * (O_glob.length * 4 + 1) * (f.natDegree + 1) + 1) ((List.range (Np ^ 2 * (cand.m ^ 3 + 1) + 1)).map (· + 1)) _ (by simp; exact Nat.add_le_add_right (Nat.mul_le_mul (pow_le_pow_left' hNp_bnd 2) (Nat.add_le_add_right (pow_le_pow_left' hmX 3) 1)) 1) hNp_bnd (Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul hNp_bnd (Nat.add_le_add_right (Nat.mul_le_mul_right 4 (hO_len O_glob hO_g)) 1)) (Nat.add_le_add_right hdegX 1)) 1) hmp_slp
            rw [Prog.cost_bind]; refine Nat.add_le_add hresB_c.1 ?_; cases hblkRes : (firstSomeLabResP f a Np _ _ _).run O with | none => simp | some tb =>
              rcases tb with ⟨c₁, R_b, b_b⟩; dsimp only; have hc1_bnd : c₁ ≤ Bcp X := hcp_bnd c₁ (firstSomeLabResP_mem hblkRes).1
              set T_all := (List.finRange cand.l).flatMap fun c => (List.finRange cand.m).flatMap fun x => (List.finRange d).flatMap fun j₁ => (List.finRange d).map fun j₂ => (c, x, j₁, j₂); set Nt := T_all.length
              have hNt_bnd : Nt ≤ BNt X := by
                dsimp [Nt, T_all, BNt]; rw [List.length_flatMap]
                have h1 : ∀ c : Fin cand.l, ((List.finRange cand.m).flatMap fun x => (List.finRange d).flatMap fun j₁ => (List.finRange d).map fun j₂ => (c, x, j₁, j₂)).length = cand.m * (d * d) := fun c => by
                  rw [List.length_flatMap]; simp only [List.length_flatMap, List.length_map, List.length_finRange]
                  rw [show ((List.finRange cand.m).map fun x => ((List.finRange d).map fun _ => d).sum) = (List.finRange cand.m).map fun _ => d * d from List.map_congr_left fun _ _ => by rw [hsum_const, List.length_finRange], hsum_const, List.length_finRange]
                rw [show ((List.finRange cand.l).map fun c => ((List.finRange cand.m).flatMap fun x => (List.finRange d).flatMap fun j₁ => (List.finRange d).map fun j₂ => (c, x, j₁, j₂)).length) = (List.finRange cand.l).map fun _ => cand.m * (d * d) from List.map_congr_left fun c _ => h1 c, hsum_const, List.length_finRange]
                calc cand.l * (cand.m * (d * d)) ≤ X * (X * (2 * X * (2 * X))) := Nat.mul_le_mul hlX (Nat.mul_le_mul hmX (Nat.mul_le_mul hd_bnd hd_bnd))
                  _ = 4 * X ^ 4 := by ring
              have hct_lam : ∀ lam ∈ (List.range (Nt ^ 2 * 3 + 1)).map (· + 1), lam ≤ Bct X := hlam_k Nt 3 (BNt X) (Bct X) hNt_bnd rfl
              have hmt_slp : ∀ lam ∈ (List.range (Nt ^ 2 * 3 + 1)).map (· + 1), ∀ j : Fin Nt, slpMeasure (f1TripSLP cand st.tower.c₀ lam₀ c₁ parts_at d lam hd_eq (T_all.get j)) ≤ Bmt X := fun lam hl j => (f1_slpMeasure_bounds cand st.tower.c₀).2.2.2 lam₀ c₁ parts_at d lam hd_eq (T_all.get j) |>.trans (by
                have hbl1 : ((parts_at (T_all.get j).1).get (Fin.cast (hd_eq (T_all.get j).1).symm (T_all.get j).2.2.1)).length ≤ F3 X := hB_len _ _ (List.get_mem _ _)
                have hbl2 : ((parts_at (T_all.get j).1).get (Fin.cast (hd_eq (T_all.get j).1).symm (T_all.get j).2.2.2)).length ≤ F3 X := hB_len _ _ (List.get_mem _ _)
                have hb1 : bitLen (c₁ : ℤ) ≤ Bcp X + 1 := by
                  have h := bitLen_le_natAbs_add_one (c₁ : ℤ)
                  rw [Int.natAbs_natCast] at h
                  have := hc1_bnd
                  omega
                have hb2 : bitLen ((lam₀ : ℤ) ^ 2) ≤ 2 + 2 * (Bc3 X + 1) := (hbit_pow lam₀ 2).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hlam0_bnd 1)) 2)
                have hblam : bitLen (lam : ℤ) ≤ Bct X + 1 := by
                  have h := bitLen_le_natAbs_add_one (lam : ℤ)
                  rw [Int.natAbs_natCast] at h
                  have hm := hct_lam lam hl
                  omega
                have hblam2 : bitLen ((lam * lam : ℕ) : ℤ) ≤ Bct X * Bct X + 1 := by
                  have h := bitLen_le_natAbs_add_one ((lam * lam : ℕ) : ℤ)
                  rw [Int.natAbs_natCast] at h
                  have hm := hct_lam lam hl
                  have hsq : lam * lam ≤ Bct X * Bct X := Nat.mul_le_mul hm hm
                  omega
                dsimp only [Bmt]; have hprod := Nat.mul_le_mul (Nat.add_le_add hbl1 hbl2) (show 3 * (f.natDegree * 4 + 4) + 4 + (bitLen (c₁ : ℤ) + 3 * (bitLen ((lam₀ : ℤ) ^ 2) + f.natDegree * bitLen st.tower.c₀ + 3) + 4) + (3 * (f.natDegree * 2 + 2) + 1) ≤ 3 * (X * 4 + 4) + 4 + (Bcp X + 1 + 3 * (2 + 2 * (Bc3 X + 1) + X * Bst X + 3) + 4) + (3 * (X * 2 + 2) + 1) by omega)
                rw [show F3 X + F3 X = 2 * F3 X by ring] at hprod
                linarith [hprod, hdegX, hblam, hblam2, hnc0])
              have hresT_c := hKt f a Nt (Nt * (O_glob.length * 4 + 2) * (f.natDegree + 1) + 1) ((List.range (Nt ^ 2 * 3 + 1)).map (· + 1)) _ T_all.get (fun _ => true) id (by simp; exact Nat.add_le_add_right (Nat.mul_le_mul_right 3 (pow_le_pow_left' hNt_bnd 2)) 1) hNt_bnd (Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul hNt_bnd (Nat.add_le_add_right (Nat.mul_le_mul_right 4 (hO_len O_glob hO_g)) 2)) (Nat.add_le_add_right hdegX 1)) 1) hmt_slp
              rw [Prog.cost_bind]; refine Nat.add_le_add hresT_c.1 ?_; cases htrip : (firstSomeOrbitsFilterP f a Nt _ _ _ T_all.get (fun _ => true) id).run O with | none => simp | some tripOrbs =>
                dsimp only; rw [Prog.cost_bind, Prog.cost_pure', add_zero]; have hto_len : tripOrbs.length ≤ cbd Kt X := le_trans (Nat.le_add_left _ _) (hresT_c.2 tripOrbs htrip)
                have hst_lin : tripOrbs.length * (cand.l * cand.m * d * d + 1) + 1 ≤ cbd Kt X * (4 * X ^ 4 + 1) + 1 := Nat.add_le_add_right (Nat.mul_le_mul hto_len (Nat.add_le_add_right ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hlX hmX) hd_bnd) hd_bnd).trans_eq (by ring)) 1)) 1
                exact (cost_stepsLinP hK₀ _).trans ((Nat.mul_le_mul_right _ hst_lin).trans (le_refl _))
  · rw [paF1CompRecogP, ite_eq_left (by simp [hdeg]), Prog.cost_pure']; exact Nat.zero_le _

end MainTheorems
end Proofs
end GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1








