import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.GeomE1
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogGrassEquiv
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogCompAux

/-!
# Family `G3` `extractFibersPure` Completeness (`PhaseD_AS.G3Flag.RecogCompFib`)
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Core
open scoped LinearAlgebra.Projectivization Matrix

section RecogCompFib

/-- Helper: any two `k`-subspaces of `Fin d → K` are connected by a chain of `dim(U_i ∩ U_{i+1}) = k - 1` steps. -/
private theorem grass_k_connected {K : Type*} [Field K] {d k : ℕ} (hk : 1 ≤ k) :
    ∀ {U₁ U₂ : Submodule K (Fin d → K)}, Module.finrank K U₁ = k → Module.finrank K U₂ = k →
      Relation.ReflTransGen
        (fun A B : Submodule K (Fin d → K) =>
          Module.finrank K A = k ∧ Module.finrank K B = k ∧
          Module.finrank K (A ⊓ B : Submodule K (Fin d → K)) = k - 1) U₁ U₂ := by
  classical
  have hmain : ∀ m : ℕ, ∀ U₁ U₂ : Submodule K (Fin d → K),
      Module.finrank K U₁ = k → Module.finrank K U₂ = k →
      k - Module.finrank K (U₁ ⊓ U₂ : Submodule K (Fin d → K)) ≤ m →
      Relation.ReflTransGen
        (fun A B : Submodule K (Fin d → K) =>
          Module.finrank K A = k ∧ Module.finrank K B = k ∧
          Module.finrank K (A ⊓ B : Submodule K (Fin d → K)) = k - 1) U₁ U₂ := by
    intro m; induction m with
    | zero =>
      intro U₁ U₂ h1 h2 hm
      have hle : Module.finrank K (U₁ ⊓ U₂ : Submodule K (Fin d → K)) ≤ k := by
        simpa [h1] using Submodule.finrank_mono (inf_le_left : U₁ ⊓ U₂ ≤ U₁)
      have heq1 : U₁ ⊓ U₂ = U₁ := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
      have heq : U₁ = U₂ := Submodule.eq_of_le_of_finrank_eq (heq1 ▸ inf_le_right) (by omega)
      rw [heq]
    | succ m ih =>
      intro U₁ U₂ h1 h2 hm
      by_cases h0 : k - Module.finrank K (U₁ ⊓ U₂ : Submodule K (Fin d → K)) ≤ m
      · exact ih U₁ U₂ h1 h2 h0
      · have hne : U₁ ≠ U₂ := fun h => by subst h; rw [inf_idem, h1, Nat.sub_self] at h0; omega
        obtain ⟨v, hv2, hv1⟩ : ∃ v ∈ U₂, v ∉ U₁ := by
          by_contra h; push Not at h
          exact hne (Submodule.eq_of_le_of_finrank_eq h (by rw [h2, h1])).symm
        have hv0 : v ≠ 0 := fun h => hv1 (h ▸ U₁.zero_mem)
        obtain ⟨W, hW⟩ := Submodule.exists_isCompl (U₁ ⊓ U₂ : Submodule K (Fin d → K))
        let C₀ : Submodule K (Fin d → K) := U₁ ⊓ W
        have hIC_sup : (U₁ ⊓ U₂) ⊔ C₀ = U₁ := by
          apply le_antisymm (sup_le inf_le_left inf_le_left)
          intro x hx1
          have hx : x ∈ (U₁ ⊓ U₂) ⊔ W := hW.sup_eq_top.symm ▸ Submodule.mem_top
          obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
          have hb1 : b ∈ U₁ := by simpa using U₁.sub_mem hx1 ha.1
          exact Submodule.add_mem_sup ha ⟨hb1, hb⟩
        have hIC_inf : (U₁ ⊓ U₂) ⊓ C₀ = ⊥ :=
          le_bot_iff.1 ((inf_le_inf_left (U₁ ⊓ U₂) inf_le_right).trans hW.inf_eq_bot.le)
        have hC_dim : Module.finrank K C₀ = k - Module.finrank K (U₁ ⊓ U₂ : Submodule K (Fin d → K)) := by
          have h := Submodule.finrank_sup_add_finrank_inf_eq (U₁ ⊓ U₂) C₀
          rw [hIC_sup, hIC_inf, finrank_bot, add_zero, h1] at h; omega
        have hCpos : 0 < Module.finrank K C₀ := by omega
        let bC := Module.finBasis K C₀
        let R : Submodule K (Fin d → K) :=
          Submodule.span K (Set.range fun j : Fin (Module.finrank K C₀ - 1) => (bC ⟨j.1 + 1, by omega⟩).1)
        have hR_le_C : R ≤ C₀ := Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact (bC _).2)
        have hR_le_U1 : R ≤ U₁ := hR_le_C.trans inf_le_left
        have hR_inf : (U₁ ⊓ U₂) ⊓ R = ⊥ :=
          le_bot_iff.1 ((inf_le_inf_left (U₁ ⊓ U₂) hR_le_C).trans hIC_inf.le)
        have hR_dim : Module.finrank K R = Module.finrank K C₀ - 1 := by
          have hli : LinearIndependent K (fun j : Fin (Module.finrank K C₀ - 1) => (bC ⟨j.1 + 1, by omega⟩).1) :=
            (bC.linearIndependent.comp
              (fun j : Fin (Module.finrank K C₀ - 1) => (⟨j.1 + 1, by omega⟩ : Fin (Module.finrank K C₀)))
              (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))).map'
                C₀.subtype (Submodule.ker_subtype _)
          rw [finrank_span_eq_card hli, Fintype.card_fin]
        let H : Submodule K (Fin d → K) := (U₁ ⊓ U₂) ⊔ R
        have hH_le : H ≤ U₁ := sup_le inf_le_left hR_le_U1
        have hI_le_H : U₁ ⊓ U₂ ≤ H := le_sup_left
        have hH_dim : Module.finrank K H = k - 1 := by
          have hs := Submodule.finrank_sup_add_finrank_inf_eq (U₁ ⊓ U₂) R
          rw [hR_inf, finrank_bot, add_zero, hR_dim, hC_dim] at hs; dsimp only [H]; omega
        let U' := H ⊔ (K ∙ v)
        have hinfv : H ⊓ (K ∙ v) = ⊥ := by
          rw [Submodule.eq_bot_iff]; rintro _ ⟨hxH, hxV⟩
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hxV
          by_cases hc : c = 0
          · simp [hc]
          · exact absurd (by simpa [hc] using U₁.smul_mem c⁻¹ (hH_le hxH)) hv1
        have hU'_dim : Module.finrank K U' = k := by
          have h := Submodule.finrank_sup_add_finrank_inf_eq H (K ∙ v)
          rw [hinfv, finrank_bot, add_zero, hH_dim, finrank_span_singleton hv0] at h; dsimp only [U']; omega
        have hU1U' : U₁ ⊓ U' = H := by
          apply le_antisymm
          · rintro x ⟨hx1, hx'⟩
            obtain ⟨h, hh, _, hv', rfl⟩ := Submodule.mem_sup.1 hx'
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv'
            by_cases hc : c = 0
            · simpa [hc] using hh
            · have hcv : c • v ∈ U₁ := by simpa using U₁.sub_mem hx1 (hH_le hh)
              have hv_in : v ∈ U₁ := by
                have := U₁.smul_mem c⁻¹ hcv
                rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
              exact absurd hv_in hv1
          · exact le_inf hH_le le_sup_left
        have hgt : Module.finrank K (U₁ ⊓ U₂ : Submodule K (Fin d → K)) <
            Module.finrank K (U' ⊓ U₂ : Submodule K (Fin d → K)) := by
          have hlt : U₁ ⊓ U₂ < U' ⊓ U₂ :=
            lt_of_le_of_ne (le_inf (hI_le_H.trans le_sup_left) inf_le_right) fun h => by
              have hv_in : v ∈ U' ⊓ U₂ := ⟨Submodule.mem_sup_right (Submodule.mem_span_singleton_self _), hv2⟩
              rw [← h] at hv_in; exact hv1 hv_in.1
          exact Submodule.finrank_lt_finrank_of_lt hlt
        exact Relation.ReflTransGen.head ⟨h1, hU'_dim, by rw [hU1U', hH_dim]⟩
          (ih U' U₂ hU'_dim h2 (by omega))
  intro U₁ U₂ h1 h2; exact hmain k U₁ U₂ h1 h2 (Nat.sub_le _ _)

/-- Helper: every `U ∈ Gr_k` and every `W ∈ Gr_{d - k}` belongs to at least one element of `FlagGeom K d k isAnti`. -/
private theorem exists_flag_with_fst {K : Type*} [Field K] {d k : ℕ} (h2k : 2 * k < d) (isAnti : Bool)
    {U : Submodule K (Fin d → K)} (hU : Module.finrank K U = k) :
    ∃ x : FlagGeom K d k isAnti, x.1.1 = U := by
  classical
  cases isAnti
  · obtain ⟨C, hC⟩ := Submodule.exists_isCompl U
    have hCdim : Module.finrank K C = d - k := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq U C
      rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, Module.finrank_fin_fun, hU] at h; omega
    let bC := Module.finBasis K C
    let R : Submodule K (Fin d → K) := Submodule.span K (Set.range fun j : Fin (d - 2 * k) => (bC ⟨j.1, by omega⟩).1)
    have hRle : R ≤ C := Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact (bC _).2)
    have hRdim : Module.finrank K R = d - 2 * k := by
      have hli : LinearIndependent K (fun j : Fin (d - 2 * k) => (bC ⟨j.1, by omega⟩).1) :=
        (bC.linearIndependent.comp (fun j : Fin (d - 2 * k) => (⟨j.1, by omega⟩ : Fin (Module.finrank K C)))
          (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))).map' C.subtype (Submodule.ker_subtype _)
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hWdim : Module.finrank K (U ⊔ R : Submodule K (Fin d → K)) = d - k := by
      have hinf : U ⊓ R = ⊥ := le_bot_iff.1 ((inf_le_inf_left U hRle).trans hC.inf_eq_bot.le)
      have h := Submodule.finrank_sup_add_finrank_inf_eq U R
      rw [hinf, finrank_bot, add_zero, hU, hRdim] at h; omega
    exact ⟨⟨(U, U ⊔ R), hU, hWdim, le_sup_left⟩, rfl⟩
  · obtain ⟨W, hW⟩ := Submodule.exists_isCompl U
    have hWdim : Module.finrank K W = d - k := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq U W
      rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, finrank_bot, Module.finrank_fin_fun, hU] at h; omega
    exact ⟨⟨(U, W), hU, hWdim, hW.inf_eq_bot⟩, rfl⟩

set_option maxHeartbeats 600000 in
/-- Completeness of `extractFibersPure` on the canonical `E₁` orbital graph of `FlagGeom K d k isAnti`. -/
theorem extractFibersPure_complete (p : ℕ) [Fact p.Prime] {e d k n : ℕ}
    (he : 1 ≤ e) (hk : 1 ≤ k) (h2k : 2 * k < d) (isAnti : Bool)
    (eF : Fin n ≃ FlagGeom (GaloisField p e) d k isAnti)
    (Γ : GraphData) (hN : Γ.N = n)
    (hΓ : ∀ u v : Fin n, Γ.adj (Fin.cast hN.symm u) (Fin.cast hN.symm v) = true ↔ flagE1Rel (eF u) (eF v)) :
    let K := GaloisField p e
    ∃ (NK : ℕ) (F1 F2 : Fin NK → List (Fin n)) (G1 G2 : CompGraph NK)
      (swapped : Bool)
      (ev1 : Fin NK ≃ { U : Submodule K (Fin d → K) // Module.finrank K U = k })
      (ev2 : Fin NK ≃ { U : Submodule K (Fin d → K) // Module.finrank K U = k }),
      let eF' : Fin n ≃ FlagGeom K d k isAnti := if swapped then eF.trans (flagDual K (d := d) (k := k) (by omega) isAnti) else eF
      extractFibersPure n Γ = some ⟨NK, F1, F2, G1, G2⟩ ∧
      (∀ i, (F1 i).Nodup) ∧
      (∀ j, (F2 j).Nodup) ∧
      (∀ i r, r ∈ F1 i ↔ (eF' r).1.1 = (ev1 i).1) ∧
      (∀ j r, r ∈ F2 j ↔ (eF' r).1.2 = dotPerp (ev2 j).1) ∧
      G1 = JqGraph K ev1 ∧
      G2 = JqGraph K ev2 := by
  classical
  set K := GaloisField p e
  let _ : Fintype K := Fintype.ofFinite K
  have hq_eq : Fintype.card K = p ^ e := by rw [Fintype.card_eq_nat_card]; exact GaloisField.card p e (by omega)
  have hq2 : 2 ≤ p ^ e := hq_eq ▸ Fintype.one_lt_card
  have hn_pos : 0 < n := by
    have hcard := Nat.card_congr eF
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, card_flagGeom_eq K hk h2k isAnti, hq_eq] at hcard
    rw [hcard]; apply Nat.mul_pos (qBinom_pos_of_le hq2 (by omega))
    cases isAnti
    · exact qBinom_pos_of_le hq2 (by omega)
    · exact Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
  set adj : Fin n → Fin n → Bool := fun u v =>
    u != v && (Γ.adj (Fin.cast hN.symm u) (Fin.cast hN.symm v) ||
      Γ.adj (Fin.cast hN.symm v) (Fin.cast hN.symm u))
  have hadj_iff : ∀ u v : Fin n, adj u v = true ↔ flagE1Rel (eF u) (eF v) := fun u v => by
    simp only [adj, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, hΓ]
    exact ⟨fun ⟨_, h⟩ => h.elim id flagE1Rel_symm, fun h => ⟨fun heq => flagE1Rel_irrefl hk h2k (eF v) (heq ▸ h), Or.inl h⟩⟩
  -- Step 1: `splitNbrTwoB adj v` succeeds for every `v` and separates `CU(v)` and `CW(v)`!
  let sideU (v : Fin n) (x : Fin n) : Prop :=
    (eF x).1.1 = (eF v).1.1 ∧ Module.finrank K ((eF v).1.2 ⊓ (eF x).1.2 : Submodule K (Fin d → K)) = d - k - 1
  let sideW (v : Fin n) (x : Fin n) : Prop :=
    (eF x).1.2 = (eF v).1.2 ∧ Module.finrank K ((eF v).1.1 ⊓ (eF x).1.1 : Submodule K (Fin d → K)) = k - 1
  have hsplit_v : ∀ v : Fin n, ∃ c0 c1 : List (Fin n), splitNbrTwoB adj v = some (c0, c1) ∧
      (((∀ x, x ∈ c0 ↔ sideU v x) ∧ (∀ x, x ∈ c1 ↔ sideW v x)) ∨
       ((∀ x, x ∈ c0 ↔ sideW v x) ∧ (∀ x, x ∈ c1 ↔ sideU v x))) := by
    intro v
    obtain ⟨hpart, hdisj, hnocross, hCU_ne, hCW_ne, hCU_diam, hCW_diam⟩ := flagE1_nbr_split hk h2k isAnti (eF v)
    set nbrs := (List.finRange n).filter (adj v)
    set ind : GraphData := ⟨nbrs.length, fun i j => adj (nbrs[i.1]'i.2) (nbrs[j.1]'j.2)⟩
    have hnbr_iff : ∀ x : Fin n, x ∈ nbrs ↔ sideU v x ∨ sideW v x := fun x => by
      simp only [nbrs, List.mem_filter, List.mem_finRange, true_and, hadj_iff]; exact hpart (eF x)
    have hdisj_f : ∀ x : Fin n, ¬ (sideU v x ∧ sideW v x) := fun x ⟨h1, h2⟩ =>
      Set.disjoint_left.1 hdisj h1 h2
    have hreach_iff : ∀ a b : Fin ind.N,
        ind.toGraph.Reachable a b ↔
          (sideU v (nbrs[a.1]'a.2) ∧ sideU v (nbrs[b.1]'b.2)) ∨
          (sideW v (nbrs[a.1]'a.2) ∧ sideW v (nbrs[b.1]'b.2)) := by
      intro a b; constructor
      · rintro ⟨w⟩; induction w with
        | nil =>
          rcases (hnbr_iff (nbrs[_]'_)).1 (List.getElem_mem _) with h | h
          · exact Or.inl ⟨h, h⟩
          · exact Or.inr ⟨h, h⟩
        | @cons a b c hab _ ih =>
          have hE : flagE1Rel (eF (nbrs[a.1]'a.2)) (eF (nbrs[b.1]'b.2)) := by
            rcases hab.2 with h | h
            · exact (hadj_iff _ _).1 h
            · exact flagE1Rel_symm ((hadj_iff _ _).1 h)
          rcases ih with ⟨hb, hc⟩ | ⟨hb, hc⟩
          · rcases (hnbr_iff (nbrs[a.1]'a.2)).1 (List.getElem_mem a.2) with ha | ha
            · exact Or.inl ⟨ha, hc⟩
            · exact absurd (flagE1Rel_symm hE) (hnocross _ hb _ ha)
          · rcases (hnbr_iff (nbrs[a.1]'a.2)).1 (List.getElem_mem a.2) with ha | ha
            · exact absurd hE (hnocross _ ha _ hb)
            · exact Or.inr ⟨ha, hc⟩
      · have hmkEdge : ∀ i j : Fin ind.N, flagE1Rel (eF (nbrs[i.1]'i.2)) (eF (nbrs[j.1]'j.2)) →
            ind.toGraph.Adj i j := fun i j hE =>
          ⟨fun heq => flagE1Rel_irrefl hk h2k (eF (nbrs[j.1]'j.2)) (heq ▸ hE), Or.inl ((hadj_iff _ _).2 hE)⟩
        rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
        · rcases hCU_diam _ ha _ hb with heq | hadj | ⟨z, hz, h1, h2⟩
          · have : a = b := Fin.ext ((List.Nodup.getElem_inj_iff ((List.nodup_finRange n).filter _)).1 (eF.injective heq))
            rw [this]
          · exact (hmkEdge a b hadj).reachable
          · obtain ⟨iz, hiz, hiz_eq⟩ := List.getElem_of_mem ((hnbr_iff (eF.symm z)).2
              (Or.inl (by dsimp only [sideU, K]; rw [Equiv.apply_symm_apply]; exact hz)))
            let c : Fin ind.N := ⟨iz, hiz⟩
            have hc_eq : eF (nbrs[c.1]'c.2) = z := by simp [c, hiz_eq]
            exact (hmkEdge a c (hc_eq ▸ h1)).reachable.trans (hmkEdge c b (hc_eq ▸ h2)).reachable
        · rcases hCW_diam _ ha _ hb with heq | hadj | ⟨z, hz, h1, h2⟩
          · have : a = b := Fin.ext ((List.Nodup.getElem_inj_iff ((List.nodup_finRange n).filter _)).1 (eF.injective heq))
            rw [this]
          · exact (hmkEdge a b hadj).reachable
          · obtain ⟨iz, hiz, hiz_eq⟩ := List.getElem_of_mem ((hnbr_iff (eF.symm z)).2
              (Or.inr (by dsimp only [sideW, K]; rw [Equiv.apply_symm_apply]; exact hz)))
            let c : Fin ind.N := ⟨iz, hiz⟩
            have hc_eq : eF (nbrs[c.1]'c.2) = z := by simp [c, hiz_eq]
            exact (hmkEdge a c (hc_eq ▸ h1)).reachable.trans (hmkEdge c b (hc_eq ▸ h2)).reachable
    obtain ⟨xU, hxU⟩ := hCU_ne; obtain ⟨xW, hxW⟩ := hCW_ne
    obtain ⟨iU, hiU, hniU⟩ := List.getElem_of_mem ((hnbr_iff (eF.symm xU)).2
      (Or.inl (by dsimp only [sideU, K]; rw [Equiv.apply_symm_apply]; exact hxU)))
    obtain ⟨iW, hiW, hniW⟩ := List.getElem_of_mem ((hnbr_iff (eF.symm xW)).2
      (Or.inr (by dsimp only [sideW, K]; rw [Equiv.apply_symm_apply]; exact hxW)))
    have hU_mem : sideU v (nbrs[iU]'hiU) := by dsimp only [sideU, K]; rw [hniU, Equiv.apply_symm_apply]; exact hxU
    have hW_mem : sideW v (nbrs[iW]'hiW) := by dsimp only [sideW, K]; rw [hniW, Equiv.apply_symm_apply]; exact hxW
    obtain ⟨CU_l, hCU_in, hCU_has⟩ := graphComponents_cover ind ⟨iU, hiU⟩
    obtain ⟨CW_l, hCW_in, hCW_has⟩ := graphComponents_cover ind ⟨iW, hiW⟩
    have hCU_char : ∀ j : Fin ind.N, j ∈ CU_l ↔ sideU v (nbrs[j.1]'j.2) := fun j => by
      constructor
      · intro hj
        rcases (hreach_iff ⟨iU, hiU⟩ j).1 ((graphComponents_same_iff ind _ _).1 ⟨CU_l, hCU_in, hCU_has, hj⟩) with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact absurd ⟨hU_mem, h⟩ (hdisj_f _)
      · intro hj
        obtain ⟨C', hC', h1, h2⟩ := (graphComponents_same_iff ind ⟨iU, hiU⟩ j).2 ((hreach_iff ⟨iU, hiU⟩ j).2 (Or.inl ⟨hU_mem, hj⟩))
        have hEq : C' = CU_l := by
          rw [graphComponents_eq] at hC' hCU_in
          obtain ⟨r1, hr1, rfl⟩ := List.mem_map.1 hC'; obtain ⟨r2, hr2, rfl⟩ := List.mem_map.1 hCU_in
          have hrr : ind.toGraph.Reachable r1 r2 :=
            ((mem_compBlock_iff ind r1 ⟨iU, hiU⟩).1 h1).trans ((mem_compBlock_iff ind r2 ⟨iU, hiU⟩).1 hCU_has).symm
          exact congrArg _ (Fin.ext (le_antisymm ((mem_compReps_iff ind r1).1 hr1 r2 hrr) ((mem_compReps_iff ind r2).1 hr2 r1 hrr.symm)))
        exact hEq ▸ h2
    have hCW_char : ∀ j : Fin ind.N, j ∈ CW_l ↔ sideW v (nbrs[j.1]'j.2) := fun j => by
      constructor
      · intro hj
        rcases (hreach_iff ⟨iW, hiW⟩ j).1 ((graphComponents_same_iff ind _ _).1 ⟨CW_l, hCW_in, hCW_has, hj⟩) with ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd ⟨h, hW_mem⟩ (hdisj_f _)
        · exact h
      · intro hj
        obtain ⟨C', hC', h1, h2⟩ := (graphComponents_same_iff ind ⟨iW, hiW⟩ j).2 ((hreach_iff ⟨iW, hiW⟩ j).2 (Or.inr ⟨hW_mem, hj⟩))
        have hEq : C' = CW_l := by
          rw [graphComponents_eq] at hC' hCW_in
          obtain ⟨r1, hr1, rfl⟩ := List.mem_map.1 hC'; obtain ⟨r2, hr2, rfl⟩ := List.mem_map.1 hCW_in
          have hrr : ind.toGraph.Reachable r1 r2 :=
            ((mem_compBlock_iff ind r1 ⟨iW, hiW⟩).1 h1).trans ((mem_compBlock_iff ind r2 ⟨iW, hiW⟩).1 hCW_has).symm
          exact congrArg _ (Fin.ext (le_antisymm ((mem_compReps_iff ind r1).1 hr1 r2 hrr) ((mem_compReps_iff ind r2).1 hr2 r1 hrr.symm)))
        exact hEq ▸ h2
    have hC_ne : CU_l ≠ CW_l := fun heq => hdisj_f _ ⟨hU_mem, (hCW_char ⟨iU, hiU⟩).1 (heq ▸ hCU_has)⟩
    have hC_all : ∀ C ∈ graphComponents ind, C = CU_l ∨ C = CW_l := fun C hC => by
      obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil C (graphComponents_nonempty ind C hC)
      rcases (hnbr_iff (nbrs[j.1]'j.2)).1 (List.getElem_mem j.2) with hU | hW
      · left; rw [graphComponents_eq] at hC hCU_in
        obtain ⟨r1, hr1, rfl⟩ := List.mem_map.1 hC; obtain ⟨r2, hr2, rfl⟩ := List.mem_map.1 hCU_in
        have hrr : ind.toGraph.Reachable r1 r2 :=
          ((mem_compBlock_iff ind r1 j).1 hj).trans ((mem_compBlock_iff ind r2 j).1 ((hCU_char j).2 hU)).symm
        exact congrArg _ (Fin.ext (le_antisymm ((mem_compReps_iff ind r1).1 hr1 r2 hrr) ((mem_compReps_iff ind r2).1 hr2 r1 hrr.symm)))
      · right; rw [graphComponents_eq] at hC hCW_in
        obtain ⟨r1, hr1, rfl⟩ := List.mem_map.1 hC; obtain ⟨r2, hr2, rfl⟩ := List.mem_map.1 hCW_in
        have hrr : ind.toGraph.Reachable r1 r2 :=
          ((mem_compBlock_iff ind r1 j).1 hj).trans ((mem_compBlock_iff ind r2 j).1 ((hCW_char j).2 hW)).symm
        exact congrArg _ (Fin.ext (le_antisymm ((mem_compReps_iff ind r1).1 hr1 r2 hrr) ((mem_compReps_iff ind r2).1 hr2 r1 hrr.symm)))
    -- Directly match `graphComponents ind` (which has length 2 = `[CU_l, CW_l]` or `[CW_l, CU_l]`)!
    have hgc_eq : graphComponents ind = [CU_l, CW_l] ∨ graphComponents ind = [CW_l, CU_l] := by
      have hnd_reps : (compReps ind).Nodup := (List.nodup_finRange _).filter _
      have hnd_comps : (graphComponents ind).Nodup := by
        rw [graphComponents_eq, List.nodup_map_iff_inj_on hnd_reps]
        intro r1 hr1 r2 hr2 heq
        have h12 : ind.toGraph.Reachable r1 r2 :=
          (mem_compBlock_iff ind r1 r2).1 (heq.symm ▸ (mem_compBlock_iff ind r2 r2).2 (SimpleGraph.Reachable.refl r2))
        exact Fin.ext (le_antisymm ((mem_compReps_iff ind r1).1 hr1 r2 h12) ((mem_compReps_iff ind r2).1 hr2 r1 h12.symm))
      cases hgc : graphComponents ind with
      | nil => rw [hgc] at hCU_in; cases hCU_in
      | cons a rest =>
        rcases hC_all a (hgc ▸ List.mem_cons_self) with rfl | rfl
        · cases rest with
          | nil => rw [hgc] at hCW_in; simp [hC_ne.symm] at hCW_in
          | cons b rest' =>
            rcases hC_all b (hgc ▸ List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl
            · rw [hgc, List.nodup_cons] at hnd_comps; exact absurd List.mem_cons_self hnd_comps.1
            · cases rest' with
              | nil => exact Or.inl rfl
              | cons c rest'' =>
                rw [hgc, List.nodup_cons, List.nodup_cons] at hnd_comps
                rcases hC_all c (hgc ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) with rfl | rfl
                · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hnd_comps.1
                · exact absurd List.mem_cons_self hnd_comps.2.1
        · cases rest with
          | nil => rw [hgc] at hCU_in; simp [hC_ne] at hCU_in
          | cons b rest' =>
            rcases hC_all b (hgc ▸ List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl
            · cases rest' with
              | nil => exact Or.inr rfl
              | cons c rest'' =>
                rw [hgc, List.nodup_cons, List.nodup_cons] at hnd_comps
                rcases hC_all c (hgc ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) with rfl | rfl
                · exact absurd List.mem_cons_self hnd_comps.2.1
                · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hnd_comps.1
            · rw [hgc, List.nodup_cons] at hnd_comps; exact absurd List.mem_cons_self hnd_comps.1
    have hmap_U : ∀ x : Fin n, x ∈ canonFinList (CU_l.map fun i => nbrs[i.1]'i.2) ↔ sideU v x := fun x => by
      simp only [canonFinList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact (hCU_char j).1 hj
      · intro hx; obtain ⟨j, hj, hnj⟩ := List.getElem_of_mem ((hnbr_iff x).2 (Or.inl hx))
        exact ⟨⟨j, hj⟩, (hCU_char ⟨j, hj⟩).2 (by simpa [hnj] using hx), hnj⟩
    have hmap_W : ∀ x : Fin n, x ∈ canonFinList (CW_l.map fun i => nbrs[i.1]'i.2) ↔ sideW v x := fun x => by
      simp only [canonFinList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact (hCW_char j).1 hj
      · intro hx; obtain ⟨j, hj, hnj⟩ := List.getElem_of_mem ((hnbr_iff x).2 (Or.inr hx))
        exact ⟨⟨j, hj⟩, (hCW_char ⟨j, hj⟩).2 (by simpa [hnj] using hx), hnj⟩
    unfold splitNbrTwoB
    rcases hgc_eq with hgc | hgc
    · exact ⟨_, _, by change (match graphComponents ind with | [c0, c1] => some _ | _ => none) = _; rw [hgc],
        Or.inl ⟨hmap_U, hmap_W⟩⟩
    · exact ⟨_, _, by change (match graphComponents ind with | [c0, c1] => some _ | _ => none) = _; rw [hgc],
        Or.inr ⟨hmap_W, hmap_U⟩⟩
  -- Step 2: Unfold `extractFibersPure n Γ` and identify `fibs` = `{fibU U} ∪ {fibW W}`!
  unfold extractFibersPure; rw [dite_eq_left hN, dite_eq_left hn_pos]
  have hno_none : ((List.finRange n).map (splitNbrTwoB adj)).any Option.isNone = false := by
    rw [Bool.eq_false_iff]; intro h; simp only [List.any_eq_true, List.mem_map, List.mem_finRange, true_and] at h
    obtain ⟨_, ⟨v, rfl⟩, hnone⟩ := h
    obtain ⟨c0, c1, hsp, _⟩ := hsplit_v v; rw [hsp] at hnone; cases hnone
  rw [ite_eq_right (by intro h; rw [h] at hno_none; cases hno_none)]
  let getSide (v : Fin n) (s : Bool) : List (Fin n) :=
    match splitNbrTwoB adj v with | some (c0, c1) => if s then c1 else c0 | none => []
  let isUSide (v : Fin n) (s : Bool) : Prop := ∀ x, x ∈ getSide v s ↔ sideU v x
  have hisSide_dich : ∀ v s, (∀ x, x ∈ getSide v s ↔ sideU v x) ∨ (∀ x, x ∈ getSide v s ↔ sideW v x) := by
    intro v s; obtain ⟨c0, c1, hsp, h1 | h1⟩ := hsplit_v v <;> cases s <;> simp [getSide, hsp, h1]
  have hisSide_opp : ∀ v, (isUSide v false ∧ ¬ isUSide v true) ∨ (¬ isUSide v false ∧ isUSide v true) := by
    intro v; obtain ⟨c0, c1, hsp, ⟨hU, hW⟩ | ⟨hW, hU⟩⟩ := hsplit_v v
    · obtain ⟨_, hdisj, _, _, hCW_ne, _, _⟩ := flagE1_nbr_split hk h2k isAnti (eF v)
      obtain ⟨xW, hxW⟩ := hCW_ne
      refine Or.inl ⟨by simpa [isUSide, getSide, hsp] using hU, fun ht => ?_⟩
      have h1 := (ht (eF.symm xW)).1 (by dsimp only [getSide]; rw [hsp]; simp only [↓reduceIte]; rw [hW]; dsimp only [sideW, K]; rw [Equiv.apply_symm_apply]; exact hxW)
      dsimp only [sideU, K] at h1; rw [Equiv.apply_symm_apply] at h1
      exact Set.disjoint_left.1 hdisj h1 hxW
    · obtain ⟨_, hdisj, _, _, hCW_ne, _, _⟩ := flagE1_nbr_split hk h2k isAnti (eF v)
      obtain ⟨xW, hxW⟩ := hCW_ne
      refine Or.inr ⟨fun hf => ?_, by simpa [isUSide, getSide, hsp] using hU⟩
      have h1 := (hf (eF.symm xW)).1 (by dsimp only [getSide]; rw [hsp]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hW]; dsimp only [sideW, K]; rw [Equiv.apply_symm_apply]; exact hxW)
      dsimp only [sideU, K] at h1; rw [Equiv.apply_symm_apply] at h1
      exact Set.disjoint_left.1 hdisj h1 hxW
  let hFib : GraphData :=
    ⟨2 * n, fun a b =>
      let va : Fin n := ⟨a.1 / 2, by omega⟩; let sa : Bool := a.1 % 2 == 1
      let vb : Fin n := ⟨b.1 / 2, by omega⟩; let sb : Bool := b.1 % 2 == 1
      decide (vb ∈ getSide va sa) && decide (va ∈ getSide vb sb)⟩
  -- Reachability in `hFib`: two vertices `a, b` are reachable iff they have the same sideTag AND the same fiber!
  have hhFib_adj : ∀ a b : Fin (2 * n), hFib.adj a b = true ↔
      let va : Fin n := ⟨a.1 / 2, by omega⟩; let sa : Bool := a.1 % 2 == 1
      let vb : Fin n := ⟨b.1 / 2, by omega⟩; let sb : Bool := b.1 % 2 == 1
      (isUSide va sa ∧ isUSide vb sb ∧ (eF va).1.1 = (eF vb).1.1 ∧ flagE1Rel (eF va) (eF vb)) ∨
      (¬ isUSide va sa ∧ ¬ isUSide vb sb ∧ (eF va).1.2 = (eF vb).1.2 ∧ flagE1Rel (eF va) (eF vb)) := by
    intro a b
    let va : Fin n := ⟨a.1 / 2, by omega⟩; let sa : Bool := a.1 % 2 == 1
    let vb : Fin n := ⟨b.1 / 2, by omega⟩; let sb : Bool := b.1 % 2 == 1
    have hWside : ∀ v s, ¬ isUSide v s → ∀ x, x ∈ getSide v s ↔ sideW v x := fun v s h =>
      (hisSide_dich v s).resolve_left h
    simp only [hFib, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases ha : isUSide va sa <;> by_cases hb : isUSide vb sb
      · have hU1 := (ha vb).1 h1; exact Or.inl ⟨ha, hb, hU1.1.symm, Or.inl ⟨hU1.1.symm, hU1.2⟩⟩
      · have hU1 := (ha vb).1 h1; have hW2 := (hWside vb sb hb va).1 h2
        have hEq : eF va = eF vb := Subtype.ext (Prod.ext hU1.1.symm hW2.1)
        exact absurd (Or.inl ⟨hU1.1.symm, hU1.2⟩ : flagE1Rel (eF va) (eF vb)) (by rw [hEq]; exact flagE1Rel_irrefl hk h2k (eF vb))
      · have hW1 := (hWside va sa ha vb).1 h1; have hU2 := (hb va).1 h2
        have hEq : eF va = eF vb := Subtype.ext (Prod.ext hU2.1 hW1.1.symm)
        exact absurd (Or.inr ⟨hW1.1.symm, hW1.2⟩ : flagE1Rel (eF va) (eF vb)) (by rw [hEq]; exact flagE1Rel_irrefl hk h2k (eF vb))
      · have hW1 := (hWside va sa ha vb).1 h1; exact Or.inr ⟨ha, hb, hW1.1.symm, Or.inr ⟨hW1.1.symm, hW1.2⟩⟩
    · rintro (⟨ha, hb, hUeq, hE⟩ | ⟨ha, hb, hWeq, hE⟩)
      · rcases hE with ⟨_, hdW⟩ | ⟨hWeq, hdimU⟩
        · exact ⟨(ha vb).2 ⟨hUeq.symm, hdW⟩, (hb va).2 ⟨hUeq, by rwa [inf_comm]⟩⟩
        · exact absurd (Subtype.ext (Prod.ext hUeq hWeq)) (fun h => by rw [h, inf_idem, (eF vb).2.1] at hdimU; omega)
      · rcases hE with ⟨hUeq, hdimW⟩ | ⟨_, hdU⟩
        · exact absurd (Subtype.ext (Prod.ext hUeq hWeq)) (fun h => by rw [h, inf_idem, (eF vb).2.2.1] at hdimW; omega)
        · exact ⟨(hWside va sa ha vb).2 ⟨hWeq.symm, hdU⟩, (hWside vb sb hb va).2 ⟨hWeq, by rwa [inf_comm]⟩⟩
  have hFib_reach : ∀ a b : Fin (2 * n), hFib.toGraph.Reachable a b ↔
      let va : Fin n := ⟨a.1 / 2, by omega⟩; let sa : Bool := a.1 % 2 == 1
      let vb : Fin n := ⟨b.1 / 2, by omega⟩; let sb : Bool := b.1 % 2 == 1
      (isUSide va sa ∧ isUSide vb sb ∧ (eF va).1.1 = (eF vb).1.1) ∨
      (¬ isUSide va sa ∧ ¬ isUSide vb sb ∧ (eF va).1.2 = (eF vb).1.2) := by
    intro a b; constructor
    · rintro ⟨w⟩; induction w with
      | @nil a =>
        have ha2 := a.2
        by_cases ha : isUSide ⟨a.1 / 2, by omega⟩ (a.1 % 2 == 1)
        · exact Or.inl ⟨ha, ha, rfl⟩
        · exact Or.inr ⟨ha, ha, rfl⟩
      | @cons a b c hab _ ih =>
        have hadj_ab : hFib.adj a b = true := by
          rcases hab.2 with h | h
          · exact h
          · rw [hhFib_adj] at h ⊢
            rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
            · exact Or.inl ⟨h2, h1, h3.symm, flagE1Rel_symm h4⟩
            · exact Or.inr ⟨h2, h1, h3.symm, flagE1Rel_symm h4⟩
        rcases (hhFib_adj a b).1 hadj_ab with ⟨ha, hb, hUab, _⟩ | ⟨ha, hb, hWab, _⟩
        · rcases ih with ⟨_, hc, hUbc⟩ | ⟨hnb, _, _⟩
          · exact Or.inl ⟨ha, hc, hUab.trans hUbc⟩
          · exact absurd hb hnb
        · rcases ih with ⟨hb', _, _⟩ | ⟨_, hc, hWbc⟩
          · exact absurd hb' hb
          · exact Or.inr ⟨ha, hc, hWab.trans hWbc⟩
    · rintro (⟨ha, hb, hUab⟩ | ⟨ha, hb, hWab⟩)
      · have hpath := flagE1_fiberU_conn hk h2k isAnti hUab
        -- Lift path in `U`-fiber to `hFib` via choosing the unique `U`-side bit for each vertex!
        have hlift : ∀ x y : FlagGeom K d k isAnti,
            Relation.ReflTransGen (fun u v => u.1.1 = (eF ⟨a.1 / 2, by omega⟩).1.1 ∧ v.1.1 = (eF ⟨a.1 / 2, by omega⟩).1.1 ∧ flagE1Rel u v) x y →
            ∀ ax ay : Fin (2 * n), eF ⟨ax.1 / 2, by omega⟩ = x → eF ⟨ay.1 / 2, by omega⟩ = y →
              isUSide ⟨ax.1 / 2, by omega⟩ (ax.1 % 2 == 1) → isUSide ⟨ay.1 / 2, by omega⟩ (ay.1 % 2 == 1) →
              hFib.toGraph.Reachable ax ay := by
          intro x y hp; induction hp with
          | refl =>
            intro ax ay hax hay hUa hUb
            have hv : (⟨ax.1 / 2, by omega⟩ : Fin n) = ⟨ay.1 / 2, by omega⟩ := eF.injective (hax.trans hay.symm)
            have hs : (ax.1 % 2 == 1) = (ay.1 % 2 == 1) := by
              rw [hv] at hUa
              rcases hisSide_opp ⟨ay.1 / 2, by omega⟩ with ⟨hf, ht⟩ | ⟨hf, ht⟩ <;>
                cases h1 : (ax.1 % 2 == 1) <;> cases h2 : (ay.1 % 2 == 1) <;> simp_all
            have heq : ax = ay := Fin.ext (by
              have hv1 := congrArg Fin.val hv; simp only at hv1
              have hs1 : ax.1 % 2 = ay.1 % 2 := by
                have := hs; cases h1 : ax.1 % 2 with
                | zero => cases h2 : ay.1 % 2 with | zero => rfl | succ m => simp [h1, h2] at this; omega
                | succ m => cases h2 : ay.1 % 2 with | zero => simp [h1, h2] at this; omega | succ m' => omega
              omega)
            rw [heq]
          | @tail y z _ hyz ih =>
            intro ax az hax haz hUa hUz
            let vy := eF.symm y
            have hvy_ex : ∃ sy : Bool, isUSide vy sy := by
              rcases hisSide_opp vy with ⟨h, _⟩ | ⟨_, h⟩
              · exact ⟨false, h⟩
              · exact ⟨true, h⟩
            obtain ⟨sy, hsy⟩ := hvy_ex
            let ay : Fin (2 * n) := ⟨2 * vy.1 + if sy then 1 else 0, by cases sy <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩
            have hay_v : (⟨ay.1 / 2, by omega⟩ : Fin n) = vy := Fin.ext (by cases sy <;> simp [ay]; omega)
            have hay_s : (ay.1 % 2 == 1) = sy := by cases sy <;> simp [ay]
            have hUy : isUSide ⟨ay.1 / 2, by omega⟩ (ay.1 % 2 == 1) := by rwa [hay_v, hay_s]
            have hE : flagE1Rel (eF ⟨ay.1 / 2, by omega⟩) (eF ⟨az.1 / 2, by omega⟩) := by
              rw [hay_v, Equiv.apply_symm_apply, haz]; exact hyz.2.2
            have hadj_yz : hFib.toGraph.Adj ay az :=
              ⟨fun heq => by subst heq; exact flagE1Rel_irrefl hk h2k _ hE,
               Or.inl ((hhFib_adj ay az).2 (Or.inl ⟨hUy, hUz, by rw [hay_v, Equiv.apply_symm_apply, haz]; exact hyz.1.trans hyz.2.1.symm, hE⟩))⟩
            exact (ih ax ay hax (by rw [hay_v, Equiv.apply_symm_apply]) hUa hUy).trans hadj_yz.reachable
        exact hlift _ _ hpath a b rfl rfl ha hb
      · -- Dual case (`W`-fiber): apply `flagE1_fiberU_conn` via `flagDual`!
        let δ := flagDual K (d := d) (k := k) (by omega) isAnti
        have hUδ : (δ (eF ⟨a.1 / 2, by omega⟩)).1.1 = (δ (eF ⟨b.1 / 2, by omega⟩)).1.1 := by
          simp only [δ, flagDual, Equiv.coe_fn_mk, hWab]
        have hpath := flagE1_fiberU_conn hk h2k isAnti hUδ
        have hlift : ∀ x y : FlagGeom K d k isAnti,
            Relation.ReflTransGen (fun u v => u.1.1 = (δ (eF ⟨a.1 / 2, by omega⟩)).1.1 ∧ v.1.1 = (δ (eF ⟨a.1 / 2, by omega⟩)).1.1 ∧ flagE1Rel u v) x y →
            ∀ ax ay : Fin (2 * n), δ (eF ⟨ax.1 / 2, by omega⟩) = x → δ (eF ⟨ay.1 / 2, by omega⟩) = y →
              ¬ isUSide ⟨ax.1 / 2, by omega⟩ (ax.1 % 2 == 1) → ¬ isUSide ⟨ay.1 / 2, by omega⟩ (ay.1 % 2 == 1) →
              hFib.toGraph.Reachable ax ay := by
          intro x y hp; induction hp with
          | refl =>
            intro ax ay hax hay hWa hWb
            have hv : (⟨ax.1 / 2, by omega⟩ : Fin n) = ⟨ay.1 / 2, by omega⟩ := eF.injective (δ.injective (hax.trans hay.symm))
            have hs : (ax.1 % 2 == 1) = (ay.1 % 2 == 1) := by
              rw [hv] at hWa
              rcases hisSide_opp ⟨ay.1 / 2, by omega⟩ with ⟨hf, ht⟩ | ⟨hf, ht⟩ <;>
                cases h1 : (ax.1 % 2 == 1) <;> cases h2 : (ay.1 % 2 == 1) <;> simp_all
            have heq : ax = ay := Fin.ext (by
              have hv1 := congrArg Fin.val hv; simp only at hv1
              have hs1 : ax.1 % 2 = ay.1 % 2 := by
                have := hs; cases h1 : ax.1 % 2 with
                | zero => cases h2 : ay.1 % 2 with | zero => rfl | succ m => simp [h1, h2] at this; omega
                | succ m => cases h2 : ay.1 % 2 with | zero => simp [h1, h2] at this; omega | succ m' => omega
              omega)
            rw [heq]
          | @tail y z _ hyz ih =>
            intro ax az hax haz hWa hWz
            let vy := eF.symm (δ.symm y)
            have hvy_ex : ∃ sy : Bool, ¬ isUSide vy sy := by
              rcases hisSide_opp vy with ⟨_, h⟩ | ⟨h, _⟩
              · exact ⟨true, h⟩
              · exact ⟨false, h⟩
            obtain ⟨sy, hsy⟩ := hvy_ex
            let ay : Fin (2 * n) := ⟨2 * vy.1 + if sy then 1 else 0, by cases sy <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩
            have hay_v : (⟨ay.1 / 2, by omega⟩ : Fin n) = vy := Fin.ext (by cases sy <;> simp [ay]; omega)
            have hay_s : (ay.1 % 2 == 1) = sy := by cases sy <;> simp [ay]
            have hWy : ¬ isUSide ⟨ay.1 / 2, by omega⟩ (ay.1 % 2 == 1) := by rwa [hay_v, hay_s]
            have hδy : δ (eF ⟨ay.1 / 2, by omega⟩) = y := by rw [hay_v, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            have hE : flagE1Rel (eF ⟨ay.1 / 2, by omega⟩) (eF ⟨az.1 / 2, by omega⟩) :=
              (flagE1Rel_map_dual hk (by omega)).1 (by rw [hδy, haz]; exact hyz.2.2)
            have hWeq : (eF ⟨ay.1 / 2, by omega⟩).1.2 = (eF ⟨az.1 / 2, by omega⟩).1.2 := by
              have h1 : dotPerp (eF ⟨ay.1 / 2, by omega⟩).1.2 = dotPerp (eF ⟨az.1 / 2, by omega⟩).1.2 := by
                have h2 : (δ (eF ⟨ay.1 / 2, by omega⟩)).1.1 = (δ (eF ⟨az.1 / 2, by omega⟩)).1.1 := by
                  rw [hδy, haz]; exact hyz.1.trans hyz.2.1.symm
                simpa [δ, flagDual] using h2
              rw [← dotPerp_dotPerp (eF ⟨ay.1 / 2, by omega⟩).1.2, h1, dotPerp_dotPerp]
            have hadj_yz : hFib.toGraph.Adj ay az :=
              ⟨fun heq => by subst heq; exact flagE1Rel_irrefl hk h2k _ hE,
               Or.inl ((hhFib_adj ay az).2 (Or.inr ⟨hWy, hWz, hWeq, hE⟩))⟩
            exact (ih ax ay hax hδy hWa hWy).trans hadj_yz.reachable
        exact hlift _ _ hpath a b rfl rfl ha hb
  -- Step 3: Characterize `fibs` = `{ fibU U | U ∈ Gr_k } ∪ { fibW W | W ∈ Gr_{d-k} }`!
  let fibU (U : Submodule K (Fin d → K)) : List (Fin n) := (List.finRange n).filter fun r => decide ((eF r).1.1 = U)
  let fibW (W : Submodule K (Fin d → K)) : List (Fin n) := (List.finRange n).filter fun r => decide ((eF r).1.2 = W)
  set fibs := ((graphComponents hFib).map fun C => canonFinList (C.map fun idx => (⟨idx.1 / 2, by have := idx.2; dsimp only [hFib] at this; omega⟩ : Fin n))).eraseDups
  have hfibs_mem : ∀ L : List (Fin n), L ∈ fibs ↔
      (∃ U : Submodule K (Fin d → K), Module.finrank K U = k ∧ L = fibU U) ∨
      (∃ W : Submodule K (Fin d → K), Module.finrank K W = d - k ∧ L = fibW W) := by
    intro L; simp only [fibs, List.mem_eraseDups, List.mem_map]; constructor
    · rintro ⟨C, hC, rfl⟩
      obtain ⟨a0, ha0⟩ := List.exists_mem_of_ne_nil C (graphComponents_nonempty hFib C hC)
      have ha02 := a0.2; dsimp only [hFib] at ha02
      let v0 : Fin n := ⟨a0.1 / 2, by omega⟩; let s0 : Bool := a0.1 % 2 == 1
      by_cases hU0 : isUSide v0 s0
      · left; refine ⟨(eF v0).1.1, (eF v0).2.1, ?_⟩
        unfold canonFinList fibU; congr 1; funext r
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, List.mem_map]; constructor
        · rintro ⟨a, ha, rfl⟩
          rcases (hFib_reach a0 a).1 ((graphComponents_same_iff hFib a0 a).1 ⟨C, hC, ha0, ha⟩) with ⟨_, _, h⟩ | ⟨h, _⟩
          · exact h.symm
          · exact absurd hU0 h
        · intro hr
          obtain ⟨sr, hsr⟩ : ∃ s : Bool, isUSide r s := by
            rcases hisSide_opp r with ⟨h, _⟩ | ⟨_, h⟩; exact ⟨false, h⟩; exact ⟨true, h⟩
          let ar : Fin (2 * n) := ⟨2 * r.1 + if sr then 1 else 0, by cases sr <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩
          have har_v : (⟨ar.1 / 2, by omega⟩ : Fin n) = r := Fin.ext (by cases sr <;> simp [ar]; omega)
          have har_s : (ar.1 % 2 == 1) = sr := by cases sr <;> simp [ar]
          have hreach := (hFib_reach a0 ar).2 (Or.inl ⟨hU0, by rwa [har_v, har_s], by rw [har_v, hr]⟩)
          obtain ⟨C', hC', h1, h2⟩ := (graphComponents_same_iff hFib a0 ar).2 hreach
          have hEq : C' = C := by
            rw [graphComponents_eq] at hC' hC
            obtain ⟨r1, hr1, rfl⟩ := List.mem_map.1 hC'; obtain ⟨r2, hr2, rfl⟩ := List.mem_map.1 hC
            have hrr := ((mem_compBlock_iff hFib r1 a0).1 h1).trans ((mem_compBlock_iff hFib r2 a0).1 ha0).symm
            exact congrArg _ (Fin.ext (le_antisymm ((mem_compReps_iff hFib r1).1 hr1 r2 hrr) ((mem_compReps_iff hFib r2).1 hr2 r1 hrr.symm)))
          exact ⟨ar, hEq ▸ h2, har_v⟩
      · right; refine ⟨(eF v0).1.2, (eF v0).2.2.1, ?_⟩
        unfold canonFinList fibW; congr 1; funext r
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, List.mem_map]; constructor
        · rintro ⟨a, ha, rfl⟩
          rcases (hFib_reach a0 a).1 ((graphComponents_same_iff hFib a0 a).1 ⟨C, hC, ha0, ha⟩) with ⟨h, _⟩ | ⟨_, _, h⟩
          · exact absurd h hU0
          · exact h.symm
        · intro hr
          obtain ⟨sr, hsr⟩ : ∃ s : Bool, ¬ isUSide r s := by
            rcases hisSide_opp r with ⟨_, h⟩ | ⟨h, _⟩; exact ⟨true, h⟩; exact ⟨false, h⟩
          let ar : Fin (2 * n) := ⟨2 * r.1 + if sr then 1 else 0, by cases sr <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩
          have har_v : (⟨ar.1 / 2, by omega⟩ : Fin n) = r := Fin.ext (by cases sr <;> simp [ar]; omega)
          have har_s : (ar.1 % 2 == 1) = sr := by cases sr <;> simp [ar]
          have hreach := (hFib_reach a0 ar).2 (Or.inr ⟨hU0, by rwa [har_v, har_s], by rw [har_v, hr]⟩)
          obtain ⟨C', hC', h1, h2⟩ := (graphComponents_same_iff hFib a0 ar).2 hreach
          have hEq : C' = C := by
            rw [graphComponents_eq] at hC' hC
            obtain ⟨r1, hr1, rfl⟩ := List.mem_map.1 hC'; obtain ⟨r2, hr2, rfl⟩ := List.mem_map.1 hC
            have hrr := ((mem_compBlock_iff hFib r1 a0).1 h1).trans ((mem_compBlock_iff hFib r2 a0).1 ha0).symm
            exact congrArg _ (Fin.ext (le_antisymm ((mem_compReps_iff hFib r1).1 hr1 r2 hrr) ((mem_compReps_iff hFib r2).1 hr2 r1 hrr.symm)))
          exact ⟨ar, hEq ▸ h2, har_v⟩
    · rintro (⟨U, hU, rfl⟩ | ⟨W, hW, rfl⟩)
      · obtain ⟨x0, hx0⟩ := exists_flag_with_fst h2k isAnti hU
        let v0 := eF.symm x0
        obtain ⟨s0, hs0⟩ : ∃ s : Bool, isUSide v0 s := by
          rcases hisSide_opp v0 with ⟨h, _⟩ | ⟨_, h⟩; exact ⟨false, h⟩; exact ⟨true, h⟩
        let a0 : Fin (2 * n) := ⟨2 * v0.1 + if s0 then 1 else 0, by cases s0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩
        have ha0_v : (⟨a0.1 / 2, by omega⟩ : Fin n) = v0 := Fin.ext (by cases s0 <;> simp [a0]; omega)
        have ha0_s : (a0.1 % 2 == 1) = s0 := by cases s0 <;> simp [a0]
        obtain ⟨C, hC, ha0C⟩ := graphComponents_cover hFib a0
        refine ⟨C, hC, ?_⟩
        unfold canonFinList fibU; congr 1; funext r
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, List.mem_map]; constructor
        · rintro ⟨a, ha, rfl⟩
          rcases (hFib_reach a0 a).1 ((graphComponents_same_iff hFib a0 a).1 ⟨C, hC, ha0C, ha⟩) with ⟨_, _, h⟩ | ⟨h, _⟩
          · rw [← h, ha0_v, Equiv.apply_symm_apply]; exact hx0
          · exact absurd (by rwa [ha0_v, ha0_s]) h
        · intro hr
          obtain ⟨sr, hsr⟩ : ∃ s : Bool, isUSide r s := by
            rcases hisSide_opp r with ⟨h, _⟩ | ⟨_, h⟩; exact ⟨false, h⟩; exact ⟨true, h⟩
          let ar : Fin (2 * n) := ⟨2 * r.1 + if sr then 1 else 0, by cases sr <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩
          have har_v : (⟨ar.1 / 2, by omega⟩ : Fin n) = r := Fin.ext (by cases sr <;> simp [ar]; omega)
          have har_s : (ar.1 % 2 == 1) = sr := by cases sr <;> simp [ar]
          have hreach := (hFib_reach a0 ar).2 (Or.inl ⟨by rwa [ha0_v, ha0_s], by rwa [har_v, har_s], by
            rw [ha0_v, har_v, Equiv.apply_symm_apply, hx0, hr]⟩)
          obtain ⟨C', hC', h1, h2⟩ := (graphComponents_same_iff hFib a0 ar).2 hreach
          have hEq : C' = C := by
            rw [graphComponents_eq] at hC' hC
            obtain ⟨r1, hr1, rfl⟩ := List.mem_map.1 hC'; obtain ⟨r2, hr2, rfl⟩ := List.mem_map.1 hC
            have hrr := ((mem_compBlock_iff hFib r1 a0).1 h1).trans ((mem_compBlock_iff hFib r2 a0).1 ha0C).symm
            exact congrArg _ (Fin.ext (le_antisymm ((mem_compReps_iff hFib r1).1 hr1 r2 hrr) ((mem_compReps_iff hFib r2).1 hr2 r1 hrr.symm)))
          exact ⟨ar, hEq ▸ h2, har_v⟩
      · have hWp_dim : Module.finrank K (dotPerp W) = k := by rw [finrank_dotPerp, hW]; omega
        obtain ⟨x0', hx0'⟩ := exists_flag_with_fst h2k isAnti hWp_dim
        let x0 := flagDual K (d := d) (k := k) (by omega) isAnti x0'
        have hx0W : x0.1.2 = W := by simp [x0, flagDual, hx0', dotPerp_dotPerp]
        let v0 := eF.symm x0
        obtain ⟨s0, hs0⟩ : ∃ s : Bool, ¬ isUSide v0 s := by
          rcases hisSide_opp v0 with ⟨_, h⟩ | ⟨h, _⟩; exact ⟨true, h⟩; exact ⟨false, h⟩
        let a0 : Fin (2 * n) := ⟨2 * v0.1 + if s0 then 1 else 0, by cases s0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩
        have ha0_v : (⟨a0.1 / 2, by omega⟩ : Fin n) = v0 := Fin.ext (by cases s0 <;> simp [a0]; omega)
        have ha0_s : (a0.1 % 2 == 1) = s0 := by cases s0 <;> simp [a0]
        obtain ⟨C, hC, ha0C⟩ := graphComponents_cover hFib a0
        refine ⟨C, hC, ?_⟩
        unfold canonFinList fibW; congr 1; funext r
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, List.mem_map]; constructor
        · rintro ⟨a, ha, rfl⟩
          rcases (hFib_reach a0 a).1 ((graphComponents_same_iff hFib a0 a).1 ⟨C, hC, ha0C, ha⟩) with ⟨h, _⟩ | ⟨_, _, h⟩
          · exact absurd h (by rwa [ha0_v, ha0_s])
          · rw [← h, ha0_v, Equiv.apply_symm_apply]; exact hx0W
        · intro hr
          obtain ⟨sr, hsr⟩ : ∃ s : Bool, ¬ isUSide r s := by
            rcases hisSide_opp r with ⟨_, h⟩ | ⟨h, _⟩; exact ⟨true, h⟩; exact ⟨false, h⟩
          let ar : Fin (2 * n) := ⟨2 * r.1 + if sr then 1 else 0, by cases sr <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩
          have har_v : (⟨ar.1 / 2, by omega⟩ : Fin n) = r := Fin.ext (by cases sr <;> simp [ar]; omega)
          have har_s : (ar.1 % 2 == 1) = sr := by cases sr <;> simp [ar]
          have hreach := (hFib_reach a0 ar).2 (Or.inr ⟨by rwa [ha0_v, ha0_s], by rwa [har_v, har_s], by
            rw [ha0_v, har_v, Equiv.apply_symm_apply, hx0W, hr]⟩)
          obtain ⟨C', hC', h1, h2⟩ := (graphComponents_same_iff hFib a0 ar).2 hreach
          have hEq : C' = C := by
            rw [graphComponents_eq] at hC' hC
            obtain ⟨r1, hr1, rfl⟩ := List.mem_map.1 hC'; obtain ⟨r2, hr2, rfl⟩ := List.mem_map.1 hC
            have hrr := ((mem_compBlock_iff hFib r1 a0).1 h1).trans ((mem_compBlock_iff hFib r2 a0).1 ha0C).symm
            exact congrArg _ (Fin.ext (le_antisymm ((mem_compReps_iff hFib r1).1 hr1 r2 hrr) ((mem_compReps_iff hFib r2).1 hr2 r1 hrr.symm)))
          exact ⟨ar, hEq ▸ h2, har_v⟩
  -- Step 4: `fibU U ≠ fibW W`, `fibU` injective, `fibW` injective, and `bAdj` is connected bipartite!
  have hfibUW_ne : ∀ U W : Submodule K (Fin d → K), Module.finrank K U = k → Module.finrank K W = d - k → fibU U ≠ fibW W := by
    intro U W hU hW heq
    obtain ⟨x0, hx0⟩ := exists_flag_with_fst h2k isAnti hU
    obtain ⟨_, _, _, hCU_ne, _, _, _⟩ := flagE1_nbr_split hk h2k isAnti x0
    obtain ⟨y, hyU, hyW⟩ := hCU_ne
    have hm1 : eF.symm x0 ∈ fibW W := heq ▸ List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true (by simpa using hx0)⟩
    have hm2 : eF.symm y ∈ fibW W := heq ▸ List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true (by simpa [hyU] using hx0)⟩
    have hW1 : x0.1.2 = W := by simpa [fibW] using hm1
    have hW2 : y.1.2 = W := by simpa [fibW] using hm2
    rw [hW1, hW2, inf_idem, hW] at hyW; omega
  have hfibU_inj : ∀ U₁ U₂ : Submodule K (Fin d → K), Module.finrank K U₁ = k → fibU U₁ = fibU U₂ → U₁ = U₂ := by
    intro U₁ U₂ h1 heq
    obtain ⟨x0, hx0⟩ := exists_flag_with_fst h2k isAnti h1
    have hm : eF.symm x0 ∈ fibU U₂ := heq ▸ List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true (by simpa using hx0)⟩
    rw [← hx0]; simpa [fibU] using hm
  have hfibW_inj : ∀ W₁ W₂ : Submodule K (Fin d → K), Module.finrank K W₁ = d - k → fibW W₁ = fibW W₂ → W₁ = W₂ := by
    intro W₁ W₂ h1 heq
    have hWp : Module.finrank K (dotPerp W₁) = k := by rw [finrank_dotPerp, h1]; omega
    obtain ⟨x0', hx0'⟩ := exists_flag_with_fst h2k isAnti hWp
    let x0 := flagDual K (d := d) (k := k) (by omega) isAnti x0'
    have hx0W : x0.1.2 = W₁ := by simp [x0, flagDual, hx0', dotPerp_dotPerp]
    have hm : eF.symm x0 ∈ fibW W₂ := heq ▸ List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true (by simpa using hx0W)⟩
    rw [← hx0W]; simpa [fibW] using hm
  set NF := fibs.length
  set bAdj : CompGraph NF := ⟨fun i j => i != j && !(interFinList (fibs[i.1]'i.2) (fibs[j.1]'j.2)).isEmpty⟩
  let col : Fin NF → Bool := fun i => decide (∃ U : Submodule K (Fin d → K), Module.finrank K U = k ∧ fibs[i.1]'i.2 = fibU U)
  have hcol_U : ∀ i : Fin NF, col i = true ↔ ∃ U : Submodule K (Fin d → K), Module.finrank K U = k ∧ fibs[i.1]'i.2 = fibU U := fun i => by
    simp [col]
  have hcol_W : ∀ i : Fin NF, col i = false ↔ ∃ W : Submodule K (Fin d → K), Module.finrank K W = d - k ∧ fibs[i.1]'i.2 = fibW W := fun i => by
    rw [Bool.eq_false_iff, ne_eq, hcol_U]
    rcases (hfibs_mem (fibs[i.1]'i.2)).1 (List.getElem_mem i.2) with ⟨U, hU, heq⟩ | ⟨W, hW, heq⟩
    · exact ⟨fun h => absurd ⟨U, hU, heq⟩ h, fun ⟨W, hW, heq'⟩ => absurd (heq.symm.trans heq') (hfibUW_ne U W hU hW)⟩
    · exact ⟨fun _ => ⟨W, hW, heq⟩, fun _ ⟨U, hU, heq'⟩ => hfibUW_ne U W hU hW (heq'.symm.trans heq)⟩
  have hbAdj_symm : ∀ i j : Fin NF, bAdj.adj i j = bAdj.adj j i := fun i j => by
    rw [Bool.eq_iff_iff]
    simp only [bAdj, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, g3_ne_nil_iff_exists_mem, interFinList, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨hne, x, h1, h2⟩ => ⟨Ne.symm hne, x, h2, h1⟩, fun ⟨hne, x, h1, h2⟩ => ⟨Ne.symm hne, x, h2, h1⟩⟩
  have hbAdj_bip : ∀ i j : Fin NF, bAdj.adj i j = true → col i ≠ col j := by
    intro i j hij heq
    simp only [bAdj, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      g3_ne_nil_iff_exists_mem, interFinList, List.mem_filter, decide_eq_true_eq] at hij
    obtain ⟨hne, r, hr1, hr2⟩ := hij
    cases hc : col i
    · obtain ⟨W1, hW1, h1⟩ := (hcol_W i).1 hc
      obtain ⟨W2, hW2, h2⟩ := (hcol_W j).1 (heq ▸ hc)
      rw [h1] at hr1; rw [h2] at hr2
      have hW12 : W1 = W2 := by simp only [fibW, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hr1 hr2; exact hr1.symm.trans hr2
      exact hne (Fin.ext ((List.Nodup.getElem_inj_iff (g3_nodup_eraseDups _ _ le_rfl)).1 (h1.trans (hW12 ▸ h2.symm))))
    · obtain ⟨U1, hU1, h1⟩ := (hcol_U i).1 hc
      obtain ⟨U2, hU2, h2⟩ := (hcol_U j).1 (heq ▸ hc)
      rw [h1] at hr1; rw [h2] at hr2
      have hU12 : U1 = U2 := by simp only [fibU, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hr1 hr2; exact hr1.symm.trans hr2
      exact hne (Fin.ext ((List.Nodup.getElem_inj_iff (g3_nodup_eraseDups _ _ le_rfl)).1 (h1.trans (hU12 ▸ h2.symm))))
  have hbAdj_conn : ∀ i j : Fin NF, Relation.ReflTransGen (fun u v => bAdj.adj u v = true) i j := by
    -- Helper: every `U`-index reaches any other `U`-index via `grass_k_connected` + `flagE1_cross_adj_iff`!
    have hidxU : ∀ U : Submodule K (Fin d → K), Module.finrank K U = k → ∃ i : Fin NF, fibs[i.1]'i.2 = fibU U := fun U hU => by
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem ((hfibs_mem (fibU U)).2 (Or.inl ⟨U, hU, rfl⟩))
      exact ⟨⟨i, hi⟩, heq⟩
    have hidxW : ∀ W : Submodule K (Fin d → K), Module.finrank K W = d - k → ∃ i : Fin NF, fibs[i.1]'i.2 = fibW W := fun W hW => by
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem ((hfibs_mem (fibW W)).2 (Or.inr ⟨W, hW, rfl⟩))
      exact ⟨⟨i, hi⟩, heq⟩
    have hUU : ∀ i j : Fin NF, col i = true → col j = true →
        Relation.ReflTransGen (fun u v => bAdj.adj u v = true) i j := by
      intro i j hi hj
      obtain ⟨Ui, hUi, hfi⟩ := (hcol_U i).1 hi; obtain ⟨Uj, hUj, hfj⟩ := (hcol_U j).1 hj
      have hpath := grass_k_connected hk hUi hUj
      have hlift : ∀ A B : Submodule K (Fin d → K),
          Relation.ReflTransGen (fun (X Y : Submodule K (Fin d → K)) => Module.finrank K X = k ∧ Module.finrank K Y = k ∧
            Module.finrank K (X ⊓ Y : Submodule K (Fin d → K)) = k - 1) A B →
          ∀ ia ib : Fin NF, fibs[ia.1]'ia.2 = fibU A → fibs[ib.1]'ib.2 = fibU B →
            Relation.ReflTransGen (fun u v => bAdj.adj u v = true) ia ib := by
        intro A B hp; induction hp with
        | refl =>
          intro ia ib ha hb
          have heq : ia = ib := Fin.ext ((List.Nodup.getElem_inj_iff (g3_nodup_eraseDups _ _ le_rfl)).1 (ha.trans hb.symm))
          rw [heq]
        | @tail B C _ hBC ih =>
          intro ia ic ha hc
          obtain ⟨ib, hb⟩ := hidxU B hBC.1
          have hneBC : B ≠ C := fun h => by have hdim := hBC.2.2; rw [h, inf_idem, hBC.2.1] at hdim; omega
          obtain ⟨x, y, hxB, hyC, hE⟩ := (flagE1_cross_adj_iff hk h2k isAnti hBC.1 hBC.2.1 hneBC).2 hBC.2.2
          have hWxy : x.1.2 = y.1.2 := by
            rcases hE with ⟨hU, _⟩ | ⟨hW, _⟩
            · exact absurd (hxB.symm.trans (hU.trans hyC)) hneBC
            · exact hW
          obtain ⟨iw, hw⟩ := hidxW x.1.2 x.2.2.1
          have hstep1 : bAdj.adj ib iw = true := by
            simp only [bAdj, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff,
              g3_ne_nil_iff_exists_mem, interFinList, List.mem_filter, decide_eq_true_eq]
            exact ⟨fun h => hfibUW_ne B x.1.2 hBC.1 x.2.2.1 (hb.symm.trans (congrArg (fun idx : Fin NF => fibs[idx.1]'idx.2) h |>.trans hw)),
              eF.symm x, by rw [hb]; simp [fibU, hxB], by rw [hw]; simp [fibW]⟩
          have hstep2 : bAdj.adj iw ic = true := by
            simp only [bAdj, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff,
              g3_ne_nil_iff_exists_mem, interFinList, List.mem_filter, decide_eq_true_eq]
            exact ⟨fun h => hfibUW_ne C x.1.2 hBC.2.1 x.2.2.1 (hc.symm.trans (congrArg (fun idx : Fin NF => fibs[idx.1]'idx.2) h.symm |>.trans hw)),
              eF.symm y, by rw [hw]; simp [fibW, hWxy], by rw [hc]; simp [fibU, hyC]⟩
          exact ((ih ia ib ha hb).tail hstep1).tail hstep2
      exact hlift Ui Uj hpath i j hfi hfj
    have hW_to_U : ∀ iw : Fin NF, col iw = false → ∃ iu : Fin NF, col iu = true ∧ bAdj.adj iw iu = true := by
      intro iw hw; obtain ⟨W, hW, hfw⟩ := (hcol_W iw).1 hw
      have hWp : Module.finrank K (dotPerp W) = k := by rw [finrank_dotPerp, hW]; omega
      obtain ⟨x0', hx0'⟩ := exists_flag_with_fst h2k isAnti hWp
      let x0 := flagDual K (d := d) (k := k) (by omega) isAnti x0'
      have hx0W : x0.1.2 = W := by simp [x0, flagDual, hx0', dotPerp_dotPerp]
      obtain ⟨iu, hfu⟩ := hidxU x0.1.1 x0.2.1
      refine ⟨iu, (hcol_U iu).2 ⟨x0.1.1, x0.2.1, hfu⟩, ?_⟩
      simp only [bAdj, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        g3_ne_nil_iff_exists_mem, interFinList, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => hfibUW_ne x0.1.1 W x0.2.1 hW (hfu.symm.trans (congrArg (fun idx : Fin NF => fibs[idx.1]'idx.2) h.symm |>.trans hfw)),
        eF.symm x0, by rw [hfw]; simp [fibW, hx0W], by rw [hfu]; simp [fibU]⟩
    intro i j
    cases hi : col i <;> cases hj : col j
    · obtain ⟨iu, hiu, hiw⟩ := hW_to_U i hi; obtain ⟨ju, hju, hjw⟩ := hW_to_U j hj
      exact (Relation.ReflTransGen.single (r := fun u v => bAdj.adj u v = true) hiw).trans
        ((hUU iu ju hiu hju).tail (hbAdj_symm j ju ▸ hjw))
    · obtain ⟨iu, hiu, hiw⟩ := hW_to_U i hi
      exact (Relation.ReflTransGen.single (r := fun u v => bAdj.adj u v = true) hiw).trans (hUU iu j hiu hj)
    · obtain ⟨ju, hju, hjw⟩ := hW_to_U j hj
      exact (hUU i ju hi hju).tail (hbAdj_symm j ju ▸ hjw)
    · exact hUU i j hi hj
  have hNF_pos : 0 < NF := by
    have h0 := (hfibs_mem (fibU (eF ⟨0, hn_pos⟩).1.1)).2 (Or.inl ⟨_, (eF ⟨0, hn_pos⟩).2.1, rfl⟩)
    exact List.length_pos_of_mem h0
  let S₁ : Finset (Fin NF) := Finset.univ.filter fun i => col i = true
  let S₂ : Finset (Fin NF) := Finset.univ.filter fun i => col i = false
  have h1ne : S₁.Nonempty := by
    obtain ⟨i0, hi0, hfi0⟩ := List.getElem_of_mem ((hfibs_mem (fibU (eF ⟨0, hn_pos⟩).1.1)).2
      (Or.inl ⟨_, (eF ⟨0, hn_pos⟩).2.1, rfl⟩))
    exact ⟨⟨i0, hi0⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hcol_U ⟨i0, hi0⟩).2 ⟨_, (eF ⟨0, hn_pos⟩).2.1, hfi0⟩⟩⟩
  have h2ne : S₂.Nonempty := by
    obtain ⟨i0, hi0, hfi0⟩ := List.getElem_of_mem ((hfibs_mem (fibW (eF ⟨0, hn_pos⟩).1.2)).2
      (Or.inr ⟨_, (eF ⟨0, hn_pos⟩).2.2.1, rfl⟩))
    exact ⟨⟨i0, hi0⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hcol_W ⟨i0, hi0⟩).2 ⟨_, (eF ⟨0, hn_pos⟩).2.2.1, hfi0⟩⟩⟩
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.2 fun x hx1 hx2 => by
    have h1 := (Finset.mem_filter.1 hx1).2; have h2 := (Finset.mem_filter.1 hx2).2; rw [h1] at h2; cases h2
  have hcov : S₁ ∪ S₂ = Finset.univ := by
    ext x; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases col x <;> simp
  have hedge : ∀ u v : Fin NF, bAdj.adj u v = true → u ≠ v →
      ((u ∈ S₁ ∧ v ∈ S₂) ∨ (u ∈ S₂ ∧ v ∈ S₁)) := fun u v ha _ => by
    have hneq := hbAdj_bip u v ha
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hu : col u <;> cases hv : col v
    · exact absurd (hu.trans hv.symm) hneq
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact absurd (hu.trans hv.symm) hneq
  have hconn_g : (⟨NF, bAdj.adj⟩ : GraphData).toGraph.Connected := by
    have : Nonempty (Fin NF) := ⟨⟨0, hNF_pos⟩⟩
    refine ⟨fun i j => ?_⟩
    induction hbAdj_conn i j with
    | refl => exact ⟨SimpleGraph.Walk.nil⟩
    | @tail b c _ hbc ih =>
      obtain ⟨w⟩ := ih
      have hne : b ≠ c := by
        simp only [bAdj, Bool.and_eq_true, bne_iff_ne, ne_eq] at hbc; exact hbc.1
      exact ⟨w.concat ⟨hne, Or.inl hbc⟩⟩
  obtain ⟨s1, s2, hbip, hs_fin⟩ :=
    isConnectedBipartiteB_complete hNF_pos hbAdj_symm S₁ S₂ h1ne h2ne hdisj hcov hedge hconn_g
  have hloop_nd : ∀ (r : ℕ) (a b : List (Fin NF)), a.Nodup → b.Nodup →
      (isConnectedBipartiteB.loop bAdj r a b).1.Nodup ∧ (isConnectedBipartiteB.loop bAdj r a b).2.Nodup := by
    intro r; induction r with
    | zero => intro a b ha hb; exact ⟨ha, hb⟩
    | succ r ih =>
      intro a b _ _
      exact ih _ _ ((List.nodup_finRange NF).filter _) ((List.nodup_finRange NF).filter _)
  have hs_nd : s1.Nodup ∧ s2.Nodup := by
    have hb' := hbip
    unfold isConnectedBipartiteB at hb'; rw [dite_eq_left hNF_pos] at hb'; dsimp only at hb'
    cases hlp : isConnectedBipartiteB.loop bAdj NF [⟨0, hNF_pos⟩] [] with
    | mk c0 c1 =>
      rw [hlp] at hb'; dsimp only at hb'; split_ifs at hb'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      have h := hloop_nd NF [⟨0, hNF_pos⟩] [] (List.nodup_singleton _) List.nodup_nil
      rwa [hlp] at h
  obtain ⟨hs1_nd, hs2_nd⟩ := hs_nd
  have hs_dich : ((∀ i, i ∈ s1 ↔ col i = true) ∧ (∀ i, i ∈ s2 ↔ col i = false)) ∨
      ((∀ i, i ∈ s1 ↔ col i = false) ∧ (∀ i, i ∈ s2 ↔ col i = true)) := by
    rcases hs_fin with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; refine ⟨fun i => ?_, fun i => ?_⟩
      · have := congrArg (i ∈ ·) h1; simpa [S₁] using this
      · have := congrArg (i ∈ ·) h2; simpa [S₂] using this
    · right; refine ⟨fun i => ?_, fun i => ?_⟩
      · have := congrArg (i ∈ ·) h1; simpa [S₂] using this
      · have := congrArg (i ∈ ·) h2; simpa [S₁] using this
  change ∃ (NK : ℕ) (F1 F2 : Fin NK → List (Fin n)) (G1 G2 : CompGraph NK) (swapped : Bool)
    (ev1 ev2 : Fin NK ≃ { U : Submodule K (Fin d → K) // Module.finrank K U = k }),
    let eF' : Fin n ≃ FlagGeom K d k isAnti := if swapped then eF.trans (flagDual K (d := d) (k := k) (by omega) isAnti) else eF
    (match isConnectedBipartiteB bAdj with
      | none => none
      | some (s1, s2) =>
        if hsEq : s1.length = s2.length then
          let NK := s1.length
          if hNK : 0 < NK then
            let F1 : Fin NK → List (Fin n) := fun i => fibs[(s1[i.1]'i.2).1]'(s1[i.1]'i.2).2
            let F2 : Fin NK → List (Fin n) := fun i => fibs[(s2[i.1]'(hsEq ▸ i.2)).1]'(s2[i.1]'(hsEq ▸ i.2)).2
            let G1 : CompGraph NK := ⟨fun i j => i != j && (F1 i).any fun v => (F1 j).any fun w => adj v w⟩
            let G2 : CompGraph NK := ⟨fun i j => i != j && (F2 i).any fun v => (F2 j).any fun w => adj v w⟩
            some (⟨NK, F1, F2, G1, G2⟩ : Σ m : ℕ, (Fin m → List (Fin n)) × (Fin m → List (Fin n)) × CompGraph m × CompGraph m)
          else none
        else none) = some ⟨NK, F1, F2, G1, G2⟩ ∧
      (∀ i, (F1 i).Nodup) ∧
      (∀ j, (F2 j).Nodup) ∧
      (∀ i r, r ∈ F1 i ↔ (eF' r).1.1 = (ev1 i).1) ∧
      (∀ j r, r ∈ F2 j ↔ (eF' r).1.2 = dotPerp (ev2 j).1) ∧
      G1 = JqGraph K ev1 ∧
      G2 = JqGraph K ev2
  rw [hbip]; dsimp only
  -- Count both color classes: both have exact size `|Gr_k(K^d)| > 0`!
  let Grk := { U : Submodule K (Fin d → K) // Module.finrank K U = k }
  have hsideU_card : ∀ (s : List (Fin NF)), s.Nodup → (∀ i, i ∈ s ↔ col i = true) →
      ∃ ev : Fin s.length ≃ Grk, ∀ i : Fin s.length, fibs[(s[i.1]'i.2).1]'(s[i.1]'i.2).2 = fibU (ev i).1 := by
    intro s hs_nd hs_iff
    have hU_of : ∀ i : Fin s.length, ∃ U : Grk, fibs[(s[i.1]'i.2).1]'(s[i.1]'i.2).2 = fibU U.1 := fun i => by
      obtain ⟨U, hU, h⟩ := (hcol_U (s[i.1]'i.2)).1 ((hs_iff _).1 (List.getElem_mem i.2)); exact ⟨⟨U, hU⟩, h⟩
    let f : Fin s.length → Grk := fun i => Classical.choose (hU_of i)
    have hf_spec : ∀ i, fibs[(s[i.1]'i.2).1]'(s[i.1]'i.2).2 = fibU (f i).1 := fun i => Classical.choose_spec (hU_of i)
    have hf_bij : Function.Bijective f := by
      constructor
      · intro i j hij
        have heq : fibs[(s[i.1]'i.2).1]'(s[i.1]'i.2).2 = fibs[(s[j.1]'j.2).1]'(s[j.1]'j.2).2 := by rw [hf_spec, hf_spec, hij]
        have hsij : s[i.1]'i.2 = s[j.1]'j.2 := Fin.ext ((List.Nodup.getElem_inj_iff (g3_nodup_eraseDups _ _ le_rfl)).1 heq)
        exact Fin.ext ((List.Nodup.getElem_inj_iff hs_nd).1 hsij)
      · intro U
        obtain ⟨k0, hk0, hfk⟩ := List.getElem_of_mem ((hfibs_mem (fibU U.1)).2 (Or.inl ⟨U.1, U.2, rfl⟩))
        obtain ⟨j0, hj0, hjs⟩ := List.getElem_of_mem ((hs_iff ⟨k0, hk0⟩).2 ((hcol_U ⟨k0, hk0⟩).2 ⟨U.1, U.2, hfk⟩))
        refine ⟨⟨j0, hj0⟩, Subtype.ext (hfibU_inj _ _ (f ⟨j0, hj0⟩).2 ?_)⟩
        have h1 := hf_spec ⟨j0, hj0⟩; simp only [hjs] at h1; exact h1.symm.trans hfk
    exact ⟨Equiv.ofBijective f hf_bij, hf_spec⟩
  have hsideW_card : ∀ (s : List (Fin NF)), s.Nodup → (∀ i, i ∈ s ↔ col i = false) →
      ∃ ev : Fin s.length ≃ Grk, ∀ i : Fin s.length, fibs[(s[i.1]'i.2).1]'(s[i.1]'i.2).2 = fibW (dotPerp (ev i).1) := by
    intro s hs_nd hs_iff
    have hW_of : ∀ i : Fin s.length, ∃ U : Grk, fibs[(s[i.1]'i.2).1]'(s[i.1]'i.2).2 = fibW (dotPerp U.1) := fun i => by
      obtain ⟨W, hW, h⟩ := (hcol_W (s[i.1]'i.2)).1 ((hs_iff _).1 (List.getElem_mem i.2))
      exact ⟨⟨dotPerp W, by rw [finrank_dotPerp, hW]; omega⟩, by simpa [dotPerp_dotPerp] using h⟩
    let f : Fin s.length → Grk := fun i => Classical.choose (hW_of i)
    have hf_spec : ∀ i, fibs[(s[i.1]'i.2).1]'(s[i.1]'i.2).2 = fibW (dotPerp (f i).1) := fun i => Classical.choose_spec (hW_of i)
    have hf_bij : Function.Bijective f := by
      constructor
      · intro i j hij
        have heq : fibs[(s[i.1]'i.2).1]'(s[i.1]'i.2).2 = fibs[(s[j.1]'j.2).1]'(s[j.1]'j.2).2 := by rw [hf_spec, hf_spec, hij]
        have hsij : s[i.1]'i.2 = s[j.1]'j.2 := Fin.ext ((List.Nodup.getElem_inj_iff (g3_nodup_eraseDups _ _ le_rfl)).1 heq)
        exact Fin.ext ((List.Nodup.getElem_inj_iff hs_nd).1 hsij)
      · intro U
        have hUp : Module.finrank K (dotPerp U.1) = d - k := by rw [finrank_dotPerp, U.2]
        obtain ⟨k0, hk0, hfk⟩ := List.getElem_of_mem ((hfibs_mem (fibW (dotPerp U.1))).2 (Or.inr ⟨dotPerp U.1, hUp, rfl⟩))
        obtain ⟨j0, hj0, hjs⟩ := List.getElem_of_mem ((hs_iff ⟨k0, hk0⟩).2 ((hcol_W ⟨k0, hk0⟩).2 ⟨dotPerp U.1, hUp, hfk⟩))
        refine ⟨⟨j0, hj0⟩, Subtype.ext ?_⟩
        have h1 := hf_spec ⟨j0, hj0⟩; simp only [hjs] at h1
        have hdp := hfibW_inj _ _ (by rw [finrank_dotPerp, (f ⟨j0, hj0⟩).2]) (h1.symm.trans hfk)
        rw [← dotPerp_dotPerp (f ⟨j0, hj0⟩).1, hdp, dotPerp_dotPerp]
    exact ⟨Equiv.ofBijective f hf_bij, hf_spec⟩
  -- Finish both orientations (`swapped = false` when `s1 = sideU`, `swapped = true` when `s1 = sideW`)!
  have hGrk_pos : 0 < Nat.card Grk := by
    rw [card_grassmann_eq_qBinom, hq_eq]; exact qBinom_pos_of_le hq2 (by omega)
  rcases hs_dich with ⟨hs1_U, hs2_W⟩ | ⟨hs1_W, hs2_U⟩
  · obtain ⟨ev1, hev1⟩ := hsideU_card s1 hs1_nd hs1_U
    obtain ⟨ev2, hev2⟩ := hsideW_card s2 hs2_nd hs2_W
    have hsEq : s1.length = s2.length := by
      have h1 := Nat.card_congr ev1; have h2 := Nat.card_congr ev2
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h1 h2; omega
    have hNK : 0 < s1.length := by
      have h1 := Nat.card_congr ev1; rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h1; omega
    rw [dite_eq_left hsEq, dite_eq_left hNK]
    let ev2' : Fin s1.length ≃ Grk := (finCongr hsEq).trans ev2
    have hF2 : ∀ x : Fin s1.length, fibs[(s2[x.1]'(hsEq ▸ x.2)).1]'(s2[x.1]'(hsEq ▸ x.2)).2 = fibW (dotPerp (ev2' x).1) :=
      fun x => hev2 (Fin.cast hsEq x)
    refine ⟨s1.length, _, _, _, _, false, ev1, ev2', rfl,
      (fun i => by rw [hev1 i]; exact (List.nodup_finRange n).filter _),
      (fun j => by rw [hF2 j]; exact (List.nodup_finRange n).filter _),
      ?_, ?_, ?_, ?_⟩
    · intro i r; rw [hev1 i]; simp [fibU]
    · intro j r; rw [hF2 j]; simp [fibW]
    · congr 1; funext i j; rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
        decide_eq_true_eq, hadj_iff, hev1, fibU, List.mem_filter, List.mem_finRange, true_and]
      refine and_congr_right fun hij => ?_
      have hne : (ev1 i).1 ≠ (ev1 j).1 := fun h => hij (ev1.injective (Subtype.ext h))
      rw [← flagE1_cross_adj_iff hk h2k isAnti (ev1 i).2 (ev1 j).2 hne]
      exact ⟨fun ⟨v, hv, w, hw, hE⟩ => ⟨eF v, eF w, hv, hw, hE⟩,
        fun ⟨x, y, hx, hy, hE⟩ => ⟨eF.symm x, by simpa using hx, eF.symm y, by simpa using hy, by simpa using hE⟩⟩
    · congr 1; funext i j; rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
        decide_eq_true_eq, hadj_iff, hF2, fibW, List.mem_filter, List.mem_finRange, true_and]
      refine and_congr_right fun hij => ?_
      have hne : (ev2' i).1 ≠ (ev2' j).1 := fun h => hij (ev2'.injective (Subtype.ext h))
      rw [← flagE1_cross_adj_iff hk h2k isAnti (ev2' i).2 (ev2' j).2 hne]
      let δ := flagDual K (d := d) (k := k) (by omega) isAnti
      constructor
      · rintro ⟨v, hv, w, hw, hE⟩
        exact ⟨δ (eF v), δ (eF w), by simp [δ, flagDual, hv, dotPerp_dotPerp],
          by simp [δ, flagDual, hw, dotPerp_dotPerp], (flagE1Rel_map_dual hk (by omega)).2 hE⟩
      · rintro ⟨x, y, hx, hy, hE⟩
        exact ⟨eF.symm (δ x), by simp [δ, flagDual, hx],
          eF.symm (δ y), by simp [δ, flagDual, hy],
          by simpa using (flagE1Rel_map_dual hk (by omega)).2 hE⟩
  · obtain ⟨ev1, hev1⟩ := hsideW_card s1 hs1_nd hs1_W
    obtain ⟨ev2, hev2⟩ := hsideU_card s2 hs2_nd hs2_U
    have hsEq : s1.length = s2.length := by
      have h1 := Nat.card_congr ev1; have h2 := Nat.card_congr ev2
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h1 h2; omega
    have hNK : 0 < s1.length := by
      have h1 := Nat.card_congr ev1; rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h1; omega
    rw [dite_eq_left hsEq, dite_eq_left hNK]
    let ev2' : Fin s1.length ≃ Grk := (finCongr hsEq).trans ev2
    have hF2 : ∀ x : Fin s1.length, fibs[(s2[x.1]'(hsEq ▸ x.2)).1]'(s2[x.1]'(hsEq ▸ x.2)).2 = fibU (ev2' x).1 :=
      fun x => hev2 (Fin.cast hsEq x)
    let δ := flagDual K (d := d) (k := k) (by omega) isAnti
    refine ⟨s1.length, _, _, _, _, true, ev1, ev2', rfl,
      (fun i => by rw [hev1 i]; exact (List.nodup_finRange n).filter _),
      (fun j => by rw [hF2 j]; exact (List.nodup_finRange n).filter _),
      ?_, ?_, ?_, ?_⟩
    · intro i r; rw [hev1 i]; simp only [↓reduceIte, fibW, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq, Equiv.trans_apply, flagDual, Equiv.coe_fn_mk]
      exact ⟨fun h => by rw [h, dotPerp_dotPerp], fun h => by rw [← dotPerp_dotPerp (eF r).1.2, h]⟩
    · intro j r; rw [hF2 j]; simp only [↓reduceIte, fibU, List.mem_filter, List.mem_finRange,
        true_and, decide_eq_true_eq, Equiv.trans_apply, flagDual, Equiv.coe_fn_mk]
      exact ⟨fun h => by rw [h], fun h => by rw [← dotPerp_dotPerp (eF r).1.1, h, dotPerp_dotPerp]⟩
    · congr 1; funext i j; rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
        decide_eq_true_eq, hadj_iff, hev1, fibW, List.mem_filter, List.mem_finRange, true_and]
      refine and_congr_right fun hij => ?_
      have hne : (ev1 i).1 ≠ (ev1 j).1 := fun h => hij (ev1.injective (Subtype.ext h))
      rw [← flagE1_cross_adj_iff hk h2k isAnti (ev1 i).2 (ev1 j).2 hne]
      constructor
      · rintro ⟨v, hv, w, hw, hE⟩
        exact ⟨δ (eF v), δ (eF w), by simp [δ, flagDual, hv, dotPerp_dotPerp],
          by simp [δ, flagDual, hw, dotPerp_dotPerp], (flagE1Rel_map_dual hk (by omega)).2 hE⟩
      · rintro ⟨x, y, hx, hy, hE⟩
        exact ⟨eF.symm (δ x), by simp [δ, flagDual, hx],
          eF.symm (δ y), by simp [δ, flagDual, hy],
          by simpa using (flagE1Rel_map_dual hk (by omega)).2 hE⟩
    · congr 1; funext i j; rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
        decide_eq_true_eq, hadj_iff, hF2, fibU, List.mem_filter, List.mem_finRange, true_and]
      refine and_congr_right fun hij => ?_
      have hne : (ev2' i).1 ≠ (ev2' j).1 := fun h => hij (ev2'.injective (Subtype.ext h))
      rw [← flagE1_cross_adj_iff hk h2k isAnti (ev2' i).2 (ev2' j).2 hne]
      exact ⟨fun ⟨v, hv, w, hw, hE⟩ => ⟨eF v, eF w, hv, hw, hE⟩,
        fun ⟨x, y, hx, hy, hE⟩ => ⟨eF.symm x, by simpa using hx, eF.symm y, by simpa using hy, by simpa using hE⟩⟩


end RecogCompFib

end GaloisGroups.E2E.Primitive
