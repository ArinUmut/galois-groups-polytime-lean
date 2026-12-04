import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.GrassStep
import GaloisGroups.E2E.Geometry.CompVY

/-!
# Family `F2.L`: Completeness of `CoreHelpers.grassDescent` and `verifyGrassB`

Proves:
1. `grassDescent_complete`: on any `CompGraph m` isomorphic to `J_q(d, k)` (`2 ≤ k`, `2 * k < d`),
   `CoreHelpers.grassDescent G` recovers `PG(d - 1, q)` points, lines, and top point-incidence
   maps `psiTop`, with `lines.Nodup`.
2. `verifyGrassB_complete`: `CoreHelpers.verifyGrassB` accepts the output of `grassDescent_complete`
   and returns `some (d, k)`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
open scoped LinearAlgebra.Projectivization

noncomputable section F2LGrassDescent

private theorem finrank_map_inj_gd {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {f : V →ₗ[K] W} (hf : Function.Injective f) (U : Submodule K V) :
    Module.finrank K (U.map f) = Module.finrank K U :=
  (Submodule.equivMapOfInjective f hf U).finrank_eq.symm

/-- Completeness of `CoreHelpers.grassDescent` on `J_q(d, k)` (`2 ≤ k`, `2 * k < d`, `K = GaloisField p e`). -/
theorem grassDescent_complete {p e d : ℕ} [Fact p.Prime] (he : 1 ≤ e) :
    ∀ {k m : ℕ}, 2 ≤ k → 2 * k < d →
      ∀ (G : CompGraph m) (φ : Fin m ≃ KSubspace (GaloisField p e) d k),
        (∀ u w : Fin m, G.adj u w = true ↔ grassAdj (φ u) (φ w)) →
        ∃ (M : ℕ) (lines : List (List (Fin M))) (psiTop : Fin m → List (Fin M))
          (ι : Fin M ≃ ℙ (GaloisField p e) (Fin d → GaloisField p e)),
          grassDescent G = some ⟨p ^ e, M, lines, psiTop⟩ ∧
          lines.Nodup ∧
          (∀ v : Fin m, ∀ x : Fin M, x ∈ psiTop v ↔ (ι x).rep ∈ (φ v).1) ∧
          (∀ l : List (Fin M), l ∈ lines ↔
            ∃ L : KSubspace (GaloisField p e) d 2,
              l = canonFinList l ∧ ∀ x : Fin M, x ∈ l ↔ (ι x).rep ∈ L.1) := by
  classical
  let K := GaloisField p e
  let q := p ^ e
  have hq : Nat.card K = q := GaloisField.card p e (by omega)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ q := le_trans hp2 (Nat.le_self_pow (by omega) p)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hk hdk G φ hG
    have hnot_comp : isCompleteGraphB G = false := by
      let eStd := Pi.basisFun K (Fin d)
      have hli : LinearIndependent K eStd := eStd.linearIndependent
      let f1 : Fin k → Fin d := fun i => ⟨i.1, by omega⟩
      let f2 : Fin k → Fin d := fun i => ⟨i.1 + 2, by omega⟩
      let U1 : Submodule K (Fin d → K) := Submodule.span K (Set.range (eStd ∘ f1))
      let U2 : Submodule K (Fin d → K) := Submodule.span K (Set.range (eStd ∘ f2))
      have hU1_dim : Module.finrank K U1 = k := by
        have h1 : LinearIndependent K (eStd ∘ f1) :=
          hli.comp f1 (fun _ _ h => Fin.ext (congrArg (fun x : Fin d => x.1) h))
        rw [finrank_span_eq_card h1, Fintype.card_fin]
      have hU2_dim : Module.finrank K U2 = k := by
        have h2 : LinearIndependent K (eStd ∘ f2) :=
          hli.comp f2 (fun a b h => by
            have hval : a.1 + 2 = b.1 + 2 := congrArg (fun x : Fin d => x.1) h
            exact Fin.ext (by omega))
        rw [finrank_span_eq_card h2, Fintype.card_fin]
      have hnot_adj : ¬ grassAdj ⟨U1, hU1_dim⟩ ⟨U2, hU2_dim⟩ := by
        intro hadj
        let f3 : Fin (k - 2) → Fin d := fun i => ⟨i.1 + 2, by omega⟩
        let B : Submodule K (Fin d → K) := Submodule.span K (Set.range (eStd ∘ f3))
        have hv1_zero_all : ∀ w ∈ U1, ∀ j : Fin d, k ≤ j.1 → w j = 0 := by
          intro w hw j hj
          induction hw using Submodule.span_induction with
          | mem x hx =>
            obtain ⟨i, rfl⟩ := hx
            simp only [Function.comp_apply, eStd, Pi.basisFun_apply]
            rw [Pi.single_eq_of_ne (fun h => by
              have hval : j.1 = i.1 := congrArg Fin.val h
              have hi := i.2; omega)]
          | zero => rfl
          | add _ _ _ _ ha hb => simp [ha, hb]
          | smul _ _ _ ha => simp [ha]
        have hv2_zero_all : ∀ w ∈ U2, ∀ j : Fin d, j.1 < 2 → w j = 0 := by
          intro w hw j hj
          induction hw using Submodule.span_induction with
          | mem x hx =>
            obtain ⟨i, rfl⟩ := hx
            simp only [Function.comp_apply, eStd, Pi.basisFun_apply]
            rw [Pi.single_eq_of_ne (fun h => by
              have hval : j.1 = i.1 + 2 := congrArg Fin.val h
              omega)]
          | zero => rfl
          | add _ _ _ _ ha hb => simp [ha, hb]
          | smul _ _ _ ha => simp [ha]
        have hle_B : U1 ⊓ U2 ≤ B := by
          intro v ⟨hv1, hv2⟩
          have hv1_zero : ∀ j : Fin d, k ≤ j.1 → v j = 0 := hv1_zero_all v hv1
          have hv2_zero : ∀ j : Fin d, j.1 < 2 → v j = 0 := hv2_zero_all v hv2
          have hv_eq : v = ∑ i : Fin (k - 2), v (f3 i) • eStd (f3 i) := by
            ext j
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eStd, Pi.basisFun_apply,
              Pi.single_apply]
            by_cases hj1 : j.1 < 2
            · rw [hv2_zero j hj1, Finset.sum_eq_zero]
              intro i _
              have hne : j ≠ f3 i := fun h => by
                have hval : j.1 = i.1 + 2 := congrArg Fin.val h; omega
              simp [hne]
            · by_cases hj2 : k ≤ j.1
              · rw [hv1_zero j hj2, Finset.sum_eq_zero]
                intro i _
                have hne : j ≠ f3 i := fun h => by
                  have hval : j.1 = i.1 + 2 := congrArg Fin.val h
                  have hi := i.2; omega
                simp [hne]
              · rw [Finset.sum_eq_single (⟨j.1 - 2, by omega⟩ : Fin (k - 2))]
                · have heq : f3 ⟨j.1 - 2, by omega⟩ = j := Fin.ext (show j.1 - 2 + 2 = j.1 by omega)
                  simp [heq]
                · intro i _ hi
                  have hne : j ≠ f3 i := fun h => hi (Fin.ext (by
                    have hval : j.1 = i.1 + 2 := congrArg Fin.val h
                    change i.1 = j.1 - 2; omega))
                  simp [hne]
                · intro hm; exact absurd (Finset.mem_univ _) hm
          rw [hv_eq]
          exact Submodule.sum_mem B fun i _ => B.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
        have hB_dim : Module.finrank K B ≤ k - 2 := by
          have h3 : LinearIndependent K (eStd ∘ f3) :=
            hli.comp f3 (fun a b h => by
              have hval : a.1 + 2 = b.1 + 2 := congrArg (fun x : Fin d => x.1) h
              exact Fin.ext (by omega))
          rw [finrank_span_eq_card h3, Fintype.card_fin]
        have hle_dim := (Submodule.finrank_mono hle_B).trans hB_dim
        rw [hadj.2] at hle_dim; omega
      have hne12 : (⟨U1, hU1_dim⟩ : KSubspace K d k) ≠ ⟨U2, hU2_dim⟩ := fun h => by
        have h0 : eStd (f1 ⟨0, by omega⟩) ∈ U1 := Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
        have hU : U1 = U2 := congrArg Subtype.val h
        rw [hU] at h0
        have hv2_zero : ∀ v ∈ U2, v ⟨0, by omega⟩ = 0 := by
          intro v hv
          induction hv using Submodule.span_induction with
          | mem x hx =>
            obtain ⟨i, rfl⟩ := hx
            simp only [Function.comp_apply, eStd, Pi.basisFun_apply]
            rw [Pi.single_eq_of_ne (fun h => by
              have hval : 0 = i.1 + 2 := congrArg Fin.val h; omega)]
          | zero => rfl
          | add _ _ _ _ ha hb => simp [ha, hb]
          | smul _ _ _ ha => simp [ha]
        have := hv2_zero _ h0
        simp only [eStd, Pi.basisFun_apply, f1, Pi.single_eq_same] at this
        exact one_ne_zero this
      rw [Bool.eq_false_iff]
      intro hcomp
      simp only [isCompleteGraphB, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
        beq_iff_eq] at hcomp
      rcases hcomp (φ.symm ⟨U1, hU1_dim⟩) (φ.symm ⟨U2, hU2_dim⟩) with heq | hadj
      · exact hne12 (φ.symm.injective heq)
      · exact hnot_adj (by simpa using (hG _ _).1 hadj)
    obtain ⟨m', S, G', φ', hstep, hm'lt, hS_mem, hG'_adj⟩ := grassStep_complete he hk hdk G φ hG
    by_cases hk2 : k = 2
    · subst hk2
      have hG'_comp : isCompleteGraphB G' = true := by
        simp only [isCompleteGraphB, List.all_eq_true, List.mem_finRange, true_implies,
          Bool.or_eq_true, beq_iff_eq]
        intro i j
        by_cases hij : i = j
        · exact Or.inl hij
        · right
          rw [hG'_adj i j]
          refine ⟨hij, ?_⟩
          have hlt : (φ' i).1 ⊓ (φ' j).1 < (φ' i).1 := lt_of_le_of_ne inf_le_left fun heq =>
            hij (φ'.injective (Subtype.ext (Submodule.eq_of_le_of_finrank_eq (heq ▸ inf_le_right)
              (by rw [(φ' i).2, (φ' j).2]))))
          have hhi := Submodule.finrank_lt_finrank_of_lt hlt
          rw [(φ' i).2] at hhi; omega
      have hex1 : ∀ W : KSubspace K d 1, ∃ v : Fin d → K, v ∈ W.1 ∧ v ≠ 0 := fun W => by
        by_contra hall; push Not at hall
        have hbot : W.1 = ⊥ := by ext v; simp only [Submodule.mem_bot]; exact ⟨hall v, fun h => h ▸ Submodule.zero_mem _⟩
        have := W.2; rw [hbot, finrank_bot] at this; omega
      let e1P : KSubspace K d 1 ≃ ℙ K (Fin d → K) :=
        { toFun := fun W => Projectivization.mk K (Classical.choose (hex1 W)) (Classical.choose_spec (hex1 W)).2
          invFun := fun pt => ⟨Submodule.span K {pt.rep}, finrank_span_singleton pt.rep_ne_zero⟩
          left_inv := fun W => by
            apply Subtype.ext
            have hspec := Classical.choose_spec (hex1 W)
            have hrep : (Projectivization.mk K (Classical.choose (hex1 W)) hspec.2).rep ∈ W.1 := by
              obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1
                (Projectivization.mk_rep (Projectivization.mk K (Classical.choose (hex1 W)) hspec.2))
              rw [← hc]; exact W.1.smul_mem (c : K) hspec.1
            exact Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 hrep)
              (by rw [finrank_span_singleton (Projectivization.rep_ne_zero _), W.2])
          right_inv := fun pt => by
            have hspec := Classical.choose_spec (hex1 ⟨Submodule.span K {pt.rep}, finrank_span_singleton pt.rep_ne_zero⟩)
            have hmem := hspec.1; rw [Submodule.mem_span_singleton] at hmem
            obtain ⟨c, hc⟩ := hmem
            have hc0 : c ≠ 0 := fun h0 => hspec.2 (by rw [← hc, h0, zero_smul])
            conv_rhs => rw [← Projectivization.mk_rep pt]
            rw [Projectivization.mk_eq_mk_iff]
            exact ⟨Units.mk0 c hc0, hc⟩ }
      let ι : Fin m' ≃ ℙ K (Fin d → K) := φ'.trans e1P
      have hι_mem : ∀ (i : Fin m') (W : Submodule K (Fin d → K)),
          (φ' i).1 ≤ W ↔ (ι i).rep ∈ W := fun i W => by
        have hspec := Classical.choose_spec (hex1 (φ' i))
        have hrep : (ι i).rep ∈ (φ' i).1 := by
          obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1
            (Projectivization.mk_rep (Projectivization.mk K (Classical.choose (hex1 (φ' i))) hspec.2))
          change (Projectivization.mk K (Classical.choose (hex1 (φ' i))) hspec.2).rep ∈ (φ' i).1
          rw [← hc]; exact (φ' i).1.smul_mem (c : K) hspec.1
        have hspan : Submodule.span K {(ι i).rep} = (φ' i).1 :=
          Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 hrep)
            (by rw [finrank_span_singleton (ι i).rep_ne_zero, (φ' i).2])
        rw [← hspan, Submodule.span_singleton_le_iff_mem]
      let psiTop : Fin m → List (Fin m') := fun v => (List.finRange m').filter fun x => v ∈ S x
      refine ⟨m', ((List.finRange m).map psiTop).eraseDups, psiTop, ι, ?_,
        f2L_nodup_eraseDups _, ?_, ?_⟩
      · rw [grassDescent, hnot_comp]; simp only [Bool.false_eq_true, ↓reduceIte, hstep, hm'lt,
          ↓reduceDIte, hG'_comp]; rfl
      · intro v x
        simp only [psiTop, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
          hS_mem, hι_mem]
      · intro l
        rw [List.mem_eraseDups, List.mem_map]
        constructor
        · rintro ⟨v, -, rfl⟩
          refine ⟨φ v, ?_, fun x => ?_⟩
          · simp only [canonFinList, psiTop]; congr 1; funext x; simp
          · simp only [psiTop, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
              hS_mem, hι_mem]
        · rintro ⟨L, hcan, hmem⟩
          refine ⟨φ.symm L, List.mem_finRange _, ?_⟩
          rw [hcan]; unfold canonFinList; simp only [psiTop]
          congr 1; funext x
          rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, hS_mem, hι_mem,
            φ.apply_symm_apply, hmem]
    · have hk3 : 3 ≤ k := by omega
      have hG'_iso : ∀ i j : Fin m', G'.adj i j = true ↔ grassAdj (φ' i) (φ' j) := fun i j => by
        rw [hG'_adj i j]; constructor
        · rintro ⟨hij, hdim⟩; exact ⟨fun h => hij (φ'.injective h), hdim⟩
        · rintro ⟨hne, hdim⟩; exact ⟨fun h => hne (congrArg φ' h), hdim⟩
      obtain ⟨M, lines, psi', ι, hdesc', hnd', hpsi'_mem, hlines_mem⟩ :=
        ih (k - 1) (by omega) (by omega) (by omega) G' φ' hG'_iso
      let psiTop : Fin m → List (Fin M) := fun v =>
        canonFinList ((List.finRange m').flatMap fun s => if v ∈ S s then psi' s else [])
      refine ⟨M, lines, psiTop, ι, ?_, hnd', ?_, hlines_mem⟩
      · rw [grassDescent, hnot_comp]
        simp only [Bool.false_eq_true, ↓reduceIte, hstep, hm'lt, ↓reduceDIte]
        have hG'_notcomp : isCompleteGraphB G' = false := by
          by_contra h
          have hc : isCompleteGraphB G' = true := Bool.eq_true_of_not_eq_false h
          rw [grassDescent, hc] at hdesc'; simp at hdesc'
        simp only [hG'_notcomp, Bool.false_eq_true, ↓reduceIte, hdesc', bne_self_eq_false]
        rfl
      · intro v x
        simp only [psiTop, f2L_canonFinList_mem, List.mem_flatMap, List.mem_finRange, true_and]
        constructor
        · rintro ⟨s, hs⟩
          split_ifs at hs with hvs
          · exact ((hS_mem s v).1 hvs) ((hpsi'_mem s x).1 hs)
          · cases hs
        · intro hx
          let L1 : Submodule K (Fin d → K) := Submodule.span K {(ι x).rep}
          have hL1_le : L1 ≤ (φ v).1 := (Submodule.span_singleton_le_iff_mem _ _).2 hx
          have hL1_dim : Module.finrank K L1 = 1 := finrank_span_singleton (ι x).rep_ne_zero
          obtain ⟨C, hC⟩ := Submodule.exists_isCompl L1
          let C' : Submodule K (Fin d → K) := (φ v).1 ⊓ C
          have hsupC' : L1 ⊔ C' = (φ v).1 := le_antisymm (sup_le hL1_le inf_le_left) fun w hw => by
            have hw' : w ∈ L1 ⊔ C := hC.sup_eq_top.symm ▸ Submodule.mem_top
            obtain ⟨u, hu, c, hc, rfl⟩ := Submodule.mem_sup.1 hw'
            exact Submodule.add_mem _ (Submodule.mem_sup_left hu)
              (Submodule.mem_sup_right ⟨by have := (φ v).1.sub_mem hw (hL1_le hu); simpa using this, hc⟩)
          have hinfC' : L1 ⊓ C' = ⊥ :=
            eq_bot_iff.2 ((inf_le_inf_left L1 inf_le_right).trans hC.inf_eq_bot.le)
          have hC'dim : Module.finrank K C' = k - 1 := by
            have hmod := Submodule.finrank_sup_add_finrank_inf_eq L1 C'
            rw [hsupC', hinfC', finrank_bot, add_zero, (φ v).2, hL1_dim] at hmod; omega
          let bC := Module.finBasisOfFinrankEq K C' hC'dim
          let B0 : Submodule K (Fin d → K) :=
            Submodule.span K (Set.range fun j : Fin (k - 2) => (bC ⟨j.1, by omega⟩).1)
          have hBle : B0 ≤ C' := Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact (bC _).2)
          have hinfLB : L1 ⊓ B0 = ⊥ :=
            eq_bot_iff.2 ((inf_le_inf_left L1 hBle).trans hinfC'.le)
          have hBdim : Module.finrank K B0 = k - 2 := by
            have hli : LinearIndependent K (fun j : Fin (k - 2) => (bC ⟨j.1, by omega⟩).1) :=
              (bC.linearIndependent.comp (fun j : Fin (k - 2) => (⟨j.1, by omega⟩ : Fin (k - 1)))
                (fun _ _ h => Fin.ext (congrArg (fun z : Fin (k - 1) => z.1) h))).map' C'.subtype (Submodule.ker_subtype C')
            dsimp only [B0]; rw [finrank_span_eq_card hli, Fintype.card_fin]
          have hUdim : Module.finrank K (L1 ⊔ B0 : Submodule K (Fin d → K)) = k - 1 := by
            have hmod := Submodule.finrank_sup_add_finrank_inf_eq L1 B0
            rw [hinfLB, finrank_bot, add_zero, hL1_dim, hBdim] at hmod; omega
          let W₀ : KSubspace K d (k - 1) := ⟨L1 ⊔ B0, hUdim⟩
          have hW₀_le : W₀.1 ≤ (φ v).1 := sup_le hL1_le (hBle.trans inf_le_left)
          have hxW₀ : (ι x).rep ∈ W₀.1 := Submodule.mem_sup_left (Submodule.subset_span rfl)
          refine ⟨φ'.symm W₀, ?_⟩
          have hvs : v ∈ S (φ'.symm W₀) := (hS_mem _ v).2 (by simpa using hW₀_le)
          simp only [hvs, ↓reduceIte, hpsi'_mem]
          simpa using hxW₀

/-- Completeness of `CoreHelpers.verifyGrassB` on the output of `grassDescent_complete`. -/
theorem verifyGrassB_complete {p e d k m M : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hd : 4 ≤ d)
    (hk : 2 ≤ k) (hdk : 2 * k < d) (G : CompGraph m)
    (φ : Fin m ≃ KSubspace (GaloisField p e) d k)
    (hG : ∀ u w : Fin m, G.adj u w = true ↔ grassAdj (φ u) (φ w))
    (lines : List (List (Fin M))) (psiTop : Fin m → List (Fin M))
    (ι : Fin M ≃ ℙ (GaloisField p e) (Fin d → GaloisField p e))
    (hpsi : ∀ v : Fin m, ∀ x : Fin M, x ∈ psiTop v ↔ (ι x).rep ∈ (φ v).1)
    (hlines : ∀ l : List (Fin M), l ∈ lines ↔
      ∃ L : KSubspace (GaloisField p e) d 2,
        l = canonFinList l ∧ ∀ x : Fin M, x ∈ l ↔ (ι x).rep ∈ L.1)
    (hlines_nd : lines.Nodup) :
    verifyGrassB G (p ^ e) M lines psiTop = some (d, k) := by
  classical
  let K := GaloisField p e
  let _ : Fintype K := Fintype.ofFinite K
  let q := p ^ e
  have hq : Nat.card K = q := GaloisField.card p e (by omega)
  have hqf : Fintype.card K = q := Fintype.card_eq_nat_card.trans hq
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ q := le_trans hp2 (Nat.le_self_pow (by omega) p)
  have hM_eq : qBinom q d 1 = M := by
    have := Nat.card_congr ι
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, card_PG_eq_qBinom_one, hq] at this
    exact this.symm
  have hm_eq : qBinom q d k = m := by
    have := Nat.card_congr φ
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, card_kSubspace_eq_qBinom, hq] at this
    exact this.symm
  have hM4 : 4 ≤ M := by
    have h4 : qBinom q 4 1 ≤ qBinom q d 1 := (qBinom_one_strictMono hq2).monotone hd
    rw [hM_eq, qBinom_one_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ] at h4
    have hq2' : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q (by omega)
    have hq3' : 1 ≤ q ^ 3 := Nat.one_le_pow 3 q (by omega)
    simp at h4; omega
  have hlines_eq : ∀ l : List (Fin M), l ∈ lines ↔
      ∃ L : KSubspace K d 2, l = (List.finRange M).filter fun x => decide ((ι x).rep ∈ L.1) := by
    intro l
    rw [hlines l]
    constructor
    · rintro ⟨L, hcan, hmem⟩
      refine ⟨L, ?_⟩
      rw [hcan]; unfold canonFinList
      congr 1; funext x
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]; exact hmem x
    · rintro ⟨L, rfl⟩
      refine ⟨L, ?_, fun x => by simp⟩
      unfold canonFinList; congr 1; funext x; simp
  have hfilt_len : ∀ W : Submodule K (Fin d → K),
      ((List.finRange M).filter fun x => decide ((ι x).rep ∈ W)).length =
        qBinom q (Module.finrank K W) 1 := fun W => by
    have hnd := (List.nodup_finRange M).filter (fun x => decide ((ι x).rep ∈ W))
    rw [← List.toFinset_card_of_nodup hnd]
    have himg : (((List.finRange M).filter fun x => decide ((ι x).rep ∈ W)).toFinset).image ι =
        ptFinset W := by
      ext pt; simp only [Finset.mem_image, List.mem_toFinset, List.mem_filter, List.mem_finRange,
        true_and, decide_eq_true_eq, mem_ptFinset]
      exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun h => ⟨ι.symm pt, by simpa using h, ι.apply_symm_apply pt⟩⟩
    rw [← Finset.card_image_of_injective _ ι.injective, himg, card_ptFinset_eq_qBinom, hqf]
  have hlineSized : (!lines.isEmpty && lines.all fun l => l.length == q + 1 && l.Nodup) = true := by
    have hne : !lines.isEmpty = true := by
      have hpos : 0 < Nat.card (KSubspace K d 2) := by
        rw [card_kSubspace_eq_qBinom, hq]; exact qBinom_pos (by omega) (by omega)
      obtain ⟨L₀⟩ := Finite.card_pos_iff.1 hpos
      have hm := (hlines_eq _).2 ⟨L₀, rfl⟩
      cases hl : lines with | nil => rw [hl] at hm; cases hm | cons _ _ => rfl
    rw [Bool.and_eq_true, List.all_eq_true]
    refine ⟨hne, fun l hl => ?_⟩
    obtain ⟨L, rfl⟩ := (hlines_eq l).1 hl
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    refine ⟨?_, (List.nodup_finRange M).filter _⟩
    rw [hfilt_len L.1, L.2, qBinom_one_eq, Finset.sum_range_succ, Finset.sum_range_succ]
    simp [add_comm]
  let lineOf : Fin M → Fin M → Option (List (Fin M)) := fun x y =>
    match lines.filter fun l => x ∈ l && y ∈ l with
    | [l] => some l
    | _ => none
  have hlineOf_eq : ∀ x y : Fin M, x ≠ y →
      ∃ L : KSubspace K d 2,
        L.1 = Submodule.span K {(ι x).rep, (ι y).rep} ∧
        lineOf x y = some ((List.finRange M).filter fun z => decide ((ι z).rep ∈ L.1)) := by
    intro x y hxy
    have hne_pt : ι x ≠ ι y := fun h => hxy (ι.injective h)
    have hlin : LinearIndependent K ![(ι x).rep, (ι y).rep] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 : c 0 • (ι x).rep + c 1 • (ι y).rep = 0 := by simpa [Fin.sum_univ_two] using hc
      by_cases hc0 : c 0 = 0
      · rw [hc0, zero_smul, zero_add] at h0
        have hc1 : c 1 = 0 := (smul_eq_zero.1 h0).resolve_right (ι y).rep_ne_zero
        intro i; fin_cases i <;> assumption
      · exfalso
        have hc1 : c 1 ≠ 0 := fun h => by
          rw [h, zero_smul, add_zero] at h0
          exact hc0 ((smul_eq_zero.1 h0).resolve_right (ι x).rep_ne_zero)
        have hmk : Projectivization.mk K (ι x).rep (ι x).rep_ne_zero =
            Projectivization.mk K (ι y).rep (ι y).rep_ne_zero := by
          rw [Projectivization.mk_eq_mk_iff]
          refine ⟨Units.mk0 (-(c 0)⁻¹ * c 1) (by simp [hc0, hc1]), ?_⟩
          have h1 : c 0 • (ι x).rep = -(c 1 • (ι y).rep) := eq_neg_of_add_eq_zero_left h0
          change (-(c 0)⁻¹ * c 1) • (ι y).rep = (ι x).rep
          calc (-(c 0)⁻¹ * c 1) • (ι y).rep
              = (c 0)⁻¹ • (-(c 1 • (ι y).rep)) := by rw [neg_mul, neg_smul, mul_smul, smul_neg]
            _ = (c 0)⁻¹ • (c 0 • (ι x).rep) := by rw [h1]
            _ = (ι x).rep := inv_smul_smul₀ hc0 _
        rw [Projectivization.mk_rep, Projectivization.mk_rep] at hmk
        exact hne_pt hmk
    have hdim2 : Module.finrank K (Submodule.span K {(ι x).rep, (ι y).rep}) = 2 := by
      have hrg : Set.range ![(ι x).rep, (ι y).rep] = {(ι x).rep, (ι y).rep} := by
        ext v; simp; tauto
      rw [← hrg, finrank_span_eq_card hlin, Fintype.card_fin]
    let L : KSubspace K d 2 := ⟨Submodule.span K {(ι x).rep, (ι y).rep}, hdim2⟩
    let l0 := (List.finRange M).filter fun z => decide ((ι z).rep ∈ L.1)
    have hfilt_eq : lines.filter (fun l => x ∈ l && y ∈ l) = [l0] := by
      have hnd := hlines_nd.filter (fun l => decide (x ∈ l) && decide (y ∈ l))
      have hl0_mem : l0 ∈ lines.filter (fun l => decide (x ∈ l) && decide (y ∈ l)) := by
        rw [List.mem_filter]
        refine ⟨(hlines_eq l0).2 ⟨L, rfl⟩, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, l0, List.mem_filter, List.mem_finRange, true_and]
        exact ⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩
      have hall : ∀ l ∈ lines.filter (fun l => decide (x ∈ l) && decide (y ∈ l)), l = l0 := by
        intro l hl
        rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hl
        obtain ⟨L', rfl⟩ := (hlines_eq l).1 hl.1
        have hx' : (ι x).rep ∈ L'.1 := by simpa using hl.2.1
        have hy' : (ι y).rep ∈ L'.1 := by simpa using hl.2.2
        have hle : L.1 ≤ L'.1 := Submodule.span_le.2 (by rintro _ (rfl | rfl) <;> assumption)
        have heq : L.1 = L'.1 := Submodule.eq_of_le_of_finrank_eq hle (by rw [L.2, L'.2])
        simp [l0, heq]
      cases hf : lines.filter (fun l => decide (x ∈ l) && decide (y ∈ l)) with
      | nil => rw [hf] at hl0_mem; cases hl0_mem
      | cons a rest =>
        have ha : a = l0 := hall a (by rw [hf]; exact List.mem_cons_self)
        cases rest with
        | nil => rw [ha]
        | cons b _ =>
          have hb : b = l0 := hall b (by rw [hf]; exact List.mem_cons_of_mem _ List.mem_cons_self)
          rw [hf, List.nodup_cons] at hnd
          exact absurd (ha.trans hb.symm ▸ List.mem_cons_self) hnd.1
    refine ⟨L, rfl, ?_⟩
    simp only [lineOf, hfilt_eq]; rfl
  have huniqueLines : ((List.finRange M).all fun x => (List.finRange M).all fun y =>
      x == y || (lineOf x y).isSome) = true := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, beq_iff_eq]
    intro x y
    by_cases hxy : x = y
    · exact Or.inl hxy
    · obtain ⟨_, _, hlo⟩ := hlineOf_eq x y hxy
      exact Or.inr (by rw [hlo]; rfl)
  let lb : Fin M → Fin M → Fin M → Bool := fun x y z =>
    if x == y then false
    else match lineOf x y with | some l => decide (z ∈ l) | none => false
  have hiso : IsLineIso (LR lb) OnLine ι := by
    intro x y z hxy
    obtain ⟨L, hL, hlo⟩ := hlineOf_eq x y hxy
    simp only [LR, lb, beq_iff_eq, hxy, ↓reduceIte, hlo, decide_eq_true_eq, List.mem_filter,
      List.mem_finRange, true_and, hL]
    rw [onLine_iff, Submodule.mem_span_pair]
  have hvyOK : Geometry.vyB lb = true := (Geometry.vyB_iff lb).2 ((hiso.vy_iff).2 Geometry.vy_proj)
  have hcandsD : (List.range (M + 1)).filter (fun d' => decide (4 ≤ d') && (qBinom q d' 1 == M)) = [d] := by
    have hd_lt : d < M + 1 := by
      have h1 : d ≤ qBinom q d 1 := by
        rw [qBinom_one_eq]
        calc d = ∑ _i ∈ Finset.range d, 1 := by simp
          _ ≤ ∑ i ∈ Finset.range d, q ^ i := Finset.sum_le_sum fun i _ => Nat.one_le_pow _ _ (by omega)
      omega
    have hnd := (List.nodup_range (n := M + 1)).filter (fun d' => decide (4 ≤ d') && (qBinom q d' 1 == M))
    have hmem : d ∈ (List.range (M + 1)).filter (fun d' => decide (4 ≤ d') && (qBinom q d' 1 == M)) := by
      rw [List.mem_filter, List.mem_range]; simp [hd_lt, hd, hM_eq]
    have hall : ∀ d' ∈ (List.range (M + 1)).filter (fun d' => decide (4 ≤ d') && (qBinom q d' 1 == M)), d' = d := by
      intro d' hd'
      rw [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hd'
      exact (qBinom_one_strictMono hq2).injective (hd'.2.2.trans hM_eq.symm)
    cases hf : (List.range (M + 1)).filter (fun d' => decide (4 ≤ d') && (qBinom q d' 1 == M)) with
    | nil => rw [hf] at hmem; cases hmem
    | cons a rest =>
      have ha : a = d := hall a (by rw [hf]; exact List.mem_cons_self)
      cases rest with
      | nil => rw [ha]
      | cons b _ =>
        have hb : b = d := hall b (by rw [hf]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        rw [hf, List.nodup_cons] at hnd
        exact absurd (ha.trans hb.symm ▸ List.mem_cons_self) hnd.1
  have hpsiSorted_eq : ∀ v : Fin m, canonFinList (psiTop v) =
      (List.finRange M).filter fun x => decide ((ι x).rep ∈ (φ v).1) := fun v => by
    simp only [canonFinList]; congr 1; funext x; simp [hpsi v x]
  have hpsiClosed : ((List.finRange m).all fun v =>
      let pv := canonFinList (psiTop v)
      !pv.isEmpty && pv.all fun x => pv.all fun y =>
        x == y || match lineOf x y with | some l => l.all fun z => z ∈ pv | none => false) = true := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true]
    intro v
    have hlen : (canonFinList (psiTop v)).length = qBinom q k 1 := by
      rw [hpsiSorted_eq v, hfilt_len (φ v).1, (φ v).2]
    have hpos : 0 < (canonFinList (psiTop v)).length := by
      rw [hlen]; exact qBinom_pos (by omega) (by omega)
    refine ⟨by cases h : canonFinList (psiTop v) with | nil => simp [h] at hpos | cons _ _ => rfl, ?_⟩
    intro x hx y hy
    simp only [Bool.or_eq_true, beq_iff_eq]
    by_cases hxy : x = y
    · exact Or.inl hxy
    · right
      obtain ⟨L, hL, hlo⟩ := hlineOf_eq x y hxy
      rw [hlo]
      simp only [List.all_eq_true, decide_eq_true_eq, List.mem_filter, List.mem_finRange, true_and,
        hpsiSorted_eq v] at hx hy ⊢
      intro z hz
      have hle : L.1 ≤ (φ v).1 := hL ▸ Submodule.span_le.2 (by rintro _ (rfl | rfl) <;> assumption)
      exact hle hz
  have hpsiInj : ((List.finRange m).all fun u => (List.finRange m).all fun w =>
      u == w || !(canonFinList (psiTop u) == canonFinList (psiTop w))) = true := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, beq_iff_eq,
      Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    intro u w
    by_cases huw : u = w
    · exact Or.inl huw
    · right
      intro heq
      apply huw
      apply φ.injective; apply Subtype.ext; apply ptFinset_injective
      ext pt
      have hx := congrArg (ι.symm pt ∈ ·) heq
      simp only [hpsiSorted_eq, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        ι.apply_symm_apply, mem_ptFinset] at hx ⊢
      exact hx.to_iff
  have hmatchK : ((List.range (d - 1)).filter fun k' => decide (2 ≤ k')).find? (fun k' =>
      qBinom q d k' == m &&
      (List.finRange m).all (fun v => (canonFinList (psiTop v)).length == qBinom q k' 1) &&
      (List.finRange m).all (fun u => (List.finRange m).all fun w =>
        G.adj u w == (u != w && (interFinList (canonFinList (psiTop u)) (canonFinList (psiTop w))).length ==
          qBinom q (k' - 1) 1))) = some k := by
    have hpred_iff : ∀ k' : ℕ,
        (qBinom q d k' == m &&
         (List.finRange m).all (fun v => (canonFinList (psiTop v)).length == qBinom q k' 1) &&
         (List.finRange m).all (fun u => (List.finRange m).all fun w =>
           G.adj u w == (u != w && (interFinList (canonFinList (psiTop u)) (canonFinList (psiTop w))).length ==
             qBinom q (k' - 1) 1))) = true ↔ k' = k := by
      intro k'
      constructor
      · intro h
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange, true_implies] at h
        have hmpos : 0 < m := by rw [← hm_eq]; exact qBinom_pos (by omega) (by omega)
        have hv0 := h.1.2 ⟨0, hmpos⟩
        rw [hpsiSorted_eq, hfilt_len (φ ⟨0, hmpos⟩).1, (φ ⟨0, hmpos⟩).2] at hv0
        exact ((qBinom_one_strictMono hq2).injective hv0).symm
      · rintro rfl
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange, true_implies]
        refine ⟨⟨hm_eq, fun v => by rw [hpsiSorted_eq v, hfilt_len (φ v).1, (φ v).2]⟩, fun u w => ?_⟩
        have hinter_len : (interFinList (canonFinList (psiTop u)) (canonFinList (psiTop w))).length =
            (ptFinset (φ u).1 ∩ ptFinset (φ w).1).card := by
          have heq : interFinList (canonFinList (psiTop u)) (canonFinList (psiTop w)) =
              (List.finRange M).filter fun x => decide ((ι x).rep ∈ (φ u).1 ⊓ (φ w).1) := by
            simp only [interFinList, hpsiSorted_eq, List.filter_filter]
            congr 1; funext x
            simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
              Submodule.mem_inf]
            by_cases h1 : (ι x).rep ∈ (φ u).1 <;> by_cases h2 : (ι x).rep ∈ (φ w).1 <;> simp [h1, h2]
          rw [heq, hfilt_len, ← ptFinset_inter, card_ptFinset_eq_qBinom, hqf]
        rw [Bool.eq_iff_iff, hG, grassAdj_iff_card_inter, hqf, Bool.and_eq_true, bne_iff_ne, ne_eq,
          beq_iff_eq, hinter_len]
        exact and_congr φ.injective.ne_iff Iff.rfl
    have hk_in : k ∈ (List.range (d - 1)).filter fun k' => decide (2 ≤ k') := by
      rw [List.mem_filter, List.mem_range]; simp [hk]; omega
    cases hfd : ((List.range (d - 1)).filter fun k' => decide (2 ≤ k')).find? (fun k' =>
        qBinom q d k' == m &&
        (List.finRange m).all (fun v => (canonFinList (psiTop v)).length == qBinom q k' 1) &&
        (List.finRange m).all (fun u => (List.finRange m).all fun w =>
          G.adj u w == (u != w && (interFinList (canonFinList (psiTop u)) (canonFinList (psiTop w))).length ==
            qBinom q (k' - 1) 1))) with
    | none =>
      exfalso
      have hn := List.find?_eq_none.1 hfd k hk_in
      exact hn ((hpred_iff k).2 rfl)
    | some k' =>
      congr 1
      have hfs := List.find?_some (p := fun k' =>
        qBinom q d k' == m &&
        (List.finRange m).all (fun v => (canonFinList (psiTop v)).length == qBinom q k' 1) &&
        (List.finRange m).all (fun u => (List.finRange m).all fun w =>
          G.adj u w == (u != w && (interFinList (canonFinList (psiTop u)) (canonFinList (psiTop w))).length ==
            qBinom q (k' - 1) 1))) hfd
      exact (hpred_iff k').1 hfs
  unfold verifyGrassB
  have h1 : (!isPrimePowerB q || M < 4) = false := by
    have hpp : isPrimePowerB q = true := isPrimePowerB_of_prime_pow Fact.out he
    simp [hpp, show ¬ (M < 4) by omega]
  have h2 : (!(!lines.isEmpty && lines.all fun l => l.length == q + 1 && l.Nodup)) = false := by
    rw [hlineSized]; rfl
  have h3 : (!((List.finRange M).all fun x => (List.finRange M).all fun y => x == y || (lineOf x y).isSome) ||
      !Geometry.vyB lb) = false := by
    rw [huniqueLines, hvyOK]; rfl
  change (if (!isPrimePowerB q || M < 4) then none
    else if !(!lines.isEmpty && lines.all fun l => l.length == q + 1 && l.Nodup) then none
    else if !(((List.finRange M).all fun x => (List.finRange M).all fun y => x == y || (lineOf x y).isSome)) ||
        !Geometry.vyB lb then none
    else match (List.range (M + 1)).filter (fun d' => decide (4 ≤ d') && (qBinom q d' 1 == M)) with
      | [d'] =>
        let psiOK := ((List.finRange m).all fun v =>
            let pv := canonFinList (psiTop v)
            !pv.isEmpty && pv.all fun x => pv.all fun y =>
              x == y || match lineOf x y with | some l => l.all fun z => z ∈ pv | none => false) &&
          (List.finRange m).all fun u => (List.finRange m).all fun w =>
            u == w || !(canonFinList (psiTop u) == canonFinList (psiTop w))
        match psiOK, ((List.range (d' - 1)).filter fun k' => decide (2 ≤ k')).find? (fun k' =>
            qBinom q d' k' == m &&
            (List.finRange m).all (fun v => (canonFinList (psiTop v)).length == qBinom q k' 1) &&
            (List.finRange m).all (fun u => (List.finRange m).all fun w =>
              G.adj u w == (u != w && (interFinList (canonFinList (psiTop u)) (canonFinList (psiTop w))).length ==
                qBinom q (k' - 1) 1))) with
        | true, some k' => some (d', k')
        | _, _ => none
      | _ => none) = some (d, k)
  rw [h1, h2, h3]
  simp only [Bool.false_eq_true, ↓reduceIte, hcandsD]
  rw [hpsiClosed, hpsiInj, hmatchK]
  rfl

end F2LGrassDescent

end GaloisGroups.E2E.Primitive
