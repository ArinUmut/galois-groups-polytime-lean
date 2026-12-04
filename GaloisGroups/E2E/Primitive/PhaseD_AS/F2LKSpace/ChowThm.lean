import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.GrassStep

/-!
# Family `F2.L`: Chow's Theorem for `2 ≤ k < d / 2`

Proves `chow_aut_grass`: every graph automorphism of the Grassmann graph `J_q(d, k)` (`2 ≤ k`,
`2 * k < d`) is induced by a collineation `π₁ : Perm (ℙ K (Fin d → K))` preserving `OnLine` and
every `k`-subspace point set.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
open scoped LinearAlgebra.Projectivization

noncomputable section F2LChowThm

private theorem finrank_map_inj_chow {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {f : V →ₗ[K] W} (hf : Function.Injective f) (U : Submodule K V) :
    Module.finrank K (U.map f) = Module.finrank K U :=
  (Submodule.equivMapOfInjective f hf U).finrank_eq.symm

/-- **Chow's Theorem (`2 ≤ k < d / 2`)**: every graph automorphism of `J_q(d, k)` is induced by a
collineation `π₁ : Perm (ℙ K (Fin d → K))` preserving `OnLine` and every `k`-subspace point set. -/
theorem chow_aut_grass {K : Type*} [Field K] [Finite K] :
    ∀ {d k : ℕ}, 2 ≤ k → 2 * k < d →
      ∀ (π : Perm (KSubspace K d k)),
        (∀ U W : KSubspace K d k, grassAdj (π U) (π W) ↔ grassAdj U W) →
        ∃ π₁ : Perm (ℙ K (Fin d → K)),
          IsLineIso OnLine OnLine π₁ ∧
          ∀ (W : KSubspace K d k) (p : ℙ K (Fin d → K)),
            (π₁ p).rep ∈ (π W).1 ↔ p.rep ∈ W.1 := by
  classical
  let q := Nat.card K
  have hq2 : 2 ≤ q := by
    let _ : Fintype K := Fintype.ofFinite K
    dsimp only [q]; rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  intro d k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk hdk π hπ
    have hstar_map : ∀ W₀ : KSubspace K d (k - 1),
        ∃ W₀' : KSubspace K d (k - 1), ∀ X : KSubspace K d k, W₀'.1 ≤ (π X).1 ↔ W₀.1 ≤ X.1 := by
      intro W₀
      obtain ⟨U, W, hUW, hcap⟩ := exists_edge_of_pred_subspace (K := K) (by omega) (by omega) W₀
      have hπUW : grassAdj (π U) (π W) := (hπ U W).2 hUW
      let W₁ : KSubspace K d (k - 1) := ⟨(π U).1 ⊓ (π W).1, hπUW.2⟩
      let U₁ : KSubspace K d (k + 1) := ⟨(π U).1 ⊔ (π W).1, ((grassAdj_iff_sup (by omega) _ _).1 hπUW).2⟩
      have hmem_or : ∀ X : KSubspace K d k, W₀.1 ≤ X.1 → W₁.1 ≤ (π X).1 ∨ (π X).1 ≤ U₁.1 := fun X hX => by
        by_cases hXU : X = U
        · rw [hXU]; exact Or.inl inf_le_left
        · by_cases hXW : X = W
          · rw [hXW]; exact Or.inl inf_le_right
          · have hc := (grassCommonNbr_iff hk hUW).2 ⟨hXU, hXW, Or.inl (hcap ▸ hX)⟩
            have hc' : grassAdj (π U) (π X) ∧ grassAdj (π W) (π X) :=
              ⟨(hπ U X).2 hc.1, (hπ W X).2 hc.2⟩
            exact ((grassCommonNbr_iff hk hπUW).1 hc').2.2
      have hall_le : (∀ X : KSubspace K d k, W₀.1 ≤ X.1 → W₁.1 ≤ (π X).1) ∨
          (∀ X : KSubspace K d k, W₀.1 ≤ X.1 → (π X).1 ≤ U₁.1) := by
        by_contra hboth
        push Not at hboth
        obtain ⟨⟨X, hXW₀, hXnotW1⟩, ⟨Y, hYW₀, hYnotU1⟩⟩ := hboth
        have hX_U1 : (π X).1 ≤ U₁.1 := (hmem_or X hXW₀).resolve_left hXnotW1
        have hY_W1 : W₁.1 ≤ (π Y).1 := (hmem_or Y hYW₀).resolve_right hYnotU1
        have hneXY : X ≠ Y := fun h => hXnotW1 (h ▸ hY_W1)
        have hXY : grassAdj X Y := ⟨hneXY, by
          have h1 : W₀.1 ≤ X.1 ⊓ Y.1 := le_inf hXW₀ hYW₀
          have h2 : X.1 ⊓ Y.1 < X.1 := lt_of_le_of_ne inf_le_left fun heq =>
            hneXY (Subtype.ext (Submodule.eq_of_le_of_finrank_eq (heq ▸ inf_le_right) (by rw [X.2, Y.2])))
          have hlo := Submodule.finrank_mono h1; have hhi := Submodule.finrank_lt_finrank_of_lt h2
          rw [W₀.2] at hlo; rw [X.2] at hhi; omega⟩
        exact not_grassAdj_star_top hπUW hY_W1 hYnotU1 hX_U1 hXnotW1 (grassAdj_symm ((hπ X Y).2 hXY))
      rcases hall_le with hstar | htop
      · refine ⟨W₁, fun X => ⟨fun h1 => ?_, hstar X⟩⟩
        let f : { Y : KSubspace K d k // W₀.1 ≤ Y.1 } → { Z : KSubspace K d k // W₁.1 ≤ Z.1 } :=
          fun Y => ⟨π Y.1, hstar Y.1 Y.2⟩
        have hf_inj : Function.Injective f := fun _ _ h => Subtype.ext (π.injective (congrArg Subtype.val h))
        have hcard_eq : Nat.card { Y : KSubspace K d k // W₀.1 ≤ Y.1 } =
            Nat.card { Z : KSubspace K d k // W₁.1 ≤ Z.1 } := by
          rw [card_star_eq (by omega) (by omega) W₀, card_star_eq (by omega) (by omega) W₁]
        let _ : Fintype { Y : KSubspace K d k // W₀.1 ≤ Y.1 } := Fintype.ofFinite _
        let _ : Fintype { Z : KSubspace K d k // W₁.1 ≤ Z.1 } := Fintype.ofFinite _
        have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2
          ⟨hf_inj, by rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]; exact hcard_eq⟩
        obtain ⟨⟨Y, hY⟩, hYf⟩ := hbij.2 ⟨π X, h1⟩
        have hYX : Y = X := π.injective (congrArg Subtype.val hYf)
        exact hYX ▸ hY
      · exfalso
        have hle := Nat.card_le_card_of_injective
          (fun Y : { Y : KSubspace K d k // W₀.1 ≤ Y.1 } => (⟨π Y.1, htop Y.1 Y.2⟩ : { Z : KSubspace K d k // Z.1 ≤ U₁.1 }))
          (fun _ _ h => Subtype.ext (π.injective (congrArg Subtype.val h)))
        rw [card_star_eq (by omega) (by omega) W₀, card_top_eq U₁] at hle
        change qBinom q (d - k + 1) 1 ≤ qBinom q (k + 1) 1 at hle
        have hlt : qBinom q (k + 1) 1 < qBinom q (d - k + 1) 1 := qBinom_one_strictMono hq2 (by omega)
        omega
    let toF : KSubspace K d (k - 1) → KSubspace K d (k - 1) := fun W₀ => Classical.choose (hstar_map W₀)
    have htoF : ∀ W₀ X, (toF W₀).1 ≤ (π X).1 ↔ W₀.1 ≤ X.1 := fun W₀ => Classical.choose_spec (hstar_map W₀)
    have htoF_inj : Function.Injective toF := fun W₁ W₂ h => by
      obtain ⟨U, W, _, hcap⟩ := exists_edge_of_pred_subspace (K := K) (by omega) (by omega) W₁
      have hU2 : W₂.1 ≤ U.1 := (htoF W₂ U).1 (h ▸ (htoF W₁ U).2 (hcap ▸ inf_le_left))
      have hW2 : W₂.1 ≤ W.1 := (htoF W₂ W).1 (h ▸ (htoF W₁ W).2 (hcap ▸ inf_le_right))
      exact Subtype.ext (Submodule.eq_of_le_of_finrank_eq (hcap ▸ le_inf hU2 hW2) (by rw [W₂.2, W₁.2])).symm
    let π' : Perm (KSubspace K d (k - 1)) :=
      Equiv.ofBijective toF ((Finite.injective_iff_bijective).1 htoF_inj)
    have hπ'_spec : ∀ W₀ X, (π' W₀).1 ≤ (π X).1 ↔ W₀.1 ≤ X.1 := fun W₀ X => htoF W₀ X
    have mkLineIso : ∀ π₁ : Perm (ℙ K (Fin d → K)),
        (∀ W : KSubspace K d k, ∀ p : ℙ K (Fin d → K), (π₁ p).rep ∈ (π W).1 ↔ p.rep ∈ W.1) →
        IsLineIso OnLine OnLine π₁ := by
      intro π₁ hπ₁
      have hspan_iff : ∀ (a b z : ℙ K (Fin d → K)), a ≠ b →
          (OnLine a b z ↔ ∀ W : KSubspace K d k, a.rep ∈ W.1 → b.rep ∈ W.1 → z.rep ∈ W.1) := by
        intro a b z hab
        have honL : OnLine a b z ↔ z.rep ∈ Submodule.span K {a.rep, b.rep} := by
          rw [onLine_iff, Submodule.mem_span_pair]
        rw [honL]
        constructor
        · intro hz W ha hb
          exact (Submodule.span_le.2 (by rintro _ (rfl | rfl) <;> assumption)) hz
        · intro hall
          by_contra hnot
          let L2 := Submodule.span K {a.rep, b.rep}
          have hL2_dim : Module.finrank K L2 = 2 := by
            have hlin : LinearIndependent K ![a.rep, b.rep] := by
              rw [Fintype.linearIndependent_iff]; intro c hc
              have h0 : c 0 • a.rep + c 1 • b.rep = 0 := by simpa [Fin.sum_univ_two] using hc
              by_cases hc0 : c 0 = 0
              · rw [hc0, zero_smul, zero_add] at h0
                have hc1 : c 1 = 0 := (smul_eq_zero.1 h0).resolve_right b.rep_ne_zero
                intro i; fin_cases i <;> assumption
              · exfalso
                have hc1 : c 1 ≠ 0 := fun h => by rw [h, zero_smul, add_zero] at h0; exact hc0 ((smul_eq_zero.1 h0).resolve_right a.rep_ne_zero)
                have hmk : Projectivization.mk K a.rep a.rep_ne_zero = Projectivization.mk K b.rep b.rep_ne_zero := by
                  rw [Projectivization.mk_eq_mk_iff]
                  refine ⟨Units.mk0 (-(c 0)⁻¹ * c 1) (by simp [hc0, hc1]), ?_⟩
                  have h1 : c 0 • a.rep = -(c 1 • b.rep) := eq_neg_of_add_eq_zero_left h0
                  change (-(c 0)⁻¹ * c 1) • b.rep = a.rep
                  calc (-(c 0)⁻¹ * c 1) • b.rep = (c 0)⁻¹ • (-(c 1 • b.rep)) := by rw [neg_mul, neg_smul, mul_smul, smul_neg]
                    _ = (c 0)⁻¹ • (c 0 • a.rep) := by rw [h1]
                    _ = a.rep := inv_smul_smul₀ hc0 _
                rw [Projectivization.mk_rep, Projectivization.mk_rep] at hmk; exact hab hmk
            have hrg : Set.range ![a.rep, b.rep] = {a.rep, b.rep} := by ext v; simp; tauto
            have hsp : L2 = Submodule.span K (Set.range ![a.rep, b.rep]) := by rw [hrg]
            rw [hsp, finrank_span_eq_card hlin, Fintype.card_fin]
          let L3 := L2 ⊔ Submodule.span K {z.rep}
          have hinf23 : L2 ⊓ Submodule.span K {z.rep} = ⊥ := by
            rw [eq_bot_iff]; rintro v ⟨hv2, hvz⟩
            have hvz' : v ∈ Submodule.span K {z.rep} := hvz
            rw [Submodule.mem_span_singleton] at hvz'; obtain ⟨c, rfl⟩ := hvz'
            by_cases hc : c = 0
            · simp [hc]
            · exfalso; exact hnot (by have := L2.smul_mem c⁻¹ hv2; rwa [inv_smul_smul₀ hc] at this)
          have hL3_dim : Module.finrank K L3 = 3 := by
            have hmod := Submodule.finrank_sup_add_finrank_inf_eq L2 (Submodule.span K {z.rep})
            rw [hinf23, finrank_bot, add_zero, hL2_dim, finrank_span_singleton z.rep_ne_zero] at hmod; exact hmod
          obtain ⟨C, hC⟩ := Submodule.exists_isCompl L3
          have hC_dim : Module.finrank K C = d - 3 := by
            have hmod := Submodule.finrank_sup_add_finrank_inf_eq L3 C
            rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, add_zero,
              Module.finrank_fin_fun, hL3_dim] at hmod; omega
          let bC := Module.finBasisOfFinrankEq K C hC_dim
          let E := Submodule.span K (Set.range fun j : Fin (k - 2) => (bC ⟨j.1, by omega⟩).1)
          let W : Submodule K (Fin d → K) := L2 ⊔ E
          have hEleC : E ≤ C := Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact (bC _).2)
          have hinfLE : L2 ⊓ E = ⊥ := eq_bot_iff.2 ((inf_le_inf le_sup_left hEleC).trans hC.inf_eq_bot.le)
          have hEdim : Module.finrank K E = k - 2 := by
            have hli : LinearIndependent K (fun j : Fin (k - 2) => (bC ⟨j.1, by omega⟩).1) :=
              (bC.linearIndependent.comp (fun j : Fin (k - 2) => (⟨j.1, by omega⟩ : Fin (d - 3)))
                (fun _ _ h => Fin.ext (congrArg (fun x : Fin (d - 3) => x.1) h))).map' C.subtype (Submodule.ker_subtype C)
            dsimp only [E]; rw [finrank_span_eq_card hli, Fintype.card_fin]
          have hWdim : Module.finrank K W = k := by
            have hmod := Submodule.finrank_sup_add_finrank_inf_eq L2 E
            rw [hinfLE, finrank_bot, add_zero, hL2_dim, hEdim] at hmod
            change Module.finrank K ↥(L2 ⊔ E) = k; omega
          have hzW : z.rep ∈ W := hall ⟨W, hWdim⟩ (Submodule.mem_sup_left (Submodule.subset_span (by simp)))
            (Submodule.mem_sup_left (Submodule.subset_span (by simp)))
          rw [Submodule.mem_sup] at hzW
          obtain ⟨u, hu, e, he, hue⟩ := hzW
          have he0 : e = 0 := by
            have heL3 : e ∈ L3 := by
              have : e = z.rep - u := eq_sub_of_add_eq' hue
              rw [this]; exact L3.sub_mem (Submodule.mem_sup_right (Submodule.subset_span rfl)) (Submodule.mem_sup_left hu)
            have heBot : e ∈ L3 ⊓ C := ⟨heL3, hEleC he⟩
            rw [hC.inf_eq_bot] at heBot; exact heBot
          rw [he0, add_zero] at hue
          exact hnot (hue ▸ hu)
      intro a b z hab
      rw [hspan_iff a b z hab, hspan_iff (π₁ a) (π₁ b) (π₁ z) (fun h => hab (π₁.injective h))]
      constructor
      · intro h W ha hb
        have h1 := (hπ₁ (π.symm W) z).2 (h (π.symm W) ((hπ₁ (π.symm W) a).1 (by simpa using ha))
          ((hπ₁ (π.symm W) b).1 (by simpa using hb)))
        simpa using h1
      · intro h W ha hb
        exact (hπ₁ W z).1 (h (π W) ((hπ₁ W a).2 ha) ((hπ₁ W b).2 hb))
    by_cases hk2 : k = 2
    · subst hk2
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
      let π₁ : Perm (ℙ K (Fin d → K)) := e1P.symm.trans (π'.trans e1P)
      have hπ₁_pt : ∀ (W : KSubspace K d 2) (p : ℙ K (Fin d → K)),
          (π₁ p).rep ∈ (π W).1 ↔ p.rep ∈ W.1 := fun W p => by
        have h1 : (π₁ p).rep ∈ (π W).1 ↔ (π' (e1P.symm p)).1 ≤ (π W).1 := by
          have hsp : (e1P.symm (π₁ p)).1 = (π' (e1P.symm p)).1 := by
            have : e1P.symm (π₁ p) = π' (e1P.symm p) := by simp [π₁]
            exact congrArg Subtype.val this
          rw [← hsp]
          change (π₁ p).rep ∈ (π W).1 ↔ Submodule.span K {(π₁ p).rep} ≤ (π W).1
          exact (Submodule.span_singleton_le_iff_mem _ _).symm
        rw [h1, hπ'_spec]
        change Submodule.span K {p.rep} ≤ W.1 ↔ p.rep ∈ W.1
        exact Submodule.span_singleton_le_iff_mem _ _
      exact ⟨π₁, mkLineIso π₁ hπ₁_pt, hπ₁_pt⟩
    · have hπ'_adj : ∀ U W : KSubspace K d (k - 1), grassAdj (π' U) (π' W) ↔ grassAdj U W := by
        intro U W
        have hiff : ∀ A B : KSubspace K d (k - 1),
            grassAdj A B ↔ A ≠ B ∧ ∃ X : KSubspace K d k, A.1 ≤ X.1 ∧ B.1 ≤ X.1 := fun A B => by
          constructor
          · intro hAB
            have hsup : Module.finrank K (A.1 ⊔ B.1 : Submodule K (Fin d → K)) = k := by
              have hmod := Submodule.finrank_sup_add_finrank_inf_eq A.1 B.1
              rw [A.2, B.2, hAB.2] at hmod; omega
            exact ⟨hAB.1, ⟨A.1 ⊔ B.1, hsup⟩, le_sup_left, le_sup_right⟩
          · rintro ⟨hne, X, hAX, hBX⟩
            have hlt : A.1 < A.1 ⊔ B.1 := lt_of_le_of_ne le_sup_left fun heq =>
              hne (Subtype.ext (Submodule.eq_of_le_of_finrank_eq (heq ▸ le_sup_right) (by rw [B.2, A.2]))).symm
            have hlo := Submodule.finrank_lt_finrank_of_lt hlt
            have hhi := Submodule.finrank_mono (sup_le hAX hBX)
            rw [A.2] at hlo; rw [X.2] at hhi
            have hmod := Submodule.finrank_sup_add_finrank_inf_eq A.1 B.1
            rw [A.2, B.2] at hmod
            exact ⟨hne, by omega⟩
        rw [hiff, hiff]
        refine and_congr π'.injective.ne_iff ⟨?_, ?_⟩
        · rintro ⟨X, h1, h2⟩
          exact ⟨π.symm X, (hπ'_spec U (π.symm X)).1 (by simpa using h1),
            (hπ'_spec W (π.symm X)).1 (by simpa using h2)⟩
        · rintro ⟨X, h1, h2⟩
          exact ⟨π X, (hπ'_spec U X).2 h1, (hπ'_spec W X).2 h2⟩
      obtain ⟨π₁, _, hπ₁'⟩ := ih (k - 1) (by omega) (by omega) (by omega) π' hπ'_adj
      have hπ₁_pt : ∀ (W : KSubspace K d k) (p : ℙ K (Fin d → K)),
          (π₁ p).rep ∈ (π W).1 ↔ p.rep ∈ W.1 := fun W p => by
        have hex_sub : ∀ (Z : KSubspace K d k) (r : ℙ K (Fin d → K)),
            r.rep ∈ Z.1 ↔ ∃ U : KSubspace K d (k - 1), U.1 ≤ Z.1 ∧ r.rep ∈ U.1 := fun Z r => by
          constructor
          · intro hr
            let L1 : Submodule K (Fin d → K) := Submodule.span K {r.rep}
            have hL1_le : L1 ≤ Z.1 := (Submodule.span_singleton_le_iff_mem _ _).2 hr
            have hL1_dim : Module.finrank K L1 = 1 := finrank_span_singleton r.rep_ne_zero
            obtain ⟨C, hC⟩ := Submodule.exists_isCompl L1
            let C' : Submodule K (Fin d → K) := Z.1 ⊓ C
            have hsupC' : L1 ⊔ C' = Z.1 := le_antisymm (sup_le hL1_le inf_le_left) fun w hw => by
              have hw' : w ∈ L1 ⊔ C := hC.sup_eq_top.symm ▸ Submodule.mem_top
              obtain ⟨u, hu, c, hc, rfl⟩ := Submodule.mem_sup.1 hw'
              exact Submodule.add_mem _ (Submodule.mem_sup_left hu)
                (Submodule.mem_sup_right ⟨by have := Z.1.sub_mem hw (hL1_le hu); simpa using this, hc⟩)
            have hinfC' : L1 ⊓ C' = ⊥ :=
              eq_bot_iff.2 ((inf_le_inf_left L1 inf_le_right).trans hC.inf_eq_bot.le)
            have hC'dim : Module.finrank K C' = k - 1 := by
              have hmod := Submodule.finrank_sup_add_finrank_inf_eq L1 C'
              rw [hsupC', hinfC', finrank_bot, add_zero, Z.2, hL1_dim] at hmod; omega
            let bC := Module.finBasisOfFinrankEq K C' hC'dim
            let B0 : Submodule K (Fin d → K) :=
              Submodule.span K (Set.range fun j : Fin (k - 2) => (bC ⟨j.1, by omega⟩).1)
            have hBle : B0 ≤ C' := Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact (bC _).2)
            have hinfLB : L1 ⊓ B0 = ⊥ :=
              eq_bot_iff.2 ((inf_le_inf_left L1 hBle).trans hinfC'.le)
            have hBdim : Module.finrank K B0 = k - 2 := by
              have hli : LinearIndependent K (fun j : Fin (k - 2) => (bC ⟨j.1, by omega⟩).1) :=
                (bC.linearIndependent.comp (fun j : Fin (k - 2) => (⟨j.1, by omega⟩ : Fin (k - 1)))
                  (fun _ _ h => Fin.ext (congrArg (fun x : Fin (k - 1) => x.1) h))).map' C'.subtype (Submodule.ker_subtype C')
              dsimp only [B0]; rw [finrank_span_eq_card hli, Fintype.card_fin]
            have hUdim : Module.finrank K (L1 ⊔ B0 : Submodule K (Fin d → K)) = k - 1 := by
              have hmod := Submodule.finrank_sup_add_finrank_inf_eq L1 B0
              rw [hinfLB, finrank_bot, add_zero, hL1_dim, hBdim] at hmod; omega
            exact ⟨⟨L1 ⊔ B0, hUdim⟩, sup_le hL1_le (hBle.trans inf_le_left),
              Submodule.mem_sup_left (Submodule.subset_span rfl)⟩
          · rintro ⟨U, hUZ, hrU⟩; exact hUZ hrU
        rw [hex_sub (π W) (π₁ p), hex_sub W p]
        constructor
        · rintro ⟨U, hU1, hU2⟩
          exact ⟨π'.symm U, (hπ'_spec (π'.symm U) W).1 (by simpa using hU1),
            (hπ₁' (π'.symm U) p).1 (by simpa using hU2)⟩
        · rintro ⟨U, hU1, hU2⟩
          exact ⟨π' U, (hπ'_spec U W).2 hU1, (hπ₁' U p).2 hU2⟩
      exact ⟨π₁, mkLineIso π₁ hπ₁_pt, hπ₁_pt⟩

end F2LChowThm

end GaloisGroups.E2E.Primitive
