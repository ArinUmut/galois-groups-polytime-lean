import Mathlib
import GaloisGroups.E2E.Primitive.ClassicalCert
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Prog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldLinAlg
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldSound
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompSetA
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompSetAOrth
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompOrbOrth
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompLinAlg

/-!
# Stage 2 Completeness: Orthogonal Sum Helpers and `c2RecoverSliceFQ`
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Polynomial
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

/-! ### Section 3: Uniform orthogonal-sum vector existence in `S_A` across all 4 classical types -/

/-- Uniform geometric helper for `c2RecoverSliceFQ`, `c2AlignFQSpaceA`, and `c2AlignSlicesFQ`:
in a nondegenerate Hermitian space `(A, H)` with `26 ≤ a₀`:
1. for any `v₁, v₂ ∈ SA`, there exists `u ∈ SA \ (K_Q • v₁)` with `u ∈ v₁^⊥ ∩ v₂^⊥`;
2. for any proper subspace `U < A` with `1 ≤ finrank U` and basis `vBas : Fin r → A` in `U ∩ SA`,
   there exist `i : Fin r` and `u ∈ SA \ U` with `∀ c : K_Q, c ≠ 0 → c • vBas i + u ∈ SA`. -/
lemma c2_herm_exists_orth_in_compl {p f₀ dQ a₀ : ℕ} [hp : Fact p.Prime]
    (hdQ : 1 ≤ dQ) (h2dQ : 2 ∣ dQ) (ha0 : 26 ≤ a₀)
    (σ₀ : GaloisField p dQ ≃+* GaloisField p dQ)
    (hσ_inv : ∀ x, σ₀ (σ₀ x) = x) (hσ_ne : σ₀ ≠ RingEquiv.refl _)
    (H : (Fin a₀ → GaloisField p dQ) → (Fin a₀ → GaloisField p dQ) → GaloisField p dQ)
    (hH : IsHermitianForm σ₀ H) :
    let K := GaloisField p dQ; let A := Fin a₀ → K
    let SA : Set A := {v | v ≠ 0 ∧ H v v = 0}
    (∀ v₁ ∈ SA, ∀ v₂ ∈ SA, ∃ u ∈ SA, (∀ c : K, u ≠ c • v₁) ∧
      (∀ c : K, c ≠ 0 → c • v₁ + u ∈ SA) ∧ (∀ c : K, c ≠ 0 → c • v₂ + u ∈ SA)) ∧
    (∀ {r : ℕ} (hr1 : 1 ≤ r) (hrlt : r < a₀) (vBas : Fin r → A),
      LinearIndependent K vBas → (∀ i, vBas i ∈ SA) →
      ∃ (i : Fin r) (u : A), u ∈ SA ∧ u ∉ Submodule.span K (Set.range vBas) ∧
        ∀ c : K, c ≠ 0 → c • vBas i + u ∈ SA) := by
  classical
  let K := GaloisField p dQ; let A := Fin a₀ → K
  let SA : Set A := {v | v ≠ 0 ∧ H v v = 0}
  have hdQ2 : dQ = 2 * (dQ / 2) := (Nat.mul_div_cancel' h2dQ).symm
  have hf2 : 1 ≤ dQ / 2 := by omega
  have hσ_symm : σ₀.symm = σ₀ := RingEquiv.ext fun x => σ₀.injective (by
    rw [RingEquiv.apply_symm_apply, hσ_inv x])
  let perpLin (v : A) : A →ₗ[K] K :=
    { toFun := fun w => H v w
      map_add' := fun w₁ w₂ => hH.add_right v w₁ w₂
      map_smul' := fun c w => by simp [hH.smul_right] }
  have hperp_dim : ∀ (W : Submodule K A) (v : A),
      Module.finrank K W - 1 ≤ Module.finrank K (W ⊓ LinearMap.ker (perpLin v) : Submodule K A) := fun W v => by
    have h1 := LinearMap.finrank_range_add_finrank_ker (K := K) ((perpLin v).comp W.subtype)
    have hrg : Module.finrank K (LinearMap.range ((perpLin v).comp W.subtype)) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range ((perpLin v).comp W.subtype))
      rwa [Module.finrank_self] at this
    have hker : Module.finrank K (LinearMap.ker ((perpLin v).comp W.subtype)) =
        Module.finrank K (W ⊓ LinearMap.ker (perpLin v) : Submodule K A) := by
      let e : LinearMap.ker ((perpLin v).comp W.subtype) ≃ₗ[K] (W ⊓ LinearMap.ker (perpLin v) : Submodule K A) :=
        { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
          invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact e.finrank_eq
    omega
  have hsum_mem : ∀ v u : A, v ∈ SA → u ∈ SA → H v u = 0 → (∀ c : K, u ≠ c • v) →
      ∀ c : K, c ≠ 0 → c • v + u ∈ SA := fun v u hv hu hvu hnot c _ => by
    refine ⟨fun h0 => hnot (-c) (by have := eq_neg_of_add_eq_zero_right h0; simpa [neg_smul] using this), ?_⟩
    rw [hH.add_left, hH.add_right, hH.add_right, hH.smul_left, hH.smul_right, hH.smul_left, hH.smul_right,
      hv.2, hu.2, hvu, show H u v = 0 by rw [hH.herm_symm, hvu, map_zero]]
    simp
  have hsum_mem_notU : ∀ {U : Submodule K A} {v u : A}, v ∈ U → v ∈ SA → u ∈ SA → H v u = 0 → u ∉ U →
      ∀ c : K, c ≠ 0 → c • v + u ∈ SA := fun {U} {v} {u} hvU hv hu hvu huU =>
    hsum_mem v u hv hu hvu (fun c hc => huU (hc ▸ U.smul_mem c hvU))
  constructor
  · intro v₁ hv₁ v₂ hv₂
    let P : Submodule K A := LinearMap.ker (perpLin v₁) ⊓ LinearMap.ker (perpLin v₂)
    have hP_dim : a₀ - 2 ≤ Module.finrank K P := by
      have h1 := hperp_dim ⊤ v₁
      rw [finrank_top, Module.finrank_fin_fun, top_inf_eq] at h1
      have h2 := hperp_dim (LinearMap.ker (perpLin v₁)) v₂
      have hle : Module.finrank K (LinearMap.ker (perpLin v₁)) ≤ a₀ :=
        (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
      change a₀ - 2 ≤ Module.finrank K
        (LinearMap.ker (perpLin v₁) ⊓ LinearMap.ker (perpLin v₂) : Submodule K A)
      omega
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (Submodule.span K ({v₁, v₂} : Set A))
    have hsp_le : Module.finrank K (Submodule.span K ({v₁, v₂} : Set A)) ≤ 2 := by
      have h1 := finrank_span_le_card (R := K) ({v₁, v₂} : Set A)
      exact h1.trans (by simp [Finset.card_le_two])
    let W := P ⊓ C
    have hW_dim : 3 ≤ Module.finrank K W := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq P C
      have hC_dim : a₀ - 2 ≤ Module.finrank K C := by
        have h2 := Submodule.finrank_add_eq_of_isCompl hC
        rw [Module.finrank_fin_fun] at h2; omega
      have hsup : Module.finrank K (P ⊔ C : Submodule K A) ≤ a₀ := (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
      change 3 ≤ Module.finrank K (P ⊓ C : Submodule K A)
      omega
    obtain ⟨u, huW, hu_nz, hu_iso⟩ := c2_herm_exists_iso_3d hdQ2 hf2 σ₀ hσ_symm hσ_ne H hH hW_dim
    have hu_not1 : ∀ c : K, u ≠ c • v₁ := fun c hc => hu_nz (by
      have h1 : u ∈ Submodule.span K ({v₁, v₂} : Set A) ⊓ C :=
        ⟨hc ▸ Submodule.smul_mem _ c (Submodule.subset_span (by simp)), huW.2⟩
      rwa [hC.inf_eq_bot, Submodule.mem_bot] at h1)
    have hu_not2 : ∀ c : K, u ≠ c • v₂ := fun c hc => hu_nz (by
      have h1 : u ∈ Submodule.span K ({v₁, v₂} : Set A) ⊓ C :=
        ⟨hc ▸ Submodule.smul_mem _ c (Submodule.subset_span (by simp)), huW.2⟩
      rwa [hC.inf_eq_bot, Submodule.mem_bot] at h1)
    exact ⟨u, ⟨hu_nz, hu_iso⟩, hu_not1,
      hsum_mem v₁ u hv₁ ⟨hu_nz, hu_iso⟩ huW.1.1 hu_not1,
      hsum_mem v₂ u hv₂ ⟨hu_nz, hu_iso⟩ huW.1.2 hu_not2⟩
  · intro r hr1 hrlt vBas hvInd hvSA
    let U : Submodule K A := Submodule.span K (Set.range vBas)
    have hU_dim : Module.finrank K U = r := by
      rw [finrank_span_eq_card hvInd, Fintype.card_fin]
    -- Step 1: Pick `i : Fin r` such that `ker (perpLin (vBas i)) ⊈ U`!
    have hex_i : ∃ i : Fin r, ¬ (LinearMap.ker (perpLin (vBas i)) ≤ U) := by
      by_cases hr_small : r ≤ a₀ - 2
      · refine ⟨⟨0, by omega⟩, fun hle => ?_⟩
        have h1 := hperp_dim ⊤ (vBas ⟨0, by omega⟩)
        rw [finrank_top, Module.finrank_fin_fun, top_inf_eq] at h1
        have h2 := Submodule.finrank_mono hle
        omega
      · have hr_eq : r = a₀ - 1 := by omega
        -- `U` is a hyperplane; if `ker (perpLin (vBas 0)) ≤ U` AND `ker (perpLin (vBas 1)) ≤ U`,
        -- then `perpLin (vBas 0)` and `perpLin (vBas 1)` have the SAME hyperplane kernel `U`, so they are proportional,
        -- contradicting nondegeneracy + linear independence of `vBas 0, vBas 1`!
        let i0 : Fin r := ⟨0, by omega⟩
        let i1 : Fin r := ⟨1, by omega⟩
        by_cases h0 : ¬ (LinearMap.ker (perpLin (vBas i0)) ≤ U)
        · exact ⟨i0, h0⟩
        · push Not at h0
          refine ⟨i1, fun h1 => ?_⟩
          have hker_dim : ∀ i : Fin r, Module.finrank K (LinearMap.ker (perpLin (vBas i))) = a₀ - 1 := fun i => by
            have hge := hperp_dim ⊤ (vBas i)
            rw [finrank_top, Module.finrank_fin_fun, top_inf_eq] at hge
            have hne : LinearMap.ker (perpLin (vBas i)) ≠ ⊤ := fun htop => (hvSA i).1 (hH.nondeg _ fun w => by
              have : w ∈ LinearMap.ker (perpLin (vBas i)) := by rw [htop]; trivial
              exact this)
            have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.2 hne)
            rw [finrank_top, Module.finrank_fin_fun] at hlt; omega
          have heq0 : LinearMap.ker (perpLin (vBas i0)) = U :=
            Submodule.eq_of_le_of_finrank_eq h0 (by rw [hker_dim i0, hU_dim, hr_eq])
          have heq1 : LinearMap.ker (perpLin (vBas i1)) = U :=
            Submodule.eq_of_le_of_finrank_eq h1 (by rw [hker_dim i1, hU_dim, hr_eq])
          -- Pick `w₀ ∉ U` (exists since `finrank U = a₀ - 1 < a₀`)
          have hU_ne : U ≠ ⊤ := fun ht => by rw [ht, finrank_top, Module.finrank_fin_fun] at hU_dim; omega
          obtain ⟨w₀, hw₀⟩ : ∃ w₀ : A, w₀ ∉ U := by
            by_contra hall; push Not at hall; exact hU_ne (eq_top_iff.2 fun w _ => hall w)
          have hH0_nz : H (vBas i0) w₀ ≠ 0 := fun hz => hw₀ (heq0 ▸ hz)
          let lam : K := H (vBas i1) w₀ * (H (vBas i0) w₀)⁻¹
          have hcomb0 : vBas i1 - σ₀.symm lam • vBas i0 = 0 := hH.nondeg _ fun w => by
            -- Write `w = u + c • w₀` with `u ∈ U`!
            have hspan_top : U ⊔ Submodule.span K {w₀} = ⊤ := by
              have hlt : U < U ⊔ Submodule.span K {w₀} := lt_of_le_of_ne le_sup_left fun heq =>
                hw₀ (heq ▸ (le_sup_right : Submodule.span K {w₀} ≤ U ⊔ Submodule.span K {w₀}) (Submodule.subset_span rfl))
              have hgt := Submodule.finrank_lt_finrank_of_lt hlt
              exact Submodule.eq_top_of_finrank_eq (le_antisymm
                ((Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])) (by rw [Module.finrank_fin_fun]; omega))
            have hw_mem : w ∈ U ⊔ Submodule.span K {w₀} := by rw [hspan_top]; trivial
            rcases Submodule.mem_sup.1 hw_mem with ⟨u, hu, z, hz, rfl⟩
            rcases Submodule.mem_span_singleton.1 hz with ⟨c, rfl⟩
            have hu0 : H (vBas i0) u = 0 := by
              have h : u ∈ LinearMap.ker (perpLin (vBas i0)) := heq0.symm ▸ hu
              simpa [perpLin] using h
            have hu1 : H (vBas i1) u = 0 := by
              have h : u ∈ LinearMap.ker (perpLin (vBas i1)) := heq1.symm ▸ hu
              simpa [perpLin] using h
            rw [sub_eq_add_neg, hH.add_left, hH.neg_left, hH.smul_left, σ₀.apply_symm_apply,
              hH.add_right, hH.add_right, hH.smul_right, hH.smul_right, hu0, hu1, zero_add, zero_add]
            dsimp only [lam]; field_simp [hH0_nz]; ring
          have hdep := (Fintype.linearIndependent_iff.1 hvInd)
            (fun j => if j = i1 then 1 else if j = i0 then -σ₀.symm lam else 0) (by
              have hi10 : i1 ≠ i0 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
              rw [Finset.sum_eq_add i1 i0 hi10 (fun j _ hj => by simp [hj.1, hj.2])
                (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
              simpa [hi10.symm, sub_eq_add_neg, neg_smul] using hcomb0) i1
          simp at hdep
    obtain ⟨i, hi_nle⟩ := hex_i
    have hviU : vBas i ∈ U := Submodule.subset_span ⟨i, rfl⟩
    -- Case A: `r ≤ a₀ - 4`: `ker(perpLin (vBas i))` has a 3D subspace disjoint from `U` -> `c2_herm_exists_iso_3d`!
    by_cases hr_case : r ≤ a₀ - 4
    · obtain ⟨C, hC⟩ := Submodule.exists_isCompl U
      let W := LinearMap.ker (perpLin (vBas i)) ⊓ C
      have hW_dim : 3 ≤ Module.finrank K W := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (perpLin (vBas i))) C
        have hP := hperp_dim ⊤ (vBas i); rw [finrank_top, Module.finrank_fin_fun, top_inf_eq] at hP
        have hC_dim : Module.finrank K C = a₀ - r := by
          have h2 := Submodule.finrank_add_eq_of_isCompl hC
          rw [hU_dim, Module.finrank_fin_fun] at h2; omega
        have hsup : Module.finrank K (LinearMap.ker (perpLin (vBas i)) ⊔ C : Submodule K A) ≤ a₀ :=
          (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
        change 3 ≤ Module.finrank K (LinearMap.ker (perpLin (vBas i)) ⊓ C : Submodule K A)
        omega
      obtain ⟨u, huW, hu_nz, hu_iso⟩ := c2_herm_exists_iso_3d hdQ2 hf2 σ₀ hσ_symm hσ_ne H hH hW_dim
      have hu_nU : u ∉ U := fun huU => hu_nz (by
        have : u ∈ U ⊓ C := ⟨huU, huW.2⟩; rwa [hC.inf_eq_bot, Submodule.mem_bot] at this)
      exact ⟨i, u, ⟨hu_nz, hu_iso⟩, hu_nU, hsum_mem_notU hviU (hvSA i) ⟨hu_nz, hu_iso⟩ huW.1 hu_nU⟩
    · -- Case B: `r ≥ a₀ - 3 ≥ 23`: pick `x ∈ v_i^⊥ \ U`, build hyperbolic pair `(e, f)` in `U ∩ v_i^⊥ ∩ x^⊥`!
      obtain ⟨x, hxP, hxU⟩ : ∃ x ∈ LinearMap.ker (perpLin (vBas i)), x ∉ U := by
        by_contra hall; push Not at hall; exact hi_nle hall
      let M : Submodule K A := (U ⊓ LinearMap.ker (perpLin (vBas i))) ⊓ LinearMap.ker (perpLin x)
      have hM_dim : a₀ - 5 ≤ Module.finrank K M := by
        have h1 := hperp_dim U (vBas i); rw [hU_dim] at h1
        have h2 := hperp_dim (U ⊓ LinearMap.ker (perpLin (vBas i))) x
        have hle : Module.finrank K (U ⊓ LinearMap.ker (perpLin (vBas i)) : Submodule K A) ≤ r := by
          rw [← hU_dim]; exact Submodule.finrank_mono inf_le_left
        change a₀ - 5 ≤ Module.finrank K ((U ⊓ LinearMap.ker (perpLin (vBas i))) ⊓ LinearMap.ker (perpLin x) : Submodule K A)
        omega
      -- Use `c2_herm_hyp_in_perp` on a basis of `M^⊥`? Even simpler: `M = (M^⊥)^⊥` (`M_perp` has dim `≤ 5`)!
      -- Wait: `M` is contained in `A`; take `M_rad = M ∩ M^⊥`: let `N` be complement of `M` in `A`, pick a basis `S` of `N`
      -- or directly take `S := {vBas i, x} ∪ (basis of a complement of U)` of size `≤ 5`!
      obtain ⟨C, hC⟩ := Submodule.exists_isCompl U
      have hC_dim : Module.finrank K C = a₀ - r := by
        have h1 := Submodule.finrank_add_eq_of_isCompl hC; rw [hU_dim, Module.finrank_fin_fun] at h1; omega
      -- Wait: `U` is a subspace of codimension `a₀ - r ≤ 3`, so `U = ⋂_{j < a₀ - r} ker (perpLin w_j)` by nondegeneracy!
      -- Build `S : Finset A` of size `≤ 5` such that `S^⊥ ⊆ M`!
      let bC := Module.finBasis K C
      have hS_ex : ∃ (S : Finset A), S.card ≤ 5 ∧ ∀ w : A, (∀ s ∈ S, H s w = 0) → w ∈ M := by
        -- For each `j : Fin (finrank K C)`, define `ψ_j : A →ₗ[K] K` vanishing on `U` and evaluating `bC`-coord on `C`,
        -- and represent `ψ_j = perpLin s_j` by nondegeneracy of `H`!
        let projC : A →ₗ[K] C := Submodule.projectionOnto C U hC.symm
        have hrepr : ∀ φ : Module.Dual K A, ∃ s : A, ∀ w : A, H s w = φ w := fun φ => by
          -- `s ↦ perpLin s` is `σ₀`-semilinear injective `A → Dual K A`, hence bijective by finite cardinality!
          let mp : A → Module.Dual K A := fun s => perpLin s
          have hinj : Function.Injective mp := fun s₁ s₂ h => sub_eq_zero.1 (hH.nondeg _ fun w => by
            rw [sub_eq_add_neg, hH.add_left, hH.neg_left]
            simpa [mp, perpLin, sub_eq_add_neg] using sub_eq_zero.2 (congrArg (fun f : Module.Dual K A => f w) h))
          haveI : Fintype K := Fintype.ofFinite K
          haveI : Fintype (Module.Dual K A) :=
            Fintype.ofInjective (fun f : Module.Dual K A => (f : A → K))
              (fun f g h => LinearMap.ext (congrFun h))
          have hcard : Nat.card A = Nat.card (Module.Dual K A) := by
            rw [Module.natCard_eq_pow_finrank (K := K) (V := A),
              Module.natCard_eq_pow_finrank (K := K) (V := Module.Dual K A),
              Subspace.dual_finrank_eq]
          obtain ⟨s, hs⟩ := ((Nat.bijective_iff_injective_and_card mp).2 ⟨hinj, hcard⟩).2 φ
          exact ⟨s, fun w => by
            have h := congrArg (fun f : Module.Dual K A => f w) hs
            simpa [mp, perpLin] using h⟩
        let sOf (j : Fin (Module.finrank K C)) : A :=
          (hrepr ((bC.coord j).comp projC)).choose
        have hsOf : ∀ j w, H (sOf j) w = bC.coord j (projC w) := fun j =>
          (hrepr ((bC.coord j).comp projC)).choose_spec
        let S : Finset A := insert (vBas i) (insert x (Finset.univ.image sOf))
        refine ⟨S, ?_, fun w hw => ?_⟩
        · calc S.card ≤ (insert x (Finset.univ.image sOf)).card + 1 := Finset.card_insert_le _ _
            _ ≤ (Finset.univ.image sOf).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ ≤ (Finset.univ : Finset (Fin (Module.finrank K C))).card + 2 := by
                have := Finset.card_image_le (f := sOf) (s := Finset.univ); omega
            _ ≤ 5 := by simp [hC_dim]; omega
        · refine ⟨⟨?_, hw (vBas i) (Finset.mem_insert_self _ _)⟩,
            hw x (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩
          have hpc0 : projC w = 0 := bC.ext_elem fun j => by
            have h1 : bC.coord j (projC w) = 0 := by
              rw [← hsOf j w]
              exact hw (sOf j) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
            simpa [Module.Basis.coord_apply] using h1
          exact (Submodule.ker_projectionOnto hC.symm) ▸ (show w ∈ LinearMap.ker projC from hpc0)
      obtain ⟨S, hScard, hSsub⟩ := hS_ex
      obtain ⟨e, f, heS, hfS, he_iso, hf_iso, hef1⟩ :=
        c2_herm_hyp_in_perp hdQ2 hf2 σ₀ hσ_symm hσ_ne H hH S (by omega : 2 * S.card + 3 ≤ a₀)
      have heM : e ∈ M := hSsub e heS
      have hfM : f ∈ M := hSsub f hfS
      have hx_fix : σ₀ (-H x x) = -H x x := by rw [map_neg, ← hH.herm_symm]
      obtain ⟨α, hα⟩ := (c2_herm_trace_surj hdQ2 hf2 σ₀ hσ_symm hσ_ne).1 _ hx_fix
      let u : A := x + e + α • f
      have huU : u ∉ U := fun hu_in => hxU (by
        have h1 : u - (e + α • f) ∈ U := U.sub_mem hu_in (U.add_mem heM.1.1 (U.smul_mem α hfM.1.1))
        simpa [u] using h1)
      have hu_nz : u ≠ 0 := fun h0 => huU (h0 ▸ U.zero_mem)
      have huP : H (vBas i) u = 0 := by
        simp only [u, hH.add_right, hH.smul_right, show H (vBas i) x = 0 from hxP,
          show H (vBas i) e = 0 from heM.1.2, show H (vBas i) f = 0 from hfM.1.2, mul_zero, add_zero]
      have hu_iso : H u u = 0 := by
        have hxe : H x e = 0 := heM.2
        have hxf : H x f = 0 := hfM.2
        have hex : H e x = 0 := by rw [hH.herm_symm, hxe, map_zero]
        have hfx : H f x = 0 := by rw [hH.herm_symm, hxf, map_zero]
        have hfe1 : H f e = 1 := by rw [hH.herm_symm, hef1, map_one]
        simp only [u, hH.add_left, hH.add_right, hH.smul_left, hH.smul_right,
          hxe, hxf, hex, hfx, he_iso, hf_iso, hef1, hfe1, mul_zero, mul_one, add_zero, zero_add]
        linear_combination hα
      exact ⟨i, u, ⟨hu_nz, hu_iso⟩, huU, hsum_mem_notU hviU (hvSA i) ⟨hu_nz, hu_iso⟩ huP huU⟩

/-- Analogous orthogonal-sum vector existence for nondegenerate quadratic spaces `(A, Q)` (`26 ≤ a₀`). -/
lemma c2_quad_exists_orth_in_compl {p dQ a₀ : ℕ} [hp : Fact p.Prime] (ha0 : 26 ≤ a₀)
    (Q : QuadraticForm (GaloisField p dQ) (Fin a₀ → GaloisField p dQ))
    (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate) :
    let K := GaloisField p dQ; let A := Fin a₀ → K
    let SA : Set A := {v | v ≠ 0 ∧ Q v = 0}
    (∀ v₁ ∈ SA, ∀ v₂ ∈ SA, ∃ u ∈ SA, (∀ c : K, u ≠ c • v₁) ∧
      (∀ c : K, c ≠ 0 → c • v₁ + u ∈ SA) ∧ (∀ c : K, c ≠ 0 → c • v₂ + u ∈ SA)) ∧
    (∀ {r : ℕ} (hr1 : 1 ≤ r) (hrlt : r < a₀) (vBas : Fin r → A),
      LinearIndependent K vBas → (∀ i, vBas i ∈ SA) →
      ∃ (i : Fin r) (u : A), u ∈ SA ∧ u ∉ Submodule.span K (Set.range vBas) ∧
        ∀ c : K, c ≠ 0 → c • vBas i + u ∈ SA) := by
  classical
  let K := GaloisField p dQ; let A := Fin a₀ → K
  let SA : Set A := {v | v ≠ 0 ∧ Q v = 0}
  let B : A →ₗ[K] (A →ₗ[K] K) := QuadraticMap.polarBilin Q
  have hB_eq : ∀ u v : A, B u v = Q (u + v) - Q u - Q v := fun u v => rfl
  have hB_nd : B.Nondegenerate := hQnd
  have hperp_dim : ∀ (W : Submodule K A) (v : A),
      Module.finrank K W - 1 ≤ Module.finrank K (W ⊓ LinearMap.ker (B v) : Submodule K A) := fun W v => by
    have h1 := LinearMap.finrank_range_add_finrank_ker (K := K) ((B v).comp W.subtype)
    have hrg : Module.finrank K (LinearMap.range ((B v).comp W.subtype)) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range ((B v).comp W.subtype))
      rwa [Module.finrank_self] at this
    have hker : Module.finrank K (LinearMap.ker ((B v).comp W.subtype)) =
        Module.finrank K (W ⊓ LinearMap.ker (B v) : Submodule K A) := by
      let e : LinearMap.ker ((B v).comp W.subtype) ≃ₗ[K] (W ⊓ LinearMap.ker (B v) : Submodule K A) :=
        { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
          invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact e.finrank_eq
    omega
  have hsum_mem : ∀ v u : A, v ∈ SA → u ∈ SA → B v u = 0 → (∀ c : K, u ≠ c • v) →
      ∀ c : K, c ≠ 0 → c • v + u ∈ SA := fun v u hv hu hvu hnot c _ => by
    refine ⟨fun h0 => hnot (-c) (by have := eq_neg_of_add_eq_zero_right h0; simpa [neg_smul] using this), ?_⟩
    have h1 : Q (c • v + u) = Q (c • v) + Q u + B (c • v) u := by rw [hB_eq]; ring
    rw [h1, QuadraticMap.map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, hv.2, hu.2, hvu]
    ring
  have hsum_mem_notU : ∀ {U : Submodule K A} {v u : A}, v ∈ U → v ∈ SA → u ∈ SA → B v u = 0 → u ∉ U →
      ∀ c : K, c ≠ 0 → c • v + u ∈ SA := fun {U} {v} {u} hvU hv hu hvu huU =>
    hsum_mem v u hv hu hvu (fun c hc => huU (hc ▸ U.smul_mem c hvU))
  constructor
  · intro v₁ hv₁ v₂ hv₂
    let P : Submodule K A := LinearMap.ker (B v₁) ⊓ LinearMap.ker (B v₂)
    have hP_dim : a₀ - 2 ≤ Module.finrank K P := by
      have h1 := hperp_dim ⊤ v₁
      rw [finrank_top, Module.finrank_fin_fun, top_inf_eq] at h1
      have h2 := hperp_dim (LinearMap.ker (B v₁)) v₂
      have hle : Module.finrank K (LinearMap.ker (B v₁)) ≤ a₀ :=
        (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
      change a₀ - 2 ≤ Module.finrank K
        (LinearMap.ker (B v₁) ⊓ LinearMap.ker (B v₂) : Submodule K A)
      omega
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (Submodule.span K ({v₁, v₂} : Set A))
    have hsp_le : Module.finrank K (Submodule.span K ({v₁, v₂} : Set A)) ≤ 2 := by
      have h1 := finrank_span_le_card (R := K) ({v₁, v₂} : Set A)
      exact h1.trans (by simp [Finset.card_le_two])
    let W := P ⊓ C
    have hW_dim : 3 ≤ Module.finrank K W := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq P C
      have hC_dim : a₀ - 2 ≤ Module.finrank K C := by
        have h2 := Submodule.finrank_add_eq_of_isCompl hC
        rw [Module.finrank_fin_fun] at h2; omega
      have hsup : Module.finrank K (P ⊔ C : Submodule K A) ≤ a₀ := (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
      change 3 ≤ Module.finrank K (P ⊓ C : Submodule K A)
      omega
    obtain ⟨u, huW, hu_nz, hu_sing⟩ := c2_quad_exists_singular_3d Q hW_dim
    have hu_n1 : ∀ c : K, u ≠ c • v₁ := fun c hc => hu_nz (by
      have : u ∈ Submodule.span K ({v₁, v₂} : Set A) ⊓ C :=
        ⟨hc ▸ Submodule.smul_mem _ c (Submodule.subset_span (by simp)), huW.2⟩
      rwa [hC.inf_eq_bot, Submodule.mem_bot] at this)
    have hu_n2 : ∀ c : K, u ≠ c • v₂ := fun c hc => hu_nz (by
      have : u ∈ Submodule.span K ({v₁, v₂} : Set A) ⊓ C :=
        ⟨hc ▸ Submodule.smul_mem _ c (Submodule.subset_span (by simp)), huW.2⟩
      rwa [hC.inf_eq_bot, Submodule.mem_bot] at this)
    exact ⟨u, ⟨hu_nz, hu_sing⟩, hu_n1,
      hsum_mem v₁ u hv₁ ⟨hu_nz, hu_sing⟩ huW.1.1 hu_n1,
      hsum_mem v₂ u hv₂ ⟨hu_nz, hu_sing⟩ huW.1.2 hu_n2⟩
  · intro r hr1 hrlt vBas hvInd hvSA
    let U : Submodule K A := Submodule.span K (Set.range vBas)
    have hU_dim : Module.finrank K U = r := by rw [finrank_span_eq_card hvInd, Fintype.card_fin]
    have hex_i : ∃ i : Fin r, ¬ (LinearMap.ker (B (vBas i)) ≤ U) := by
      by_cases hr_small : r ≤ a₀ - 2
      · refine ⟨⟨0, by omega⟩, fun hle => ?_⟩
        have h1 := hperp_dim ⊤ (vBas ⟨0, by omega⟩)
        rw [finrank_top, Module.finrank_fin_fun, top_inf_eq] at h1
        have h2 : Module.finrank K (LinearMap.ker (B (vBas ⟨0, by omega⟩))) ≤ r :=
          (Submodule.finrank_mono hle).trans_eq hU_dim
        omega
      · have hr_eq : r = a₀ - 1 := by omega
        let i0 : Fin r := ⟨0, by omega⟩; let i1 : Fin r := ⟨1, by omega⟩
        by_cases h0 : ¬ (LinearMap.ker (B (vBas i0)) ≤ U)
        · exact ⟨i0, h0⟩
        · push Not at h0
          refine ⟨i1, fun h1 => ?_⟩
          have hker_dim : ∀ i : Fin r, Module.finrank K (LinearMap.ker (B (vBas i))) = a₀ - 1 := fun i => by
            have hge := hperp_dim ⊤ (vBas i)
            rw [finrank_top, Module.finrank_fin_fun, top_inf_eq] at hge
            have hne : LinearMap.ker (B (vBas i)) ≠ ⊤ := fun htop => (hvSA i).1 (hB_nd.1 _ fun w => by
              have : w ∈ LinearMap.ker (B (vBas i)) := by rw [htop]; trivial
              exact this)
            have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.2 hne)
            rw [finrank_top, Module.finrank_fin_fun] at hlt; omega
          have heq0 : LinearMap.ker (B (vBas i0)) = U :=
            Submodule.eq_of_le_of_finrank_eq h0 (by rw [hker_dim i0, hU_dim, hr_eq])
          have heq1 : LinearMap.ker (B (vBas i1)) = U :=
            Submodule.eq_of_le_of_finrank_eq h1 (by rw [hker_dim i1, hU_dim, hr_eq])
          have hU_ne : U ≠ ⊤ := fun ht => by rw [ht, finrank_top, Module.finrank_fin_fun] at hU_dim; omega
          obtain ⟨w₀, hw₀⟩ : ∃ w₀ : A, w₀ ∉ U := by
            by_contra hall; push Not at hall; exact hU_ne (eq_top_iff.2 fun w _ => hall w)
          have hB0_nz : B (vBas i0) w₀ ≠ 0 := fun hz => hw₀ (heq0 ▸ hz)
          let lam : K := B (vBas i1) w₀ * (B (vBas i0) w₀)⁻¹
          have hcomb0 : vBas i1 - lam • vBas i0 = 0 := hB_nd.1 _ fun w => by
            have hspan_top : U ⊔ Submodule.span K {w₀} = ⊤ := by
              have hlt : U < U ⊔ Submodule.span K {w₀} := lt_of_le_of_ne le_sup_left fun heq =>
                hw₀ (heq ▸ (le_sup_right : Submodule.span K {w₀} ≤ U ⊔ Submodule.span K {w₀}) (Submodule.subset_span rfl))
              have hgt := Submodule.finrank_lt_finrank_of_lt hlt
              exact Submodule.eq_top_of_finrank_eq (le_antisymm
                ((Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])) (by rw [Module.finrank_fin_fun]; omega))
            have hw_mem : w ∈ U ⊔ Submodule.span K {w₀} := by rw [hspan_top]; trivial
            rcases Submodule.mem_sup.1 hw_mem with ⟨u, hu, z, hz, rfl⟩
            rcases Submodule.mem_span_singleton.1 hz with ⟨c, rfl⟩
            have hu0 : B (vBas i0) u = 0 := by
              have h : u ∈ LinearMap.ker (B (vBas i0)) := heq0.symm ▸ hu
              simpa [LinearMap.mem_ker] using h
            have hu1 : B (vBas i1) u = 0 := by
              have h : u ∈ LinearMap.ker (B (vBas i1)) := heq1.symm ▸ hu
              simpa [LinearMap.mem_ker] using h
            simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, map_add,
              hu0, hu1, zero_add, smul_eq_mul, lam]
            field_simp [hB0_nz]; ring
          have hdep := (Fintype.linearIndependent_iff.1 hvInd)
            (fun j => if j = i1 then 1 else if j = i0 then -lam else 0) (by
              have hi10 : i1 ≠ i0 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
              rw [Finset.sum_eq_add i1 i0 hi10 (fun j _ hj => by simp [hj.1, hj.2])
                (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
              simpa [hi10.symm, sub_eq_add_neg, neg_smul] using hcomb0) i1
          simp at hdep
    obtain ⟨i, hi_nle⟩ := hex_i
    have hviU : vBas i ∈ U := Submodule.subset_span ⟨i, rfl⟩
    by_cases hr_case : r ≤ a₀ - 4
    · obtain ⟨C, hC⟩ := Submodule.exists_isCompl U
      let W := LinearMap.ker (B (vBas i)) ⊓ C
      have hW_dim : 3 ≤ Module.finrank K W := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (B (vBas i))) C
        have hP := hperp_dim ⊤ (vBas i); rw [finrank_top, Module.finrank_fin_fun, top_inf_eq] at hP
        have hC_dim : Module.finrank K C = a₀ - r := by
          have h2 := Submodule.finrank_add_eq_of_isCompl hC
          rw [hU_dim, Module.finrank_fin_fun] at h2; omega
        have hsup : Module.finrank K (LinearMap.ker (B (vBas i)) ⊔ C : Submodule K A) ≤ a₀ :=
          (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
        change 3 ≤ Module.finrank K (LinearMap.ker (B (vBas i)) ⊓ C : Submodule K A)
        omega
      obtain ⟨u, huW, hu_nz, hu_sing⟩ := c2_quad_exists_singular_3d Q hW_dim
      have hu_nU : u ∉ U := fun huU => hu_nz (by
        have : u ∈ U ⊓ C := ⟨huU, huW.2⟩; rwa [hC.inf_eq_bot, Submodule.mem_bot] at this)
      exact ⟨i, u, ⟨hu_nz, hu_sing⟩, hu_nU, hsum_mem_notU hviU (hvSA i) ⟨hu_nz, hu_sing⟩ huW.1 hu_nU⟩
    · obtain ⟨x, hxP, hxU⟩ : ∃ x ∈ LinearMap.ker (B (vBas i)), x ∉ U := by
        by_contra hall; push Not at hall; exact hi_nle hall
      let M : Submodule K A := (U ⊓ LinearMap.ker (B (vBas i))) ⊓ LinearMap.ker (B x)
      obtain ⟨C, hC⟩ := Submodule.exists_isCompl U
      have hC_dim : Module.finrank K C = a₀ - r := by
        have h1 := Submodule.finrank_add_eq_of_isCompl hC; rw [hU_dim, Module.finrank_fin_fun] at h1; omega
      let bC := Module.finBasis K C
      have hS_ex : ∃ (S : Finset A), S.card ≤ 5 ∧ ∀ w : A, (∀ s ∈ S, B s w = 0) → w ∈ M := by
        let projC : A →ₗ[K] C := Submodule.projectionOnto C U hC.symm
        have hrepr : ∀ φ : Module.Dual K A, ∃ s : A, ∀ w : A, B s w = φ w := fun φ => by
          have hinj : Function.Injective (fun s : A => B s) := fun s₁ s₂ h => sub_eq_zero.1 (hB_nd.1 _ fun w => by
            rw [map_sub, LinearMap.sub_apply]; exact sub_eq_zero.2 (congrArg (fun f : Module.Dual K A => f w) h))
          haveI : Fintype K := Fintype.ofFinite K
          haveI : Fintype (Module.Dual K A) :=
            Fintype.ofInjective (fun f : Module.Dual K A => (f : A → K))
              (fun f g h => LinearMap.ext (congrFun h))
          have hcard : Fintype.card A = Fintype.card (Module.Dual K A) := by
            rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
              Module.natCard_eq_pow_finrank (K := K) (V := A),
              Module.natCard_eq_pow_finrank (K := K) (V := Module.Dual K A),
              Subspace.dual_finrank_eq]
          obtain ⟨s, hs⟩ := ((Fintype.bijective_iff_injective_and_card (fun s : A => B s)).2 ⟨hinj, hcard⟩).2 φ
          exact ⟨s, fun w => by
            have h := congrArg (fun f : Module.Dual K A => f w) hs
            simpa using h⟩
        let sOf (j : Fin (Module.finrank K C)) : A := (hrepr ((bC.coord j).comp projC)).choose
        have hsOf : ∀ j w, B (sOf j) w = bC.coord j (projC w) := fun j =>
          (hrepr ((bC.coord j).comp projC)).choose_spec
        let S : Finset A := insert (vBas i) (insert x (Finset.univ.image sOf))
        refine ⟨S, ?_, fun w hw => ?_⟩
        · calc S.card ≤ (insert x (Finset.univ.image sOf)).card + 1 := Finset.card_insert_le _ _
            _ ≤ (Finset.univ.image sOf).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ ≤ (Finset.univ : Finset (Fin (Module.finrank K C))).card + 2 := by
                have := Finset.card_image_le (f := sOf) (s := Finset.univ); omega
            _ ≤ 5 := by simp [hC_dim]; omega
        · refine ⟨⟨?_, hw (vBas i) (Finset.mem_insert_self _ _)⟩,
            hw x (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩
          have hpc0 : projC w = 0 := bC.ext_elem fun j => by
            have h1 : bC.coord j (projC w) = 0 := by
              rw [← hsOf j w]
              exact hw (sOf j) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
            simpa [Module.Basis.coord_apply] using h1
          exact (Submodule.ker_projectionOnto hC.symm) ▸ (show w ∈ LinearMap.ker projC from hpc0)
      obtain ⟨S, hScard, hSsub⟩ := hS_ex
      obtain ⟨e, f, heS, hfS, he_sing, hf_sing, hef1⟩ :=
        c2_quad_hyp_in_perp Q hQnd S (by omega : 2 * S.card + 3 ≤ a₀)
      have heM : e ∈ M := hSsub e heS
      have hfM : f ∈ M := hSsub f hfS
      let u : A := x + e - Q x • f
      have huU : u ∉ U := fun hu_in => hxU (by
        have h1 : u - (e - Q x • f) ∈ U := U.sub_mem hu_in (U.sub_mem heM.1.1 (U.smul_mem (Q x) hfM.1.1))
        simpa [u, sub_eq_add_neg, add_assoc] using h1)
      have hu_nz : u ≠ 0 := fun h0 => huU (h0 ▸ U.zero_mem)
      have huP : B (vBas i) u = 0 := by
        simp only [u, map_sub, map_add, map_smul, smul_eq_mul,
          show B (vBas i) x = 0 from hxP, show B (vBas i) e = 0 from heM.1.2,
          show B (vBas i) f = 0 from hfM.1.2, mul_zero, add_zero, sub_zero]
      have hu_sing : Q u = 0 := by
        have hxe : B x e = 0 := heM.2
        have hxf : B x f = 0 := hfM.2
        have h1 : Q (x + (e - Q x • f)) = Q x + Q (e - Q x • f) + B x (e - Q x • f) := by rw [hB_eq]; ring
        have h2 : Q (e + (-Q x) • f) = Q e + Q ((-Q x) • f) + B e ((-Q x) • f) := by rw [hB_eq]; ring
        have hu_r : u = x + (e - Q x • f) := by simp only [u]; abel
        have hBsub : B x (e - Q x • f) = B x e - B x (Q x • f) := map_sub (B x) e (Q x • f)
        have hBs : B x (Q x • f) = Q x * B x f := by rw [map_smul, smul_eq_mul]
        have hQef : Q (e - Q x • f) = - Q x := by
          rw [show e - Q x • f = e + (-Q x) • f by rw [neg_smul, sub_eq_add_neg], h2,
            QuadraticMap.map_smul, he_sing, hf_sing, map_smul, smul_eq_mul, hef1]
          ring
        rw [hu_r, h1, hBsub, hBs, hQef, hxe, hxf, mul_zero, sub_zero]
        ring
      exact ⟨i, u, ⟨hu_nz, hu_sing⟩, huU, hsum_mem_notU hviU (hvSA i) ⟨hu_nz, hu_sing⟩ huP huU⟩

/-! ### Section 4: Completeness of `c2RecoverSliceFQ` (Desarguesian spread recovery) -/

set_option maxHeartbeats 1000000 in
/-- Exact completeness of `c2RecoverSliceFQ`: recovers a `C2FQFieldData p dQ` passing
`c2FQCheckField`, together with a `ZMod p`-linear ring isomorphism `eF : (Fin dQ → ZMod p) ≃ K_Q`
and `bPts0` forming the `ZMod p`-basis `(eF (Pi.single j 1) • v₁) ⊗ w₀` of `src0 + (K_Q • v₁) ⊗ w₀`. -/
lemma c2RecoverSliceFQ_complete {n p e f₀ dQ a₀ b : ℕ} [hp : Fact p.Prime]
    (hp2 : 2 ≤ p) (hdQ : 1 ≤ dQ) (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    {τ : Fin n ≃ (letI := alg; TensorProduct (GaloisField p f₀)
      (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀))}
    {eV : (letI := alg; TensorProduct (GaloisField p f₀)
      (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀)) ≃ₗ[ZMod p] (Fin e → ZMod p)}
    {vecIdx : Fin n → Fin e → ZMod p} {idxVec : (Fin e → ZMod p) → Fin n}
    {src0 : Fin n}
    (hvec : ∀ x, vecIdx x = eV (τ x - τ src0))
    (hidx : ∀ v, idxVec v = τ.symm (τ src0 + eV.symm v))
    {orb3 : List (List (Fin 3 ↪ Fin n))} {r0 a0 : List (Fin n)} {thresh : ℕ}
    {SA : Set (Fin a₀ → GaloisField p dQ)} {w₀ : Fin b → GaloisField p f₀}
    (hSA_zero : (0 : Fin a₀ → GaloisField p dQ) ∉ SA) (hw₀ : w₀ ≠ 0)
    (ha0 : letI := alg; ∀ y : Fin n, y ∈ a0 ↔ ∃ u : Fin a₀ → GaloisField p dQ, τ y - τ src0 = u ⊗ₜ[GaloisField p f₀] w₀)
    (hr0 : letI := alg; ∀ y : Fin n, y ∈ r0 ↔ ∃ u ∈ SA, τ y - τ src0 = u ⊗ₜ[GaloisField p f₀] w₀)
    {v₁ : Fin a₀ → GaloisField p dQ} (hv₁_SA : v₁ ∈ SA)
    (hsmall : letI := alg; ∀ u ∈ SA,
      let su := τ.symm (τ src0 + u ⊗ₜ[GaloisField p f₀] w₀)
      let line := (src0 :: (c2SmallOrbitUnion n orb3 src0 su thresh).filter fun z => a0.any (· == z)).eraseDups
      line.Nodup ∧ line.length = p ^ dQ ∧
      ∀ y : Fin n, y ∈ line ↔ ∃ c : GaloisField p dQ, τ y - τ src0 = (c • u) ⊗ₜ[GaloisField p f₀] w₀)
    (hex_u2 : ∃ u₂ ∈ SA, (∀ c : GaloisField p dQ, u₂ ≠ c • v₁) ∧
      ∀ c : GaloisField p dQ, c ≠ 0 → c • v₁ + u₂ ∈ SA) :
    letI := alg
    let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
    let s1 := τ.symm (τ src0 + v₁ ⊗ₜ[K_q] w₀)
    ∃ (F : C2FQFieldData p dQ) (bPts : List (Fin n)) (eF : (Fin dQ → ZMod p) ≃ K_Q),
      c2RecoverSliceFQ n p e dQ hp2 hdQ vecIdx idxVec orb3 src0 s1 r0 a0 thresh = some (F, bPts) ∧
      c2FQCheckField p dQ hdQ F = true ∧
      bPts.length = dQ ∧ bPts.getD 0 src0 = s1 ∧
      eF (fun _ => 0) = 0 ∧ eF F.oneVec = 1 ∧
      (∀ x y, eF (fun k => x k + y k) = eF x + eF y) ∧
      (∀ (c : ZMod p) x, eF (fun k => c * x k) = algebraMap (ZMod p) K_Q c * eF x) ∧
      (∀ x y, eF (c2FQMul F x y) = eF x * eF y) ∧
      (∀ j : Fin dQ, τ (bPts.getD j.1 src0) - τ src0 = (eF (Pi.single j 1) • v₁) ⊗ₜ[K_q] w₀) := by
  classical
  letI := alg
  let A := Fin a₀ → GaloisField p dQ; let B := Fin b → GaloisField p f₀
  let s1 := τ.symm (τ src0 + v₁ ⊗ₜ[GaloisField p f₀] w₀)
  have hv₁_nz : v₁ ≠ 0 := fun h0 => hSA_zero (h0 ▸ hv₁_SA)
  have hadd_idx : ∀ x y : Fin n, τ (idxVec (fun k => vecIdx x k + vecIdx y k)) - τ src0 =
      (τ x - τ src0) + (τ y - τ src0) := fun x y => by
    rw [hidx, Equiv.apply_symm_apply, add_sub_cancel_left]
    have hsum : (fun k => vecIdx x k + vecIdx y k) = eV ((τ x - τ src0) + (τ y - τ src0)) := by
      rw [map_add, ← hvec x, ← hvec y]; rfl
    rw [hsum, LinearEquiv.symm_apply_apply]
  -- `w1Pts = src0 + (GaloisField p dQ • v₁) ⊗ w₀`
  let w1Pts := (src0 :: (c2SmallOrbitUnion n orb3 src0 s1 thresh).filter fun u => a0.any (· == u)).eraseDups
  obtain ⟨hw1_nd, hw1_len, hw1_mem⟩ := hsmall v₁ hv₁_SA
  -- `bVecs` is a `ZMod p`-basis of `eV ((GaloisField p dQ • v₁) ⊗ w₀)` of length `dQ`, starting with `vecIdx s1`
  let restVecs := (w1Pts.filter fun u => u != src0 && u != s1).map vecIdx
  let bVecs := c2ExtractBasisZMod p e (vecIdx s1 :: restVecs)
  let lineMap : GaloisField p dQ →ₗ[ZMod p] (Fin e → ZMod p) :=
    { toFun := fun c => eV ((c • v₁) ⊗ₜ[GaloisField p f₀] w₀)
      map_add' := fun c₁ c₂ => by rw [add_smul, TensorProduct.add_tmul, map_add]
      map_smul' := fun r c => by
        have hsm : (r • c) • v₁ = r • (c • v₁) := smul_assoc r c v₁
        rw [hsm, ← TensorProduct.smul_tmul', map_smul, RingHom.id_apply] }
  have hline_inj : Function.Injective lineMap := fun c₁ c₂ h => by
    have h1 := eV.injective h
    have hsub : ((c₁ - c₂) • v₁) ⊗ₜ[GaloisField p f₀] w₀ = 0 := by rw [sub_smul, TensorProduct.sub_tmul, h1, sub_self]
    by_contra hne; exact c2_tmul_ne_zero (smul_ne_zero (sub_ne_zero.2 hne) hv₁_nz) hw₀ hsub
  have hvecs_span : Submodule.span (ZMod p) {v | v ∈ vecIdx s1 :: restVecs} = LinearMap.range lineMap := by
    refine le_antisymm (Submodule.span_le.2 fun v hv => ?_) (fun v hv => ?_)
    · rcases List.mem_cons.1 hv with rfl | hrest
      · exact ⟨1, by simp [lineMap, hvec, s1]⟩
      · rcases List.mem_map.1 hrest with ⟨u, hu, rfl⟩
        obtain ⟨c, hc⟩ := (hw1_mem u).1 (List.mem_filter.1 hu).1
        exact ⟨c, by simp [lineMap, hvec, hc]⟩
    · rcases hv with ⟨c, rfl⟩
      by_cases hc0 : c = 0
      · rw [hc0, map_zero]; exact Submodule.zero_mem _
      · by_cases hc1 : c = 1
        · rw [hc1]; exact Submodule.subset_span (by simp [lineMap, hvec, s1])
        · let u := τ.symm (τ src0 + (c • v₁) ⊗ₜ[GaloisField p f₀] w₀)
          have hu_w1 : u ∈ w1Pts := (hw1_mem u).2 ⟨c, by simp [u]⟩
          have hu_ne0 : u ≠ src0 := fun h0 => c2_tmul_ne_zero (smul_ne_zero hc0 hv₁_nz) hw₀ (by
            have := congrArg (fun q => τ q - τ src0) h0; simpa [u] using this)
          have hu_ne1 : u ≠ s1 := fun h1 => hc1 (hline_inj (by
            have := congrArg (fun q => eV (τ q - τ src0)) h1; simpa [lineMap, u, s1] using this))
          have hu_mem : lineMap c ∈ vecIdx s1 :: restVecs := List.mem_cons_of_mem _ (List.mem_map.2
            ⟨u, List.mem_filter.2 ⟨hu_w1, by simp [hu_ne0, hu_ne1]⟩, by simp [lineMap, hvec, u]⟩)
          exact Submodule.subset_span hu_mem
  have hvs1_nz : vecIdx s1 ≠ 0 := fun h0 => c2_tmul_ne_zero hv₁_nz hw₀ (by
    have h1 : eV (τ s1 - τ src0) = 0 := by rw [← hvec s1, h0]
    have h2 : τ s1 - τ src0 = v₁ ⊗ₜ[GaloisField p f₀] w₀ := by
      simp only [s1, Equiv.apply_symm_apply, add_sub_cancel_left]
    have h3 : τ s1 - τ src0 = 0 := eV.injective (h1.trans (map_zero eV).symm)
    rw [← h2]; exact h3)
  obtain ⟨hb_sub, hb_ind, hb_span, hb_len_raw, hb_head_fn⟩ := c2ExtractBasisZMod_spec (vecIdx s1 :: restVecs)
  have hb_head : bVecs.head? = some (vecIdx s1) := hb_head_fn (vecIdx s1) restVecs rfl hvs1_nz
  have hb_len : bVecs.length = dQ := by
    rw [hb_len_raw, hvecs_span, LinearMap.finrank_range_of_inj hline_inj]
    haveI : Fintype (GaloisField p dQ) := Fintype.ofFinite (GaloisField p dQ)
    have hcard := Module.natCard_eq_pow_finrank (K := ZMod p) (V := GaloisField p dQ)
    rw [GaloisField.card p dQ (by omega), Nat.card_eq_fintype_card, ZMod.card] at hcard
    exact (Nat.pow_right_injective hp.out.two_le hcard).symm
  -- Lift `bVecs` to `α : Fin dQ → GaloisField p dQ` (a `ZMod p`-basis of `GaloisField p dQ` with `α 0 = 1`)
  have hα_ex : ∀ j : Fin dQ, ∃ a : GaloisField p dQ, lineMap a = bVecs.getD j.1 0 := fun j => by
    have hj_lt : j.1 < bVecs.length := hb_len.symm ▸ j.2
    have hmem : bVecs[j.1]'hj_lt ∈ LinearMap.range lineMap := by
      rw [← hvecs_span, ← hb_span]; exact Submodule.subset_span (List.getElem_mem hj_lt)
    rcases hmem with ⟨a, ha⟩
    exact ⟨a, by rw [List.getD_eq_getElem _ _ hj_lt]; exact ha⟩
  let α : Fin dQ → GaloisField p dQ := fun j => (hα_ex j).choose
  have hα_spec : ∀ j : Fin dQ, lineMap (α j) = bVecs.getD j.1 0 := fun j => (hα_ex j).choose_spec
  have hα0 : α ⟨0, by omega⟩ = 1 := hline_inj (by
    rw [hα_spec]
    have h0 : bVecs.getD 0 0 = vecIdx s1 := by
      cases h : bVecs with
      | nil => simp [h] at hb_head
      | cons x xs => rw [h] at hb_head; simp [Option.some.inj hb_head]
    rw [h0, hvec s1]; simp [lineMap, s1])
  have hα_ind : LinearIndependent (ZMod p) α := by
    rw [Fintype.linearIndependent_iff]; intro cs hsum
    have h0 : ∑ j : Fin bVecs.length, cs ⟨j.1, hb_len ▸ j.2⟩ • bVecs[j.1]'j.2 = 0 := by
      have h1 : ∑ j : Fin dQ, cs j • lineMap (α j) = 0 := by
        simp only [← map_smul]
        rw [← map_sum, hsum, map_zero]
      rw [← h1]
      exact Finset.sum_equiv (finCongr hb_len) (fun _ => by simp) fun j _ => by
        simp only [hα_spec, List.getD_eq_getElem _ _ j.2]
        congr 1
        rw [List.getD_eq_getElem _ _ (by simpa [hb_len] using j.2)]
        rfl
    have hcs0 := (Fintype.linearIndependent_iff.1 hb_ind) _ h0
    intro j; exact hcs0 ⟨j.1, hb_len.symm ▸ j.2⟩
  have hα_top : Submodule.span (ZMod p) (Set.range α) = ⊤ := by
    haveI : Fintype (GaloisField p dQ) := Fintype.ofFinite (GaloisField p dQ)
    have hdimK : Module.finrank (ZMod p) (GaloisField p dQ) = dQ := by
      have hcard := Module.natCard_eq_pow_finrank (K := ZMod p) (V := GaloisField p dQ)
      rw [GaloisField.card p dQ (by omega), Nat.card_eq_fintype_card, ZMod.card] at hcard
      exact (Nat.pow_right_injective hp.out.two_le hcard).symm
    exact Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hα_ind, Fintype.card_fin, hdimK])
  let basα : Module.Basis (Fin dQ) (ZMod p) (GaloisField p dQ) := Module.Basis.mk hα_ind hα_top.ge
  let eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ := basα.equivFun.symm.toEquiv
  have heF_apply : ∀ cs : Fin dQ → ZMod p, eF cs = ∑ j : Fin dQ, algebraMap (ZMod p) (GaloisField p dQ) (cs j) * α j := fun cs => by
    change basα.equivFun.symm cs = _
    rw [Module.Basis.equivFun_symm_apply]
    exact Finset.sum_congr rfl fun j _ => by simp [basα, Module.Basis.coe_mk, Algebra.smul_def]
  have heF_single : ∀ j : Fin dQ, eF (Pi.single j 1) = α j := fun j => by
    rw [heF_apply, Finset.sum_eq_single j
      (fun k _ hk => by
        rw [Pi.single_eq_of_ne (M := fun _ : Fin dQ => ZMod p) hk, map_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, map_one, one_mul]
  have heF_0 : eF (fun _ => 0) = 0 := basα.equivFun.symm.map_zero
  have heF_add : ∀ x y, eF (fun k => x k + y k) = eF x + eF y := fun x y => basα.equivFun.symm.map_add x y
  have heF_smul : ∀ (c : ZMod p) x, eF (fun k => c * x k) = algebraMap (ZMod p) (GaloisField p dQ) c * eF x := fun c x => by
    change basα.equivFun.symm (c • x) = _; rw [map_smul, Algebra.smul_def]; rfl
  -- Check `u2?` returns `some u2`!
  let bPts := bVecs.map idxVec
  have hbPts_get : ∀ j : Fin dQ, τ (bPts.getD j.1 src0) - τ src0 = (α j • v₁) ⊗ₜ[GaloisField p f₀] w₀ := fun j => by
    have hj : j.1 < bVecs.length := hb_len.symm ▸ j.2
    rw [List.getD_eq_getElem _ _ (by simp [bPts, hj]), List.getElem_map, hidx, Equiv.apply_symm_apply,
      add_sub_cancel_left]
    have h1 := hα_spec j; rw [List.getD_eq_getElem _ _ hj] at h1
    rw [← h1]; exact eV.symm_apply_apply _
  have hu2_find : ∃ u2 : Fin n,
      (r0.find? fun u => !(w1Pts.any (· == u)) &&
        w1Pts.all fun b => b == src0 || r0.any (· == idxVec (fun k => vecIdx b k + vecIdx u k))) = some u2 := by
    obtain ⟨u₂, hu₂_SA, hu₂_not, hu₂_sum⟩ := hex_u2
    let pt2 := τ.symm (τ src0 + u₂ ⊗ₜ[GaloisField p f₀] w₀)
    have hpt2_r0 : pt2 ∈ r0 := (hr0 pt2).2 ⟨u₂, hu₂_SA, by simp [pt2]⟩
    have hpred : (!(w1Pts.any (· == pt2)) &&
        w1Pts.all fun b => b == src0 || r0.any (· == idxVec (fun k => vecIdx b k + vecIdx pt2 k))) = true := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
      refine ⟨Bool.eq_false_iff.2 fun h => ?_, fun b hb => ?_⟩
      · obtain ⟨y, hy, hye⟩ := List.any_eq_true.1 h
        rw [beq_iff_eq.1 hye] at hy
        obtain ⟨c, hc⟩ := (hw1_mem pt2).1 hy
        simp only [pt2, Equiv.apply_symm_apply, add_sub_cancel_left] at hc
        have hsub : (u₂ - c • v₁) ⊗ₜ[GaloisField p f₀] w₀ = 0 := by rw [TensorProduct.sub_tmul, hc, sub_self]
        exact hu₂_not c (sub_eq_zero.1 (by by_contra hne; exact c2_tmul_ne_zero hne hw₀ hsub))
      · by_cases hb0 : b = src0
        · exact Or.inl hb0
        · right
          obtain ⟨c, hc⟩ := (hw1_mem b).1 hb
          have hc_nz : c ≠ 0 := fun h0 => hb0 (τ.injective (sub_eq_zero.1 (by rw [hc, h0, zero_smul, TensorProduct.zero_tmul])))
          refine List.any_eq_true.2 ⟨idxVec (fun k => vecIdx b k + vecIdx pt2 k), ?_, beq_self_eq_true _⟩
          refine (hr0 _).2 ⟨c • v₁ + u₂, hu₂_sum c hc_nz, ?_⟩
          rw [hadd_idx, hc]; simp [pt2, TensorProduct.add_tmul]
    cases hf : r0.find? fun u => !(w1Pts.any (· == u)) &&
        w1Pts.all fun b => b == src0 || r0.any (· == idxVec (fun k => vecIdx b k + vecIdx u k)) with
    | none =>
      have h1 := List.find?_eq_none.1 hf pt2 hpt2_r0
      rw [hpred] at h1; exfalso; exact h1 rfl
    | some u2 => exact ⟨u2, rfl⟩
  obtain ⟨u2, hu2_eq⟩ := hu2_find
  have hu2_mem : u2 ∈ r0 := List.mem_of_find?_eq_some hu2_eq
  have hu2_spec := List.find?_some hu2_eq
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hu2_spec
  obtain ⟨v₂, hv₂_SA, hv₂_eq⟩ := (hr0 u2).1 hu2_mem
  have hv₂_nz : v₂ ≠ 0 := fun h0 => hSA_zero (h0 ▸ hv₂_SA)
  have hu2_pt : u2 = τ.symm (τ src0 + v₂ ⊗ₜ[GaloisField p f₀] w₀) := τ.injective (by simp [eq_add_of_sub_eq' hv₂_eq])
  have hv₁v₂_ind : ∀ c₁ c₂ : GaloisField p dQ, c₁ • v₁ + c₂ • v₂ = 0 → c₁ = 0 ∧ c₂ = 0 := fun c₁ c₂ h0 => by
    by_cases hc₂ : c₂ = 0
    · rw [hc₂, zero_smul, add_zero] at h0; exact ⟨(smul_eq_zero.1 h0).resolve_right hv₁_nz, hc₂⟩
    · exfalso
      have hv₂_sc : v₂ = (-c₂⁻¹ * c₁) • v₁ := by
        have h1 : c₂ • v₂ = -(c₁ • v₁) := eq_neg_of_add_eq_zero_right h0
        have h2 := congrArg (c₂⁻¹ • ·) h1; rw [inv_smul_smul₀ hc₂] at h2
        rw [h2, smul_neg, smul_smul, neg_mul, neg_smul]
      have hu2_in_w1 : u2 ∈ w1Pts := (hw1_mem u2).2 ⟨-c₂⁻¹ * c₁, by rw [hv₂_eq, hv₂_sc]⟩
      have h1 : w1Pts.any (· == u2) = true := List.any_eq_true.2 ⟨u2, hu2_in_w1, beq_self_eq_true _⟩
      rw [h1] at hu2_spec; exact Bool.false_ne_true hu2_spec.1.symm
  -- Check `c • v₁ + v₂ ∈ SA` for every `c ≠ 0` (from `hu2_spec.2`)!
  have hsum_SA : ∀ c : GaloisField p dQ, c ≠ 0 → c • v₁ + v₂ ∈ SA := fun c hc => by
    let b := τ.symm (τ src0 + (c • v₁) ⊗ₜ[GaloisField p f₀] w₀)
    have hb_w1 : b ∈ w1Pts := (hw1_mem b).2 ⟨c, by simp [b]⟩
    have hb_ne0 : b ≠ src0 := fun h0 => c2_tmul_ne_zero (smul_ne_zero hc hv₁_nz) hw₀ (by
      have := congrArg (fun q => τ q - τ src0) h0; simpa [b] using this)
    rcases hu2_spec.2 b hb_w1 with h0 | hany
    · exact absurd h0 hb_ne0
    · obtain ⟨z, hz_r0, hzeq⟩ := List.any_eq_true.1 hany
      rw [beq_iff_eq.1 hzeq] at hz_r0
      obtain ⟨u, hu_SA, hu_eq⟩ := (hr0 _).1 hz_r0
      rw [hadd_idx] at hu_eq
      have hdiff : (u - (c • v₁ + v₂)) ⊗ₜ[GaloisField p f₀] w₀ = 0 := by
        rw [TensorProduct.sub_tmul, TensorProduct.add_tmul, ← hu_eq, hv₂_eq]; simp [b]
      have hu_eq' : u = c • v₁ + v₂ := sub_eq_zero.1 (by by_contra hne; exact c2_tmul_ne_zero hne hw₀ hdiff)
      exact hu_eq' ▸ hu_SA
  -- `w2Pts` has length `p ^ dQ` and equals `src0 + (GaloisField p dQ • v₂) ⊗ w₀`
  let w2Pts := (src0 :: (c2SmallOrbitUnion n orb3 src0 u2 thresh).filter fun u => a0.any (· == u)).eraseDups
  obtain ⟨hw2_nd, hw2_len, hw2_mem⟩ := hu2_pt ▸ hsmall v₂ hv₂_SA
  -- For any `c ≠ 0`, `sumLine (c • v₁ ⊗ w₀)` equals `src0 + (GaloisField p dQ • (c • v₁ + v₂)) ⊗ w₀`
  let sumLine (bi : Fin n) : List (Fin n) :=
    let s := idxVec (fun k => vecIdx bi k + vecIdx u2 k)
    (src0 :: (c2SmallOrbitUnion n orb3 src0 s thresh).filter fun u => a0.any (· == u)).eraseDups
  have hsumLine_mem : ∀ (bi : Fin n) (c : GaloisField p dQ), c ≠ 0 → τ bi - τ src0 = (c • v₁) ⊗ₜ[GaloisField p f₀] w₀ →
      ∀ y : Fin n, y ∈ sumLine bi ↔ ∃ t : GaloisField p dQ, τ y - τ src0 = (t • (c • v₁ + v₂)) ⊗ₜ[GaloisField p f₀] w₀ := fun bi c hc hbi => by
    have hs_eq : idxVec (fun k => vecIdx bi k + vecIdx u2 k) =
        τ.symm (τ src0 + (c • v₁ + v₂) ⊗ₜ[GaloisField p f₀] w₀) := τ.injective (sub_left_inj.1 (by
      rw [hadd_idx, hbi, hv₂_eq, Equiv.apply_symm_apply, add_sub_cancel_left, TensorProduct.add_tmul]))
    simpa [sumLine, hs_eq] using (hsmall (c • v₁ + v₂) (hsum_SA c hc)).2.2
  -- Unique `phi` filter for every `x ∈ w1Pts`: `x ↔ (c • v₁) ⊗ w₀` maps to `y ↔ (c • v₂) ⊗ w₀`!
  have hphi_filter : ∀ (c : GaloisField p dQ),
      w2Pts.filter (fun y => (sumLine s1).any (· == idxVec (fun k => vecIdx (τ.symm (τ src0 + (c • v₁) ⊗ₜ[GaloisField p f₀] w₀)) k + vecIdx y k))) =
        [τ.symm (τ src0 + (c • v₂) ⊗ₜ[GaloisField p f₀] w₀)] := fun c => by
    let y0 := τ.symm (τ src0 + (c • v₂) ⊗ₜ[GaloisField p f₀] w₀)
    have hfl_nd : (w2Pts.filter fun y => (sumLine s1).any (· == idxVec (fun k => vecIdx (τ.symm (τ src0 + (c • v₁) ⊗ₜ[GaloisField p f₀] w₀)) k + vecIdx y k))).Nodup :=
      hw2_nd.filter _
    have hmem_iff : ∀ y : Fin n, y ∈ w2Pts.filter (fun y => (sumLine s1).any (· == idxVec (fun k => vecIdx (τ.symm (τ src0 + (c • v₁) ⊗ₜ[GaloisField p f₀] w₀)) k + vecIdx y k))) ↔ y = y0 := fun y => by
      rw [List.mem_filter, List.any_eq_true]
      constructor
      · rintro ⟨hy2, ⟨z, hz_sl, hzeq⟩⟩
        rw [beq_iff_eq.1 hzeq] at hz_sl
        obtain ⟨d, hd⟩ := (hw2_mem y).1 hy2
        obtain ⟨t, ht⟩ := (hsumLine_mem s1 1 one_ne_zero (by simp [s1]) _).1 hz_sl
        rw [hadd_idx, Equiv.apply_symm_apply, add_sub_cancel_left, hd] at ht
        have hdiff : ((c - t) • v₁ + (d - t) • v₂) ⊗ₜ[GaloisField p f₀] w₀ = 0 := by
          rw [TensorProduct.add_tmul, sub_smul, sub_smul, TensorProduct.sub_tmul, TensorProduct.sub_tmul]
          have h1 : (t • ((1 : GaloisField p dQ) • v₁ + v₂)) ⊗ₜ[GaloisField p f₀] w₀ = (t • v₁) ⊗ₜ[GaloisField p f₀] w₀ + (t • v₂) ⊗ₜ[GaloisField p f₀] w₀ := by
            rw [one_smul, smul_add, TensorProduct.add_tmul]
          rw [h1] at ht
          have := sub_eq_zero.2 ht; abel_nf at this ⊢; exact this
        have hlin : (c - t) • v₁ + (d - t) • v₂ = 0 := by
          by_contra hne; exact c2_tmul_ne_zero hne hw₀ hdiff
        obtain ⟨hct, hdt⟩ := hv₁v₂_ind _ _ hlin
        have hdc : d = c := (sub_eq_zero.1 hdt).trans (sub_eq_zero.1 hct).symm
        apply τ.injective
        simp only [y0, Equiv.apply_symm_apply]
        rw [← hdc]
        exact eq_add_of_sub_eq' hd
      · rintro rfl
        refine ⟨(hw2_mem y0).2 ⟨c, by simp [y0]⟩, ⟨_, (hsumLine_mem s1 1 one_ne_zero (by simp [s1]) _).2 ⟨c, ?_⟩, beq_self_eq_true _⟩⟩
        rw [hadd_idx]; simp [y0, one_smul, smul_add, TensorProduct.add_tmul]
    cases hfl : w2Pts.filter (fun y => (sumLine s1).any (· == idxVec (fun k => vecIdx (τ.symm (τ src0 + (c • v₁) ⊗ₜ[GaloisField p f₀] w₀)) k + vecIdx y k))) with
    | nil => exact absurd ((hmem_iff y0).2 rfl) (by simp [hfl])
    | cons a rest =>
      have ha : a = y0 := (hmem_iff a).1 (by rw [hfl]; simp)
      subst ha
      cases rest with
      | nil => rfl
      | cons b _ =>
        exfalso
        have hb : b = y0 := (hmem_iff b).1 (by rw [hfl]; simp)
        rw [hfl, hb] at hfl_nd; simp at hfl_nd
  -- Check `phiMap` length and values: `phi (bPts[j]) = src0 + (α j • v₂) ⊗ w₀`
  let phiMap : List (Fin n × Fin n) := w1Pts.filterMap fun x =>
    match w2Pts.filter fun y => (sumLine s1).any (· == idxVec (fun k => vecIdx x k + vecIdx y k)) with
    | [y] => some (x, y)
    | _ => none
  have hphiMap_len : phiMap.length = w1Pts.length := by
    have haux : ∀ l : List (Fin n), (∀ x ∈ l, x ∈ w1Pts) →
        (l.filterMap fun x => match w2Pts.filter fun y => (sumLine s1).any (· == idxVec (fun k => vecIdx x k + vecIdx y k)) with
          | [y] => some (x, y) | _ => none).length = l.length := fun l => by
      induction l with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro hl
        obtain ⟨c, hc⟩ := (hw1_mem x).1 (hl x List.mem_cons_self)
        have hx_eq : x = τ.symm (τ src0 + (c • v₁) ⊗ₜ[GaloisField p f₀] w₀) := τ.injective (by simp [eq_add_of_sub_eq' hc])
        simp only [List.filterMap_cons, hx_eq, hphi_filter c, List.length_cons]
        exact congrArg (· + 1) (ih fun z hz => hl z (List.mem_cons_of_mem _ hz))
    exact haux w1Pts fun _ h => h
  have hphi_val : ∀ (c : GaloisField p dQ),
      ((phiMap.find? fun pr => pr.1 == τ.symm (τ src0 + (c • v₁) ⊗ₜ[GaloisField p f₀] w₀)).map Prod.snd).getD src0 =
        τ.symm (τ src0 + (c • v₂) ⊗ₜ[GaloisField p f₀] w₀) := fun c => by
    let x0 := τ.symm (τ src0 + (c • v₁) ⊗ₜ[GaloisField p f₀] w₀)
    let y0 := τ.symm (τ src0 + (c • v₂) ⊗ₜ[GaloisField p f₀] w₀)
    have hmem : (x0, y0) ∈ phiMap := List.mem_filterMap.2 ⟨x0, (hw1_mem x0).2 ⟨c, by simp [x0]⟩, by
      simp [x0, y0, hphi_filter c]⟩
    cases hf : phiMap.find? fun pr => pr.1 == x0 with
    | none =>
      have := List.find?_eq_none.1 hf (x0, y0) hmem; simp at this
    | some pr =>
      have hpr_mem := List.mem_of_find?_eq_some hf
      have hpr_eq : pr.1 = x0 := by
        have h := List.find?_some (p := fun pr => pr.1 == x0) (a := pr) hf
        simpa using h
      rcases List.mem_filterMap.1 hpr_mem with ⟨x', hx', hstep⟩
      obtain ⟨c', hc'⟩ := (hw1_mem x').1 hx'
      have hx'_eq : x' = τ.symm (τ src0 + (c' • v₁) ⊗ₜ[GaloisField p f₀] w₀) := τ.injective (by simp [eq_add_of_sub_eq' hc'])
      rw [hx'_eq, hphi_filter c'] at hstep
      obtain rfl := Option.some.inj hstep
      have hcc' : c' = c := hline_inj (by
        have := congrArg (fun q => eV (τ q - τ src0)) hpr_eq; simpa [lineMap, x0] using this)
      simp [y0, hcc']
  -- Check `mulRows?`: for each `(i, j)`, the filter yields `[τ.symm (τ src0 + ((α i * α j) • v₁) ⊗ w₀)]`,
  -- whose coordinates in `bVecs` equal `eF.symm (α i * α j)`!
  let tblFn (i j : Fin dQ) : Fin dQ → ZMod p := eF.symm (α i * α j)
  have hmul_filter : ∀ i j : Fin dQ,
      let li := (bPts.map sumLine).getD i.1 []
      let phij := ((phiMap.find? fun pr => pr.1 == bPts.getD j.1 src0).map Prod.snd).getD src0
      w1Pts.filter (fun z => li.any (· == idxVec (fun k => vecIdx z k + vecIdx phij k))) =
        [τ.symm (τ src0 + ((α i * α j) • v₁) ⊗ₜ[GaloisField p f₀] w₀)] := fun i j => by
    have hi_lt : i.1 < bPts.length := by simp [bPts, hb_len]
    have hli : (bPts.map sumLine).getD i.1 [] = sumLine (bPts.getD i.1 src0) := by
      rw [List.getD_eq_getElem _ _ (by simp [hi_lt]), List.getElem_map, List.getD_eq_getElem _ _ hi_lt]
    have hbj_eq : bPts.getD j.1 src0 = τ.symm (τ src0 + (α j • v₁) ⊗ₜ[GaloisField p f₀] w₀) :=
      τ.injective (by
        rw [Equiv.apply_symm_apply]
        exact eq_add_of_sub_eq' (hbPts_get j))
    have hphij : ((phiMap.find? fun pr => pr.1 == bPts.getD j.1 src0).map Prod.snd).getD src0 =
        τ.symm (τ src0 + (α j • v₂) ⊗ₜ[GaloisField p f₀] w₀) := by rw [hbj_eq]; exact hphi_val (α j)
    have hαi_nz : α i ≠ 0 := hα_ind.ne_zero i
    let z0 := τ.symm (τ src0 + ((α i * α j) • v₁) ⊗ₜ[GaloisField p f₀] w₀)
    rw [hli, hphij]
    have hfl_nd : (w1Pts.filter fun z => (sumLine (bPts.getD i.1 src0)).any
        (· == idxVec (fun k => vecIdx z k + vecIdx (τ.symm (τ src0 + (α j • v₂) ⊗ₜ[GaloisField p f₀] w₀)) k))).Nodup :=
      hw1_nd.filter _
    have hmem_iff : ∀ z : Fin n, z ∈ w1Pts.filter (fun z => (sumLine (bPts.getD i.1 src0)).any
        (· == idxVec (fun k => vecIdx z k + vecIdx (τ.symm (τ src0 + (α j • v₂) ⊗ₜ[GaloisField p f₀] w₀)) k))) ↔ z = z0 := fun z => by
      rw [List.mem_filter, List.any_eq_true]
      constructor
      · rintro ⟨hz1, ⟨y, hy_sl, hyeq⟩⟩
        rw [beq_iff_eq.1 hyeq] at hy_sl
        obtain ⟨γ, hγ⟩ := (hw1_mem z).1 hz1
        obtain ⟨t, ht⟩ := (hsumLine_mem (bPts.getD i.1 src0) (α i) hαi_nz (hbPts_get i) _).1 hy_sl
        rw [hadd_idx, hγ, Equiv.apply_symm_apply, add_sub_cancel_left] at ht
        have hdiff : ((γ - t * α i) • v₁ + (α j - t) • v₂) ⊗ₜ[GaloisField p f₀] w₀ = 0 := by
          rw [TensorProduct.add_tmul, sub_smul, sub_smul, TensorProduct.sub_tmul, TensorProduct.sub_tmul]
          have h1 : (t • (α i • v₁ + v₂)) ⊗ₜ[GaloisField p f₀] w₀ = ((t * α i) • v₁) ⊗ₜ[GaloisField p f₀] w₀ + (t • v₂) ⊗ₜ[GaloisField p f₀] w₀ := by
            rw [smul_add, smul_smul, TensorProduct.add_tmul]
          rw [h1] at ht
          have := sub_eq_zero.2 ht; abel_nf at this ⊢; exact this
        obtain ⟨h1, h2⟩ := hv₁v₂_ind _ _ (by by_contra hne; exact c2_tmul_ne_zero hne hw₀ hdiff)
        have ht_eq : t = α j := (sub_eq_zero.1 h2).symm
        have hγ_eq : γ = α i * α j := by rw [sub_eq_zero.1 h1, ht_eq, mul_comm]
        apply τ.injective
        simp only [z0, Equiv.apply_symm_apply]
        rw [← hγ_eq]
        exact eq_add_of_sub_eq' hγ
      · rintro rfl
        refine ⟨(hw1_mem z0).2 ⟨α i * α j, by simp [z0]⟩,
          ⟨_, (hsumLine_mem (bPts.getD i.1 src0) (α i) hαi_nz (hbPts_get i) _).2 ⟨α j, ?_⟩, beq_self_eq_true _⟩⟩
        rw [hadd_idx]; simp [z0, smul_add, smul_smul, mul_comm (α j) (α i), TensorProduct.add_tmul]
    let l := w1Pts.filter fun z => (sumLine (bPts.getD i.1 src0)).any
        (· == idxVec (fun k => vecIdx z k + vecIdx (τ.symm (τ src0 + (α j • v₂) ⊗ₜ[GaloisField p f₀] w₀)) k))
    have hmem_l : z0 ∈ l := (hmem_iff z0).2 rfl
    have hsub_l : ∀ z ∈ l, z = z0 := fun z hz => (hmem_iff z).1 hz
    have hnd_l : l.Nodup := hfl_nd
    change l = [z0]
    cases h : l with
    | nil =>
      rw [h] at hmem_l
      cases hmem_l
    | cons a t =>
      rw [h] at hsub_l hnd_l
      have ha : a = z0 := hsub_l a List.mem_cons_self
      subst ha
      cases t with
      | nil => rfl
      | cons b t' =>
        exfalso
        have hb : b = z0 := hsub_l b (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [hb] at hnd_l
        simp at hnd_l
  have hbVecs_lin : ∀ cs : Fin bVecs.length → ZMod p,
      (fun col => ∑ k : Fin bVecs.length, cs k * (bVecs.getD k.1 0) col) = 0 → cs = 0 := fun cs h0 => by
    exact funext fun k => (Fintype.linearIndependent_iff.1 hb_ind) cs (funext fun col => by
      have hc := congrFun h0 col
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, List.getD_eq_getElem?_getD] using hc) k
  have hcoords_mul : ∀ i j : Fin dQ,
      (c2CoordsInBasisZMod p e bVecs (vecIdx (τ.symm (τ src0 + ((α i * α j) • v₁) ⊗ₜ[GaloisField p f₀] w₀)))).map
        (fun cs k => cs.getD k.1 0) = some (tblFn i j) := fun i j => by
    have hin : ∃ cs : Fin bVecs.length → ZMod p,
        vecIdx (τ.symm (τ src0 + ((α i * α j) • v₁) ⊗ₜ[GaloisField p f₀] w₀)) =
          fun col => ∑ k : Fin bVecs.length, cs k * (bVecs.getD k.1 0) col := by
      refine ⟨fun k => tblFn i j ⟨k.1, hb_len ▸ k.2⟩, ?_⟩
      have hexp : α i * α j = ∑ k : Fin dQ, tblFn i j k • α k := by
        have h1 := heF_apply (tblFn i j)
        simp only [tblFn, eF.apply_symm_apply] at h1
        rw [h1]; exact Finset.sum_congr rfl fun k _ => (Algebra.smul_def _ _).symm
      have hvec_eq : vecIdx (τ.symm (τ src0 + ((α i * α j) • v₁) ⊗ₜ[GaloisField p f₀] w₀)) = lineMap (α i * α j) := by
        simp [hvec, lineMap]
      rw [hvec_eq, hexp, map_sum]
      funext col; simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
      exact (Finset.sum_equiv (finCongr hb_len) (fun _ => by simp) fun k _ => by
        rw [hα_spec]
        rfl).symm
    obtain ⟨csL, hcsL⟩ := Option.isSome_iff_exists.1 ((c2CoordsInBasisZMod_spec bVecs hbVecs_lin _).2 hin)
    rw [hcsL]; simp only [Option.map_some, Option.some.injEq]
    obtain ⟨hcs_len, hcs_eq⟩ := (c2CoordsInBasisZMod_spec bVecs hbVecs_lin _).1 csL hcsL
    obtain ⟨cs0, hcs0⟩ := hin
    have hdiff : (fun col => ∑ k : Fin bVecs.length,
        (csL.getD k.1 0 - tblFn i j ⟨k.1, hb_len ▸ k.2⟩) * (bVecs.getD k.1 0) col) = 0 := funext fun col => by
      change (∑ k : Fin bVecs.length,
        (csL.getD k.1 0 - tblFn i j ⟨k.1, hb_len ▸ k.2⟩) * (bVecs.getD k.1 0) col) = 0
      have h1 := congrFun hcs_eq col
      have h2fun : vecIdx (τ.symm (τ src0 + ((α i * α j) • v₁) ⊗ₜ[GaloisField p f₀] w₀)) =
          fun col => ∑ k : Fin bVecs.length, tblFn i j ⟨k.1, hb_len ▸ k.2⟩ * (bVecs.getD k.1 0) col := by
        have hexp : α i * α j = ∑ k : Fin dQ, tblFn i j k • α k := by
          have h3 := heF_apply (tblFn i j)
          simp only [tblFn, eF.apply_symm_apply] at h3
          rw [h3]; exact Finset.sum_congr rfl fun k _ => (Algebra.smul_def _ _).symm
        have hvec_eq : vecIdx (τ.symm (τ src0 + ((α i * α j) • v₁) ⊗ₜ[GaloisField p f₀] w₀)) = lineMap (α i * α j) := by
          simp [hvec, lineMap]
        rw [hvec_eq, hexp, map_sum]
        funext c
        simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
        exact (Finset.sum_equiv (finCongr hb_len) (fun _ => by simp) fun k _ => by
          rw [hα_spec]
          rfl).symm
      have h2 := congrFun h2fun col
      calc ∑ k : Fin bVecs.length, (csL.getD k.1 0 - tblFn i j ⟨k.1, hb_len ▸ k.2⟩) * (bVecs.getD k.1 0) col
          = (∑ k : Fin bVecs.length, csL.getD k.1 0 * (bVecs.getD k.1 0) col) -
              ∑ k : Fin bVecs.length, tblFn i j ⟨k.1, hb_len ▸ k.2⟩ * (bVecs.getD k.1 0) col := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by
          change (∑ k : Fin bVecs.length, csL.getD k.1 0 * (bVecs.getD k.1 (fun x => 0)) col) -
            ∑ k : Fin bVecs.length, tblFn i j ⟨k.1, hb_len ▸ k.2⟩ * (bVecs.getD k.1 0) col = 0
          rw [← h1, ← h2, sub_self]
    have hzero := hbVecs_lin _ hdiff
    funext k; exact sub_eq_zero.1 (congrFun hzero ⟨k.1, hb_len.symm ▸ k.2⟩)
  -- Build `F` and verify `c2RecoverSliceFQ = some (F, bPts)` and `c2FQCheckField = true`!
  let F : C2FQFieldData p dQ :=
    { mulTable := tblFn
      oneVec := fun k => if k.1 == 0 then 1 else 0 }
  have hF_one : eF F.oneVec = 1 := by
    have h1 : F.oneVec = Pi.single ⟨0, by omega⟩ (1 : ZMod p) := funext fun k => by
      simp only [F, Pi.single_apply]; by_cases hk : k.1 = 0
      · have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk; simp [hkeq]
      · have hkne : k ≠ ⟨0, by omega⟩ := fun h => hk (congrArg Fin.val h); simp [hk, hkne]
    rw [h1, heF_single, hα0]
  have hF_tbl : ∀ i j : Fin dQ, eF (F.mulTable i j) = eF (Pi.single i 1) * eF (Pi.single j 1) := fun i j => by
    simp [F, tblFn, heF_single]
  have hF_mul : ∀ x y : Fin dQ → ZMod p, eF (c2FQMul F x y) = eF x * eF y := fun x y => by
    have heSum : ∀ (s : Finset (Fin dQ)) (g : Fin dQ → Fin dQ → ZMod p),
        eF (fun k => ∑ i ∈ s, g i k) = ∑ i ∈ s, eF (g i) := fun s g => by
      induction s using Finset.induction_on with
      | empty => simp [heF_0]
      | insert a s ha ih =>
        rw [show (fun k => ∑ i ∈ insert a s, g i k) = (fun k => g a k + ∑ i ∈ s, g i k) from
          funext fun k => Finset.sum_insert ha, heF_add, ih, Finset.sum_insert ha]
    unfold c2FQMul
    rw [heSum Finset.univ]
    calc ∑ i : Fin dQ, eF (fun k => ∑ j : Fin dQ, x i * y j * F.mulTable i j k)
        = ∑ i : Fin dQ, ∑ j : Fin dQ, algebraMap (ZMod p) (GaloisField p dQ) (x i * y j) * (α i * α j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [heSum Finset.univ]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [heF_smul (x i * y j) (F.mulTable i j), hF_tbl, heF_single, heF_single]
      _ = (∑ i : Fin dQ, algebraMap (ZMod p) (GaloisField p dQ) (x i) * α i) *
          (∑ j : Fin dQ, algebraMap (ZMod p) (GaloisField p dQ) (y j) * α j) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
      _ = eF x * eF y := by rw [heF_apply, heF_apply]
  have hchk : c2FQCheckField p dQ hdQ F = true :=
    c2FQCheckField_complete hdQ F eF heF_0 hF_one heF_add heF_smul hF_mul hF_tbl
  have hmapM_eq : (List.finRange dQ).mapM (fun i =>
      let li := (bPts.map sumLine).getD i.1 []
      (List.finRange dQ).mapM fun j =>
        let phij := ((phiMap.find? fun pr => pr.1 == bPts.getD j.1 src0).map Prod.snd).getD src0
        match w1Pts.filter fun z => li.any (· == idxVec (fun k => vecIdx z k + vecIdx phij k)) with
        | [z] => (c2CoordsInBasisZMod p e bVecs (vecIdx z)).map fun cs k => cs.getD k.1 0
        | _ => none) = some ((List.finRange dQ).map fun i => (List.finRange dQ).map fun j => tblFn i j) := by
    have hinner : ∀ i : Fin dQ,
        ((List.finRange dQ).mapM fun j =>
          let phij := ((phiMap.find? fun pr => pr.1 == bPts.getD j.1 src0).map Prod.snd).getD src0
          match w1Pts.filter fun z => ((bPts.map sumLine).getD i.1 []).any (· == idxVec (fun k => vecIdx z k + vecIdx phij k)) with
          | [z] => (c2CoordsInBasisZMod p e bVecs (vecIdx z)).map fun cs k => cs.getD k.1 0
          | _ => none) = some ((List.finRange dQ).map fun j => tblFn i j) := fun i => by
      have hcongr : ∀ l : List (Fin dQ),
          (l.mapM fun j =>
            let phij := ((phiMap.find? fun pr => pr.1 == bPts.getD j.1 src0).map Prod.snd).getD src0
            match w1Pts.filter fun z => ((bPts.map sumLine).getD i.1 []).any (· == idxVec (fun k => vecIdx z k + vecIdx phij k)) with
            | [z] => (c2CoordsInBasisZMod p e bVecs (vecIdx z)).map fun cs k => cs.getD k.1 0
            | _ => none) = some (l.map fun j => tblFn i j) := fun l => by
        induction l with
        | nil => rfl
        | cons j js ih =>
          simp only [List.mapM_cons, hmul_filter i j, hcoords_mul i j, ih]
          simp
      exact hcongr (List.finRange dQ)
    have houter : ∀ l : List (Fin dQ),
        (l.mapM fun i =>
          let li := (bPts.map sumLine).getD i.1 []
          (List.finRange dQ).mapM fun j =>
            let phij := ((phiMap.find? fun pr => pr.1 == bPts.getD j.1 src0).map Prod.snd).getD src0
            match w1Pts.filter fun z => li.any (· == idxVec (fun k => vecIdx z k + vecIdx phij k)) with
            | [z] => (c2CoordsInBasisZMod p e bVecs (vecIdx z)).map fun cs k => cs.getD k.1 0
            | _ => none) = some (l.map fun i => (List.finRange dQ).map fun j => tblFn i j) := fun l => by
      induction l with
      | nil => rfl
      | cons i is ih =>
        simp only [List.mapM_cons, hinner i, ih]
        simp
    exact houter (List.finRange dQ)
  refine ⟨F, bPts, eF, ?_, hchk, by simp [bPts, hb_len], ?_, heF_0, hF_one, heF_add, heF_smul, hF_mul, fun j => ?_⟩
  · unfold c2RecoverSliceFQ
    change (if w1Pts.length != p ^ dQ then none else _) = some (F, bPts)
    rw [hw1_len, bne_self_eq_false, if_neg Bool.false_ne_true]
    change (if bVecs.length == dQ then _ else none) = some (F, bPts)
    rw [hb_len, beq_self_eq_true, if_pos rfl]
    change (match r0.find? _ with | none => none | some u2 => _) = some (F, bPts)
    rw [hu2_eq]
    change (if w2Pts.length != p ^ dQ then none else _) = some (F, bPts)
    rw [hw2_len, bne_self_eq_false, if_neg Bool.false_ne_true]
    change (if (w1Pts.filterMap (fun x =>
        match w2Pts.filter (fun y => (sumLine s1).any (· == idxVec (fun k => vecIdx x k + vecIdx y k))) with
        | [y] => some (x, y)
        | _ => none)).length != p ^ dQ then none else _) = some (F, bPts)
    have hphi_len : (w1Pts.filterMap (fun x =>
        match w2Pts.filter (fun y => (sumLine s1).any (· == idxVec (fun k => vecIdx x k + vecIdx y k))) with
        | [y] => some (x, y)
        | _ => none)).length = p ^ dQ := hphiMap_len.trans hw1_len
    rw [hphi_len, bne_self_eq_false, if_neg Bool.false_ne_true]
    change (match List.mapM (m := Option) (fun i =>
        let li := (bPts.map sumLine).getD i.1 []
        List.mapM (m := Option) (fun j =>
          let phij := ((phiMap.find? fun pr => pr.1 == bPts.getD j.1 src0).map Prod.snd).getD src0
          match w1Pts.filter fun z => li.any (· == idxVec (fun k => vecIdx z k + vecIdx phij k)) with
          | [z] => (c2CoordsInBasisZMod p e bVecs (vecIdx z)).map fun (cs : List (ZMod p)) (k : Fin dQ) => cs.getD k.1 0
          | _ => none) (List.finRange dQ)) (List.finRange dQ) with | none => none | some tbl => _) = some (F, bPts)
    rw [hmapM_eq]
    dsimp only
    have hF_eq : ({ mulTable := fun i j => (((List.finRange dQ).map fun i => (List.finRange dQ).map fun j => tblFn i j).getD i.1 []).getD j.1 (fun _ => 0)
                    oneVec := fun k => if k.1 == 0 then 1 else 0 } : C2FQFieldData p dQ) = F := by
      congr 1; funext i j
      simp [List.getD_eq_getElem, List.getElem_map, List.getElem_finRange]
    rw [hF_eq, hchk]; rfl
  · have h0 := hbPts_get ⟨0, by omega⟩
    rw [hα0, one_smul] at h0
    apply τ.injective
    simp only [s1, Equiv.apply_symm_apply]
    exact eq_add_of_sub_eq' h0
  · rw [heF_single]; exact hbPts_get j

end

end GaloisGroups.E2E.Primitive.PhaseC_HA
