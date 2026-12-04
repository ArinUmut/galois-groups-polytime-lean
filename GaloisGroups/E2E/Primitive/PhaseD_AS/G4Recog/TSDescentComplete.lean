import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.TSDescentCore
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.NondegRed

/-!
# Abstract Polar Grassmannian Step & Full Descent Completeness (`TS_k → S`)
(`GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.TSDescentComplete`)

Completes the abstract polar Grassmannian descent over any `PolarTSCtx K V`:
1. `polarGrassStep_complete_ctx`: descends `TS_j → TS_{j-1}` (`2 ≤ j ≤ k`) with `4 ≤ m' < m`,
   collinearity `adj'`, and `psiTop'(H) = {U ∈ TS_k : H ≤ U}`.
2. `polarGrassStep_stop_ctx`: stops cleanly at `j = 1` (`TS_1 = S`).
3. `polarGrassDescent_complete_ctx`: full descent from `TS_k` terminates on `S` with exact
   point-subset family `B_pts(P) = {U ∈ TS_k : P ≤ U}` and `isIncInjectiveB B_pts = true`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization

noncomputable section G4TSDescentComplete

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Nontrivial V] (ctx : PolarTSCtx K V)

/-! ## 1. One-Step Descent (`2 ≤ j ≤ k`) -/

/-- Exact one-step descent of `polarGrassStep` from `TSOf ctx j` to `TSOf ctx (j - 1)`
(`2 ≤ j ≤ k`, `24 ≤ dim V`, `3 * k + 6 ≤ dim V`). -/
theorem polarGrassStep_complete_ctx {n m k j : ℕ} (hj2 : 2 ≤ j) (hjk : j ≤ k)
    (hd24 : 24 ≤ Module.finrank K V) (h3k6 : 3 * k + 6 ≤ Module.finrank K V)
    (eK : Fin n ≃ {U : SubspaceK K V k // U ∈ TSOf ctx k})
    (eJ : Fin m ≃ {X : SubspaceK K V j // X ∈ TSOf ctx j})
    (adj : Fin m → Fin m → Bool)
    (hadj : ∀ x y : Fin m, adj x y = true ↔ IsCollinearTS ctx (eJ x).1 (eJ y).1)
    (psiTop : Fin m → List (Fin n))
    (hpsi : ∀ (x : Fin m) (u : Fin n), u ∈ psiTop x ↔ (eJ x).1.1 ≤ (eK u).1.1) :
    ∃ (m' : ℕ) (adj' : Fin m' → Fin m' → Bool) (psiTop' : Fin m' → List (Fin n))
      (eJ' : Fin m' ≃ {H : SubspaceK K V (j - 1) // H ∈ TSOf ctx (j - 1)}),
      polarGrassStep adj psiTop = some ⟨m', adj', psiTop'⟩ ∧
      4 ≤ m' ∧ m' < m ∧
      (∀ x y : Fin m', adj' x y = true ↔ IsCollinearTS ctx (eJ' x).1 (eJ' y).1) ∧
      (∀ (x : Fin m') (u : Fin n), u ∈ psiTop' x ↔ (eJ' x).1.1 ≤ (eK u).1.1) := by
  classical
  have h3j6 : 3 * j + 6 ≤ Module.finrank K V := by omega
  have hmem_can : ∀ {α : ℕ} (L : List (Fin α)) (z : Fin α), z ∈ canonFinList L ↔ z ∈ L := fun L z => by
    have := congrArg (z ∈ ·) (canonFinList_toFinset L); simpa [List.mem_toFinset] using this
  let edges := (List.finRange m).flatMap fun u =>
    ((List.finRange m).filter fun w => adj u w).map fun w => (u, w)
  have hedges_iff : ∀ e : Fin m × Fin m, e ∈ edges ↔ adj e.1 e.2 = true := fun ⟨u, w⟩ => by
    simp [edges]
  obtain ⟨H0, hH0, -⟩ := exists_ts_sup ctx (r := j - 1) (by omega) (j - 1) (⊥ : Submodule K V)
    (fun x hx => by rw [(Submodule.mem_bot K).1 hx]; exact ctx.isSing_zero)
    (fun a ha b hb => by rw [(Submodule.mem_bot K).1 ha, (Submodule.mem_bot K).1 hb]; exact ctx.perp_zero_right 0)
    (by simp)
  obtain ⟨U0, W0, hcol0, -⟩ := exists_collinear_edge_with_inter ctx (by omega) (by omega) H0 hH0
  have hedges_ne : edges.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff_exists_mem]
    exact ⟨(eJ.symm U0, eJ.symm W0), (hedges_iff _).2 ((hadj _ _).2 (by simpa using hcol0))⟩
  have hall_some : (edges.all fun e => (starLocalOfEdge adj e.1 e.2).isSome) = true := by
    rw [List.all_eq_true]; intro e he
    obtain ⟨s1, st', hloc, -, -⟩ := starLocalOfEdge_complete_ctx ctx hj2 hd24 h3j6 eJ adj hadj ((hedges_iff e).1 he)
    rw [hloc]; rfl
  let starOf (H : {H : SubspaceK K V (j - 1) // H ∈ TSOf ctx (j - 1)}) : List (Fin m) :=
    canonFinList ((List.finRange m).filter fun x => decide (H.1.1 ≤ (eJ x).1.1))
  have hstarOf_inj : Function.Injective starOf := by
    intro H₁ H₂ heq
    obtain ⟨U, W, _, hinf⟩ := exists_collinear_edge_with_inter ctx (by omega) (by omega) H₂.1 H₂.2
    have hU2 : eJ.symm U ∈ starOf H₂ := by simp [starOf, hmem_can, ← hinf]
    have hW2 : eJ.symm W ∈ starOf H₂ := by simp [starOf, hmem_can, ← hinf]
    rw [← heq] at hU2 hW2
    simp only [starOf, hmem_can, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
      Equiv.apply_symm_apply] at hU2 hW2
    exact Subtype.ext (Subtype.ext (Submodule.eq_of_le_of_finrank_eq (hinf ▸ le_inf hU2 hW2) (H₁.1.2.trans H₂.1.2.symm)))
  let stars := (edges.filterMap fun e => starFullOfEdge adj e.1 e.2).eraseDups
  have hstars_nodup : stars.Nodup := nodup_eraseDups_g5 _
  have hstars_iff : ∀ L : List (Fin m), L ∈ stars ↔
      ∃ H : {H : SubspaceK K V (j - 1) // H ∈ TSOf ctx (j - 1)}, L = starOf H := by
    intro L
    rw [show L ∈ stars ↔ L ∈ edges.filterMap (fun e => starFullOfEdge adj e.1 e.2) from List.mem_eraseDups,
      List.mem_filterMap]
    constructor
    · rintro ⟨⟨u, w⟩, he, hsf⟩
      have huw := (hedges_iff (u, w)).1 he
      obtain ⟨S, hsf_eq, hS_can, hS_iff⟩ := starFullOfEdge_complete_ctx ctx hj2 hd24 h3j6 eJ adj hadj huw
      rw [hsf_eq, Option.some.injEq] at hsf
      let H : {H : SubspaceK K V (j - 1) // H ∈ TSOf ctx (j - 1)} :=
        ⟨⟨(eJ u).1.1 ⊓ (eJ w).1.1, finrank_inf_of_collinear ctx ((hadj u w).1 huw)⟩,
         fun v hv => (eJ u).2.1 v hv.1, fun a ha b hb => (eJ u).2.2 a ha.1 b hb.1⟩
      refine ⟨H, ?_⟩
      rw [← hsf, hS_can]; apply (canonFinList_eq_iff _ _).2; ext x
      simp [List.mem_toFinset, hS_iff, H]
    · rintro ⟨H, rfl⟩
      obtain ⟨U, W, hcol, hinf⟩ := exists_collinear_edge_with_inter ctx (by omega) (by omega) H.1 H.2
      let u := eJ.symm U; let w := eJ.symm W
      have huw : adj u w = true := (hadj u w).2 (by simpa [u, w] using hcol)
      obtain ⟨S, hsf_eq, hS_can, hS_iff⟩ := starFullOfEdge_complete_ctx ctx hj2 hd24 h3j6 eJ adj hadj huw
      refine ⟨(u, w), (hedges_iff (u, w)).2 huw, ?_⟩
      rw [hsf_eq]; congr 1
      rw [hS_can]; apply (canonFinList_eq_iff _ _).2; ext x
      simp [List.mem_toFinset, hS_iff, u, w, hinf]
  have hstar_mem : ∀ H, starOf H ∈ stars := fun H => (hstars_iff (starOf H)).2 ⟨H, rfl⟩
  let eJ' : Fin stars.length ≃ {H : SubspaceK K V (j - 1) // H ∈ TSOf ctx (j - 1)} :=
    { toFun := fun i => Classical.choose ((hstars_iff (stars.get i)).1 (List.get_mem stars i))
      invFun := fun H => ⟨stars.idxOf (starOf H), List.idxOf_lt_length_of_mem (hstar_mem H)⟩
      left_inv := fun i => Fin.ext (by
        have hspec := Classical.choose_spec ((hstars_iff (stars.get i)).1 (List.get_mem stars i))
        change stars.idxOf (starOf _) = i.1
        rw [← hspec]; exact List.Nodup.idxOf_getElem hstars_nodup i.1 i.2)
      right_inv := fun H => by
        apply hstarOf_inj
        have hspec := Classical.choose_spec ((hstars_iff (stars.get ⟨stars.idxOf (starOf H), List.idxOf_lt_length_of_mem (hstar_mem H)⟩)).1 (List.get_mem stars _))
        rw [← hspec]; exact List.getElem_idxOf _ }
  have hstars_get : ∀ i : Fin stars.length, stars.get i = starOf (eJ' i) := fun i =>
    Classical.choose_spec ((hstars_iff (stars.get i)).1 (List.get_mem stars i))
  have : Finite (SubspaceK K V (j - 1)) := ts_finite_subspaces (K := K) (V := V) (j - 1)
  have : Finite (SubspaceK K V j) := ts_finite_subspaces (K := K) (V := V) j
  -- Prove `4 ≤ stars.length`:
  have h4_le : 4 ≤ stars.length := by
    have hcard_eq : stars.length = Nat.card {H : SubspaceK K V (j - 1) // H ∈ TSOf ctx (j - 1)} := by
      rw [← Nat.card_congr eJ', Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hcard_eq]
    obtain ⟨U1, W1, _, hinf1⟩ := exists_collinear_edge_with_inter ctx (by omega) (by omega) H0 hH0
    let bU : Module.Basis (Fin j) K U1.1.1 := (Module.finBasis K U1.1.1).reindex (finCongr U1.1.2)
    let kerOf (P : ℙ K (Fin j → K)) : {H : SubspaceK K V (j - 1) // H ∈ TSOf ctx (j - 1)} :=
      let φ : U1.1.1 →ₗ[K] K :=
        { toFun := fun v => ∑ i : Fin j, P.rep i * bU.repr v i
          map_add' := fun a b => by simp [map_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c a => by simp [map_smul, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm] }
      have hsurj : Function.Surjective φ := by
        obtain ⟨i0, hi0⟩ : ∃ i0 : Fin j, P.rep i0 ≠ 0 := by
          by_contra h; push Not at h; exact P.rep_ne_zero (funext h)
        intro c; refine ⟨(c * (P.rep i0)⁻¹) • bU i0, ?_⟩
        simp [φ, bU.repr_self, Finsupp.single_apply, mul_assoc, inv_mul_cancel₀ hi0]
      have hker_dim : Module.finrank K ((LinearMap.ker φ).map U1.1.1.subtype) = j - 1 := by
        rw [← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective U1.1.1.subtype Subtype.val_injective _)]
        have hrk := LinearMap.finrank_range_add_finrank_ker φ
        rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self, U1.1.2] at hrk; omega
      ⟨⟨(LinearMap.ker φ).map U1.1.1.subtype, hker_dim⟩,
       fun v hv => by obtain ⟨x, -, rfl⟩ := hv; exact U1.2.1 x.1 x.2,
       fun a ha b hb => by obtain ⟨xa, -, rfl⟩ := ha; obtain ⟨xb, -, rfl⟩ := hb; exact U1.2.2 xa.1 xa.2 xb.1 xb.2⟩
    have hker_inj : Function.Injective kerOf := by
      intro P₁ P₂ heq
      have hker_eq : ∀ v : U1.1.1, (∑ i, P₁.rep i * bU.repr v i = 0) ↔ (∑ i, P₂.rep i * bU.repr v i = 0) := fun v => by
        have h1 : v.1 ∈ (kerOf P₁).1.1 ↔ v.1 ∈ (kerOf P₂).1.1 := by rw [heq]
        simpa [kerOf] using h1
      obtain ⟨i0, hi0⟩ : ∃ i0 : Fin j, P₁.rep i0 ≠ 0 := by
        by_contra h; push Not at h; exact P₁.rep_ne_zero (funext h)
      have hi02 : P₂.rep i0 ≠ 0 := fun h0 => by
        have h1 := (hker_eq (bU i0)).2 (by simp [bU.repr_self, Finsupp.single_apply, h0])
        simp [bU.repr_self, Finsupp.single_apply] at h1; exact hi0 h1
      let c : Kˣ := Units.mk0 (P₁.rep i0 * (P₂.rep i0)⁻¹) (mul_ne_zero hi0 (inv_ne_zero hi02))
      rw [← Projectivization.mk_rep P₁, ← Projectivization.mk_rep P₂, Projectivization.mk_eq_mk_iff]
      refine ⟨c, funext fun i => ?_⟩
      let v : U1.1.1 := P₁.rep i0 • bU i - P₁.rep i • bU i0
      have hv1 : ∑ r, P₁.rep r * bU.repr v r = 0 := by
        simp only [v, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
          bU.repr_self, Finsupp.single_apply, mul_sub, Finset.sum_sub_distrib,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        ring
      have hv2 := (hker_eq v).1 hv1
      simp only [v, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
        bU.repr_self, Finsupp.single_apply, mul_sub, Finset.sum_sub_distrib,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hv2
      change (P₁.rep i0 * (P₂.rep i0)⁻¹) * P₂.rep i = P₁.rep i
      field_simp [hi02]; linear_combination hv2
    -- Plus one `(j - 1)`-space NOT contained in `U1`:
    have hnot_in : ∃ H_out : {H : SubspaceK K V (j - 1) // H ∈ TSOf ctx (j - 1)}, ¬ (H_out.1.1 ≤ U1.1.1) := by
      obtain ⟨w1, hw1W, hw1H, -⟩ := ts_exists_ext_vec (hinf1 ▸ inf_le_right) (by rw [W1.1.2, H0.2]; omega)
      have hw1U : w1 ∉ U1.1.1 := fun h => hw1H (hinf1 ▸ ⟨h, hw1W⟩)
      have hpos : 0 < Module.finrank K H0.1 := by rw [H0.2]; omega
      let bH := Module.finBasis K H0.1; let i0 : Fin (Module.finrank K H0.1) := ⟨0, hpos⟩
      let H' : Submodule K V := Submodule.span K ((fun i : {i : Fin (Module.finrank K H0.1) // i ≠ i0} => (bH i.1).1) '' Set.univ)
      have hH'le : H' ≤ H0.1 := Submodule.span_le.2 (by rintro _ ⟨i, -, rfl⟩; exact (bH i.1).2)
      have hnot : (bH i0).1 ∉ H' := by
        intro hm
        have hle_map : H' ≤ (Submodule.span K (bH '' {i | i ≠ i0})).map H0.1.subtype := by
          rw [Submodule.map_span]; apply Submodule.span_mono
          rintro _ ⟨i, -, rfl⟩; exact ⟨bH i.1, ⟨i.1, i.2, rfl⟩, rfl⟩
        obtain ⟨z, hz, hzeq⟩ := hle_map hm
        have h0 : bH.repr (bH i0) i0 = 0 := by
          rw [← Subtype.ext hzeq]
          refine Submodule.span_induction (p := fun y _ => bH.repr y i0 = 0) ?_ (by simp)
            (fun a b _ _ ha hb => by simp [ha, hb]) (fun c a _ ha => by simp [ha]) hz
          rintro _ ⟨i, hi, rfl⟩; have hne : i ≠ i0 := hi; simp [bH.repr_self, hne]
        rw [bH.repr_self, Finsupp.single_eq_same] at h0; exact one_ne_zero h0
      have hH'dim : Module.finrank K H' = j - 2 := by
        have hsup : H' ⊔ K ∙ (bH i0).1 = H0.1 := by
          refine le_antisymm (sup_le hH'le ((Submodule.span_singleton_le_iff_mem _ _).2 (bH i0).2)) ?_
          intro v hv
          have hv_eq : v = ∑ i, (bH.repr ⟨v, hv⟩ i) • (bH i).1 := by
            have h1 := congrArg H0.1.subtype (bH.sum_repr ⟨v, hv⟩)
            rw [map_sum] at h1; simpa [map_smul] using h1.symm
          rw [hv_eq]; refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
          by_cases hi : i = i0
          · subst hi; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
          · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨i, hi⟩, trivial, rfl⟩)
        have hd := ts_finrank_sup_span_singleton hnot; rw [hsup, H0.2] at hd; omega
      have hsubW : H' ⊔ K ∙ w1 ≤ W1.1.1 :=
        sup_le (le_trans hH'le (hinf1 ▸ inf_le_right)) ((Submodule.span_singleton_le_iff_mem _ _).2 hw1W)
      refine ⟨⟨⟨H' ⊔ K ∙ w1, by rw [ts_finrank_sup_span_singleton (fun h => hw1H (hH'le h)), hH'dim]; omega⟩,
        fun v hv => W1.2.1 v (hsubW hv), fun a ha b hb => W1.2.2 a (hsubW ha) b (hsubW hb)⟩,
        fun hle => hw1U (hle (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w1)))⟩
    obtain ⟨H_out, hH_out⟩ := hnot_in
    let _ : Fintype {H : SubspaceK K V (j - 1) // H ∈ TSOf ctx (j - 1)} := Fintype.ofFinite _
    let _ : Fintype (ℙ K (Fin j → K)) := Fintype.ofFinite _
    have hcard_PG : 3 ≤ Fintype.card (ℙ K (Fin j → K)) := by
      let p0 := Projectivization.mk K (Pi.single (M := fun _ : Fin j => K) ⟨0, by omega⟩ (1 : K))
        (fun h => one_ne_zero (by have h1 := congrFun h ⟨0, by omega⟩; simp only [Pi.single_eq_same, Pi.zero_apply] at h1; exact h1))
      let p1 := Projectivization.mk K (Pi.single (M := fun _ : Fin j => K) ⟨1, by omega⟩ (1 : K))
        (fun h => one_ne_zero (by have h1 := congrFun h ⟨1, by omega⟩; simp only [Pi.single_eq_same, Pi.zero_apply] at h1; exact h1))
      let p2 := Projectivization.mk K (Pi.single (M := fun _ : Fin j => K) ⟨0, by omega⟩ (1 : K) +
          Pi.single (M := fun _ : Fin j => K) ⟨1, by omega⟩ (1 : K))
        (fun h => one_ne_zero (by
          have hne01 : (⟨0, by omega⟩ : Fin j) ≠ ⟨1, by omega⟩ := fun heq => by
            have := congrArg Fin.val heq; dsimp only at this; omega
          have h1 := congrFun h ⟨0, by omega⟩
          simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne01, add_zero, Pi.zero_apply] at h1
          exact h1))
      have h01 : p0 ≠ p1 := fun h => by obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 h; have := congrFun hc ⟨0, by omega⟩; simp [Units.smul_def] at this
      have h02 : p0 ≠ p2 := fun h => by obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 h; have := congrFun hc ⟨1, by omega⟩; simp [Units.smul_def] at this
      have h12 : p1 ≠ p2 := fun h => by obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 h; have := congrFun hc ⟨0, by omega⟩; simp [Units.smul_def] at this
      have h3 : ({p0, p1, p2} : Finset (ℙ K (Fin j → K))).card ≤ Fintype.card (ℙ K (Fin j → K)) := Finset.card_le_univ _
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton] at h3
      exact h3
    have h_not_mem : H_out ∉ Finset.univ.image kerOf := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro P hP; apply hH_out; rw [← hP]; intro v hv; obtain ⟨x, -, rfl⟩ := hv; exact x.2
    have hcard_ins := Finset.card_le_univ (insert H_out (Finset.univ.image kerOf))
    rw [Finset.card_insert_of_notMem h_not_mem, Finset.card_image_of_injective _ hker_inj, Finset.card_univ] at hcard_ins
    rw [Nat.card_eq_fintype_card]; omega
  -- Prove `stars.length < m` via double-counting `(H, U)` with `H ≤ U` and `ctx.card_star_gt`!
  have hlt_m : stars.length < m := by
    let _ : Fintype {H : SubspaceK K V (j - 1) // H ∈ TSOf ctx (j - 1)} := Fintype.ofFinite _
    let _ : Fintype {U : SubspaceK K V j // U ∈ TSOf ctx j} := Fintype.ofFinite _
    let q := Fintype.card K
    let incSet := (Finset.univ : Finset ({H : SubspaceK K V (j - 1) // H ∈ TSOf ctx (j - 1)} ×
      {U : SubspaceK K V j // U ∈ TSOf ctx j})).filter fun p => p.1.1.1 ≤ p.2.1.1
    have hlo : Fintype.card {H : SubspaceK K V (j - 1) // H ∈ TSOf ctx (j - 1)} * (q ^ j + 1) ≤ incSet.card := by
      have hcard_inc : incSet.card = ∑ H : {H : SubspaceK K V (j - 1) // H ∈ TSOf ctx (j - 1)},
          ((Finset.univ : Finset {U : SubspaceK K V j // U ∈ TSOf ctx j}).filter fun U => H.1.1 ≤ U.1.1).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun H _ => by rw [Finset.card_filter]
      rw [hcard_inc, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun H _ => ?_
      have hgt := ctx.card_star_gt H.1.1 H.2.1 H.2.2 (by rw [H.1.2]; omega)
      have hj_eq : Module.finrank K H.1.1 + 1 = j := by rw [H.1.2]; omega
      let eStar : {U : SubspaceK K V (Module.finrank K H.1.1 + 1) //
          (∀ v ∈ U.1, ctx.isSing v) ∧ (∀ a ∈ U.1, ∀ b ∈ U.1, ctx.perp a b) ∧ H.1.1 ≤ U.1} ≃
          {U : {U : SubspaceK K V j // U ∈ TSOf ctx j} // H.1.1 ≤ U.1.1} :=
        { toFun := fun U => ⟨⟨⟨U.1.1, U.1.2.trans hj_eq⟩, U.2.1, U.2.2.1⟩, U.2.2.2⟩
          invFun := fun U => ⟨⟨U.1.1.1, U.1.1.2.trans hj_eq.symm⟩, U.1.2.1, U.1.2.2, U.2⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      have hcard_eq : Nat.card {U : SubspaceK K V (Module.finrank K H.1.1 + 1) //
          (∀ v ∈ U.1, ctx.isSing v) ∧ (∀ a ∈ U.1, ∀ b ∈ U.1, ctx.perp a b) ∧ H.1.1 ≤ U.1} =
          ((Finset.univ : Finset {U : SubspaceK K V j // U ∈ TSOf ctx j}).filter fun U => H.1.1 ≤ U.1.1).card := by
        rw [Nat.card_congr eStar, Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [hcard_eq, hj_eq] at hgt
      change q ^ j < _ at hgt; omega
    have hhi : incSet.card ≤ Fintype.card {U : SubspaceK K V j // U ∈ TSOf ctx j} * q ^ j := by
      have hcard_inc : incSet.card = ∑ U : {U : SubspaceK K V j // U ∈ TSOf ctx j},
          ((Finset.univ : Finset {H : SubspaceK K V (j - 1) // H ∈ TSOf ctx (j - 1)}).filter fun H => H.1.1 ≤ U.1.1).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type_right]
        exact Finset.sum_congr rfl fun U _ => by rw [Finset.card_filter]
      rw [hcard_inc, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun U _ => ?_
      let bU : Module.Basis (Fin j) K U.1.1 := (Module.finBasis K U.1.1).reindex (finCongr U.1.2)
      have hex_f : ∀ H : {H : {H : SubspaceK K V (j - 1) // H ∈ TSOf ctx (j - 1)} // H.1.1 ≤ U.1.1},
          ∃ f : U.1.1 →ₗ[K] K, f ≠ 0 ∧ H.1.1.1.comap U.1.1.subtype ≤ LinearMap.ker f := fun H => by
        let H_in := H.1.1.1.comap U.1.1.subtype
        have hH_dim : Module.finrank K H_in = j - 1 := by
          have hmap : H_in.map U.1.1.subtype = H.1.1.1 :=
            Submodule.map_comap_eq_self (by rw [Submodule.range_subtype]; exact H.2)
          rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective U.1.1.subtype Subtype.val_injective H_in), hmap, H.1.1.2]
        obtain ⟨C, hC⟩ := Submodule.exists_isCompl H_in
        have hCdim : Module.finrank K C = 1 := by
          have := Submodule.finrank_sup_add_finrank_inf_eq H_in C
          rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, add_zero, U.1.2, hH_dim] at this; omega
        let bC := Module.finBasis K C
        let φ : C →ₗ[K] K := bC.coord ⟨0, by omega⟩
        let f : U.1.1 →ₗ[K] K := (φ.comp (LinearMap.snd K H_in C)).comp (Submodule.prodEquivOfIsCompl H_in C hC).symm.toLinearMap
        refine ⟨f, fun hf0 => ?_, fun x hx => ?_⟩
        · have h1 := LinearMap.congr_fun hf0 (bC ⟨0, by omega⟩).1
          have hpair : Submodule.prodEquivOfIsCompl H_in C hC (0, bC ⟨0, by omega⟩) = (bC ⟨0, by omega⟩).1 := by simp
          change φ ((Submodule.prodEquivOfIsCompl H_in C hC).symm (bC ⟨0, by omega⟩).1).2 = 0 at h1
          rw [← hpair, LinearEquiv.symm_apply_apply] at h1; simp [φ] at h1
        · change φ ((Submodule.prodEquivOfIsCompl H_in C hC).symm x).2 = 0
          have hpair : Submodule.prodEquivOfIsCompl H_in C hC (⟨x, hx⟩, 0) = x := by simp
          rw [← hpair, LinearEquiv.symm_apply_apply]; simp
      let fOf H := Classical.choose (hex_f H)
      have hfOf_spec : ∀ H, fOf H ≠ 0 ∧ H.1.1.1.comap U.1.1.subtype ≤ LinearMap.ker (fOf H) := fun H => Classical.choose_spec (hex_f H)
      let toPG (H : {H : {H : SubspaceK K V (j - 1) // H ∈ TSOf ctx (j - 1)} // H.1.1 ≤ U.1.1}) : ℙ K (Fin j → K) :=
        Projectivization.mk K (fun i => fOf H (bU i)) (fun h0 => (hfOf_spec H).1 (by
          ext v; rw [← bU.sum_repr v, map_sum]; simp [map_smul, congrFun h0]))
      have htoPG_inj : Function.Injective toPG := fun H₁ H₂ heq => by
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 heq
        have hf_eq : ∀ v : U.1.1, (fOf H₂ v = 0) ↔ (fOf H₁ v = 0) := fun v => by
          rw [← bU.sum_repr v, map_sum, map_sum]
          have hsum : ∑ i, (bU.repr v i) • fOf H₁ (bU i) = (c : K) • ∑ i, (bU.repr v i) • fOf H₂ (bU i) := by
            rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            have hi : (c : K) * fOf H₂ (bU i) = fOf H₁ (bU i) := congrFun hc i
            simp only [smul_eq_mul, ← hi]; ring
          simp only [map_smul]; rw [hsum, smul_eq_zero]
          exact ⟨fun h => Or.inr h, fun h => h.resolve_left c.ne_zero⟩
        have hker_eq : ∀ H, H.1.1.1.comap U.1.1.subtype = LinearMap.ker (fOf H) := fun H => by
          have hsurj : Function.Surjective (fOf H) := by
            obtain ⟨x, hx⟩ : ∃ x, fOf H x ≠ 0 := by by_contra hall; push Not at hall; exact (hfOf_spec H).1 (LinearMap.ext hall)
            intro r; exact ⟨(r * (fOf H x)⁻¹) • x, by rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx, mul_one]⟩
          have hrk := LinearMap.finrank_range_add_finrank_ker (fOf H)
          rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self, U.1.2] at hrk
          have hH_dim : Module.finrank K (H.1.1.1.comap U.1.1.subtype) = j - 1 := by
            have hmap : (H.1.1.1.comap U.1.1.subtype).map U.1.1.subtype = H.1.1.1 :=
              Submodule.map_comap_eq_self (by rw [Submodule.range_subtype]; exact H.2)
            rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective U.1.1.subtype Subtype.val_injective _), hmap, H.1.1.2]
          exact Submodule.eq_of_le_of_finrank_eq (hfOf_spec H).2 (by omega)
        have hcomap_eq : H₁.1.1.1.comap U.1.1.subtype = H₂.1.1.1.comap U.1.1.subtype := by
          rw [hker_eq H₁, hker_eq H₂]; ext v; exact (hf_eq v).symm
        have h1 : (H₁.1.1.1.comap U.1.1.subtype).map U.1.1.subtype = H₁.1.1.1 :=
          Submodule.map_comap_eq_self (by rw [Submodule.range_subtype]; exact H₁.2)
        have h2 : (H₂.1.1.1.comap U.1.1.subtype).map U.1.1.subtype = H₂.1.1.1 :=
          Submodule.map_comap_eq_self (by rw [Submodule.range_subtype]; exact H₂.2)
        exact Subtype.ext (Subtype.ext (Subtype.ext (by rw [← h1, hcomap_eq, h2])))
      have hcard_le : ((Finset.univ : Finset {H : SubspaceK K V (j - 1) // H ∈ TSOf ctx (j - 1)}).filter fun H => H.1.1 ≤ U.1.1).card ≤
          Nat.card (ℙ K (Fin j → K)) := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact Nat.card_le_card_of_injective toPG htoPG_inj
      exact hcard_le.trans card_PG_le_pow
    have hmul := hlo.trans hhi
    have hcard_H : stars.length = Fintype.card {H : SubspaceK K V (j - 1) // H ∈ TSOf ctx (j - 1)} := by
      rw [← Fintype.card_fin stars.length]; exact Fintype.card_congr eJ'
    have hcard_U : m = Fintype.card {U : SubspaceK K V j // U ∈ TSOf ctx j} := by
      rw [← Fintype.card_fin m]; exact Fintype.card_congr eJ
    rw [← hcard_H, ← hcard_U] at hmul
    have hqpos : 0 < q ^ j := pow_pos Fintype.card_pos j
    exact lt_of_mul_lt_mul_right (show stars.length * q ^ j < m * q ^ j by nlinarith) (Nat.zero_le _)
  -- Characterize `adj'`, `psiTop'`, and `isDistinctCanon psiTop' = true`:
  let adj' : Fin stars.length → Fin stars.length → Bool := fun a b =>
    a != b && hasCommonFin (stars.get a) (stars.get b)
  let psiTop' : Fin stars.length → List (Fin n) := fun a =>
    canonFinList ((stars.get a).flatMap psiTop)
  have hadj'_iff : ∀ a b : Fin stars.length, adj' a b = true ↔ IsCollinearTS ctx (eJ' a).1 (eJ' b).1 := by
    intro a b
    simp only [adj', hasCommonFin, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, decide_eq_true_eq,
      hstars_get, starOf, hmem_can, List.mem_filter, List.mem_finRange, true_and]
    constructor
    · rintro ⟨hab, x, hxA, hxB⟩
      have hne : (eJ' a).1 ≠ (eJ' b).1 := fun h => hab (eJ'.injective (Subtype.ext h))
      have hsup_le : (eJ' a).1.1 ⊔ (eJ' b).1.1 ≤ (eJ x).1.1 := sup_le hxA hxB
      have hsup_gt : j - 1 < Module.finrank K ((eJ' a).1.1 ⊔ (eJ' b).1.1 : Submodule K V) := by
        by_contra hnot; push Not at hnot
        have hge : j - 1 ≤ Module.finrank K ((eJ' a).1.1 ⊔ (eJ' b).1.1 : Submodule K V) := by
          have h1 := Submodule.finrank_mono (le_sup_left : (eJ' a).1.1 ≤ (eJ' a).1.1 ⊔ (eJ' b).1.1)
          rw [(eJ' a).1.2] at h1; exact h1
        have h1 := Submodule.eq_of_le_of_finrank_eq (le_sup_left : (eJ' a).1.1 ≤ (eJ' a).1.1 ⊔ (eJ' b).1.1)
          (by rw [(eJ' a).1.2]; omega)
        have h2 := Submodule.eq_of_le_of_finrank_eq (le_sup_right : (eJ' b).1.1 ≤ (eJ' a).1.1 ⊔ (eJ' b).1.1)
          (by rw [(eJ' b).1.2]; omega)
        exact hne (Subtype.ext (h1.trans h2.symm))
      have hsup_le_dim := (Submodule.finrank_mono hsup_le).trans (eJ x).1.2.le
      exact ⟨hne, by omega, fun u hu v hv => (eJ x).2.2 u (hxA hu) v (hxB hv)⟩
    · rintro ⟨hne, hsup_dim, hperp⟩
      refine ⟨fun h => hne (by rw [h]), ?_⟩
      let X : {X : SubspaceK K V j // X ∈ TSOf ctx j} :=
        ⟨⟨(eJ' a).1.1 ⊔ (eJ' b).1.1, by omega⟩, ts_sup_isTS ctx (eJ' a).2.1 (eJ' a).2.2 (eJ' b).2.1 (eJ' b).2.2 hperp⟩
      exact ⟨eJ.symm X, by simp [X], by simp [X]⟩
  have hpsi'_iff : ∀ (a : Fin stars.length) (u : Fin n), u ∈ psiTop' a ↔ (eJ' a).1.1 ≤ (eK u).1.1 := by
    intro a u
    simp only [psiTop', hmem_can, List.mem_flatMap, hstars_get, starOf, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq, hpsi]
    constructor
    · rintro ⟨x, hxA, hxU⟩; exact hxA.trans hxU
    · intro hAU
      have hlt : Module.finrank K (eJ' a).1.1 < Module.finrank K (eK u).1.1 := by rw [(eJ' a).1.2, (eK u).1.2]; omega
      obtain ⟨v, hvU, hvA⟩ : ∃ v ∈ (eK u).1.1, v ∉ (eJ' a).1.1 := by
        by_contra hall; push Not at hall
        have := Submodule.finrank_mono (show (eK u).1.1 ≤ (eJ' a).1.1 from hall); omega
      have hsub : (eJ' a).1.1 ⊔ K ∙ v ≤ (eK u).1.1 := sup_le hAU ((Submodule.span_singleton_le_iff_mem _ _).2 hvU)
      let X : {X : SubspaceK K V j // X ∈ TSOf ctx j} :=
        ⟨⟨(eJ' a).1.1 ⊔ K ∙ v, by rw [ts_finrank_sup_span_singleton hvA, (eJ' a).1.2]; omega⟩,
         fun z hz => (eK u).2.1 z (hsub hz), fun p hp q hq => (eK u).2.2 p (hsub hp) q (hsub hq)⟩
      exact ⟨eJ.symm X, by simp [X], by simp [X, hsub]⟩
  have hdist : isDistinctCanon psiTop' = true := by
    simp only [isDistinctCanon, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
      beq_iff_eq, bne_iff_ne, ne_eq]
    intro a b
    by_cases hab : a = b
    · exact Or.inl hab
    · right; intro heq
      have hsub : (eJ' a).1.1 ≤ (eJ' b).1.1 := by
        intro v hv; by_contra hvB
        obtain ⟨U, hUs, hBU, hvU⟩ := exists_ts_sup_notMem ctx (k := k) (by omega) (k - (j - 1))
          (eJ' b).1.1 (eJ' b).2.1 (eJ' b).2.2 (by rw [(eJ' b).1.2]; omega) v hvB
        have hmemB : eK.symm ⟨U, hUs⟩ ∈ psiTop' b := (hpsi'_iff b _).2 (by simpa using hBU)
        rw [← heq] at hmemB
        exact hvU ((by simpa using (hpsi'_iff a _).1 hmemB : (eJ' a).1.1 ≤ U.1) hv)
      exact hab (eJ'.injective (Subtype.ext (Subtype.ext (Submodule.eq_of_le_of_finrank_eq hsub
        ((eJ' a).1.2.trans (eJ' b).1.2.symm)))))
  refine ⟨stars.length, adj', psiTop', eJ', ?_, h4_le, hlt_m, hadj'_iff, hpsi'_iff⟩
  unfold polarGrassStep
  change (if edges.isEmpty then none
    else if !(edges.all fun e => (starLocalOfEdge adj e.1 e.2).isSome) then none
    else if 4 ≤ stars.length ∧ stars.length < m then
      if isDistinctCanon psiTop' then
        some (⟨stars.length, adj', psiTop'⟩ : Σ m' : ℕ, (Fin m' → Fin m' → Bool) × (Fin m' → List (Fin n)))
      else none
    else none) = some (⟨stars.length, adj', psiTop'⟩ : Σ m' : ℕ, (Fin m' → Fin m' → Bool) × (Fin m' → List (Fin n)))
  simp [hedges_ne, hall_some, h4_le, hlt_m, hdist]

/-! ## 2. Termination at `j = 1` and Full Descent Completeness -/

/-- Termination at `j = 1` (`TS_1 = S`): `polarGrassStep` returns `none` because `Top' = ∅` and
`Star'` is a single connected non-clique component. -/
theorem polarGrassStep_stop_ctx {n m : ℕ} (hd24 : 24 ≤ Module.finrank K V)
    (e1 : Fin m ≃ {X : SubspaceK K V 1 // X ∈ TSOf ctx 1})
    (adj : Fin m → Fin m → Bool)
    (hadj : ∀ x y : Fin m, adj x y = true ↔ IsCollinearTS ctx (e1 x).1 (e1 y).1)
    (psiTop : Fin m → List (Fin n)) :
    polarGrassStep adj psiTop = none := by
  classical
  let H0 : SubspaceK K V 0 := ⟨⊥, finrank_bot K V⟩
  obtain ⟨U, W, hcolUW, -⟩ := exists_collinear_edge_with_inter ctx (j := 1) le_rfl (by omega) H0
    ⟨fun v hv => by rw [(Submodule.mem_bot K).1 hv]; exact ctx.isSing_zero,
     fun a ha b hb => by rw [(Submodule.mem_bot K).1 ha, (Submodule.mem_bot K).1 hb]; exact ctx.perp_zero_right 0⟩
  let u := e1.symm U; let w := e1.symm W
  have huw : adj u w = true := (hadj u w).2 (by simpa [u, w] using hcolUW)
  have hloc_none : starLocalOfEdge adj u w = none := by
    unfold starLocalOfEdge; rw [if_neg (by simp [huw])]
    set PiSub : Submodule K V := (e1 u).1.1 ⊔ (e1 w).1.1
    have hPdim : Module.finrank K PiSub = 2 := ((hadj u w).1 huw).2.1
    have hPiTS := ts_sup_isTS ctx (e1 u).2.1 (e1 u).2.2 (e1 w).2.1 (e1 w).2.2 ((hadj u w).1 huw).2.2
    let C := (List.finRange m).filter fun x => adj u x && adj w x
    let P := C.filter fun x => C.all fun y => (x == y) || adj x y
    let R := C.filter fun x => !decide (x ∈ P)
    have hC_iff : ∀ x : Fin m, x ∈ C ↔ IsCollinearTS ctx (e1 u).1 (e1 x).1 ∧ IsCollinearTS ctx (e1 w).1 (e1 x).1 := fun x => by
      simp only [C, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, hadj]
    have hmk1 : ∀ v : V, v ≠ 0 → ctx.isSing v → ∃ x : Fin m, (e1 x).1.1 = K ∙ v := fun v hv0 hvs =>
      ⟨e1.symm ⟨⟨K ∙ v, finrank_span_singleton hv0⟩,
        fun z hz => by obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz; exact ctx.isSing_smul c v hvs,
        fun a ha b hb => by
          obtain ⟨ca, rfl⟩ := Submodule.mem_span_singleton.1 ha
          obtain ⟨cb, rfl⟩ := Submodule.mem_span_singleton.1 hb
          rw [ctx.perp_comm]; exact ctx.perp_smul_right (cb • v) ca v
            ((ctx.perp_comm v (cb • v)).1 (ctx.perp_smul_right v cb v (ctx.perp_self_of_isSing v hvs)))⟩, by simp⟩
    have hcol1 : ∀ x y : Fin m, x ≠ y → (∀ a ∈ (e1 x).1.1, ∀ b ∈ (e1 y).1.1, ctx.perp a b) → adj x y = true := fun x y hxy hp =>
      (hadj x y).2 (ts_collinear_of_common_H ctx (H := ⊥) (finrank_bot K V)
        (fun h => hxy (e1.injective (Subtype.ext h))) bot_le bot_le hp).1
    have hP_iff : ∀ x : Fin m, x ∈ P ↔ x ∈ C ∧ (e1 x).1.1 ≤ PiSub := by
      intro x; simp only [P, List.mem_filter, List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨hxC, huniv⟩; refine ⟨hxC, ?_⟩; by_contra hnotP
        obtain ⟨vx, hvx, -, hXeq⟩ := ts_exists_ext_vec (bot_le : ⊥ ≤ (e1 x).1.1) (by rw [(e1 x).1.2, finrank_bot])
        rw [bot_sup_eq] at hXeq
        have hvxP : vx ∉ PiSub := fun hm => hnotP (hXeq ▸ (Submodule.span_singleton_le_iff_mem _ _).2 hm)
        have hPvx : ∀ p ∈ PiSub, ctx.perp p vx := fun p hp =>
          ts_perp_of_sup ctx (fun a ha => ((hC_iff x).1 hxC).1.2.2 a ha vx hvx)
            (fun b hb => ((hC_iff x).1 hxC).2.2.2 b hb vx hvx) p hp
        obtain ⟨vy, hvys, hvyP, hPvy, hnpxy⟩ :=
          ctx.exists_nonperp_sing_in_perp PiSub hPiTS.1 hPiTS.2 (by omega) vx ((e1 x).2.1 vx hvx) hvxP hPvx
        obtain ⟨y, hy⟩ := hmk1 vy (fun h0 => hvyP (h0 ▸ PiSub.zero_mem)) hvys
        have hyneU : y ≠ u := fun h => hvyP (Submodule.mem_sup_left (h ▸ (hy ▸ Submodule.mem_span_singleton_self vy)))
        have hyneW : y ≠ w := fun h => hvyP (Submodule.mem_sup_right (h ▸ (hy ▸ Submodule.mem_span_singleton_self vy)))
        have hyC : y ∈ C := (hC_iff y).2
          ⟨(hadj u y).1 (hcol1 u y hyneU.symm fun a ha b hb => by
            rw [hy] at hb; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
            exact ctx.perp_smul_right a c vy (hPvy a (Submodule.mem_sup_left ha))),
           (hadj w y).1 (hcol1 w y hyneW.symm fun a ha b hb => by
            rw [hy] at hb; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
            exact ctx.perp_smul_right a c vy (hPvy a (Submodule.mem_sup_right ha)))⟩
        rcases huniv y hyC with rfl | had
        · exact hnpxy ((e1 x).2.2 vx hvx vy (hy ▸ Submodule.mem_span_singleton_self vy))
        · exact hnpxy (((hadj x y).1 had).2.2 vx hvx vy (hy ▸ Submodule.mem_span_singleton_self vy))
      · rintro ⟨hxC, hxP⟩; refine ⟨hxC, fun y hyC => ?_⟩
        by_cases hxy : x = y
        · exact Or.inl hxy
        · right; apply hcol1 x y hxy; intro a ha b hb
          exact ts_perp_of_sup ctx (fun p hp => ((hC_iff y).1 hyC).1.2.2 p hp b hb)
            (fun q hq => ((hC_iff y).1 hyC).2.2.2 q hq b hb) a (hxP ha)
    let GR : GraphData := ⟨R.length, fun i j => adj (R.get i) (R.get j)⟩
    let comps := (graphComponents GR).map fun comp => canonFinList (comp.map fun idx => R.get idx)
    have hR_iff : ∀ x : Fin m, x ∈ R ↔ x ∈ C ∧ ¬ ((e1 x).1.1 ≤ PiSub) := fun x => by
      simp only [R, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, hP_iff]; tauto
    obtain ⟨v₁, v₂, hv1s, hv2s, hnp12, hv1P, hv2P, hPv1, hPv2⟩ := ctx.exists_hyp_pair_in_perp PiSub (by omega)
    have hmkR : ∀ v : V, ctx.isSing v → v ∉ PiSub → (∀ p ∈ PiSub, ctx.perp p v) → ∃ x : Fin m, (e1 x).1.1 = K ∙ v ∧ x ∈ R := by
      intro v hvs hvP hPv
      obtain ⟨x, hx⟩ := hmk1 v (fun h0 => hvP (h0 ▸ PiSub.zero_mem)) hvs
      have hnotP : ¬ ((e1 x).1.1 ≤ PiSub) := fun h => hvP (h (hx ▸ Submodule.mem_span_singleton_self v))
      have hxC : x ∈ C := (hC_iff x).2
        ⟨(hadj u x).1 (hcol1 u x (fun h => hnotP (h ▸ le_sup_left)) fun a ha b hb => by
          rw [hx] at hb; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
          exact ctx.perp_smul_right a c v (hPv a (Submodule.mem_sup_left ha))),
         (hadj w x).1 (hcol1 w x (fun h => hnotP (h ▸ le_sup_right)) fun a ha b hb => by
          rw [hx] at hb; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
          exact ctx.perp_smul_right a c v (hPv a (Submodule.mem_sup_right ha)))⟩
      exact ⟨x, hx, (hR_iff x).2 ⟨hxC, hnotP⟩⟩
    obtain ⟨x₁, hx1, hx1R⟩ := hmkR v₁ hv1s hv1P hPv1
    obtain ⟨x₂, hx2, hx2R⟩ := hmkR v₂ hv2s hv2P hPv2
    have hGR_conn : ∀ i j : Fin R.length, GR.toGraph.Reachable i j := fun i j => by
      by_cases hij : i = j
      · subst hij; exact SimpleGraph.Reachable.refl i
      · by_cases had : adj (R.get i) (R.get j) = true
        · exact SimpleGraph.Adj.reachable ⟨hij, Or.inl had⟩
        · obtain ⟨vi, -, -, hIeq⟩ := ts_exists_ext_vec (bot_le : ⊥ ≤ (e1 (R.get i)).1.1) (by rw [(e1 (R.get i)).1.2, finrank_bot])
          obtain ⟨vj, -, -, hJeq⟩ := ts_exists_ext_vec (bot_le : ⊥ ≤ (e1 (R.get j)).1.1) (by rw [(e1 (R.get j)).1.2, finrank_bot])
          rw [bot_sup_eq] at hIeq hJeq
          let A : Submodule K V := (PiSub ⊔ K ∙ vi) ⊔ K ∙ vj
          have hdimA : Module.finrank K A ≤ 4 := by
            have h1 : Module.finrank K (PiSub ⊔ K ∙ vi : Submodule K V) ≤ 3 := by
              by_cases hm : vi ∈ PiSub
              · rw [sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 hm), hPdim]; omega
              · rw [ts_finrank_sup_span_singleton hm, hPdim]
            by_cases hm2 : vj ∈ PiSub ⊔ K ∙ vi
            · rw [show A = PiSub ⊔ K ∙ vi from sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 hm2)]; omega
            · rw [show A = (PiSub ⊔ K ∙ vi) ⊔ K ∙ vj from rfl, ts_finrank_sup_span_singleton hm2]; omega
          obtain ⟨vz, -, hvzs, -, -, hvzA, -, hAvz, -⟩ := ctx.exists_hyp_pair_in_perp A (by omega)
          obtain ⟨z, hz, hzR⟩ := hmkR vz hvzs (fun h => hvzA (Submodule.mem_sup_left (Submodule.mem_sup_left h)))
            (fun p hp => hAvz p (Submodule.mem_sup_left (Submodule.mem_sup_left hp)))
          let k : Fin R.length := ⟨R.idxOf z, List.idxOf_lt_length_of_mem hzR⟩
          have hk : R.get k = z := List.getElem_idxOf _
          have hiz_ne : R.get i ≠ z := fun h => by
            rw [h] at hIeq
            exact hvzA (Submodule.mem_sup_left (Submodule.mem_sup_right
              (hIeq ▸ (hz ▸ Submodule.mem_span_singleton_self vz))))
          have hzj_ne : z ≠ R.get j := fun h => by
            rw [← h] at hJeq
            exact hvzA (Submodule.mem_sup_right
              (hJeq ▸ (hz ▸ Submodule.mem_span_singleton_self vz)))
          have hiz : adj (R.get i) z = true := hcol1 _ _ hiz_ne fun a ha b hb => by
            rw [hIeq] at ha; rw [hz] at hb
            obtain ⟨ca, rfl⟩ := Submodule.mem_span_singleton.1 ha
            obtain ⟨cb, rfl⟩ := Submodule.mem_span_singleton.1 hb
            exact ctx.perp_smul_right _ cb vz (ts_perp_of_span_singleton ctx
              (hAvz vi (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self vi))))
              _ (Submodule.mem_span_singleton.2 ⟨ca, rfl⟩))
          have hzj : adj z (R.get j) = true := hcol1 _ _ hzj_ne fun a ha b hb => by
            rw [hz] at ha; rw [hJeq] at hb
            obtain ⟨ca, rfl⟩ := Submodule.mem_span_singleton.1 ha
            obtain ⟨cb, rfl⟩ := Submodule.mem_span_singleton.1 hb
            rw [ctx.perp_comm]
            exact ctx.perp_smul_right _ ca vz (ts_perp_of_span_singleton ctx
              (hAvz vj (Submodule.mem_sup_right (Submodule.mem_span_singleton_self vj)))
              _ (Submodule.mem_span_singleton.2 ⟨cb, rfl⟩))
          exact (SimpleGraph.Adj.reachable (show GR.toGraph.Adj i k from ⟨fun h => hiz_ne (by rw [h, hk]),
            Or.inl (by change adj (R.get i) (R.get k) = true; rw [hk]; exact hiz)⟩)).trans
            (SimpleGraph.Adj.reachable (show GR.toGraph.Adj k j from ⟨fun h => hzj_ne (by rw [← h, hk]),
              Or.inl (by change adj (R.get k) (R.get j) = true; rw [hk]; exact hzj)⟩))
    let i1 : Fin R.length := ⟨R.idxOf x₁, List.idxOf_lt_length_of_mem hx1R⟩
    obtain ⟨c0, hc0, hi1c0⟩ := graphComponents_cover GR i1
    have hgc_eq : graphComponents GR = [c0] := by
      have hall : ∀ c ∈ graphComponents GR, c = c0 := fun c hc => by
        obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil c (graphComponents_nonempty GR c hc)
        obtain ⟨c', hc', h1', h2'⟩ := (graphComponents_same_iff GR i1 j).2 (hGR_conn i1 j)
        exact (graphComponents_disjoint GR c hc c' hc' j hj h2').trans
          (graphComponents_disjoint GR c' hc' c0 hc0 i1 h1' hi1c0)
      have hnd : (graphComponents GR).Nodup := by
        have hrep : (compReps GR).Nodup := (List.nodup_finRange GR.N).filter _
        rw [graphComponents_eq, List.nodup_map_iff_inj_on hrep]
        intro a ha b hb hEq
        have h12 : GR.toGraph.Reachable a b :=
          (mem_compBlock_iff GR a b).1 (hEq ▸ (mem_compBlock_iff GR b b).2 (SimpleGraph.Reachable.refl b))
        rw [mem_compReps_iff] at ha hb; exact Fin.ext (le_antisymm (ha b h12) (hb a h12.symm))
      cases h : graphComponents GR with
      | nil => rw [h] at hc0; cases hc0
      | cons a l =>
        cases l with
        | nil => rw [h] at hc0; rw [List.mem_singleton.1 hc0]
        | cons b rest =>
          exfalso; rw [h] at hnd
          exact (List.nodup_cons.1 hnd).1 (by simp [hall a (by rw [h]; simp), hall b (by rw [h]; simp)])
    have hc0_nclique : isCliqueAdj adj (canonFinList (c0.map fun idx => R.get idx)) = false := by
      rw [Bool.eq_false_iff]; intro hcl
      simp only [isCliqueAdj, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hcl
      have hmem_c : ∀ x ∈ R, x ∈ canonFinList (c0.map fun idx => R.get idx) := fun x hxR => by
        have := congrArg (x ∈ ·) (canonFinList_toFinset (c0.map fun idx => R.get idx))
        rw [show (x ∈ canonFinList (c0.map fun idx => R.get idx)) ↔ x ∈ c0.map (fun idx => R.get idx) from by
          simpa [List.mem_toFinset] using this, List.mem_map]
        let ix : Fin R.length := ⟨R.idxOf x, List.idxOf_lt_length_of_mem hxR⟩
        obtain ⟨c', hc', h1', h2'⟩ := (graphComponents_same_iff GR i1 ix).2 (hGR_conn i1 ix)
        exact ⟨ix, (graphComponents_disjoint GR c' hc' c0 hc0 i1 h1' hi1c0) ▸ h2', List.getElem_idxOf _⟩
      rcases hcl x₁ (hmem_c x₁ hx1R) x₂ (hmem_c x₂ hx2R) with rfl | had
      · exact hnp12 ((e1 x₁).2.2 v₁ (hx1 ▸ Submodule.mem_span_singleton_self v₁) v₂ (hx2 ▸ Submodule.mem_span_singleton_self v₂))
      · exact hnp12 (((hadj x₁ x₂).1 had).2.2 v₁ (hx1 ▸ Submodule.mem_span_singleton_self v₁)
          v₂ (hx2 ▸ Submodule.mem_span_singleton_self v₂))
    change (match comps.filter (isCliqueAdj adj), comps.filter (fun c => !(isCliqueAdj adj c)) with
      | [_], [star'] => some (canonFinList (u :: w :: P ++ star'), star')
      | _, _ => none) = none
    have hcomps_eq : comps = [canonFinList (c0.map fun idx => R.get idx)] := by
      simp [comps, hgc_eq]
    rw [hcomps_eq, List.filter_cons, hc0_nclique, List.filter_nil]; rfl
  unfold polarGrassStep
  let edges := (List.finRange m).flatMap fun x =>
    ((List.finRange m).filter fun y => adj x y).map fun y => (x, y)
  have hall_false : (edges.all fun e => (starLocalOfEdge adj e.1 e.2).isSome) = false := by
    rw [List.all_eq_false]; exact ⟨(u, w), by simp [edges, huw], by rw [hloc_none]; simp⟩
  change (if edges.isEmpty then none
    else if !(edges.all fun e => (starLocalOfEdge adj e.1 e.2).isSome) then none
    else _) = none
  by_cases hemp : edges.isEmpty = true
  · simp [hemp]
  · simp [hemp, hall_false]

/-- Full completeness of `polarGrassDescent` on `TSOf ctx k` (`2 ≤ k`, `24 ≤ dim V`,
`3 * k + 6 ≤ dim V`): terminates on singular points `S` (`j = 1`) with `4 ≤ M ≤ n`,
`B_pts(P) = {U ∈ TS_k : P ≤ U}`, and `isIncInjectiveB B_pts = true`. -/
theorem polarGrassDescent_complete_ctx {n k : ℕ} (hk2 : 2 ≤ k)
    (hd24 : 24 ≤ Module.finrank K V) (h3k6 : 3 * k + 6 ≤ Module.finrank K V)
    (eK : Fin n ≃ {U : SubspaceK K V k // U ∈ TSOf ctx k})
    (adj : Fin n → Fin n → Bool)
    (hadj : ∀ x y : Fin n, adj x y = true ↔ IsCollinearTS ctx (eK x).1 (eK y).1) :
    let res := polarGrassDescent adj
    ∃ φ : Fin res.1 ≃ {P : ℙ K V // ctx.isSing P.rep},
      4 ≤ res.1 ∧ res.1 ≤ n ∧
      (∀ s u, u ∈ res.2.2 s ↔ (φ s).1.rep ∈ (eK u).1.1) ∧
      isIncInjectiveB res.2.2 = true := by
  classical
  have hloop : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k) (fuel m : ℕ) (hfm : j ≤ fuel + 1)
      (eJ : Fin m ≃ {X : SubspaceK K V j // X ∈ TSOf ctx j})
      (adjJ : Fin m → Fin m → Bool)
      (hadjJ : ∀ x y : Fin m, adjJ x y = true ↔ IsCollinearTS ctx (eJ x).1 (eJ y).1)
      (psiTop : Fin m → List (Fin n))
      (hpsi : ∀ (x : Fin m) (u : Fin n), u ∈ psiTop x ↔ (eJ x).1.1 ≤ (eK u).1.1),
      let res := polarGrassDescentLoop fuel m adjJ psiTop
      ∃ e1 : Fin res.1 ≃ {X : SubspaceK K V 1 // X ∈ TSOf ctx 1},
        res.1 ≤ m ∧ (j ≥ 2 → 4 ≤ res.1) ∧
        (∀ x u, u ∈ res.2.2 x ↔ (e1 x).1.1 ≤ (eK u).1.1) := by
    intro j
    induction j with
    | zero => intro hj1; omega
    | succ j' ih =>
      intro _ hjk fuel m hfm eJ adjJ hadjJ psiTop hpsi
      by_cases hj'0 : j' = 0
      · subst hj'0
        cases fuel with
        | zero => exact ⟨eJ, le_rfl, by omega, hpsi⟩
        | succ f' =>
          dsimp only [polarGrassDescentLoop]
          rw [polarGrassStep_stop_ctx ctx hd24 eJ adjJ hadjJ psiTop]
          exact ⟨eJ, le_rfl, by omega, hpsi⟩
      · have hj2 : 2 ≤ j' + 1 := by omega
        cases fuel with
        | zero => omega
        | succ f' =>
          obtain ⟨m', adj', psiTop', eJ', hstep, h4m', hlt, hadj', hpsi'⟩ :=
            polarGrassStep_complete_ctx ctx hj2 hjk hd24 h3k6 eK eJ adjJ hadjJ psiTop hpsi
          have hloop_step : polarGrassDescentLoop (f' + 1) m adjJ psiTop =
              polarGrassDescentLoop f' m' adj' psiTop' := by
            dsimp only [polarGrassDescentLoop]; rw [hstep]
          rw [hloop_step]
          by_cases hj'1 : j' = 1
          · subst hj'1
            cases f' with
            | zero => exact ⟨eJ', hlt.le, fun _ => h4m', hpsi'⟩
            | succ f'' =>
              have hstop : polarGrassDescentLoop (f'' + 1) m' adj' psiTop' = ⟨m', adj', psiTop'⟩ := by
                dsimp only [polarGrassDescentLoop]
                rw [polarGrassStep_stop_ctx ctx hd24 eJ' adj' hadj' psiTop']
              rw [hstop]
              exact ⟨eJ', hlt.le, fun _ => h4m', hpsi'⟩
          · obtain ⟨e1, hle, h4, hpsi1⟩ := ih (by omega) (by omega) f' m' (by omega) eJ' adj' hadj' psiTop' hpsi'
            exact ⟨e1, hle.trans hlt.le, fun _ => h4 (by omega), hpsi1⟩
  have hkn : k ≤ n := by
    have hjm : ∀ (j : ℕ), 1 ≤ j → j ≤ k → j ≤ Nat.card {X : SubspaceK K V j // X ∈ TSOf ctx j} := by
      intro j; induction j with
      | zero => omega
      | succ j' ihj =>
        intro _ hjk'
        have : Finite (SubspaceK K V (j' + 1)) := ts_finite_subspaces (K := K) (V := V) (j' + 1)
        by_cases hj'0 : j' = 0
        · subst hj'0
          obtain ⟨U, hU, -⟩ := exists_ts_sup ctx (r := 1) (by omega) 1 (⊥ : Submodule K V)
            (fun x hx => by rw [(Submodule.mem_bot K).1 hx]; exact ctx.isSing_zero)
            (fun a ha b hb => by rw [(Submodule.mem_bot K).1 ha, (Submodule.mem_bot K).1 hb]; exact ctx.perp_zero_right 0)
            (by simp)
          exact Nat.card_pos_iff.2 ⟨⟨⟨U, hU⟩⟩, Subtype.finite⟩
        · have hj2 : 2 ≤ j' + 1 := by omega
          let _ : Fintype {X : SubspaceK K V (j' + 1) // X ∈ TSOf ctx (j' + 1)} := Fintype.ofFinite _
          let m_j := Fintype.card {X : SubspaceK K V (j' + 1) // X ∈ TSOf ctx (j' + 1)}
          let eJ_j := (Fintype.equivFin {X : SubspaceK K V (j' + 1) // X ∈ TSOf ctx (j' + 1)}).symm
          let adj_j : Fin m_j → Fin m_j → Bool := fun x y => decide (IsCollinearTS ctx (eJ_j x).1 (eJ_j y).1)
          obtain ⟨m', _, _, eJ', _, _, hlt, _, _⟩ :=
            polarGrassStep_complete_ctx ctx hj2 hjk' hd24 h3k6 eK eJ_j adj_j
              (fun _ _ => decide_eq_true_iff)
              (fun x => (List.finRange n).filter fun u => decide ((eJ_j x).1.1 ≤ (eK u).1.1))
              (fun _ _ => by simp)
          have hm'_eq : m' = Nat.card {X : SubspaceK K V j' // X ∈ TSOf ctx j'} := by
            let eJ'' : Fin m' ≃ {X : SubspaceK K V j' // X ∈ TSOf ctx j'} := eJ'
            rw [← Nat.card_congr eJ'', Nat.card_eq_fintype_card, Fintype.card_fin]
          have hmj_eq : m_j = Nat.card {X : SubspaceK K V (j' + 1) // X ∈ TSOf ctx (j' + 1)} :=
            Nat.card_eq_fintype_card.symm
          have ih' := ihj (by omega) (by omega); omega
    have hn_eq : n = Nat.card {U : SubspaceK K V k // U ∈ TSOf ctx k} := by
      rw [← Nat.card_congr eK, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hn_eq]; exact hjm k (by omega) le_rfl
  obtain ⟨e1, hle, h4, hpsi1⟩ := hloop k (by omega) le_rfl n n (by omega) eK adj hadj (fun i => [i])
    (fun x u => by
      simp only [List.mem_singleton]
      exact ⟨fun h => by rw [h], fun h => eK.injective (Subtype.ext (Subtype.ext
        (Submodule.eq_of_le_of_finrank_eq h ((eK x).1.2.trans (eK u).1.2.symm)).symm))⟩)
  let e1ToS : {X : SubspaceK K V 1 // X ∈ TSOf ctx 1} ≃ {P : ℙ K V // ctx.isSing P.rep} :=
    { toFun := fun X =>
        let v := (Module.finBasis K X.1.1 ⟨0, by rw [X.1.2]; omega⟩).1
        have hv0 : v ≠ 0 := fun h0 => (Module.finBasis K X.1.1).ne_zero ⟨0, by rw [X.1.2]; omega⟩ (Subtype.ext h0)
        have hvs : ctx.isSing v := X.2.1 v (Module.finBasis K X.1.1 ⟨0, by rw [X.1.2]; omega⟩).2
        let P := Projectivization.mk K v hv0
        have hPs : ctx.isSing P.rep := by
          obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 (Projectivization.mk_rep P)
          rw [← hc]; exact ctx.isSing_smul c v hvs
        ⟨P, hPs⟩
      invFun := fun P =>
        ⟨⟨K ∙ P.1.rep, finrank_span_singleton P.1.rep_ne_zero⟩,
         fun v hv => by obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv; exact ctx.isSing_smul c _ P.2,
         fun a ha b hb => by
           obtain ⟨ca, rfl⟩ := Submodule.mem_span_singleton.1 ha
           obtain ⟨cb, rfl⟩ := Submodule.mem_span_singleton.1 hb
           rw [ctx.perp_comm]; exact ctx.perp_smul_right (cb • P.1.rep) ca P.1.rep
             ((ctx.perp_comm P.1.rep (cb • P.1.rep)).1 (ctx.perp_smul_right P.1.rep cb P.1.rep (ctx.perp_self_of_isSing _ P.2)))⟩
      left_inv := fun X => Subtype.ext (Subtype.ext <| by
        dsimp only
        set v := (Module.finBasis K X.1.1 ⟨0, by rw [X.1.2]; omega⟩).1
        have hv0 : v ≠ 0 := fun h0 => (Module.finBasis K X.1.1).ne_zero ⟨0, by rw [X.1.2]; omega⟩ (Subtype.ext h0)
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 (Projectivization.mk_rep (Projectivization.mk K v hv0))
        have hle : K ∙ (Projectivization.mk K v hv0).rep ≤ X.1.1 := by
          rw [Submodule.span_singleton_le_iff_mem _ _, ← hc]
          exact X.1.1.smul_mem c (Module.finBasis K X.1.1 ⟨0, by rw [X.1.2]; omega⟩).2
        exact Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton (Projectivization.rep_ne_zero _), X.1.2]))
      right_inv := fun P => Subtype.ext <| by
        dsimp only
        set S1 : Submodule K V := K ∙ P.1.rep
        have hS1 : Module.finrank K S1 = 1 := finrank_span_singleton P.1.rep_ne_zero
        let v := (Module.finBasis K S1 ⟨0, by rw [hS1]; omega⟩).1
        have hv0 : v ≠ 0 := fun h0 => (Module.finBasis K S1).ne_zero ⟨0, by rw [hS1]; omega⟩ (Subtype.ext h0)
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (Module.finBasis K S1 ⟨0, by rw [hS1]; omega⟩).2
        have hc0 : c ≠ 0 := fun h0 => hv0 (by dsimp only [v]; rw [← hc, h0, zero_smul])
        have hmk : Projectivization.mk K v hv0 = Projectivization.mk K P.1.rep P.1.rep_ne_zero :=
          (Projectivization.mk_eq_mk_iff K v P.1.rep hv0 P.1.rep_ne_zero).2
            ⟨Units.mk0 c hc0, by change c • P.1.rep = v; exact hc⟩
        exact hmk.trans (Projectivization.mk_rep P.1) }
  let φ : Fin (polarGrassDescent adj).1 ≃ {P : ℙ K V // ctx.isSing P.rep} := e1.trans e1ToS
  have hrep_iff : ∀ (s : Fin (polarGrassDescent adj).1) (U : Submodule K V),
      (φ s).1.rep ∈ U ↔ (e1 s).1.1 ≤ U := fun s U => by
    have hEq : (e1 s).1.1 = K ∙ (φ s).1.rep := (congrArg (fun X => X.1.1) (e1ToS.left_inv (e1 s))).symm
    rw [hEq, Submodule.span_singleton_le_iff_mem _ _]
  have hB_iff : ∀ s u, u ∈ (polarGrassDescent adj).2.2 s ↔ (φ s).1.rep ∈ (eK u).1.1 := fun s u => by
    change u ∈ (polarGrassDescentLoop n n adj (fun i => [i])).2.2 s ↔ _
    rw [hpsi1 s u, hrep_iff]
  have hinc : isIncInjectiveB (polarGrassDescent adj).2.2 = true := by
    simp only [isIncInjectiveB, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
      beq_iff_eq, bne_iff_ne, ne_eq]
    intro u₁ u₂
    by_cases h12 : u₁ = u₂
    · exact Or.inl h12
    · right; intro heq
      have hsub : (eK u₁).1.1 ≤ (eK u₂).1.1 := by
        intro v hv
        by_cases hv0 : v = 0
        · rw [hv0]; exact (eK u₂).1.1.zero_mem
        · let P : {P : ℙ K V // ctx.isSing P.rep} :=
            ⟨Projectivization.mk K v hv0, by
              obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 (Projectivization.mk_rep (Projectivization.mk K v hv0))
              rw [← hc]; exact ctx.isSing_smul c v ((eK u₁).2.1 v hv)⟩
          let s : Fin (polarGrassDescent adj).1 := φ.symm P
          have hmem1 : s ∈ (List.finRange (polarGrassDescent adj).1).filter fun y => decide (u₁ ∈ (polarGrassDescent adj).2.2 y) := by
            rw [List.mem_filter]; refine ⟨List.mem_finRange _, decide_eq_true_iff.2 ?_⟩
            rw [hB_iff]; simp only [s, Equiv.apply_symm_apply]
            obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 (Projectivization.mk_rep (Projectivization.mk K v hv0))
            change (Projectivization.mk K v hv0).rep ∈ (eK u₁).1.1
            rw [← hc]; exact (eK u₁).1.1.smul_mem c hv
          have hmem2 : s ∈ (List.finRange (polarGrassDescent adj).1).filter fun y => decide (u₂ ∈ (polarGrassDescent adj).2.2 y) := by
            have hiff : s ∈ ((List.finRange (polarGrassDescent adj).1).filter fun y => decide (u₁ ∈ (polarGrassDescent adj).2.2 y)).toFinset ↔
                s ∈ ((List.finRange (polarGrassDescent adj).1).filter fun y => decide (u₂ ∈ (polarGrassDescent adj).2.2 y)).toFinset :=
              iff_of_eq (congrArg (s ∈ ·) ((canonFinList_eq_iff _ _).1 heq))
            exact List.mem_toFinset.1 (hiff.1 (List.mem_toFinset.2 hmem1))
          have hu2 : (φ s).1.rep ∈ (eK u₂).1.1 := (hB_iff s u₂).1 (decide_eq_true_iff.1 (List.mem_filter.1 hmem2).2)
          simp only [s, Equiv.apply_symm_apply] at hu2
          obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 (Projectivization.mk_rep (Projectivization.mk K v hv0))
          change (Projectivization.mk K v hv0).rep ∈ (eK u₂).1.1 at hu2
          rw [← hc] at hu2
          have := (eK u₂).1.1.smul_mem (c : K)⁻¹ hu2
          rwa [Units.smul_def, smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul] at this
      exact h12 (eK.injective (Subtype.ext (Subtype.ext (Submodule.eq_of_le_of_finrank_eq hsub
        ((eK u₁).1.2.trans (eK u₂).1.2.symm)))))
  exact ⟨φ, h4 hk2, hle, hB_iff, hinc⟩

end G4TSDescentComplete

end GaloisGroups.E2E.Primitive
