import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Eichler

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization

noncomputable section G4TSBoundsSpU

/-! ## 1. Ordered-Basis & Hyperbolic-Splitting Helpers -/

theorem card_ordered_bases_eq_prod {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Finite V] {k : ℕ} (U : SubspaceK K V k) :
    Nat.card {f : Fin k → V // LinearIndependent K f ∧ Submodule.span K (Set.range f) = U.1} =
      ∏ i : Fin k, (Fintype.card K ^ k - Fintype.card K ^ i.1) := by
  classical
  let _ : Module.Finite K V := Module.Finite.of_finite
  let b0 : Module.Basis (Fin k) K U.1 := (Module.finBasis K U.1).reindex (finCongr U.2)
  let mkBasis : {f : Fin k → V // LinearIndependent K f ∧ Submodule.span K (Set.range f) = U.1} →
      Module.Basis (Fin k) K U.1 := fun f =>
    let fU : Fin k → U.1 := fun i => ⟨f.1 i, (le_of_eq f.2.2) (Submodule.subset_span ⟨i, rfl⟩)⟩
    have hliU : LinearIndependent K fU := fun c₁ c₂ hc => f.2.1 (by
      have h1 := congrArg Subtype.val hc
      simpa [Finsupp.linearCombination_apply, Finsupp.sum, fU] using h1)
    have hspU : ⊤ ≤ Submodule.span K (Set.range fU) := fun u _ => by
      have hu : u.1 ∈ Submodule.span K (Set.range f.1) := (le_of_eq f.2.2.symm) u.2
      have hmap : Submodule.map U.1.subtype (Submodule.span K (Set.range fU)) = Submodule.span K (Set.range f.1) := by
        rw [Submodule.map_span, ← Set.range_comp]; rfl
      rw [← hmap] at hu; obtain ⟨y, hy, hyu⟩ := hu; exact (Subtype.ext hyu) ▸ hy
    Module.Basis.mk hliU hspU
  have hmkBasis_apply : ∀ (f : {f : Fin k → V // LinearIndependent K f ∧ Submodule.span K (Set.range f) = U.1})
      (i : Fin k), (mkBasis f i).1 = f.1 i := fun f i => by
    dsimp only [mkBasis]
    exact congrArg Subtype.val (Module.Basis.mk_apply _ _ i)
  have hequivFun_single : ∀ (b : Module.Basis (Fin k) K U.1) (i : Fin k),
      b.equivFun.symm (Pi.single i (1 : K)) = b i := fun b i => by
    apply b.equivFun.injective
    rw [b.equivFun.apply_symm_apply]
    funext j; simp [Pi.single_apply, eq_comm]
  let e : GLV K (Fin k → K) ≃ {f : Fin k → V // LinearIndependent K f ∧ Submodule.span K (Set.range f) = U.1} :=
    { toFun := fun g =>
        let L : (Fin k → K) ≃ₗ[K] (Fin k → K) := Classical.choose g.2
        let f : Fin k → V := fun i => (b0.equivFun.symm (L (Pi.single i 1))).1
        ⟨f, by
          let eU : (Fin k → K) ≃ₗ[K] U.1 := L.trans b0.equivFun.symm
          have hli : LinearIndependent K (fun i => eU (Pi.single i 1)) := by
            simpa [Function.comp_def, Pi.basisFun_apply] using
              (Pi.basisFun K (Fin k)).linearIndependent.map' eU.toLinearMap eU.ker
          refine ⟨?_, ?_⟩
          · exact hli.map' U.1.subtype U.1.ker_subtype
          · have hsp : Submodule.span K (Set.range fun i => eU (Pi.single i 1)) = ⊤ := by
              rw [eq_top_iff]; intro u _
              have hu := (Pi.basisFun K (Fin k)).sum_repr (eU.symm u)
              have hu' : u = ∑ i : Fin k, ((Pi.basisFun K (Fin k)).repr (eU.symm u) i) • eU (Pi.single i 1) := by
                calc u = eU (eU.symm u) := (eU.apply_symm_apply u).symm
                  _ = eU (∑ i, ((Pi.basisFun K (Fin k)).repr (eU.symm u) i) • Pi.single i 1) := by
                        simpa [Pi.basisFun_apply] using congrArg eU hu.symm
                  _ = _ := by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul eU _ _
              rw [hu']; exact Submodule.sum_mem _ fun i _ =>
                Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
            have hmap := congrArg (Submodule.map U.1.subtype) hsp
            rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at hmap
            exact hmap⟩
      invFun := fun f =>
        let L : (Fin k → K) ≃ₗ[K] (Fin k → K) := (mkBasis f).equivFun.symm.trans b0.equivFun
        ⟨L.toEquiv, L, rfl⟩
      left_inv := fun g => by
        apply Subtype.ext; apply Equiv.ext; intro v
        let L := Classical.choose g.2
        have hL : L.toEquiv = g.1 := Classical.choose_spec g.2
        rw [← hL]
        change b0.equivFun ((mkBasis _).equivFun.symm v) = L v
        have hpi : v = ∑ i : Fin k, v i • Pi.single i (1 : K) := by funext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [hpi, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, map_smul, map_smul]
        congr 1
        rw [hequivFun_single]
        exact (congrArg b0.equivFun (Subtype.ext (hmkBasis_apply _ i))).trans (b0.equivFun.apply_symm_apply _)
      right_inv := fun f => by
        apply Subtype.ext; funext i
        let bf := mkBasis f
        let L : (Fin k → K) ≃ₗ[K] (Fin k → K) := bf.equivFun.symm.trans b0.equivFun
        have hch : Classical.choose (⟨L, rfl⟩ : ∃ L' : (Fin k → K) ≃ₗ[K] (Fin k → K), L'.toEquiv = L.toEquiv) = L :=
          linearToPerm_injective K (Fin k → K) (Classical.choose_spec (⟨L, rfl⟩ : ∃ L' : (Fin k → K) ≃ₗ[K] (Fin k → K), L'.toEquiv = L.toEquiv))
        change (b0.equivFun.symm (Classical.choose (⟨L, rfl⟩ : ∃ L' : (Fin k → K) ≃ₗ[K] (Fin k → K), L'.toEquiv = L.toEquiv) (Pi.single i 1))).1 = f.1 i
        rw [hch]; simp only [L, LinearEquiv.trans_apply, b0.equivFun.symm_apply_apply]
        rw [hequivFun_single]
        exact hmkBasis_apply f i }
  rw [← Nat.card_congr e, card_GLV]

theorem linearIndependent_fin_snoc {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {j : ℕ} {f : Fin j → V} (hf : LinearIndependent K f) {v : V}
    (hv : v ∉ Submodule.span K (Set.range f)) :
    LinearIndependent K (Fin.snoc f v) := by
  rw [Fintype.linearIndependent_iff] at hf ⊢
  intro g hg
  rw [Fin.sum_univ_castSucc] at hg
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
  have hgl : g (Fin.last j) = 0 := by
    by_contra hne
    apply hv
    have hv_eq : v = ∑ i : Fin j, (-(g (Fin.last j))⁻¹ * g i.castSucc) • f i := by
      have h1 : g (Fin.last j) • v = -(∑ i : Fin j, g i.castSucc • f i) := eq_neg_of_add_eq_zero_right hg
      calc v = (g (Fin.last j))⁻¹ • (g (Fin.last j) • v) := (inv_smul_smul₀ hne v).symm
        _ = (g (Fin.last j))⁻¹ • (-(∑ i : Fin j, g i.castSucc • f i)) := by rw [h1]
        _ = ∑ i : Fin j, (-(g (Fin.last j))⁻¹ * g i.castSucc) • f i := by
              rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, neg_mul, neg_smul]
    rw [hv_eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [hgl, zero_smul, add_zero] at hg
  have hgi := hf (fun i => g i.castSucc) hg
  intro i
  refine Fin.lastCases hgl (fun i' => hgi i') i

theorem span_fin_snoc {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {j : ℕ} (f : Fin j → V) (v : V) :
    Submodule.span K (Set.range (Fin.snoc f v)) = Submodule.span K (Set.range f) ⊔ K ∙ v := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · rw [Fin.snoc_last]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
    · rw [Fin.snoc_castSucc]; exact Submodule.mem_sup_left (Submodule.subset_span ⟨i', rfl⟩)
  · refine sup_le ?_ ?_
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i.castSucc, by simp⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨Fin.last j, by simp⟩

/-- Exact telescoping lower bound on nonzero singular vectors in a nondegenerate quadratic space `W`
containing a totally singular `r`-subspace (`1 ≤ r`):
`(|K|^r - 1) * |K|^{dim W - r - 1} ≤ |{w : W // w ≠ 0 ∧ Q w = 0}|`. -/
theorem card_TSAlt_ge {K : Type*} [Field K] [Fintype K] {d k : ℕ}
    (B : LinearMap.BilinForm K (Fin d → K)) (hAlt : B.IsAlt) (hNd : B.Nondegenerate)
    (hk1 : 1 ≤ k) (h2k : 2 * k ≤ d) :
    Fintype.card K ^ (k * (2 * d - 3 * k + 1) / 2) ≤ Nat.card (TSAlt B k) := by
  classical
  let V := Fin d → K
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  let Bases (j : ℕ) := {f : Fin j → V // LinearIndependent K f ∧ ∀ a b : Fin j, B (f a) (f b) = 0}
  have hstep : ∀ j : ℕ, j < k →
      Nat.card (Bases j) * (Fintype.card K ^ j * (Fintype.card K ^ (d - 2 * j) - 1)) ≤
        Nat.card (Bases (j + 1)) := by
    intro j hj
    let _ : Fintype (Bases j) := Fintype.ofFinite _
    let _ : Fintype (Bases (j + 1)) := Fintype.ofFinite _
    have hfib : ∀ f : Bases j,
        Fintype.card K ^ j * (Fintype.card K ^ (d - 2 * j) - 1) ≤
          Nat.card {v : V // v ∉ Submodule.span K (Set.range f.1) ∧ ∀ a : Fin j, B (f.1 a) v = 0} := fun f => by
      let U : Submodule K V := Submodule.span K (Set.range f.1)
      have hUdim : Module.finrank K U = j := by rw [finrank_span_eq_card f.2.1, Fintype.card_fin]
      let Uperp : Submodule K V :=
        { carrier := {v | ∀ a : Fin j, B (f.1 a) v = 0}
          add_mem' := fun hx hy a => by change B (f.1 a) (_ + _) = 0; rw [map_add, hx a, hy a, add_zero]
          zero_mem' := fun a => map_zero _
          smul_mem' := fun c _ hx a => by change B (f.1 a) (c • _) = 0; rw [map_smul, smul_eq_mul, hx a, mul_zero] }
      have hU_le : U ≤ Uperp := Submodule.span_le.2 (by rintro _ ⟨b, rfl⟩ a; exact f.2.2 a b)
      have hdimUp : d - j ≤ Module.finrank K Uperp := by
        let ev : V →ₗ[K] (Fin j → K) :=
          { toFun := fun v a => B (f.1 a) v
            map_add' := fun _ _ => funext fun _ => map_add _ _ _
            map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
        have hker : LinearMap.ker ev = Uperp := by ext v; simp [ev, Uperp, LinearMap.mem_ker, funext_iff]
        have hrk := LinearMap.finrank_range_add_finrank_ker ev
        have hrg : Module.finrank K (LinearMap.range ev) ≤ j :=
          (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
        rw [hker, Module.finrank_fin_fun] at hrk; omega
      have hcardUp : Fintype.card K ^ (d - j) ≤ Nat.card Uperp := by
        rw [Module.natCard_eq_pow_finrank (K := K) (V := Uperp), Nat.card_eq_fintype_card]
        exact Nat.pow_le_pow_right (by omega) hdimUp
      have hcardU : Nat.card U = Fintype.card K ^ j := by
        rw [Module.natCard_eq_pow_finrank (K := K) (V := U), Nat.card_eq_fintype_card, hUdim]
      -- `{v ∈ Uperp \ U}` has size `|Uperp| - |U| ≥ q^{d - j} - q^j = q^j * (q^{d - 2j} - 1)`!
      let _ : Fintype Uperp := Fintype.ofFinite _
      let _ : Fintype U := Fintype.ofFinite _
      let S1 : Finset V := Finset.univ.filter fun v => v ∈ Uperp
      let S2 : Finset V := Finset.univ.filter fun v => v ∈ U
      have hS2_sub : S2 ⊆ S1 := fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, hU_le (Finset.mem_filter.1 hv).2⟩
      have hS1c : S1.card = Nat.card Uperp := by
        rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun v => by simp [S1])
      have hS2c : S2.card = Nat.card U := by
        rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun v => by simp [S2])
      have hsdiff : (S1 \ S2).card = Nat.card {v : V // v ∉ U ∧ ∀ a : Fin j, B (f.1 a) v = 0} := by
        rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun v => by simp [S1, S2, Uperp, and_comm])
      rw [← hsdiff, Finset.card_sdiff_of_subset hS2_sub, hS1c, hS2c, hcardU]
      have hpow : Fintype.card K ^ j * (Fintype.card K ^ (d - 2 * j) - 1) =
          Fintype.card K ^ (d - j) - Fintype.card K ^ j := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, show j + (d - 2 * j) = d - j by omega]
      rw [hpow]; omega
    let emb : (Σ f : Bases j, {v : V // v ∉ Submodule.span K (Set.range f.1) ∧ ∀ a : Fin j, B (f.1 a) v = 0}) →
        Bases (j + 1) := fun ⟨f, v⟩ =>
      ⟨Fin.snoc f.1 v.1, linearIndependent_fin_snoc f.2.1 v.2.1, fun a b => by
        refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
        · simp [hAlt v.1]
        · simp only [Fin.snoc_last, Fin.snoc_castSucc]; rw [← hAlt.neg_eq, v.2.2 b', neg_zero]
        · simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact v.2.2 a'
        · simp only [Fin.snoc_castSucc]; exact f.2.2 a' b'⟩
    have hinj : Function.Injective emb := by
      rintro ⟨f₁, v₁⟩ ⟨f₂, v₂⟩ h
      have hval := congrArg Subtype.val h
      have hf : f₁ = f₂ := Subtype.ext (funext fun i => by
        have := congrFun hval i.castSucc; simpa [emb] using this)
      subst hf
      have hv : v₁ = v₂ := Subtype.ext (by
        have := congrFun hval (Fin.last j); simpa [emb] using this)
      rw [hv]
    have hle := Nat.card_le_card_of_injective emb hinj
    rw [Nat.card_eq_fintype_card (α := Σ _ : Bases j, _), Fintype.card_sigma] at hle
    calc Nat.card (Bases j) * (Fintype.card K ^ j * (Fintype.card K ^ (d - 2 * j) - 1))
        = ∑ _f : Bases j, (Fintype.card K ^ j * (Fintype.card K ^ (d - 2 * j) - 1)) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
      _ ≤ ∑ f : Bases j, Fintype.card {v : V // v ∉ Submodule.span K (Set.range f.1) ∧ ∀ a : Fin j, B (f.1 a) v = 0} :=
            Finset.sum_le_sum fun f _ => by
              rw [← Nat.card_eq_fintype_card (α := {v : V // v ∉ Submodule.span K (Set.range f.1) ∧ ∀ a : Fin j, B (f.1 a) v = 0})]
              exact hfib f
      _ ≤ Nat.card (Bases (j + 1)) := hle
  -- Unroll `j = 0 .. k - 1`: `∏_{j=0}^{k-1} q^j (q^{d - 2j} - 1) ≤ |Bases k|`.
  have hprod_le : ∀ m : ℕ, m ≤ k →
      (∏ j : Fin m, (Fintype.card K ^ j.1 * (Fintype.card K ^ (d - 2 * j.1) - 1))) ≤ Nat.card (Bases m) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      exact Nat.card_pos_iff.2 ⟨⟨Fin.elim0, linearIndependent_empty_type, fun a => a.elim0⟩, inferInstance⟩
    | succ m' ih =>
      rw [Fin.prod_univ_castSucc]
      exact (Nat.mul_le_mul_right _ (ih (by omega))).trans (hstep m' (by omega))
  -- Compare `|Bases k|` with `|TSAlt B k| * |GL_k(K)|`!
  have hB_eq : Nat.card (Bases k) =
      Nat.card (TSAlt B k) * ∏ j : Fin k, (Fintype.card K ^ k - Fintype.card K ^ j.1) := by
    let toTS : Bases k → TSAlt B k := fun f =>
      ⟨⟨Submodule.span K (Set.range f.1), by rw [finrank_span_eq_card f.2.1, Fintype.card_fin]⟩, fun u hu v hv => by
        rw [Finsupp.mem_span_range_iff_exists_finsupp] at hu hv
        obtain ⟨cu, rfl⟩ := hu; obtain ⟨cv, rfl⟩ := hv
        simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        exact Finset.sum_eq_zero fun a _ => by
          rw [Finset.sum_eq_zero fun b _ => by rw [f.2.2 b a, mul_zero], mul_zero]⟩
    let _ : Fintype (Bases k) := Fintype.ofFinite _
    let _ : Fintype (TSAlt B k) := Fintype.ofFinite _
    have hbij : Bases k ≃ Σ U : TSAlt B k, {f : Fin k → V // LinearIndependent K f ∧ Submodule.span K (Set.range f) = U.1.1} :=
      { toFun := fun f => ⟨toTS f, ⟨f.1, f.2.1, rfl⟩⟩
        invFun := fun ⟨U, f⟩ => ⟨f.1, f.2.1, fun a b =>
          U.2 (f.1 a) ((le_of_eq f.2.2) (Submodule.subset_span ⟨a, rfl⟩))
              (f.1 b) ((le_of_eq f.2.2) (Submodule.subset_span ⟨b, rfl⟩))⟩
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨⟨W, hW⟩, hU⟩, ⟨f, hli, hsp⟩⟩ => by
          dsimp only at hsp; subst hsp; rfl }
    rw [Nat.card_eq_fintype_card, Fintype.card_congr hbij, Fintype.card_sigma]
    calc ∑ U : TSAlt B k, Fintype.card {f : Fin k → V // LinearIndependent K f ∧ Submodule.span K (Set.range f) = U.1.1}
        = ∑ _U : TSAlt B k, ∏ j : Fin k, (Fintype.card K ^ k - Fintype.card K ^ j.1) :=
            Finset.sum_congr rfl fun U _ => by rw [← Nat.card_eq_fintype_card, card_ordered_bases_eq_prod]
      _ = Nat.card (TSAlt B k) * ∏ j : Fin k, (Fintype.card K ^ k - Fintype.card K ^ j.1) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  have hprod_pos : 0 < ∏ j : Fin k, (Fintype.card K ^ k - Fintype.card K ^ j.1) :=
    Finset.prod_pos fun j _ => Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by omega) j.2)
  have hterm : ∀ j : Fin k, Fintype.card K ^ (d - k - j.1) * (Fintype.card K ^ k - Fintype.card K ^ j.1) ≤
      Fintype.card K ^ j.1 * (Fintype.card K ^ (d - 2 * j.1) - 1) := fun j => by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_one, ← pow_add, ← pow_add, ← pow_add,
      show d - k - j.1 + k = d - j.1 by omega, show j.1 + (d - 2 * j.1) = d - j.1 by omega,
      show d - k - j.1 + j.1 = d - k by omega]
    exact Nat.sub_le_sub_left (Nat.pow_le_pow_right (by omega) (by omega)) _
  have hsum_exp : ∑ j : Fin k, (d - k - j.1) = k * (2 * d - 3 * k + 1) / 2 := by
    have h2 : 2 * ∑ j : Fin k, (d - k - j.1) = k * (2 * d - 3 * k + 1) := by
      have hsum_id : 2 * ∑ j : Fin k, j.1 = k * (k - 1) := by
        rw [show (∑ j : Fin k, j.1) = ∑ j ∈ Finset.range k, j from Fin.sum_univ_eq_sum_range (fun x => x) k,
          mul_comm, Finset.sum_range_id_mul_two]
      have hsub : ∑ j : Fin k, (d - k - j.1) + ∑ j : Fin k, j.1 = k * (d - k) := by
        rw [← Finset.sum_add_distrib]
        calc ∑ j : Fin k, (d - k - j.1 + j.1) = ∑ _j : Fin k, (d - k) :=
              Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (by omega)
          _ = k * (d - k) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      zify [show k ≤ d by omega, show 3 * k ≤ 2 * d by omega, show 1 ≤ k by omega] at hsum_id hsub ⊢
      linarith
    omega
  have hmul : Fintype.card K ^ (k * (2 * d - 3 * k + 1) / 2) *
      ∏ j : Fin k, (Fintype.card K ^ k - Fintype.card K ^ j.1) ≤
      Nat.card (TSAlt B k) * ∏ j : Fin k, (Fintype.card K ^ k - Fintype.card K ^ j.1) := by
    rw [← hB_eq, ← hsum_exp, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact (Finset.prod_le_prod' fun j _ => hterm j).trans (hprod_le k le_rfl)
  exact Nat.le_of_mul_le_mul_right hmul hprod_pos

/-- For a nondegenerate quadratic form `Q` on `K^d` with `TSQuad Q k` nonempty (`1 ≤ k`, `2 * k ≤ d`):
`q^{k(2d - 3k - 1) / 2} ≤ |TSQuad Q k|`. -/
theorem card_TSHerm_ge {p f d k : ℕ} [Fact p.Prime] (hf : 1 ≤ f)
    (σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f))
    (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl _)
    (B : (Fin d → GaloisField p (2 * f)) → (Fin d → GaloisField p (2 * f)) → GaloisField p (2 * f))
    (hB : IsHermitianForm σ B) (hk1 : 1 ≤ k) (h2k : 2 * k ≤ d) :
    (p ^ f) ^ (k * (2 * d - 3 * k - 1)) ≤ Nat.card (TSHerm B k) := by
  classical
  let K := GaloisField p (2 * f)
  let V := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = (p ^ f) ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p (2 * f) (by omega), mul_comm 2 f, pow_mul]
  have hq0_2 : 2 ≤ p ^ f := le_trans (Fact.out : p.Prime).two_le
    (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos hf)
  have hσ_inv : ∀ c : K, σ (σ c) = c := fun c => by
    have h1 : σ.symm (σ c) = c := σ.symm_apply_apply c
    rwa [hσ] at h1
  have hsumR : ∀ {ι : Type} (s : Finset ι) (x : V) (h : ι → V),
      B x (∑ i ∈ s, h i) = ∑ i ∈ s, B x (h i) := by
    intro ι s x h
    induction s using Finset.induction_on with
    | empty => simp [hermitian_zero_right hB]
    | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hB.1, ih]
  let σV : V → V := fun v i => σ (v i)
  have hσV_inv : ∀ v, σV (σV v) = v := fun v => funext fun i => hσ_inv (v i)
  let Φ : V →ₗ[K] (Fin d → K) :=
    { toFun := fun v i => B (σV v) (Pi.single i (1 : K))
      map_add' := fun u v => funext fun i => by
        change B (fun r => σ (u r + v r)) _ = B (σV u) _ + B (σV v) _
        have : (fun r => σ (u r + v r)) = σV u + σV v := funext fun r => map_add σ _ _
        rw [this, hermitian_add_left hB]
      map_smul' := fun c v => funext fun i => by
        change B (fun r => σ (c * v r)) _ = c * B (σV v) _
        have : (fun r => σ (c * v r)) = σ c • σV v := funext fun r => map_mul σ _ _
        rw [this, hermitian_smul_left hB, hσ_inv c] }
  have hΦ_inj : Function.Injective Φ := fun u v huv => by
    have h0 : σV u - σV v = 0 := hB.2.2.2 _ fun x => by
      have hx : x = ∑ i : Fin d, x i • Pi.single i (1 : K) := by
        funext r; simp [Finset.sum_apply, Pi.single_apply]
      rw [hx, hsumR]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hB.2.1, hermitian_sub_left hB]
      have hΦi : B (σV u) (Pi.single i 1) = B (σV v) (Pi.single i 1) := congrFun huv i
      rw [hΦi, sub_self, mul_zero]
    rw [← hσV_inv u, ← hσV_inv v, sub_eq_zero.1 h0]
  have hΦ_surj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).1 hΦ_inj
  have hdual_V : ∀ ℓ : V →ₗ[K] K, ∃ w : V, ∀ x : V, B (σV w) x = ℓ x := fun ℓ => by
    obtain ⟨w, hw⟩ := hΦ_surj (fun i => ℓ (Pi.single i (1 : K)))
    refine ⟨w, fun x => ?_⟩
    have hx : x = ∑ i : Fin d, x i • Pi.single i (1 : K) := by
      funext r; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    rw [hsumR, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hB.2.1, map_smul, smul_eq_mul]
    have hΦi : B (σV w) (Pi.single i 1) = ℓ (Pi.single i 1) := congrFun hw i
    rw [hΦi]
  let Bases (j : ℕ) := {g : Fin j → V // LinearIndependent K g ∧ ∀ a b : Fin j, B (g a) (g b) = 0}
  have hstep : ∀ j : ℕ, j < k →
      Nat.card (Bases j) * ((p ^ f) ^ (2 * j) * (((p ^ f) ^ 2 - 1) * (p ^ f) ^ (2 * (d - 2 * j) - 3))) ≤
        Nat.card (Bases (j + 1)) := by
    intro j hj
    let _ : Fintype (Bases j) := Fintype.ofFinite _
    let _ : Fintype (Bases (j + 1)) := Fintype.ofFinite _
    have hfib : ∀ g : Bases j,
        (p ^ f) ^ (2 * j) * (((p ^ f) ^ 2 - 1) * (p ^ f) ^ (2 * (d - 2 * j) - 3)) ≤
          Nat.card {v : V // v ∉ Submodule.span K (Set.range g.1) ∧ B v v = 0 ∧ ∀ a : Fin j, B (g.1 a) v = 0} := fun g => by
      let U : Submodule K V := Submodule.span K (Set.range g.1)
      have hUdim : Module.finrank K U = j := by rw [finrank_span_eq_card g.2.1, Fintype.card_fin]
      let Uperp : Submodule K V :=
        { carrier := {v | ∀ a : Fin j, B (g.1 a) v = 0}
          add_mem' := fun hx hy a => by change B (g.1 a) (_ + _) = 0; rw [hB.1, hx a, hy a, add_zero]
          zero_mem' := fun a => hermitian_zero_right hB _
          smul_mem' := fun c _ hx a => by change B (g.1 a) (c • _) = 0; rw [hB.2.1, hx a, mul_zero] }
      have hU_le : U ≤ Uperp := Submodule.span_le.2 (by rintro _ ⟨b, rfl⟩ a; exact g.2.2 a b)
      have hdimUp : Module.finrank K Uperp = d - j := by
        let ev : V →ₗ[K] (Fin j → K) :=
          { toFun := fun v a => B (g.1 a) v
            map_add' := fun _ _ => funext fun _ => hB.1 _ _ _
            map_smul' := fun _ _ => funext fun _ => hB.2.1 _ _ _ }
        let _ : Module.Finite K V := Module.Finite.of_finite
        have hker : LinearMap.ker ev = Uperp := by ext v; simp [ev, Uperp, LinearMap.mem_ker, funext_iff]
        have hrk := LinearMap.finrank_range_add_finrank_ker ev
        let bU := Module.Basis.span g.2.1
        obtain ⟨Ucomp, hUcomp⟩ := Submodule.exists_isCompl U
        have hev_surj : Function.Surjective ev := fun y => by
          let ℓ : V →ₗ[K] K := ((bU.constr K (fun a => σ (y a))).comp (LinearMap.fst K U Ucomp)).comp
            (Submodule.prodEquivOfIsCompl U Ucomp hUcomp).symm.toLinearMap
          obtain ⟨w, hw⟩ := hdual_V ℓ
          refine ⟨σV w, funext fun a => ?_⟩
          have h1 := hw (g.1 a)
          have hpair : Submodule.prodEquivOfIsCompl U Ucomp hUcomp (bU a, 0) = g.1 a := by simp [bU]
          have h2 : ℓ (g.1 a) = σ (y a) := by
            change (bU.constr K _) ((Submodule.prodEquivOfIsCompl U Ucomp hUcomp).symm (g.1 a)).1 = σ (y a)
            rw [← hpair, LinearEquiv.symm_apply_apply]; simp
          have h3 : B (σV w) (g.1 a) = σ (y a) := h1.trans h2
          change B (g.1 a) (σV w) = y a
          rw [hB.2.2.1, h3, hσ_inv (y a)]
        rw [LinearMap.range_eq_top.2 hev_surj, finrank_top, hker, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrk
        omega
      let U_in : Submodule K Uperp := U.comap Uperp.subtype
      obtain ⟨C, hC⟩ := Submodule.exists_isCompl U_in
      have hUin_dim : Module.finrank K U_in = j := by
        have hmap : U_in.map Uperp.subtype = U := Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hU_le)
        rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Uperp.subtype Subtype.val_injective U_in), hmap, hUdim]
      have hCdim : Module.finrank K C = d - 2 * j := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq U_in C
        rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, add_zero, hUin_dim, hdimUp] at h1; omega
      have hBC : IsHermitianForm σ (fun x y : C => B x.1.1 y.1.1) :=
        ⟨fun a b c => hB.1 a.1.1 b.1.1 c.1.1, fun c a b => hB.2.1 c a.1.1 b.1.1,
         fun a b => hB.2.2.1 a.1.1 b.1.1, fun x hx => Subtype.ext (by
          have hxUp : ∀ w ∈ Uperp, B x.1.1 w = 0 := fun w hw => by
            obtain ⟨u, hu, c, hc, huc⟩ := Submodule.mem_sup.1 (show (⟨w, hw⟩ : Uperp) ∈ U_in ⊔ C by rw [hC.sup_eq_top]; trivial)
            have hw_eq : w = u.1 + c.1 := congrArg Subtype.val huc.symm
            have hxu : B x.1.1 u.1 = 0 := by
              have hu' : u.1 ∈ Submodule.span K (Set.range g.1) := hu
              rw [Finsupp.mem_span_range_iff_exists_finsupp] at hu'
              obtain ⟨coeffs, hcoeffs⟩ := hu'
              rw [← hcoeffs, Finsupp.sum, hsumR]
              exact Finset.sum_eq_zero fun a _ => by
                rw [hB.2.1, hB.2.2.1, x.1.2 a, map_zero, mul_zero]
            rw [hw_eq, hB.1, hxu, zero_add]; exact hx ⟨c, hc⟩
          let UpP : Submodule K V :=
            { carrier := {v | ∀ w ∈ Uperp, B w v = 0}
              add_mem' := fun ha hb w hw => by change B w (_ + _) = 0; rw [hB.1, ha w hw, hb w hw, add_zero]
              zero_mem' := fun w _ => hermitian_zero_right hB w
              smul_mem' := fun c _ ha w hw => by change B w (c • _) = 0; rw [hB.2.1, ha w hw, mul_zero] }
          have hU_le_UpP : U ≤ UpP := fun u hu w hw => by
            rw [Finsupp.mem_span_range_iff_exists_finsupp] at hu
            obtain ⟨coeffs, rfl⟩ := hu
            rw [Finsupp.sum, hsumR]
            exact Finset.sum_eq_zero fun a _ => by rw [hB.2.1, hB.2.2.1, hw a, map_zero, mul_zero]
          have hdimUpP : Module.finrank K UpP ≤ j := by
            let bUp := Module.finBasis K Uperp
            let ev2 : V →ₗ[K] (Fin (Module.finrank K Uperp) → K) :=
              { toFun := fun v i => B (bUp i).1 v
                map_add' := fun _ _ => funext fun _ => hB.1 _ _ _
                map_smul' := fun _ _ => funext fun _ => hB.2.1 _ _ _ }
            have hev2_surj : Function.Surjective ev2 := fun y => by
              obtain ⟨Wcomp, hWcomp⟩ := Submodule.exists_isCompl Uperp
              let ℓ : V →ₗ[K] K := ((bUp.constr K (fun i => σ (y i))).comp (LinearMap.fst K Uperp Wcomp)).comp
                (Submodule.prodEquivOfIsCompl Uperp Wcomp hWcomp).symm.toLinearMap
              obtain ⟨w, hw⟩ := hdual_V ℓ
              refine ⟨σV w, funext fun i => ?_⟩
              have h1 := hw (bUp i).1
              have hpair : Submodule.prodEquivOfIsCompl Uperp Wcomp hWcomp (bUp i, 0) = (bUp i).1 := by simp
              have h2 : ℓ (bUp i).1 = σ (y i) := by
                change (bUp.constr K _) ((Submodule.prodEquivOfIsCompl Uperp Wcomp hWcomp).symm (bUp i).1).1 = σ (y i)
                rw [← hpair, LinearEquiv.symm_apply_apply]; simp
              change B (bUp i).1 (σV w) = y i
              rw [hB.2.2.1, h1.trans h2, hσ_inv (y i)]
            have hUpP_ker : UpP ≤ LinearMap.ker ev2 := fun v hv => funext fun i => hv _ (bUp i).2
            have hrk := LinearMap.finrank_range_add_finrank_ker ev2
            rw [LinearMap.range_eq_top.2 hev2_surj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrk
            have hdimUp_eq : Module.finrank K Uperp = d - j := hdimUp
            exact (Submodule.finrank_mono hUpP_ker).trans (by omega)
          have hUpP_eq : U = UpP := Submodule.eq_of_le_of_finrank_eq hU_le_UpP (by
            have := Submodule.finrank_mono hU_le_UpP; omega)
          have hxU : x.1 ∈ U_in := by
            change x.1.1 ∈ U; rw [hUpP_eq]
            exact fun w hw => by rw [hB.2.2.1, hxUp w hw, map_zero]
          exact (Submodule.disjoint_def.1 hC.disjoint) x.1 hxU x.2)⟩
      have hC_S := card_herm_eq_c_ge_sharp hf hσ hne hBC (by change 2 ≤ Module.finrank K C; rw [hCdim]; omega) (map_zero σ)
      rw [hCdim] at hC_S
      let ψ_lift : U × {c : C // c ≠ 0 ∧ B c.1.1 c.1.1 = 0} →
          {v : V // v ∉ U ∧ B v v = 0 ∧ ∀ a : Fin j, B (g.1 a) v = 0} := fun ⟨u, c⟩ =>
        ⟨u.1 + c.1.1.1, by
          refine ⟨fun hmem => c.2.1 (Subtype.ext ?_), ?_, fun a => ?_⟩
          · have hcU : c.1.1 ∈ U_in := by
              change c.1.1.1 ∈ U
              rw [show c.1.1.1 = (u.1 + c.1.1.1) - u.1 by abel]; exact U.sub_mem hmem u.2
            exact (Submodule.disjoint_def.1 hC.disjoint) c.1.1 hcU c.1.2
          · have huu : B u.1 u.1 = 0 := by
              have hu := u.2; rw [Finsupp.mem_span_range_iff_exists_finsupp] at hu
              obtain ⟨coeffs, hcoeffs⟩ := hu; rw [← hcoeffs, Finsupp.sum, hermitian_sum_left hB]
              exact Finset.sum_eq_zero fun a _ => by
                rw [hsumR]; exact Finset.sum_eq_zero fun b _ => by
                  rw [hermitian_smul_left hB, hB.2.1, g.2.2 a b, mul_zero, mul_zero]
            have huc : B u.1 c.1.1.1 = 0 := by
              have hu := u.2; rw [Finsupp.mem_span_range_iff_exists_finsupp] at hu
              obtain ⟨coeffs, hcoeffs⟩ := hu; rw [← hcoeffs, Finsupp.sum, hermitian_sum_left hB]
              exact Finset.sum_eq_zero fun a _ => by rw [hermitian_smul_left hB, c.1.1.2 a, mul_zero]
            have hcu : B c.1.1.1 u.1 = 0 := by rw [hB.2.2.1, huc, map_zero]
            rw [hermitian_add_left hB, hB.1, hB.1, huu, huc, hcu, c.2.2]; ring
          · rw [hB.1, hU_le u.2 a, c.1.1.2 a, add_zero]⟩
      have hinj_lift : Function.Injective ψ_lift := by
        rintro ⟨u₁, c₁⟩ ⟨u₂, c₂⟩ h
        have hval : u₁.1 + c₁.1.1.1 = u₂.1 + c₂.1.1.1 := congrArg Subtype.val h
        have hdiff : c₁.1.1 - c₂.1.1 ∈ U_in := by
          change c₁.1.1.1 - c₂.1.1.1 ∈ U
          rw [show c₁.1.1.1 - c₂.1.1.1 = u₂.1 - u₁.1 by
            have := congrArg (· - u₁.1 - c₂.1.1.1) hval; simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this]
          exact U.sub_mem u₂.2 u₁.2
        have hc0 : c₁.1.1 - c₂.1.1 = 0 := (Submodule.disjoint_def.1 hC.disjoint) _ hdiff (C.sub_mem c₁.1.2 c₂.1.2)
        have hc_eq : c₁ = c₂ := Subtype.ext (Subtype.ext (sub_eq_zero.1 hc0))
        subst hc_eq
        have hu_eq : u₁ = u₂ := Subtype.ext (add_right_cancel hval)
        rw [hu_eq]
      have hle_lift := Nat.card_le_card_of_injective ψ_lift hinj_lift
      rw [Nat.card_prod, Module.natCard_eq_pow_finrank (K := K) (V := U), Nat.card_eq_fintype_card, hK,
        ← pow_mul, hUdim] at hle_lift
      exact (Nat.mul_le_mul_left _ hC_S).trans hle_lift
    let emb : (Σ g : Bases j, {v : V // v ∉ Submodule.span K (Set.range g.1) ∧ B v v = 0 ∧
        ∀ a : Fin j, B (g.1 a) v = 0}) → Bases (j + 1) := fun ⟨g, v⟩ =>
      ⟨Fin.snoc g.1 v.1, linearIndependent_fin_snoc g.2.1 v.2.1, fun a b => by
        refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
        · simp [v.2.2.1]
        · simp only [Fin.snoc_last, Fin.snoc_castSucc]; rw [hB.2.2.1, v.2.2.2 b', map_zero]
        · simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact v.2.2.2 a'
        · simp only [Fin.snoc_castSucc]; exact g.2.2 a' b'⟩
    have hinj : Function.Injective emb := by
      rintro ⟨g₁, v₁⟩ ⟨g₂, v₂⟩ h
      have hval := congrArg Subtype.val h
      have hg : g₁ = g₂ := Subtype.ext (funext fun i => by have := congrFun hval i.castSucc; simpa [emb] using this)
      subst hg
      have hv : v₁ = v₂ := Subtype.ext (by have := congrFun hval (Fin.last j); simpa [emb] using this)
      rw [hv]
    have hle := Nat.card_le_card_of_injective emb hinj
    rw [Nat.card_eq_fintype_card (α := Σ _ : Bases j, _), Fintype.card_sigma] at hle
    calc Nat.card (Bases j) * ((p ^ f) ^ (2 * j) * (((p ^ f) ^ 2 - 1) * (p ^ f) ^ (2 * (d - 2 * j) - 3)))
        = ∑ _g : Bases j, ((p ^ f) ^ (2 * j) * (((p ^ f) ^ 2 - 1) * (p ^ f) ^ (2 * (d - 2 * j) - 3))) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
      _ ≤ ∑ g : Bases j, Fintype.card {v : V // v ∉ Submodule.span K (Set.range g.1) ∧ B v v = 0 ∧
            ∀ a : Fin j, B (g.1 a) v = 0} :=
            Finset.sum_le_sum fun g _ => by
              rw [← Nat.card_eq_fintype_card (α := {v : V // v ∉ Submodule.span K (Set.range g.1) ∧ B v v = 0 ∧ ∀ a : Fin j, B (g.1 a) v = 0})]
              exact hfib g
      _ ≤ Nat.card (Bases (j + 1)) := hle
  have hprod_le : ∀ m : ℕ, m ≤ k →
      (∏ j : Fin m, ((p ^ f) ^ (2 * j.1) * (((p ^ f) ^ 2 - 1) * (p ^ f) ^ (2 * (d - 2 * j.1) - 3)))) ≤
        Nat.card (Bases m) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      exact Nat.card_pos_iff.2 ⟨⟨Fin.elim0, linearIndependent_empty_type, fun a => a.elim0⟩, inferInstance⟩
    | succ m' ih =>
      rw [Fin.prod_univ_castSucc]
      exact (Nat.mul_le_mul_right _ (ih (by omega))).trans (hstep m' (by omega))
  have hB_eq : Nat.card (Bases k) =
      Nat.card (TSHerm B k) * ∏ j : Fin k, (Fintype.card K ^ k - Fintype.card K ^ j.1) := by
    let toTS : Bases k → TSHerm B k := fun g =>
      ⟨⟨Submodule.span K (Set.range g.1), by rw [finrank_span_eq_card g.2.1, Fintype.card_fin]⟩, fun u hu v hv => by
        rw [Finsupp.mem_span_range_iff_exists_finsupp] at hu hv
        obtain ⟨cu, rfl⟩ := hu; obtain ⟨cv, rfl⟩ := hv
        rw [Finsupp.sum, Finsupp.sum, hermitian_sum_left hB]
        exact Finset.sum_eq_zero fun a _ => by
          rw [hsumR]; exact Finset.sum_eq_zero fun b _ => by
            rw [hermitian_smul_left hB, hB.2.1, g.2.2 a b, mul_zero, mul_zero]⟩
    let _ : Fintype (Bases k) := Fintype.ofFinite _
    let _ : Fintype (TSHerm B k) := Fintype.ofFinite _
    have hbij : Bases k ≃ Σ U : TSHerm B k, {g : Fin k → V // LinearIndependent K g ∧ Submodule.span K (Set.range g) = U.1.1} :=
      { toFun := fun g => ⟨toTS g, ⟨g.1, g.2.1, rfl⟩⟩
        invFun := fun ⟨U, g⟩ => ⟨g.1, g.2.1, fun a b =>
          U.2 (g.1 a) ((le_of_eq g.2.2) (Submodule.subset_span ⟨a, rfl⟩))
              (g.1 b) ((le_of_eq g.2.2) (Submodule.subset_span ⟨b, rfl⟩))⟩
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨⟨W, hW⟩, hU⟩, ⟨g, hli, hsp⟩⟩ => by dsimp only at hsp; subst hsp; rfl }
    rw [Nat.card_eq_fintype_card, Fintype.card_congr hbij, Fintype.card_sigma]
    calc ∑ U : TSHerm B k, Fintype.card {g : Fin k → V // LinearIndependent K g ∧ Submodule.span K (Set.range g) = U.1.1}
        = ∑ _U : TSHerm B k, ∏ j : Fin k, (Fintype.card K ^ k - Fintype.card K ^ j.1) :=
            Finset.sum_congr rfl fun U _ => by rw [← Nat.card_eq_fintype_card, card_ordered_bases_eq_prod]
      _ = Nat.card (TSHerm B k) * ∏ j : Fin k, (Fintype.card K ^ k - Fintype.card K ^ j.1) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  have hprod_pos : 0 < ∏ j : Fin k, (Fintype.card K ^ k - Fintype.card K ^ j.1) :=
    Finset.prod_pos fun j _ => Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by rw [hK]; nlinarith) j.2)
  have hterm : ∀ j : Fin k,
      (p ^ f) ^ (2 * d - 2 * k - 2 * j.1 - 2) * (Fintype.card K ^ k - Fintype.card K ^ j.1) ≤
        (p ^ f) ^ (2 * j.1) * (((p ^ f) ^ 2 - 1) * (p ^ f) ^ (2 * (d - 2 * j.1) - 3)) := fun j => by
    rw [hK, ← pow_mul (p ^ f) 2 k, ← pow_mul (p ^ f) 2 j.1]
    have hq_le : p ^ f ≤ (p ^ f) ^ 2 - 1 := by
      have h1 : 1 ≤ (p ^ f) ^ 2 := by nlinarith
      zify [h1]; nlinarith
    calc (p ^ f) ^ (2 * d - 2 * k - 2 * j.1 - 2) * ((p ^ f) ^ (2 * k) - (p ^ f) ^ (2 * j.1))
        ≤ (p ^ f) ^ (2 * d - 2 * k - 2 * j.1 - 2) * (p ^ f) ^ (2 * k) :=
            Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = (p ^ f) ^ (2 * j.1) * ((p ^ f) * (p ^ f) ^ (2 * (d - 2 * j.1) - 3)) := by
            rw [← pow_add, ← pow_succ', ← pow_add]; congr 1; omega
      _ ≤ (p ^ f) ^ (2 * j.1) * (((p ^ f) ^ 2 - 1) * (p ^ f) ^ (2 * (d - 2 * j.1) - 3)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq_le)
  have hsum_exp : ∑ j : Fin k, (2 * d - 2 * k - 2 * j.1 - 2) = k * (2 * d - 3 * k - 1) := by
    have hsum_id : 2 * ∑ j : Fin k, j.1 = k * (k - 1) := by
      rw [show (∑ j : Fin k, j.1) = ∑ j ∈ Finset.range k, j from Fin.sum_univ_eq_sum_range (fun x => x) k,
        mul_comm, Finset.sum_range_id_mul_two]
    have hsub : ∑ j : Fin k, (2 * d - 2 * k - 2 * j.1 - 2) + 2 * ∑ j : Fin k, j.1 = k * (2 * d - 2 * k - 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      calc ∑ j : Fin k, (2 * d - 2 * k - 2 * j.1 - 2 + 2 * j.1) = ∑ _j : Fin k, (2 * d - 2 * k - 2) :=
            Finset.sum_congr rfl fun j _ => by omega
        _ = k * (2 * d - 2 * k - 2) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    zify [show 2 * k ≤ 2 * d by omega, show 2 ≤ 2 * d - 2 * k by omega,
      show 3 * k ≤ 2 * d by omega, show 1 ≤ 2 * d - 3 * k by omega, show 1 ≤ k by omega] at hsum_id hsub ⊢
    linarith
  have hmul : (p ^ f) ^ (k * (2 * d - 3 * k - 1)) *
      ∏ j : Fin k, (Fintype.card K ^ k - Fintype.card K ^ j.1) ≤
      Nat.card (TSHerm B k) * ∏ j : Fin k, (Fintype.card K ^ k - Fintype.card K ^ j.1) := by
    rw [← hB_eq, ← hsum_exp, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact (Finset.prod_le_prod' fun j _ => hterm j).trans (hprod_le k le_rfl)
  exact Nat.le_of_mul_le_mul_right hmul hprod_pos

/-! ## 3. Large-Group Dimension & Monotonicity Bounds (`ts_bounds_of_large_*`) -/

/-- Flag double counting for `TS_{j-1} ⊂ TS_j`: whenever every `H ∈ TS_{j-1}` has at least `q^j`
extensions to `TS_j` and `TS_j` is nonempty, `|TS_{j-1}| < |TS_j|`. -/
theorem card_subspace_lt_of_flag_deg {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Finite V] {j : ℕ} (hj : 2 ≤ j)
    (A : Set (SubspaceK K V (j - 1))) (B : Set (SubspaceK K V j))
    (hBne : B.Nonempty)
    (hsub : ∀ W ∈ B, ∀ H : SubspaceK K V (j - 1), H.1 ≤ W.1 → H ∈ A)
    (hext : ∀ H ∈ A, Fintype.card K ^ j ≤ Nat.card {W : SubspaceK K V j // W ∈ B ∧ H.1 ≤ W.1}) :
    Nat.card A < Nat.card B := by
  classical
  let _ : Fintype A := Fintype.ofFinite _
  let _ : Fintype B := Fintype.ofFinite _
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  -- Every `W ∈ B` contains strictly fewer than `|K|^j` hyperplanes `H` (since `|ℙ(W^*)| = (q^j - 1)/(q - 1) < q^j`).
  have hhyp_lt : ∀ W : B, Nat.card {H : SubspaceK K V (j - 1) // H ∈ A ∧ H.1 ≤ W.1.1} < Fintype.card K ^ j := by
    intro W
    -- Map each hyperplane `H ≤ W` to a nonzero functional `ℓ ∈ (W.1 →ₗ K) / Kˣ = ℙ K (W.1 →ₗ K)` vanishing on `H`!
    let _ : Module.Finite K V := Module.Finite.of_finite
    let bW : Module.Basis (Fin j) K W.1.1 := (Module.finBasis K W.1.1).reindex (finCongr W.1.2)
    have hex_f : ∀ H : {H : SubspaceK K V (j - 1) // H ∈ A ∧ H.1 ≤ W.1.1},
        ∃ P : ℙ K (Fin j → K), ∀ w : W.1.1, w.1 ∈ H.1.1 ↔ ∑ i : Fin j, P.rep i * bW.repr w i = 0 := fun H => by
      let H_in : Submodule K W.1.1 := H.1.1.comap W.1.1.subtype
      have hHdim : Module.finrank K H_in = j - 1 := by
        have hmap : H_in.map W.1.1.subtype = H.1.1 := Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using H.2.2)
        rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective W.1.1.subtype Subtype.val_injective H_in), hmap, H.1.2]
      have hqdim : Module.finrank K (W.1.1 ⧸ H_in) = 1 := by
        have := Submodule.finrank_quotient_add_finrank H_in; rw [hHdim, W.1.2] at this; omega
      let bQ : Module.Basis (Fin 1) K (W.1.1 ⧸ H_in) := (Module.finBasis K (W.1.1 ⧸ H_in)).reindex (finCongr hqdim)
      let ℓ : W.1.1 →ₗ[K] K := ((LinearEquiv.funUnique (Fin 1) K K).toLinearMap.comp bQ.equivFun.toLinearMap).comp (Submodule.mkQ H_in)
      have hker : LinearMap.ker ℓ = H_in := by
        ext w; simp only [LinearMap.mem_ker, ℓ, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      let c : Fin j → K := fun i => ℓ (bW i)
      have hc0 : c ≠ 0 := fun h0 => by
        have hℓ0 : ℓ = 0 := bW.ext fun i => congrFun h0 i
        have htop : H_in = ⊤ := by rw [← hker, hℓ0, LinearMap.ker_zero]
        have := congrArg (fun S : Submodule K W.1.1 => Module.finrank K S) htop
        rw [hHdim, finrank_top, W.1.2] at this; omega
      let P : ℙ K (Fin j → K) := Projectivization.mk K c hc0
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff K P.rep c P.rep_ne_zero hc0).1 (Projectivization.mk_rep P)
      refine ⟨P, fun w => ?_⟩
      have hsum : ℓ w = ∑ i : Fin j, c i * bW.repr w i := by
        conv_lhs => rw [← bW.sum_repr w]
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
      have hsumP : ∑ i : Fin j, P.rep i * bW.repr w i = (a : K) * ℓ w := by
        rw [hsum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi := congrFun ha.symm i; simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul] at hi
        rw [hi]; ring
      rw [hsumP, mul_eq_zero, or_iff_right a.ne_zero]
      exact (show w.1 ∈ H.1.1 ↔ w ∈ H_in from Iff.rfl).trans (by rw [← hker, LinearMap.mem_ker])
    let toP : {H : SubspaceK K V (j - 1) // H ∈ A ∧ H.1 ≤ W.1.1} → ℙ K (Fin j → K) :=
      fun H => Classical.choose (hex_f H)
    have hinj : Function.Injective toP := fun H₁ H₂ h => by
      have h1 := Classical.choose_spec (hex_f H₁)
      have h2 := Classical.choose_spec (hex_f H₂)
      dsimp only [toP] at h
      rw [h] at h1
      apply Subtype.ext; apply Subtype.ext; ext v
      constructor
      · intro hv; exact (h2 ⟨v, H₁.2.2 hv⟩).2 ((h1 ⟨v, H₁.2.2 hv⟩).1 hv)
      · intro hv; exact (h1 ⟨v, H₂.2.2 hv⟩).2 ((h2 ⟨v, H₂.2.2 hv⟩).1 hv)
    have hPG_lt : Nat.card (ℙ K (Fin j → K)) < Fintype.card K ^ j := by
      have hmul := card_projectivization_mul_g4 K j
      have hlt : Nat.card (ℙ K (Fin j → K)) * (Fintype.card K - 1) < Fintype.card K ^ j * (Fintype.card K - 1) := by
        rw [hmul]
        have hpos : 1 ≤ Fintype.card K ^ j := Nat.one_le_pow j _ (by omega)
        have hq1 : 1 ≤ Fintype.card K - 1 := by omega
        calc Fintype.card K ^ j - 1 < Fintype.card K ^ j := Nat.sub_lt hpos (by omega)
          _ ≤ Fintype.card K ^ j * (Fintype.card K - 1) := Nat.le_mul_of_pos_right _ hq1
      exact Nat.lt_of_mul_lt_mul_right hlt
    exact lt_of_le_of_lt (Nat.card_le_card_of_injective toP hinj) hPG_lt
  -- Double count flags `F = {(H, W) ∈ A × B : H ≤ W}`!
  let Flags := {p : A × B // p.1.1.1 ≤ p.2.1.1}
  let _ : Fintype Flags := Fintype.ofFinite _
  let _ : ∀ H : A, Fintype {W : SubspaceK K V j // W ∈ B ∧ H.1.1 ≤ W.1} := fun _ => Fintype.ofFinite _
  let _ : ∀ W : B, Fintype {H : SubspaceK K V (j - 1) // H ∈ A ∧ H.1 ≤ W.1.1} := fun _ => Fintype.ofFinite _
  have hL : Nat.card A * Fintype.card K ^ j ≤ Nat.card Flags := by
    have hbij : Flags ≃ Σ H : A, {W : SubspaceK K V j // W ∈ B ∧ H.1.1 ≤ W.1} :=
      { toFun := fun ⟨⟨H, W⟩, h⟩ => ⟨H, ⟨W.1, W.2, h⟩⟩
        invFun := fun ⟨H, ⟨W, hW, h⟩⟩ => ⟨⟨H, ⟨W, hW⟩⟩, h⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Nat.card_eq_fintype_card (α := Flags), Fintype.card_congr hbij, Fintype.card_sigma]
    calc Nat.card A * Fintype.card K ^ j = ∑ _H : A, Fintype.card K ^ j := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
      _ ≤ ∑ H : A, Fintype.card {W : SubspaceK K V j // W ∈ B ∧ H.1.1 ≤ W.1} :=
            Finset.sum_le_sum fun H _ => by
              rw [← Nat.card_eq_fintype_card (α := {W : SubspaceK K V j // W ∈ B ∧ H.1.1 ≤ W.1})]
              exact hext H.1 H.2
  have hR : Nat.card Flags < Nat.card B * Fintype.card K ^ j := by
    have hbij : Flags ≃ Σ W : B, {H : SubspaceK K V (j - 1) // H ∈ A ∧ H.1 ≤ W.1.1} :=
      { toFun := fun ⟨⟨H, W⟩, h⟩ => ⟨W, ⟨H.1, H.2, h⟩⟩
        invFun := fun ⟨W, ⟨H, hH, h⟩⟩ => ⟨⟨⟨H, hH⟩, W⟩, h⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Nat.card_eq_fintype_card (α := Flags), Fintype.card_congr hbij, Fintype.card_sigma]
    obtain ⟨W₀, hW₀⟩ := hBne
    have hneB : (Finset.univ : Finset B).Nonempty := ⟨⟨W₀, hW₀⟩, Finset.mem_univ _⟩
    calc ∑ W : B, Fintype.card {H : SubspaceK K V (j - 1) // H ∈ A ∧ H.1 ≤ W.1.1}
        < ∑ _W : B, Fintype.card K ^ j :=
          Finset.sum_lt_sum_of_nonempty hneB fun W _ => by rw [← Nat.card_eq_fintype_card]; exact hhyp_lt W
      _ = Nat.card B * Fintype.card K ^ j := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hL hR)

/-- Large-group `TS_k` dimension & monotonicity bounds for `Sp`. -/
theorem ts_bounds_of_large_sp {p e d k n : ℕ} [Fact p.Prime] (he : 1 ≤ e)
    (hd4 : 4 ≤ d) (hk2 : 2 ≤ k) (h2k : 2 * k ≤ d)
    (B : LinearMap.BilinForm (GaloisField p e) (Fin d → GaloisField p e))
    (hAlt : B.IsAlt) (hNd : B.Nondegenerate)
    (hn : n = Nat.card (TSAlt B k))
    (hbig : g4Cutoff n < Nat.card (PGammaSp (GaloisField p e) (Fin d → GaloisField p e) B)) :
    24 ≤ d ∧ 3 * k + 6 ≤ d ∧
      Nat.card (ℙ (GaloisField p e) (Fin d → GaloisField p e)) ≤ n := by
  let K := GaloisField p e
  let V := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = p ^ e := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p e (by omega)]
  have hq2 : 2 ≤ p ^ e := le_trans (Fact.out : p.Prime).two_le
    (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos he)
  have he_lt : e < p ^ e := by have := le_prime_pow_sub_one (Fact.out : p.Prime).two_le he; omega
  have hTS := card_TSAlt_ge B hAlt hNd (by omega) h2k
  rw [hK, ← hn] at hTS
  have hord := card_PGammaSp_le he (by omega) B hAlt hNd
  have hexp_lt : 16 * (k * (2 * d - 3 * k + 1) / 2) < d * (d + 1) / 2 + 1 := by
    by_contra hge; push Not at hge
    have hlo : (p ^ e) ^ (16 * (k * (2 * d - 3 * k + 1) / 2)) ≤ g4Cutoff n := by
      unfold g4Cutoff; rw [mul_comm 16, pow_mul]
      exact Nat.pow_le_pow_left (hTS.trans (Nat.le_mul_of_pos_left n (by norm_num))) 16
    have hup : Nat.card (PGammaSp K V B) < (p ^ e) ^ (d * (d + 1) / 2 + 1) :=
      calc Nat.card (PGammaSp K V B) ≤ e * (p ^ e) ^ (d * (d + 1) / 2) := hord
        _ < p ^ e * (p ^ e) ^ (d * (d + 1) / 2) := Nat.mul_lt_mul_of_pos_right he_lt (pow_pos (by omega) _)
        _ = (p ^ e) ^ (d * (d + 1) / 2 + 1) := (pow_succ' _ _).symm
    exact absurd (lt_of_le_of_lt (hlo.trans' (Nat.pow_le_pow_right (by omega) hge)) hbig) (not_lt_of_ge hup.le)
  have hkd_ineq : 16 * (k * (2 * d - 3 * k + 1)) ≤ d * (d + 1) + 16 := by omega
  have hd24 : 24 ≤ d := by
    by_contra hlt
    by_cases hk2_eq : k = 2
    · subst hk2_eq
      have h1 : 2 * d - 3 * 2 + 1 + 6 = 2 * d + 1 := by omega
      nlinarith
    · have hk3 : 3 ≤ k := by omega
      have h2 : d + 2 ≤ 2 * (2 * d - 3 * k + 1) := by omega
      have h3 : 3 * (d + 2) ≤ 2 * (k * (2 * d - 3 * k + 1)) := by
        calc 3 * (d + 2) ≤ k * (d + 2) := Nat.mul_le_mul_right _ hk3
          _ ≤ k * (2 * (2 * d - 3 * k + 1)) := Nat.mul_le_mul_left _ h2
          _ = 2 * (k * (2 * d - 3 * k + 1)) := by ring
      nlinarith
  have h3k6 : 3 * k + 6 ≤ d := by
    by_contra hlt
    have h1 : d - 5 ≤ 3 * k := by omega
    have h2 : d + 2 ≤ 2 * (2 * d - 3 * k + 1) := by omega
    have h3 : (d - 5) * (d + 2) ≤ 6 * (k * (2 * d - 3 * k + 1)) := by
      calc (d - 5) * (d + 2) ≤ (3 * k) * (d + 2) := Nat.mul_le_mul_right _ h1
        _ ≤ (3 * k) * (2 * (2 * d - 3 * k + 1)) := Nat.mul_le_mul_left _ h2
        _ = 6 * (k * (2 * d - 3 * k + 1)) := by ring
    zify [show 5 ≤ d by omega] at h3 hkd_ineq
    nlinarith
  have hS_le : Nat.card (ℙ K V) ≤ n := by
    have hPG : Nat.card (ℙ K V) ≤ (p ^ e) ^ d := by rw [← hK]; exact card_PG_le_pow
    have hexp : d ≤ k * (2 * d - 3 * k + 1) / 2 := by
      have h1 : d + 7 ≤ 2 * d - 3 * k + 1 := by omega
      have h2d : 2 * d ≤ k * (2 * d - 3 * k + 1) := by nlinarith
      omega
    exact hPG.trans ((Nat.pow_le_pow_right (by omega) hexp).trans hTS)
  exact ⟨hd24, h3k6, hS_le⟩

/-- Large-group `TS_k` dimension & monotonicity bounds for `SU`. -/
theorem ts_bounds_of_large_su {p f d k n : ℕ} [Fact p.Prime] (hf : 1 ≤ f)
    (hd4 : 4 ≤ d) (hk2 : 2 ≤ k) (h2k : 2 * k ≤ d)
    (σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f))
    (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl _)
    (B : (Fin d → GaloisField p (2 * f)) → (Fin d → GaloisField p (2 * f)) → GaloisField p (2 * f))
    (hB : IsHermitianForm σ B)
    (hn : n = Nat.card (TSHerm B k))
    (hbig : g4Cutoff n < Nat.card (PGammaU (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B)) :
    24 ≤ d ∧ 3 * k + 6 ≤ d ∧
      Nat.card {P : ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) // B P.rep P.rep = 0} ≤ n := by
  let K := GaloisField p (2 * f)
  let V := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = (p ^ f) ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p (2 * f) (by omega), mul_comm 2 f, pow_mul]
  have hq0_2 : 2 ≤ p ^ f := le_trans (Fact.out : p.Prime).two_le
    (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos hf)
  have h2f_lt : 2 * f < (p ^ f) ^ 2 := by
    have h1 : f + 1 ≤ p ^ f := by have := le_prime_pow_sub_one (Fact.out : p.Prime).two_le hf; omega
    nlinarith
  have hTS := card_TSHerm_ge hf σ hσ hne B hB (by omega) h2k
  rw [← hn] at hTS
  have hord := card_PGammaU_le hf (by omega) B hB
  have hexp_lt : 16 * (k * (2 * d - 3 * k - 1)) < d * (d + 1) + 2 := by
    by_contra hge; push Not at hge
    have hlo : (p ^ f) ^ (16 * (k * (2 * d - 3 * k - 1))) ≤ g4Cutoff n := by
      unfold g4Cutoff; rw [mul_comm 16, pow_mul]
      exact Nat.pow_le_pow_left (hTS.trans (Nat.le_mul_of_pos_left n (by norm_num))) 16
    have hup : Nat.card (PGammaU K V B) < (p ^ f) ^ (d * (d + 1) + 2) :=
      calc Nat.card (PGammaU K V B) ≤ 2 * f * (p ^ f) ^ (d * (d + 1)) := hord
        _ < (p ^ f) ^ 2 * (p ^ f) ^ (d * (d + 1)) := Nat.mul_lt_mul_of_pos_right h2f_lt (pow_pos (by omega) _)
        _ = (p ^ f) ^ (d * (d + 1) + 2) := by rw [← pow_add, add_comm]
    exact absurd (lt_of_le_of_lt (hlo.trans' (Nat.pow_le_pow_right (by omega) hge)) hbig) (not_lt_of_ge hup.le)
  have hd24 : 24 ≤ d := by
    by_contra hlt
    by_cases hk2_eq : k = 2
    · subst hk2_eq
      have h1 : 2 * d - 3 * 2 - 1 + 7 = 2 * d := by omega
      nlinarith
    · by_cases hk3_eq : k = 3
      · subst hk3_eq
        have h1 : 2 * d - 3 * 3 - 1 + 10 = 2 * d := by omega
        nlinarith
      · have hk4 : 4 ≤ k := by omega
        have h2 : d - 2 ≤ 2 * (2 * d - 3 * k - 1) := by omega
        have h3 : 4 * (d - 2) ≤ 2 * (k * (2 * d - 3 * k - 1)) := by
          calc 4 * (d - 2) ≤ k * (d - 2) := Nat.mul_le_mul_right _ hk4
            _ ≤ k * (2 * (2 * d - 3 * k - 1)) := Nat.mul_le_mul_left _ h2
            _ = 2 * (k * (2 * d - 3 * k - 1)) := by ring
        zify [show 2 ≤ d by omega] at h3 hexp_lt
        nlinarith
  have h3k6 : 3 * k + 6 ≤ d := by
    by_contra hlt
    have h1 : d - 5 ≤ 3 * k := by omega
    have h2 : d - 2 ≤ 2 * (2 * d - 3 * k - 1) := by omega
    have h3 : (d - 5) * (d - 2) ≤ 6 * (k * (2 * d - 3 * k - 1)) := by
      calc (d - 5) * (d - 2) ≤ (3 * k) * (d - 2) := Nat.mul_le_mul_right _ h1
        _ ≤ (3 * k) * (2 * (2 * d - 3 * k - 1)) := Nat.mul_le_mul_left _ h2
        _ = 6 * (k * (2 * d - 3 * k - 1)) := by ring
    zify [show 5 ≤ d by omega, show 2 ≤ d by omega] at h3 hexp_lt
    nlinarith
  have hS_le : Nat.card {P : ℙ K V // B P.rep P.rep = 0} ≤ n := by
    have hS_PG : Nat.card {P : ℙ K V // B P.rep P.rep = 0} ≤ Nat.card (ℙ K V) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have hPG : Nat.card (ℙ K V) ≤ (p ^ f) ^ (2 * d) := by
      have := card_PG_le_pow (K := K) (d := d); rwa [hK, ← pow_mul] at this
    have h1 : d + 5 ≤ 2 * d - 3 * k - 1 := by omega
    have hexp : 2 * d ≤ k * (2 * d - 3 * k - 1) := by nlinarith
    exact hS_PG.trans (hPG.trans ((Nat.pow_le_pow_right (by omega) hexp).trans hTS))
  exact ⟨hd24, h3k6, hS_le⟩

end G4TSBoundsSpU

end GaloisGroups.E2E.Primitive
