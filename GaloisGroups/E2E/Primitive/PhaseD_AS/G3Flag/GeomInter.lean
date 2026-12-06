import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.Geom
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.GeomCount
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.GeomSp

/-!
# Family `G3` Point-Hyperplane Intersection Counts & Incidence Uniqueness (`PhaseD_AS.G3Flag.GeomInter`)
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization Matrix

noncomputable section InterCounts

open scoped Classical

private theorem card_dotInc_counts (K : Type*) [Field K] [Fintype K] {d : ℕ} [NeZero d]
    (hd : 3 ≤ d) (P : ℙ K (Fin d → K)) :
    Nat.card { Q : ℙ K (Fin d → K) // dotInc P Q } = qBinom (Fintype.card K) (d - 1) 1 ∧
    Nat.card { Q : ℙ K (Fin d → K) // ¬ dotInc P Q } = Fintype.card K ^ (d - 1) ∧
    0 < qBinom (Fintype.card K) (d - 1) 1 ∧
    qBinom (Fintype.card K) (d - 1) 1 < Fintype.card K ^ (d - 1) := by
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hdimP : Module.finrank K (dotPerp P.submodule) = d - 1 := by
    rw [finrank_dotPerp, Projectivization.submodule_eq, finrank_span_singleton P.rep_ne_zero]
  let eH : (Fin (d - 1) → K) ≃ₗ[K] dotPerp P.submodule :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hdimP])
  have hinc_card : Nat.card { Q : ℙ K (Fin d → K) // dotInc P Q } = qBinom (Fintype.card K) (d - 1) 1 := by
    rw [← card_PG_eq_qBinom K (d - 1)]
    refine Nat.card_congr
      { toFun := fun ⟨Q, hQ⟩ =>
          Projectivization.mk K (eH.symm ⟨Q.rep, fun w hw => by
            rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hw
            obtain ⟨c, rfl⟩ := hw
            rw [LinearMap.BilinForm.smul_right, dotBilin_symm, hQ, mul_zero]⟩)
            (fun h => Q.rep_ne_zero (congrArg Subtype.val (eH.symm.injective (h.trans (map_zero eH.symm).symm))))
        invFun := fun R =>
          ⟨Projectivization.mk K (eH R.rep).1 (fun h => R.rep_ne_zero (eH.injective (Subtype.ext (by simpa using h)))), by
            have hmk : dotInc (Projectivization.mk K P.rep P.rep_ne_zero)
                (Projectivization.mk K (eH R.rep).1
                  (fun h => R.rep_ne_zero (eH.injective (Subtype.ext (by simpa using h))))) := by
              rw [dotInc_mk_iff, dotBilin_symm]
              exact (eH R.rep).2 P.rep (by rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _)
            rwa [Projectivization.mk_rep P] at hmk⟩
        left_inv := fun ⟨Q, hQ⟩ => Subtype.ext (by
          dsimp only
          refine Eq.trans ?_ (Projectivization.mk_rep Q)
          rw [Projectivization.mk_eq_mk_iff]
          have hQmem : Q.rep ∈ dotPerp P.submodule := fun w hw => by
            rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hw
            obtain ⟨c, rfl⟩ := hw
            rw [LinearMap.BilinForm.smul_right, dotBilin_symm, hQ, mul_zero]
          have hne : eH.symm ⟨Q.rep, hQmem⟩ ≠ 0 :=
            fun h => Q.rep_ne_zero (congrArg Subtype.val (eH.symm.injective (h.trans (map_zero eH.symm).symm)))
          have hrep := Projectivization.mk_rep (Projectivization.mk K (eH.symm ⟨Q.rep, hQmem⟩) hne)
          rw [Projectivization.mk_eq_mk_iff] at hrep
          obtain ⟨c, hc⟩ := hrep
          refine ⟨c, ?_⟩
          have h1 := congrArg (fun v => (eH v).1) hc
          simpa [Units.smul_def, SetLike.val_smul] using h1)
        right_inv := fun R => by
          dsimp only
          refine Eq.trans ?_ (Projectivization.mk_rep R)
          rw [Projectivization.mk_eq_mk_iff]
          have hne : (eH R.rep).1 ≠ 0 := fun h => R.rep_ne_zero (eH.injective (Subtype.ext (by simpa using h)))
          have hrep := Projectivization.mk_rep (Projectivization.mk K (eH R.rep).1 hne)
          rw [Projectivization.mk_eq_mk_iff] at hrep
          obtain ⟨c, hc⟩ := hrep
          refine ⟨c, ?_⟩
          have hsub : (c : K) • eH R.rep =
              ⟨(Projectivization.mk K (eH R.rep).1 hne).rep, fun w hw => by
                rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hw
                obtain ⟨a, rfl⟩ := hw
                rw [LinearMap.BilinForm.smul_right, dotBilin_symm]
                have hmk : dotInc (Projectivization.mk K P.rep P.rep_ne_zero)
                    (Projectivization.mk K (eH R.rep).1 hne) := by
                  rw [dotInc_mk_iff, dotBilin_symm]
                  exact (eH R.rep).2 P.rep (by rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _)
                rw [Projectivization.mk_rep P] at hmk
                rw [hmk, mul_zero]⟩ := Subtype.ext (by simpa [Units.smul_def, SetLike.val_smul] using hc)
          have h1 := congrArg eH.symm hsub
          simpa [Units.smul_def] using h1 }
  have hnon_card : Nat.card { Q : ℙ K (Fin d → K) // ¬ dotInc P Q } = Fintype.card K ^ (d - 1) := by
    let _ : Fintype (ℙ K (Fin d → K)) := Fintype.ofFinite _
    have htot : Nat.card (ℙ K (Fin d → K)) =
        Nat.card { Q : ℙ K (Fin d → K) // dotInc P Q } +
        Nat.card { Q : ℙ K (Fin d → K) // ¬ dotInc P Q } := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      have h1 := Fintype.card_subtype_compl (fun Q : ℙ K (Fin d → K) => dotInc P Q)
      have h2 := Fintype.card_subtype_le (fun Q : ℙ K (Fin d → K) => dotInc P Q)
      omega
    rw [card_PG_eq_qBinom, hinc_card, qBinom_one_eq_sum, qBinom_one_eq_sum] at htot
    have hsum : ∑ j ∈ Finset.range d, Fintype.card K ^ j =
        (∑ j ∈ Finset.range (d - 1), Fintype.card K ^ j) + Fintype.card K ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, Finset.sum_range_succ]
    omega
  have hpos : 0 < qBinom (Fintype.card K) (d - 1) 1 := by
    rw [qBinom_one_eq_sum]
    calc 0 < 1 := by omega
      _ = Fintype.card K ^ 0 := by simp
      _ ≤ ∑ j ∈ Finset.range (d - 1), Fintype.card K ^ j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  have hlt : qBinom (Fintype.card K) (d - 1) 1 < Fintype.card K ^ (d - 1) := by
    have hmul := qBinom_one_mul_sub (Fintype.card K) (d - 1) (by omega)
    have hle : qBinom (Fintype.card K) (d - 1) 1 ≤ qBinom (Fintype.card K) (d - 1) 1 * (Fintype.card K - 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  exact ⟨hinc_card, hnon_card, hpos, hlt⟩

set_option maxHeartbeats 600000 in
/-- `|B_PG P ∩ B_PGstar Q|` depends ONLY on `dotInc P Q` and takes two strictly distinct values,
with `dotInc P Q` always being the strict minority across `Q` (`[d - 1]_q < q^(d - 1)`). -/
theorem flagK_inter_card_iff (K : Type*) [Field K] [Fintype K] {d k : ℕ} [NeZero d]
    (hd : 3 ≤ d) (hk : 1 ≤ k) (h2k : 2 * k < d) (isAnti : Bool) :
    ∃ (cInc cNon : ℕ), cInc ≠ cNon ∧
      (∀ (P Q : ℙ K (Fin d → K)),
        Nat.card { x : FlagGeom K d k isAnti // P.submodule ≤ x.1.1 ∧ x.1.2 ≤ dotPerp Q.submodule } =
          if dotInc P Q then cInc else cNon) ∧
      (∀ P : ℙ K (Fin d → K),
        Nat.card { Q : ℙ K (Fin d → K) // dotInc P Q } = qBinom (Fintype.card K) (d - 1) 1 ∧
        Nat.card { Q : ℙ K (Fin d → K) // ¬ dotInc P Q } = Fintype.card K ^ (d - 1) ∧
        0 < qBinom (Fintype.card K) (d - 1) 1 ∧
        qBinom (Fintype.card K) (d - 1) 1 < Fintype.card K ^ (d - 1)) := by
  let cnt (P Q : ℙ K (Fin d → K)) : ℕ :=
    Nat.card { x : FlagGeom K d k isAnti // P.submodule ≤ x.1.1 ∧ x.1.2 ≤ dotPerp Q.submodule }
  -- `GL_d(K)` preserves `cnt`
  have hcnt_gl : ∀ (g : GammaL K (Fin d → K)) (P Q : ℙ K (Fin d → K)),
      cnt (projHom K _ g P) (projHom K _ (dualGammaL g) Q) = cnt P Q := fun g P Q => by
    have hsub_P : (projHom K (Fin d → K) g P).submodule = mapSubmodule g P.submodule := by
      rw [show projHom K (Fin d → K) g = projPerm g from rfl, ← Projectivization.mk_rep P,
        projPerm_mk g P.rep P.rep_ne_zero (GammaL_apply_ne_zero g P.rep_ne_zero),
        Projectivization.submodule_mk, Projectivization.submodule_mk]
      ext v; simp only [Submodule.mem_span_singleton, mem_mapSubmodule]
      constructor
      · rintro ⟨c, rfl⟩
        refine ⟨(gammaSigma K _ g).symm c • P.rep, ⟨_, rfl⟩, ?_⟩
        rw [gammaSigma_spec, RingEquiv.apply_symm_apply]
      · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
        exact ⟨gammaSigma K _ g c, (gammaSigma_spec g c P.rep).symm⟩
    have hsub_Q : dotPerp (projHom K (Fin d → K) (dualGammaL g) Q).submodule =
        mapSubmodule g (dotPerp Q.submodule) := by
      have hQ : (projHom K (Fin d → K) (dualGammaL g) Q).submodule = mapSubmodule (dualGammaL g) Q.submodule := by
        rw [show projHom K (Fin d → K) (dualGammaL g) = projPerm (dualGammaL g) from rfl,
          ← Projectivization.mk_rep Q,
          projPerm_mk (dualGammaL g) Q.rep Q.rep_ne_zero (GammaL_apply_ne_zero (dualGammaL g) Q.rep_ne_zero),
          Projectivization.submodule_mk, Projectivization.submodule_mk]
        ext v; simp only [Submodule.mem_span_singleton, mem_mapSubmodule]
        constructor
        · rintro ⟨c, rfl⟩
          refine ⟨(gammaSigma K _ (dualGammaL g)).symm c • Q.rep, ⟨_, rfl⟩, ?_⟩
          rw [gammaSigma_spec, RingEquiv.apply_symm_apply]
        · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
          exact ⟨gammaSigma K _ (dualGammaL g) c, (gammaSigma_spec (dualGammaL g) c Q.rep).symm⟩
      rw [hQ]; ext v; simp only [mem_dotPerp, mem_mapSubmodule]
      constructor
      · intro hv
        refine ⟨(g⁻¹ : Perm _) v, fun w hw => ?_, by simp⟩
        have h1 := hv ((dualGammaL g : Perm _) w) ⟨w, hw, rfl⟩
        have h2 := dotBilin_dualGammaL g ((g⁻¹ : Perm _) v) w
        have hg : (g : Perm _) ((g⁻¹ : Perm _) v) = v := by simp
        rw [hg, h1] at h2
        exact (gammaSigma K _ g).injective (h2.symm.trans (map_zero _).symm)
      · rintro ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩
        rw [dotBilin_dualGammaL, hu w hw, map_zero]
    refine Nat.card_congr
      { toFun := fun ⟨x, hxP, hxQ⟩ =>
          ⟨(flagGammaLHom K d k isAnti g)⁻¹ x,
            by rw [← map_inv]; change P.submodule ≤ mapSubmodule g⁻¹ x.1.1
               rw [hsub_P] at hxP; intro v hv
               have hgv : (g : Perm _) v ∈ x.1.1 := hxP ⟨v, hv, rfl⟩
               exact ⟨(g : Perm _) v, hgv, Equiv.symm_apply_apply (g : Perm _) v⟩,
            by rw [← map_inv]; change mapSubmodule g⁻¹ x.1.2 ≤ dotPerp Q.submodule
               rw [hsub_Q] at hxQ; rintro _ ⟨w, hw, rfl⟩; obtain ⟨u, hu, heq⟩ := hxQ hw
               have : (g⁻¹ : Perm _) w = u := by
                 rw [← heq]; exact Equiv.symm_apply_apply (g : Perm _) u
               exact this ▸ hu⟩
        invFun := fun ⟨x, hxP, hxQ⟩ =>
          ⟨flagGammaLHom K d k isAnti g x,
            by rw [hsub_P]; change mapSubmodule g P.submodule ≤ mapSubmodule g x.1.1
               rintro _ ⟨v, hv, rfl⟩; exact ⟨v, hxP hv, rfl⟩,
            by rw [hsub_Q]; change mapSubmodule g x.1.2 ≤ mapSubmodule g (dotPerp Q.submodule)
               rintro _ ⟨v, hv, rfl⟩; exact ⟨v, hxQ hv, rfl⟩⟩
        left_inv := fun ⟨x, _, _⟩ => Subtype.ext (by simp)
        right_inv := fun ⟨x, _, _⟩ => Subtype.ext (by simp) }
  -- Transitivity on non-incident pairs `(P, Q)` (`¬ dotInc P Q`)
  have htrans_non : ∀ P₁ Q₁ P₂ Q₂ : ℙ K (Fin d → K), ¬ dotInc P₁ Q₁ → ¬ dotInc P₂ Q₂ →
      ∃ g : GammaL K (Fin d → K), projHom K _ g P₁ = P₂ ∧ projHom K _ (dualGammaL g) Q₁ = Q₂ := by
    have hca1 : coordAut d (1 : RingAut K) = 1 := Equiv.ext fun x => funext fun i => by simp [coordAut]
    have hbase : ∀ P Q : ℙ K (Fin d → K), ¬ dotInc P Q →
        ∃ L : (Fin d → K) ≃ₗ[K] (Fin d → K),
          projHom K _ ⟨linearToPerm K _ L, GLV_le_GammaL K _ ⟨L, rfl⟩⟩
            (Projectivization.mk K (Pi.single ⟨0, by omega⟩ 1) (fun h => one_ne_zero (α := K)
              (by simpa using congrFun h ⟨0, by omega⟩))) = P ∧
          projHom K _ (dualGammaL ⟨linearToPerm K _ L, GLV_le_GammaL K _ ⟨L, rfl⟩⟩)
            (Projectivization.mk K (Pi.single ⟨0, by omega⟩ 1) (fun h => one_ne_zero (α := K)
              (by simpa using congrFun h ⟨0, by omega⟩))) = Q := by
      intro P Q hPQ
      let W := dotPerp (K ∙ Q.rep)
      have hPQ0 : dotBilin K d P.rep Q.rep ≠ 0 := hPQ
      let p' := (dotBilin K d P.rep Q.rep)⁻¹ • P.rep
      have hp'Q : dotBilin K d p' Q.rep = 1 := by
        dsimp only [p']; rw [LinearMap.BilinForm.smul_left, inv_mul_cancel₀ hPQ0]
      have hW_dim : Module.finrank K W = d - 1 := by rw [finrank_dotPerp, finrank_span_singleton Q.rep_ne_zero]
      let bW : Module.Basis (Fin (d - 1)) K W := (Module.finBasis K W).reindex (finCongr hW_dim)
      let fv : Fin d → Fin d → K := fun i => if h0 : i.1 = 0 then p' else (bW ⟨i.1 - 1, by omega⟩).1
      have hli : LinearIndependent K fv := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have hdot : dotBilin K d (∑ i, c i • fv i) Q.rep = 0 := by rw [hc, map_zero, LinearMap.zero_apply]
        rw [map_sum, LinearMap.sum_apply] at hdot
        have ht : ∀ i : Fin d, dotBilin K d (c i • fv i) Q.rep = if i = ⟨0, by omega⟩ then c i else 0 := fun i => by
          rw [LinearMap.BilinForm.smul_left]
          by_cases h0 : i = ⟨0, by omega⟩
          · subst h0; simp [fv, hp'Q]
          · rw [ite_eq_right h0]; dsimp only [fv]; rw [dite_eq_right (fun h => h0 (Fin.ext h))]
            rw [(bW _).2 Q.rep (Submodule.mem_span_singleton_self _), mul_zero]
        simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hdot
        have hc0 : c ⟨0, by omega⟩ = 0 := hdot
        have hW0 : ∑ j : Fin (d - 1), c ⟨j.1 + 1, by omega⟩ • bW j = 0 := by
          apply Subtype.ext
          have htot : ∑ i : Fin d, c i • fv i = c ⟨0, by omega⟩ • p' +
              ∑ j : Fin (d - 1), c ⟨j.1 + 1, by omega⟩ • (bW j).1 := by
            have heq : (Finset.univ : Finset (Fin d)) =
                insert ⟨0, by omega⟩ (Finset.univ.image fun j : Fin (d - 1) => (⟨j.1 + 1, by omega⟩ : Fin d)) := by
              ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
              by_cases h0 : i.1 = 0
              · exact Or.inl (Fin.ext h0)
              · exact Or.inr ⟨⟨i.1 - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
            rw [heq, Finset.sum_insert (by simp),
              Finset.sum_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
            simp only [fv, ↓reduceDIte]
            congr 1
          rw [hc0, zero_smul, zero_add] at htot
          simpa [Submodule.coe_sum, SetLike.val_smul] using htot.symm.trans hc
        intro i
        by_cases hi0 : i.1 = 0
        · exact (Fin.ext (show i.1 = (⟨0, by omega⟩ : Fin d).1 from hi0)) ▸ hc0
        · have hj := Fintype.linearIndependent_iff.1 bW.linearIndependent _ hW0 ⟨i.1 - 1, by omega⟩
          convert hj using 2; exact Fin.ext (by dsimp; omega)
      let B := basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, Module.finrank_fin_fun])
      let L : (Fin d → K) ≃ₗ[K] (Fin d → K) := (Pi.basisFun K (Fin d)).equiv B (Equiv.refl _)
      have hDL : dualLin L (Pi.single ⟨0, by omega⟩ 1) = Q.rep := by
        apply sub_eq_zero.1; apply (dotBilin_nondegenerate K d).2; intro v
        rw [map_sub, sub_eq_zero]
        obtain ⟨u, rfl⟩ := L.surjective v
        rw [dotBilin_dualLin]
        have hu : u = ∑ i : Fin d, u i • Pi.single i (1 : K) := by ext j; simp [Finset.sum_apply, Pi.single_apply]
        have hdot0 : dotBilin K d u (Pi.single ⟨0, by omega⟩ (1 : K)) = u ⟨0, by omega⟩ := by
          simp only [dotBilin_apply]
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp
          · intro j _ hj; rw [Pi.single_eq_of_ne hj, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hdot0]; conv_rhs => rw [hu, map_sum, map_sum, LinearMap.sum_apply]
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · rw [map_smul, LinearMap.BilinForm.smul_left, ← Pi.basisFun_apply K (Fin d),
            show L = (Pi.basisFun K (Fin d)).equiv B (Equiv.refl _) from rfl,
            Module.Basis.equiv_apply]
          simp [B, fv, hp'Q]
        · intro i _ hi
          rw [map_smul, LinearMap.BilinForm.smul_left, ← Pi.basisFun_apply K (Fin d),
            show L = (Pi.basisFun K (Fin d)).equiv B (Equiv.refl _) from rfl,
            Module.Basis.equiv_apply]
          simp only [B, Equiv.refl_apply, coe_basisOfLinearIndependentOfCardEqFinrank, fv,
            show i.1 ≠ 0 from fun h => hi (Fin.ext h), ↓reduceDIte]
          rw [(bW _).2 Q.rep (Submodule.mem_span_singleton_self _), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      let gL : GammaL K (Fin d → K) := ⟨linearToPerm K _ L, GLV_le_GammaL K _ ⟨L, rfl⟩⟩
      have hdual_eq : (dualGammaL gL : Perm _) = linearToPerm K _ (dualLin L) := by
        have hσ : gammaSigma K _ gL = 1 := by
          rw [← MonoidHom.mem_ker, ker_gammaSigma]; exact ⟨L, rfl⟩
        have hLP : gammaLinPart gL = L := linearToPerm_injective K _ (by
          have := gammaLinPart_spec gL
          rw [hσ, hca1, one_mul] at this; exact this.symm)
        change coordAut d (gammaSigma K _ gL) * linearToPerm K _ (dualLin (gammaLinPart gL)) = _
        rw [hσ, hLP, hca1, one_mul]
      have he0' : (Pi.single ⟨0, by omega⟩ (1 : K) : Fin d → K) ≠ 0 :=
        fun h => one_ne_zero (α := K) (by simpa using congrFun h ⟨0, by omega⟩)
      refine ⟨L, ?_, ?_⟩
      · change projPerm gL (Projectivization.mk K (Pi.single ⟨0, by omega⟩ 1) he0') = P
        rw [projPerm_mk gL _ he0' (GammaL_apply_ne_zero gL he0')]
        refine Eq.trans ?_ (Projectivization.mk_rep P)
        rw [Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 (dotBilin K d P.rep Q.rep)⁻¹ (inv_ne_zero hPQ0), ?_⟩
        change _ = (Pi.basisFun K (Fin d)).equiv B (Equiv.refl _) (Pi.single ⟨0, by omega⟩ 1)
        rw [← Pi.basisFun_apply K (Fin d), Module.Basis.equiv_apply]; simp [B, fv, p']
      · change projPerm (dualGammaL gL) (Projectivization.mk K (Pi.single ⟨0, by omega⟩ 1) he0') = Q
        rw [projPerm_mk (dualGammaL gL) _ he0' (GammaL_apply_ne_zero (dualGammaL gL) he0')]
        refine Eq.trans ?_ (Projectivization.mk_rep Q)
        rw [Projectivization.mk_eq_mk_iff]
        exact ⟨1, by simp only [one_smul, hdual_eq]; exact hDL.symm⟩
    intro P₁ Q₁ P₂ Q₂ h1 h2
    obtain ⟨L₁, hP1, hQ1⟩ := hbase P₁ Q₁ h1
    obtain ⟨L₂, hP2, hQ2⟩ := hbase P₂ Q₂ h2
    let g₁ : GammaL K (Fin d → K) := ⟨linearToPerm K _ L₁, GLV_le_GammaL K _ ⟨L₁, rfl⟩⟩
    let g₂ : GammaL K (Fin d → K) := ⟨linearToPerm K _ L₂, GLV_le_GammaL K _ ⟨L₂, rfl⟩⟩
    have hdu : dualGammaL (g₂ * g₁⁻¹) = dualGammaL g₂ * (dualGammaL g₁)⁻¹ := by
      apply Subtype.ext; apply Equiv.ext; intro v
      have hld : ∀ (L : (Fin d → K) ≃ₗ[K] (Fin d → K)) (g : GammaL K (Fin d → K)),
          (g : Perm _) = linearToPerm K _ L → (dualGammaL g : Perm _) = linearToPerm K _ (dualLin L) := by
        intro L g hg
        have hσ : gammaSigma K _ g = 1 := by rw [← MonoidHom.mem_ker, ker_gammaSigma]; exact ⟨L, hg.symm⟩
        have hLP : gammaLinPart g = L := linearToPerm_injective K _ (by
          have := gammaLinPart_spec g; rw [hσ, hca1, one_mul] at this; exact this.symm.trans hg)
        change coordAut d (gammaSigma K _ g) * linearToPerm K _ (dualLin (gammaLinPart g)) = _
        rw [hσ, hLP, hca1, one_mul]
      have h12 : ((g₂ * g₁⁻¹ : GammaL K (Fin d → K)) : Perm (Fin d → K)) = linearToPerm K _ (L₂ * L₁⁻¹) := by
        change (g₂ : Perm (Fin d → K)) * (g₁ : Perm (Fin d → K))⁻¹ = _; rw [map_mul, map_inv]
      have hcomp : dualLin (L₂ * L₁⁻¹) = dualLin L₂ * (dualLin L₁)⁻¹ := by
        apply LinearEquiv.ext; intro y; apply sub_eq_zero.1; apply (dotBilin_nondegenerate K d).2; intro x
        rw [map_sub, sub_eq_zero]
        obtain ⟨u, rfl⟩ := (L₂ * L₁⁻¹).surjective x
        rw [dotBilin_dualLin]; symm
        change dotBilin K d (L₂ (L₁⁻¹ u)) (dualLin L₂ ((dualLin L₁).symm y)) = _
        rw [dotBilin_dualLin]; simpa using (dotBilin_dualLin L₁ (L₁⁻¹ u) ((dualLin L₁).symm y)).symm
      change (dualGammaL (g₂ * g₁⁻¹) : Perm (Fin d → K)) v =
        ((dualGammaL g₂ : Perm (Fin d → K)) * (dualGammaL g₁ : Perm (Fin d → K))⁻¹) v
      rw [hld _ _ h12, hld _ _ rfl, hld _ _ rfl, hcomp, map_mul, map_inv]
    refine ⟨g₂ * g₁⁻¹, ?_, ?_⟩
    · rw [map_mul, map_inv, ← hP1, Perm.mul_apply]
      change (projHom K _ g₂) ((projHom K _ g₁).symm ((projHom K _ g₁) _)) = P₂
      rw [Equiv.symm_apply_apply, hP2]
    · rw [hdu, map_mul, map_inv, ← hQ1, Perm.mul_apply]
      change (projHom K _ (dualGammaL g₂)) ((projHom K _ (dualGammaL g₁)).symm ((projHom K _ (dualGammaL g₁)) _)) = Q₂
      rw [Equiv.symm_apply_apply, hQ2]
  -- Canonical incident `(P₀, Q₀)` and non-incident `(P₀, P₀)`
  have he0 : (Pi.single ⟨0, by omega⟩ (1 : K) : Fin d → K) ≠ 0 := fun h =>
    one_ne_zero (α := K) (by simpa using congrFun h ⟨0, by omega⟩)
  have he1 : (Pi.single ⟨1, by omega⟩ (1 : K) : Fin d → K) ≠ 0 := fun h =>
    one_ne_zero (α := K) (by simpa using congrFun h ⟨1, by omega⟩)
  let P₀ : ℙ K (Fin d → K) := Projectivization.mk K (Pi.single ⟨0, by omega⟩ 1) he0
  let Q₀ : ℙ K (Fin d → K) := Projectivization.mk K (Pi.single ⟨1, by omega⟩ 1) he1
  have hinc0 : dotInc P₀ Q₀ := by
    rw [dotInc_mk_iff, dotBilin_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi; simp
    · rw [Pi.single_eq_of_ne hi, zero_mul]
  have hnon0 : ¬ dotInc P₀ P₀ := by
    rw [dotInc_mk_iff, dotBilin_apply, Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro j _ hj; rw [Pi.single_eq_of_ne hj, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Prove `cnt P₀ Q₀ ≠ cnt P₀ P₀` for both `isAnti = false` and `isAnti = true`!
  have hne : cnt P₀ Q₀ ≠ cnt P₀ P₀ := by
    cases isAnti
    · -- Flag case: `cnt P₀ P₀ = 0`, `cnt P₀ Q₀ > 0`
      have hnon_zero : cnt P₀ P₀ = 0 :=
        Nat.card_eq_zero.2 (Or.inl ⟨fun ⟨x, hxP, hxQ⟩ => hnon0 (by
          have hle : P₀.submodule ≤ dotPerp P₀.submodule := hxP.trans (x.2.2.2.trans hxQ)
          have hmem : P₀.rep ∈ P₀.submodule := by rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _
          exact hle hmem P₀.rep hmem)⟩)
      have hinc_pos : 0 < cnt P₀ Q₀ := by
        let U : Submodule K (Fin d → K) := Submodule.span K (Set.range fun j : Fin k =>
          if j.1 = 0 then (Pi.single ⟨0, by omega⟩ (1 : K) : Fin d → K) else Pi.single ⟨j.1 + 1, by omega⟩ 1)
        let W : Submodule K (Fin d → K) := Submodule.span K (Set.range fun j : Fin (d - k) =>
          if j.1 = 0 then (Pi.single ⟨0, by omega⟩ (1 : K) : Fin d → K) else Pi.single ⟨j.1 + 1, by omega⟩ 1)
        have hli : ∀ m (hm : m ≤ d - 1), LinearIndependent K (fun j : Fin m =>
            if j.1 = 0 then (Pi.single ⟨0, by omega⟩ (1 : K) : Fin d → K) else Pi.single ⟨j.1 + 1, by omega⟩ 1) := by
          intro m hm; rw [Fintype.linearIndependent_iff]; intro c hc j
          by_cases hj : j.1 = 0
          · have h0 := congrFun hc ⟨0, by omega⟩
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
            rw [Finset.sum_eq_single j] at h0
            · simpa [hj] using h0
            · intro i _ hij; split_ifs with hi
              · exact absurd (Fin.ext (hi.trans hj.symm)) hij
              · rw [Pi.single_eq_of_ne (show (⟨0, by omega⟩ : Fin d) ≠ ⟨i.1 + 1, by omega⟩ by intro h; have := congrArg Fin.val h; simp at this), mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have h1 := congrFun hc ⟨j.1 + 1, by omega⟩
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
            rw [Finset.sum_eq_single j] at h1
            · simpa [hj] using h1
            · intro i _ hij; split_ifs with hi
              · rw [Pi.single_eq_of_ne (show (⟨j.1 + 1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ by intro h; have := congrArg Fin.val h; simp at this), mul_zero]
              · rw [Pi.single_eq_of_ne (show (⟨j.1 + 1, by omega⟩ : Fin d) ≠ ⟨i.1 + 1, by omega⟩ by intro h; exact hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))), mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
        have hUdim : Module.finrank K U = k := by rw [finrank_span_eq_card (hli k (by omega)), Fintype.card_fin]
        have hWdim : Module.finrank K W = d - k := by rw [finrank_span_eq_card (hli (d - k) (by omega)), Fintype.card_fin]
        have hUW : U ≤ W := Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨⟨j.1, by omega⟩, rfl⟩)
        have hP0U : P₀.submodule ≤ U := by
          rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
          exact Submodule.subset_span ⟨⟨0, by omega⟩, by simp⟩
        have hWQ0 : W ≤ dotPerp Q₀.submodule := by
          rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩ w hw
          rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hw
          obtain ⟨c, rfl⟩ := hw
          rw [LinearMap.BilinForm.smul_right]
          have h0 : ∀ idx : Fin d, idx ≠ ⟨1, by omega⟩ →
              dotBilin K d (Pi.single idx (1 : K)) (Pi.single ⟨1, by omega⟩ 1) = 0 := fun idx hidx => by
            rw [dotBilin_apply, Finset.sum_eq_single ⟨1, by omega⟩]
            · simp [Pi.single_eq_of_ne (Ne.symm hidx)]
            · intro i _ hi; rw [Pi.single_eq_of_ne hi, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          by_cases hj : j.1 = 0
          · dsimp only; rw [ite_eq_left hj, h0 ⟨0, by omega⟩ (by intro h; have := congrArg Fin.val h; simp at this), mul_zero]
          · dsimp only; rw [ite_eq_right hj, h0 ⟨j.1 + 1, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega), mul_zero]
        have : Nonempty { x : FlagGeom K d k false // P₀.submodule ≤ x.1.1 ∧ x.1.2 ≤ dotPerp Q₀.submodule } :=
          ⟨⟨⟨(U, W), hUdim, hWdim, hUW⟩, hP0U, hWQ0⟩⟩
        exact Nat.card_pos
      omega
    · -- Antiflag case
      let F (P : ℙ K (Fin d → K)) (W : Submodule K (Fin d → K)) : ℕ :=
        Nat.card { U : Submodule K (Fin d → K) // Module.finrank K U = k ∧ P.submodule ≤ U ∧ U ⊓ W = ⊥ }
      have hbasis_W : ∀ W : Submodule K (Fin d → K), Module.finrank K W = d - k → ¬ P₀.submodule ≤ W →
          ∃ B : Module.Basis (Fin d) K (Fin d → K),
            B ⟨0, by omega⟩ = P₀.rep ∧
            Submodule.span K (Set.range fun j : Fin (d - k) => B ⟨j.1 + 1, by omega⟩) = W ∧
            0 < F P₀ W := by
        intro W hW hPW
        have hpW : P₀.rep ∉ W := fun h => hPW (by
          rw [Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem]; exact h)
        have hinf : P₀.submodule ⊓ W = ⊥ := by
          rw [Submodule.eq_bot_iff]; rintro v ⟨h1, h2⟩
          have h1' : v ∈ K ∙ P₀.rep := by rwa [← Projectivization.submodule_eq]
          rw [Submodule.mem_span_singleton] at h1'
          obtain ⟨c, rfl⟩ := h1'; by_cases hc : c = 0
          · simp [hc]
          · exact absurd (by simpa [hc] using W.smul_mem c⁻¹ h2) hpW
        obtain ⟨R, hR⟩ := Submodule.exists_isCompl (P₀.submodule ⊔ W)
        have hR_dim : Module.finrank K R = k - 1 := by
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq P₀.submodule W
          have h2 := Submodule.finrank_sup_add_finrank_inf_eq (P₀.submodule ⊔ W) R
          have hP0_dim : Module.finrank K P₀.submodule = 1 := by
            rw [Projectivization.submodule_eq, finrank_span_singleton P₀.rep_ne_zero]
          rw [hinf, finrank_bot, add_zero, hP0_dim, hW] at h1
          rw [hR.sup_eq_top, hR.inf_eq_bot, finrank_top, finrank_bot, add_zero, Module.finrank_fin_fun] at h2
          omega
        let bW : Module.Basis (Fin (d - k)) K W := (Module.finBasis K W).reindex (finCongr hW)
        let bR : Module.Basis (Fin (k - 1)) K R := (Module.finBasis K R).reindex (finCongr hR_dim)
        let fv : Fin d → Fin d → K := fun i =>
          if h0 : i.1 = 0 then P₀.rep
          else if h1 : i.1 ≤ d - k then (bW ⟨i.1 - 1, by omega⟩).1
          else (bR ⟨i.1 - (d - k + 1), by omega⟩).1
        have hspan : Submodule.span K (Set.range fv) = ⊤ := by
          rw [eq_top_iff]; intro v _
          have hd1 := Submodule.projection_add_projection_eq_self hR v
          set a1 := (P₀.submodule ⊔ W).projectionOnto R hR v
          set a2 := R.projectionOnto (P₀.submodule ⊔ W) hR.symm v
          have hv1 : v = a1.1 + a2.1 := hd1.symm
          rw [hv1]; refine Submodule.add_mem _ ?_ ?_
          · obtain ⟨p1, hp1, w1, hw1, heq⟩ := Submodule.mem_sup.1 a1.2
            rw [← heq]; refine Submodule.add_mem _ ?_ ?_
            · have hp1' : p1 ∈ K ∙ P₀.rep := by rwa [← Projectivization.submodule_eq]
              rw [Submodule.mem_span_singleton] at hp1'
              obtain ⟨c, rfl⟩ := hp1'
              exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, by omega⟩, by simp [fv]⟩)
            · have hw1' : w1 = ∑ j : Fin (d - k), bW.repr ⟨w1, hw1⟩ j • (bW j).1 := by
                have hsr := congrArg Subtype.val (bW.sum_repr ⟨w1, hw1⟩)
                rw [Submodule.coe_sum] at hsr
                simpa [SetLike.val_smul] using hsr.symm
              rw [hw1']; refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
              refine ⟨⟨j.1 + 1, by omega⟩, ?_⟩; dsimp only [fv]
              rw [dite_eq_right (by omega), dite_eq_left (by omega)]
              congr 2
          · have ha2' : a2.1 = ∑ j : Fin (k - 1), bR.repr a2 j • (bR j).1 := by
              have hsr := congrArg Subtype.val (bR.sum_repr a2)
              rw [Submodule.coe_sum] at hsr
              simpa [SetLike.val_smul] using hsr.symm
            rw [ha2']; refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
            refine ⟨⟨d - k + 1 + j.1, by omega⟩, ?_⟩; dsimp only [fv]
            rw [dite_eq_right (by omega), dite_eq_right (by omega)]
            congr 2; exact Fin.ext (by dsimp; omega)
        let B := basisOfTopLeSpanOfCardEqFinrank fv (by rw [hspan]) (by rw [Fintype.card_fin, Module.finrank_fin_fun])
        have hU_ex : ∃ U : Submodule K (Fin d → K), Module.finrank K U = k ∧ P₀.submodule ≤ U ∧ U ⊓ W = ⊥ := by
          refine ⟨P₀.submodule ⊔ R, ?_, le_sup_left, ?_⟩
          · have hinfPR : P₀.submodule ⊓ R = ⊥ :=
              le_bot_iff.1 ((inf_le_inf_right R le_sup_left).trans hR.inf_eq_bot.le)
            have h1 := Submodule.finrank_sup_add_finrank_inf_eq P₀.submodule R
            have hP0_dim : Module.finrank K P₀.submodule = 1 := by
              rw [Projectivization.submodule_eq, finrank_span_singleton P₀.rep_ne_zero]
            rw [hinfPR, finrank_bot, add_zero, hP0_dim, hR_dim] at h1; omega
          · rw [Submodule.eq_bot_iff]; rintro v ⟨hvPR, hvW⟩
            obtain ⟨p1, hp1, r1, hr1, rfl⟩ := Submodule.mem_sup.1 hvPR
            have hr1_in : r1 ∈ (P₀.submodule ⊔ W) ⊓ R :=
              ⟨by have : r1 = (p1 + r1) - p1 := by abel
                  rw [this]; exact (P₀.submodule ⊔ W).sub_mem (Submodule.mem_sup_right hvW) (Submodule.mem_sup_left hp1), hr1⟩
            rw [hR.inf_eq_bot, Submodule.mem_bot] at hr1_in
            rw [hr1_in, add_zero] at hvW ⊢
            have : p1 ∈ P₀.submodule ⊓ W := ⟨hp1, hvW⟩
            rwa [hinf, Submodule.mem_bot] at this
        obtain ⟨U₀, hU₀⟩ := hU_ex
        have : Nonempty { U : Submodule K (Fin d → K) // Module.finrank K U = k ∧ P₀.submodule ≤ U ∧ U ⊓ W = ⊥ } :=
          ⟨⟨U₀, hU₀⟩⟩
        refine ⟨B, by simp [B, fv], ?_, Nat.card_pos⟩
        apply le_antisymm
        · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
          simp only [B, coe_basisOfTopLeSpanOfCardEqFinrank, fv, show j.1 + 1 ≠ 0 by omega,
            show j.1 + 1 ≤ d - k by omega, ↓reduceDIte]
          exact (bW _).2
        · intro w hw
          have hw' : w = ∑ j : Fin (d - k), bW.repr ⟨w, hw⟩ j • (bW j).1 := by
            have hsr := congrArg Subtype.val (bW.sum_repr ⟨w, hw⟩)
            rw [Submodule.coe_sum] at hsr
            simpa [SetLike.val_smul] using hsr.symm
          rw [hw']; refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
          refine ⟨j, ?_⟩
          simp only [B, coe_basisOfTopLeSpanOfCardEqFinrank, fv, show j.1 + 1 ≠ 0 by omega,
            show j.1 + 1 ≤ d - k by omega, ↓reduceDIte]
          congr 2
      have hF_const : ∀ (W₁ W₂ : Submodule K (Fin d → K)),
          Module.finrank K W₁ = d - k → Module.finrank K W₂ = d - k →
          ¬ P₀.submodule ≤ W₁ → ¬ P₀.submodule ≤ W₂ → F P₀ W₁ = F P₀ W₂ := by
        intro W₁ W₂ hW1 hW2 hP1 hP2
        obtain ⟨B₁, hB1_0, hB1_W, _⟩ := hbasis_W W₁ hW1 hP1
        obtain ⟨B₂, hB2_0, hB2_W, _⟩ := hbasis_W W₂ hW2 hP2
        obtain ⟨L, hL⟩ : ∃ L : (Fin d → K) ≃ₗ[K] (Fin d → K), ∀ i, L (B₁ i) = B₂ i :=
          ⟨B₁.equiv B₂ (Equiv.refl _), fun i => by rw [Module.Basis.equiv_apply]; rfl⟩
        have hLP : Submodule.map L.toLinearMap P₀.submodule = P₀.submodule := by
          rw [Projectivization.submodule_eq, Submodule.map_span, Set.image_singleton]
          have h1 : L P₀.rep = P₀.rep := calc
            L P₀.rep = L (B₁ ⟨0, by omega⟩) := by rw [hB1_0]
            _ = B₂ ⟨0, by omega⟩ := hL _
            _ = P₀.rep := hB2_0
          rw [show L.toLinearMap P₀.rep = P₀.rep from h1]
        have hLW : Submodule.map L.toLinearMap W₁ = W₂ := by
          rw [← hB1_W, ← hB2_W, Submodule.map_span]
          congr 1; ext v; simp only [Set.mem_image, Set.mem_range]
          constructor
          · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, (hL ⟨j.1 + 1, by omega⟩).symm⟩
          · rintro ⟨j, rfl⟩; exact ⟨B₁ ⟨j.1 + 1, by omega⟩, ⟨j, rfl⟩, hL ⟨j.1 + 1, by omega⟩⟩
        have hmap_inf : ∀ U : Submodule K (Fin d → K),
            Submodule.map L.toLinearMap U ⊓ W₂ = Submodule.map L.toLinearMap (U ⊓ W₁) := fun U => by
          rw [← hLW]; ext v; simp only [Submodule.mem_inf, Submodule.mem_map]
          constructor
          · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩; exact ⟨a, ⟨ha, L.injective hab ▸ hb⟩, rfl⟩
          · rintro ⟨a, ⟨ha, hb⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩
        have hsymm_P : Submodule.map L.symm.toLinearMap P₀.submodule = P₀.submodule := by
          ext v; simp only [Submodule.mem_map]; constructor
          · rintro ⟨w, hw, rfl⟩; rw [← hLP] at hw; obtain ⟨u, hu, rfl⟩ := hw; simpa using hu
          · intro hv; exact ⟨L v, hLP ▸ ⟨v, hv, rfl⟩, L.symm_apply_apply v⟩
        have hsymm_W : Submodule.map L.symm.toLinearMap W₂ = W₁ := by
          ext v; simp only [Submodule.mem_map]; constructor
          · rintro ⟨w, hw, rfl⟩; rw [← hLW] at hw; obtain ⟨u, hu, rfl⟩ := hw; simpa using hu
          · intro hv; exact ⟨L v, hLW ▸ ⟨v, hv, rfl⟩, L.symm_apply_apply v⟩
        refine Nat.card_congr
          { toFun := fun ⟨U, hU, hPU, hUW⟩ =>
              ⟨Submodule.map L.toLinearMap U, by rw [(Submodule.equivMapOfInjective L.toLinearMap L.injective U).finrank_eq.symm, hU],
                by rw [← hLP]; exact Submodule.map_mono hPU, by rw [hmap_inf, hUW, Submodule.map_bot]⟩
            invFun := fun ⟨U, hU, hPU, hUW⟩ =>
              ⟨Submodule.map L.symm.toLinearMap U,
                by rw [(Submodule.equivMapOfInjective L.symm.toLinearMap L.symm.injective U).finrank_eq.symm, hU],
                by rw [← hsymm_P]; exact Submodule.map_mono hPU, by
                  rw [← hsymm_W]; ext v; simp only [Submodule.mem_inf, Submodule.mem_map, Submodule.mem_bot]
                  constructor
                  · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
                    have hab' := L.symm.injective hab
                    have h0 : a ∈ U ⊓ W₂ := ⟨ha, hab' ▸ hb⟩
                    rw [hUW, Submodule.mem_bot] at h0; simp [h0]
                  · rintro rfl; exact ⟨⟨0, U.zero_mem, map_zero _⟩, ⟨0, W₂.zero_mem, map_zero _⟩⟩⟩
            left_inv := fun ⟨U, _, _, _⟩ => Subtype.ext (by
              ext v; simp only [Submodule.mem_map]; constructor
              · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha
              · intro hv; exact ⟨L v, ⟨v, hv, rfl⟩, L.symm_apply_apply v⟩)
            right_inv := fun ⟨U, _, _, _⟩ => Subtype.ext (by
              ext v; simp only [Submodule.mem_map]; constructor
              · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha
              · intro hv; exact ⟨L.symm v, ⟨v, hv, rfl⟩, L.apply_symm_apply v⟩) }
      -- Compute `cnt P₀ Q = (#{W ≤ Q^⊥ | dim W = d - k ∧ P₀ ≰ W}) * F₀` for `Q ∈ {Q₀, P₀}`!
      let Wref : Submodule K (Fin d → K) :=
        Submodule.span K (Set.range fun j : Fin (d - k) => (Pi.single ⟨j.1 + 1, by omega⟩ (1 : K) : Fin d → K))
      have hWref_dim : Module.finrank K Wref = d - k := by
        have hli : LinearIndependent K (fun j : Fin (d - k) => (Pi.single ⟨j.1 + 1, by omega⟩ (1 : K) : Fin d → K)) := by
          rw [Fintype.linearIndependent_iff]; intro c hc j
          have hj := congrFun hc ⟨j.1 + 1, by omega⟩
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
          rw [Finset.sum_eq_single j] at hj
          · simpa using hj
          · intro i _ hij; rw [Pi.single_eq_of_ne (show (⟨j.1 + 1, by omega⟩ : Fin d) ≠ ⟨i.1 + 1, by omega⟩ by
              intro h; exact hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))), mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      have hWref_notP0 : ¬ P₀.submodule ≤ Wref := fun h => by
        have hmem : (Pi.single ⟨0, by omega⟩ (1 : K) : Fin d → K) ∈ Wref :=
          h (by rw [Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self _)
        have h0 : ∀ v ∈ Wref, v ⟨0, by omega⟩ = 0 := fun v hv => by
          refine Submodule.span_induction ?_ (by simp)
            (fun _ _ _ _ ha hb => by rw [Pi.add_apply, ha, hb, add_zero])
            (fun c _ _ ha => by rw [Pi.smul_apply, smul_eq_mul, ha, mul_zero]) hv
          rintro _ ⟨j, rfl⟩
          dsimp only
          exact Pi.single_eq_of_ne (M := fun _ : Fin d => K) (show (⟨0, by omega⟩ : Fin d) ≠ ⟨j.1 + 1, by omega⟩ by
            intro h; have := congrArg Fin.val h; dsimp at this; omega) 1
        exact one_ne_zero (α := K) (by simpa using h0 _ hmem)
      obtain ⟨-, -, -, hF0_pos⟩ := hbasis_W Wref hWref_dim hWref_notP0
      have hcnt_eq : ∀ Q : ℙ K (Fin d → K),
          cnt P₀ Q = Nat.card { W : Submodule K (Fin d → K) // Module.finrank K W = d - k ∧
            W ≤ dotPerp Q.submodule ∧ ¬ P₀.submodule ≤ W } * F P₀ Wref := fun Q => by
        let GoodW := { W : Submodule K (Fin d → K) // Module.finrank K W = d - k ∧
          W ≤ dotPerp Q.submodule ∧ ¬ P₀.submodule ≤ W }
        let X := { x : FlagGeom K d k true // P₀.submodule ≤ x.1.1 ∧ x.1.2 ≤ dotPerp Q.submodule }
        let _ : Fintype X := Fintype.ofFinite X
        let _ : Fintype GoodW := Fintype.ofFinite GoodW
        let projW : X → GoodW := fun ⟨x, hxP, hxQ⟩ =>
          ⟨x.1.2, x.2.2.1, hxQ, fun hPW => P₀.rep_ne_zero (by
            have hmem : P₀.rep ∈ x.1.1 ⊓ x.1.2 :=
              ⟨hxP (by rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _),
               hPW (by rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _)⟩
            rwa [x.2.2.2, Submodule.mem_bot] at hmem)⟩
        have hfib : ∀ W : GoodW, Fintype.card { x : X // projW x = W } = F P₀ Wref := fun W => by
          rw [← hF_const W.1 Wref W.2.1 hWref_dim W.2.2.2 hWref_notP0, ← Nat.card_eq_fintype_card]
          exact Nat.card_congr
            { toFun := fun ⟨⟨x, hxP, _⟩, hW⟩ => ⟨x.1.1, x.2.1, hxP, (congrArg Subtype.val hW) ▸ x.2.2.2⟩
              invFun := fun ⟨U, hU, hPU, hUW⟩ => ⟨⟨⟨(U, W.1), hU, W.2.1, hUW⟩, hPU, W.2.2.1⟩, rfl⟩
              left_inv := fun ⟨⟨⟨⟨U, W'⟩, _, _, _⟩, _, _⟩, hW⟩ => by
                have hWeq : W' = W.1 := congrArg Subtype.val hW; subst hWeq; rfl
              right_inv := fun ⟨_, _, _, _⟩ => rfl }
        change Nat.card X = Nat.card GoodW * F P₀ Wref
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          ← Fintype.card_congr (Equiv.sigmaFiberEquiv projW), Fintype.card_sigma,
          Finset.sum_congr rfl fun W _ => hfib W, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rw [hcnt_eq Q₀, hcnt_eq P₀]
      have hlt_good : Nat.card { W : Submodule K (Fin d → K) // Module.finrank K W = d - k ∧
            W ≤ dotPerp Q₀.submodule ∧ ¬ P₀.submodule ≤ W } <
          Nat.card { W : Submodule K (Fin d → K) // Module.finrank K W = d - k ∧
            W ≤ dotPerp P₀.submodule ∧ ¬ P₀.submodule ≤ W } := by
        have hall_eq : ∀ Q : ℙ K (Fin d → K),
            Nat.card { W : Submodule K (Fin d → K) // Module.finrank K W = d - k ∧ W ≤ dotPerp Q.submodule } =
              qBinom (Fintype.card K) (d - 1) (d - k) := fun Q => by
          have hdimQ : Module.finrank K (dotPerp Q.submodule) = d - 1 := by
            rw [finrank_dotPerp, Projectivization.submodule_eq, finrank_span_singleton Q.rep_ne_zero]
          let eQ : (Fin (d - 1) → K) ≃ₗ[K] dotPerp Q.submodule :=
            LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hdimQ])
          rw [← card_grassmann_eq_qBinom K (d - 1) (d - k)]
          refine Nat.card_congr
            { toFun := fun ⟨W, hW, hWQ⟩ =>
                ⟨(W.comap (dotPerp Q.submodule).subtype).comap eQ.toLinearMap, by
                  have h1 := (Submodule.equivMapOfInjective (dotPerp Q.submodule).subtype
                    (Submodule.injective_subtype _) (W.comap (dotPerp Q.submodule).subtype)).finrank_eq
                  rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.2 hWQ] at h1
                  have h2 := (Submodule.equivMapOfInjective eQ.toLinearMap eQ.injective
                    ((W.comap (dotPerp Q.submodule).subtype).comap eQ.toLinearMap)).finrank_eq
                  rw [Submodule.map_comap_eq_of_surjective eQ.surjective] at h2; omega⟩
              invFun := fun ⟨S, hS⟩ =>
                ⟨Submodule.map (dotPerp Q.submodule).subtype (Submodule.map eQ.toLinearMap S),
                  by rw [(Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq.symm,
                    (Submodule.equivMapOfInjective _ eQ.injective _).finrank_eq.symm, hS],
                  by rintro _ ⟨v, _, rfl⟩; exact v.2⟩
              left_inv := fun ⟨W, _, hWQ⟩ => Subtype.ext (by
                dsimp only; rw [Submodule.map_comap_eq_of_surjective eQ.surjective, Submodule.map_comap_eq,
                  Submodule.range_subtype, inf_eq_right.2 hWQ])
              right_inv := fun ⟨S, _⟩ => Subtype.ext (by
                dsimp only; rw [Submodule.comap_map_eq_of_injective (Submodule.injective_subtype _),
                  Submodule.comap_map_eq_of_injective eQ.injective]) }
        have hP0_all : Nat.card { W : Submodule K (Fin d → K) // Module.finrank K W = d - k ∧
              W ≤ dotPerp P₀.submodule ∧ ¬ P₀.submodule ≤ W } =
            Nat.card { W : Submodule K (Fin d → K) // Module.finrank K W = d - k ∧ W ≤ dotPerp P₀.submodule } :=
          Nat.card_congr
            { toFun := fun ⟨W, hW, hWP, _⟩ => ⟨W, hW, hWP⟩
              invFun := fun ⟨W, hW, hWP⟩ => ⟨W, hW, hWP, fun hle => hnon0 (by
                have hmem : P₀.rep ∈ P₀.submodule := by rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _
                exact hWP (hle hmem) P₀.rep hmem)⟩
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [hP0_all, hall_eq P₀, ← hall_eq Q₀]
        let AllQ := { W : Submodule K (Fin d → K) // Module.finrank K W = d - k ∧ W ≤ dotPerp Q₀.submodule }
        let _ : Fintype AllQ := Fintype.ofFinite AllQ
        have hlt_sub : Nat.card { W : AllQ // ¬ P₀.submodule ≤ W.1 } < Nat.card AllQ := by
          -- Exhibit `W₀ ∈ AllQ` with `P₀.submodule ≤ W₀`
          let W₀ : Submodule K (Fin d → K) := Submodule.span K (Set.range fun j : Fin (d - k) =>
            if j.1 = 0 then (Pi.single ⟨0, by omega⟩ (1 : K) : Fin d → K) else Pi.single ⟨j.1 + 1, by omega⟩ 1)
          have hW0_dim : Module.finrank K W₀ = d - k := by
            have hli : LinearIndependent K (fun j : Fin (d - k) =>
                if j.1 = 0 then (Pi.single ⟨0, by omega⟩ (1 : K) : Fin d → K) else Pi.single ⟨j.1 + 1, by omega⟩ 1) := by
              rw [Fintype.linearIndependent_iff]; intro c hc j
              by_cases hj : j.1 = 0
              · have h0 := congrFun hc ⟨0, by omega⟩
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
                rw [Finset.sum_eq_single j] at h0
                · simpa [hj] using h0
                · intro i _ hij; split_ifs with hi
                  · exact absurd (Fin.ext (hi.trans hj.symm)) hij
                  · rw [Pi.single_eq_of_ne (show (⟨0, by omega⟩ : Fin d) ≠ ⟨i.1 + 1, by omega⟩ by intro h; have := congrArg Fin.val h; dsimp at this; omega), mul_zero]
                · intro h; exact absurd (Finset.mem_univ _) h
              · have h1 := congrFun hc ⟨j.1 + 1, by omega⟩
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
                rw [Finset.sum_eq_single j] at h1
                · simpa [hj] using h1
                · intro i _ hij; split_ifs with hi
                  · rw [Pi.single_eq_of_ne (show (⟨j.1 + 1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ by intro h; have := congrArg Fin.val h; dsimp at this; omega), mul_zero]
                  · rw [Pi.single_eq_of_ne (show (⟨j.1 + 1, by omega⟩ : Fin d) ≠ ⟨i.1 + 1, by omega⟩ by intro h; exact hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))), mul_zero]
                · intro h; exact absurd (Finset.mem_univ _) h
            rw [finrank_span_eq_card hli, Fintype.card_fin]
          have hW0_Q0 : W₀ ≤ dotPerp Q₀.submodule := by
            rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩ w hw
            rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hw
            obtain ⟨c, rfl⟩ := hw
            rw [LinearMap.BilinForm.smul_right]
            have h0 : ∀ idx : Fin d, idx ≠ ⟨1, by omega⟩ →
                dotBilin K d (Pi.single idx (1 : K)) (Pi.single ⟨1, by omega⟩ 1) = 0 := fun idx hidx => by
              rw [dotBilin_apply, Finset.sum_eq_single ⟨1, by omega⟩]
              · simp [Pi.single_eq_of_ne (Ne.symm hidx)]
              · intro i _ hi; rw [Pi.single_eq_of_ne hi, mul_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
            dsimp only; split_ifs with hj
            · rw [h0 ⟨0, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega), mul_zero]
            · rw [h0 ⟨j.1 + 1, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega), mul_zero]
          have hW0_P0 : P₀.submodule ≤ W₀ := by
            rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
            exact Submodule.subset_span ⟨⟨0, by omega⟩, by simp⟩
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
          exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨⟨W₀, hW0_dim, hW0_Q0⟩, Finset.mem_univ _, fun h => h hW0_P0⟩)
        have hcongr : Nat.card { W : Submodule K (Fin d → K) // Module.finrank K W = d - k ∧
              W ≤ dotPerp Q₀.submodule ∧ ¬ P₀.submodule ≤ W } = Nat.card { W : AllQ // ¬ P₀.submodule ≤ W.1 } :=
          Nat.card_congr
            { toFun := fun ⟨W, h1, h2, h3⟩ => ⟨⟨W, h1, h2⟩, h3⟩
              invFun := fun ⟨⟨W, h1, h2⟩, h3⟩ => ⟨W, h1, h2, h3⟩
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [hcongr]; exact hlt_sub
      exact Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_right hlt_good hF0_pos)
  refine ⟨cnt P₀ Q₀, cnt P₀ P₀, hne, fun P Q => ?_, fun P => card_dotInc_counts K hd P⟩
  by_cases hPQ : dotInc P Q
  · rw [ite_eq_left hPQ]
    obtain ⟨g, -, hP, hQ⟩ := sl_trans_dotInc hd hinc0 hPQ
    change cnt P Q = cnt P₀ Q₀
    rw [← hP, ← hQ, hcnt_gl]
  · rw [ite_eq_right hPQ]
    obtain ⟨g, hP, hQ⟩ := htrans_non P₀ P₀ P Q hnon0 hPQ
    change cnt P Q = cnt P₀ P₀
    rw [← hP, ← hQ, hcnt_gl]

/-- Distinct flags/antiflags `(U₁, W₁) ≠ (U₂, W₂)` have distinct `PG ⊔ PG^*` incidence signatures. -/
theorem flag_inc_unique {K : Type*} [Field K] {d k : ℕ} {isAnti : Bool}
    {x y : FlagGeom K d k isAnti}
    (hP : ∀ P : ℙ K (Fin d → K), P.submodule ≤ x.1.1 ↔ P.submodule ≤ y.1.1)
    (hQ : ∀ Q : ℙ K (Fin d → K), x.1.2 ≤ dotPerp Q.submodule ↔ y.1.2 ≤ dotPerp Q.submodule) :
    x = y := by
  have hsub_eq : ∀ A B : Submodule K (Fin d → K),
      (∀ P : ℙ K (Fin d → K), P.submodule ≤ A ↔ P.submodule ≤ B) → A = B := fun A B h => by
    ext v; by_cases hv : v = 0
    · simp [hv]
    · have h1 := h (Projectivization.mk K v hv)
      simpa [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem] using h1
  have hU : x.1.1 = y.1.1 := hsub_eq x.1.1 y.1.1 hP
  have hW : x.1.2 = y.1.2 := by
    rw [← dotPerp_dotPerp x.1.2, ← dotPerp_dotPerp y.1.2]
    congr 1; apply hsub_eq
    intro Q
    have hiff : ∀ W : Submodule K (Fin d → K), Q.submodule ≤ dotPerp W ↔ W ≤ dotPerp Q.submodule := fun W => by
      constructor
      · intro h w hw q hq; rw [dotBilin_symm]; exact h hq w hw
      · intro h q hq w hw; rw [dotBilin_symm]; exact h hw q hq
    rw [hiff, hiff]; exact hQ Q
  exact Subtype.ext (Prod.ext hU hW)

end InterCounts

end GaloisGroups.E2E.Primitive
