import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.PolarAmbientCtx

/-!
# Orthogonal & Unitary Ambient Projective-Space Completeness (`buildAmbientPG_OU?`)
(`GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.PolarAmbientComplete`)

Instantiates `PolarAmbientCtx.buildAmbientPG_OU?_complete` for nondegenerate orthogonal (`O`) and
unitary (`U`) polar spaces of dimension `d ≥ 9`, proving:
- `buildAmbientPG_OU?_complete_orth`
- `buildAmbientPG_OU?_complete_su`
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization

noncomputable section G4PolarAmbientComplete

private theorem span_sing_nondeg_orth {K W : Type*} [Field K] [Fintype K]
    [AddCommGroup W] [Module K W] [Finite W]
    (Q : QuadraticForm K W) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (h3 : 3 ≤ Module.finrank K W) :
    Submodule.span K {v : W | Q v = 0} = ⊤ := by
  classical
  have hcard0 := PhaseC_HA.card_quad_eq_c_ge Q hQ h3 0
  have hpos : 0 < (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K W - 2) := by
    have := Fintype.one_lt_card (α := K); exact Nat.mul_pos (by omega) (pow_pos Fintype.card_pos _)
  obtain ⟨⟨v₀, hv₀0, hQv₀⟩⟩ := Nat.card_pos_iff.1 (lt_of_lt_of_le hpos hcard0)
  have hex_v1 : ∃ v₁ : W, Q v₁ = 0 ∧ QuadraticMap.polarBilin Q v₀ v₁ = 1 := by
    have hex_z : ∃ z : W, QuadraticMap.polarBilin Q v₀ z ≠ 0 := by
      by_contra h; push Not at h; exact hv₀0 (hQ.1 v₀ h)
    obtain ⟨z, hz⟩ := hex_z
    let z' := (QuadraticMap.polarBilin Q v₀ z)⁻¹ • z
    have hBz' : QuadraticMap.polarBilin Q v₀ z' = 1 := by
      simp only [z', map_smul, smul_eq_mul, inv_mul_cancel₀ hz]
    refine ⟨z' - Q z' • v₀, ?_, ?_⟩
    · have h1 : z' - Q z' • v₀ = z' + (-Q z') • v₀ := by rw [sub_eq_add_neg, neg_smul]
      rw [h1, QuadraticMap.map_add Q, QuadraticMap.map_smul Q (-Q z') v₀, hQv₀, smul_zero, add_zero,
        ← QuadraticMap.polarBilin_apply_apply, LinearMap.map_smul, smul_eq_mul,
        QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply, hBz']
      ring
    · rw [map_sub, hBz', map_smul, smul_eq_mul, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self,
        hQv₀, smul_zero, mul_zero, sub_zero]
  obtain ⟨v₁, hQv₁, hB01⟩ := hex_v1
  have hB00 : QuadraticMap.polarBilin Q v₀ v₀ = 0 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hQv₀, smul_zero]
  have hB11 : QuadraticMap.polarBilin Q v₁ v₁ = 0 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hQv₁, smul_zero]
  have hB10 : QuadraticMap.polarBilin Q v₁ v₀ = 1 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply, hB01]
  rw [eq_top_iff]; intro x _
  let a := QuadraticMap.polarBilin Q v₁ x
  let b := QuadraticMap.polarBilin Q v₀ x
  let w := x - a • v₀ - b • v₁
  have hw0 : QuadraticMap.polarBilin Q v₀ w = 0 := by
    change QuadraticMap.polarBilin Q v₀ (x - a • v₀ - b • v₁) = 0
    rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hB00, hB01]
    simp only [b]; ring
  have hw1 : QuadraticMap.polarBilin Q v₁ w = 0 := by
    change QuadraticMap.polarBilin Q v₁ (x - a • v₀ - b • v₁) = 0
    rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hB10, hB11]
    simp only [a]; ring
  let s := w - Q w • v₀ + v₁
  have hQs : Q s = 0 := by
    have h1 : Q (w - Q w • v₀) = Q w := by
      have he : w - Q w • v₀ = w + (-Q w) • v₀ := by rw [sub_eq_add_neg, neg_smul]
      rw [he, QuadraticMap.map_add Q, QuadraticMap.map_smul Q, hQv₀, smul_zero, add_zero,
        ← QuadraticMap.polarBilin_apply_apply, map_smul, smul_eq_mul,
        QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply, hw0]
      ring
    have hpol : QuadraticMap.polarBilin Q (w - Q w • v₀) v₁ = -Q w := by
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
        ← QuadraticMap.polarBilin_apply_apply, hw1, hB01]; ring
    rw [show s = (w - Q w • v₀) + v₁ from rfl, QuadraticMap.map_add Q, h1, hQv₁, add_zero,
      ← QuadraticMap.polarBilin_apply_apply, hpol]; ring
  have hx_eq : x = s + (a + Q w) • v₀ + (b - 1) • v₁ := by
    simp only [s, w, add_smul, sub_smul, one_smul]; abel
  rw [hx_eq]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.subset_span hQs)
    (Submodule.smul_mem _ _ (Submodule.subset_span hQv₀)))
    (Submodule.smul_mem _ _ (Submodule.subset_span hQv₁))

private theorem span_sing_nondeg_su {K W : Type*} [Field K] [Fintype K]
    [AddCommGroup W] [Module K W] [Finite W]
    {σ : K ≃+* K} (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl K)
    {B : W → W → K} (hB : IsHermitianForm σ B) (h3 : 3 ≤ Module.finrank K W) :
    Submodule.span K {v : W | B v v = 0} = ⊤ := by
  classical
  have hcard0 := PhaseC_HA.card_herm_eq_c_ge hσ hne hB (by omega : 2 ≤ Module.finrank K W) (map_zero σ)
  have hpos : 0 < (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K W - 2) := by
    have := Fintype.one_lt_card (α := K); exact Nat.mul_pos (by omega) (pow_pos Fintype.card_pos _)
  obtain ⟨⟨v₀, hv₀0, hBv₀⟩⟩ := Nat.card_pos_iff.1 (lt_of_lt_of_le hpos hcard0)
  have hex_v1 : ∃ v₁ : W, B v₁ v₁ = 0 ∧ B v₀ v₁ = 1 := by
    have hex_z : ∃ z : W, B v₀ z ≠ 0 := by by_contra h; push Not at h; exact hv₀0 (hB.2.2.2 v₀ h)
    obtain ⟨z, hz⟩ := hex_z
    let z' := (B v₀ z)⁻¹ • z
    have hBz' : B v₀ z' = 1 := by simp only [z', hB.2.1, inv_mul_cancel₀ hz]
    have hBz'0 : B z' v₀ = 1 := by rw [hB.2.2.1, hBz', map_one]
    obtain ⟨c, hc⟩ := (hermitian_norm_trace_surjective σ hσ hne).2 (-B z' z') (by rw [map_neg, hermitian_self_fixed hB])
    refine ⟨z' + c • v₀, ?_, ?_⟩
    · simp only [hermitian_add_left hB, hB.1, hermitian_smul_left hB, hB.2.1, hBv₀, hBz', hBz'0,
        mul_zero, add_zero, mul_one]
      linear_combination hc
    · rw [hB.1, hBz', hB.2.1, hBv₀, mul_zero, add_zero]
  obtain ⟨v₁, hBv₁, hB01⟩ := hex_v1
  have hB10 : B v₁ v₀ = 1 := by rw [hB.2.2.1, hB01, map_one]
  rw [eq_top_iff]; intro x _
  let a := B v₁ x
  let b := B v₀ x
  let w := x - a • v₀ - b • v₁
  have hw0 : B v₀ w = 0 := by
    simp only [w, hermitian_sub_right hB, hB.2.1, hB01, hBv₀]; ring
  have hw1 : B v₁ w = 0 := by
    simp only [w, hermitian_sub_right hB, hB.2.1, hB10, hBv₁]; ring
  obtain ⟨c, hc⟩ := (hermitian_norm_trace_surjective σ hσ hne).2 (-B w w) (by rw [map_neg, hermitian_self_fixed hB])
  let s := w + c • v₀ + v₁
  have hBs : B s s = 0 := by
    have hw0' : B w v₀ = 0 := by rw [hB.2.2.1, hw0, map_zero]
    have hw1' : B w v₁ = 0 := by rw [hB.2.2.1, hw1, map_zero]
    simp only [s, hermitian_add_left hB, hB.1, hermitian_smul_left hB, hB.2.1,
      hw0, hw1, hw0', hw1', hBv₀, hBv₁, hB01, hB10, mul_zero, add_zero, zero_add]
    linear_combination hc
  have hx_eq : x = s + (a - c) • v₀ + (b - 1) • v₁ := by
    simp only [s, w, sub_smul, one_smul]; abel
  rw [hx_eq]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.subset_span hBs)
    (Submodule.smul_mem _ _ (Submodule.subset_span hBv₀)))
    (Submodule.smul_mem _ _ (Submodule.subset_span hBv₁))

/-- Completeness of `buildAmbientPG_OU?` for any nondegenerate orthogonal polar space (`d ≥ 9`). -/
theorem buildAmbientPG_OU?_complete_orth {p e d M : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hd9 : 9 ≤ d)
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    {perpS : Fin M → Fin M → Bool}
    (ιS : Fin M ≃ {P : ℙ (GaloisField p e) (Fin d → GaloisField p e) // Q P.rep = 0})
    (hperp : ∀ x y : Fin M, perpS x y = true ↔
      QuadraticMap.polarBilin Q (ιS x).1.rep (ιS y).1.rep = 0) :
    ∃ (N_pg : ℕ) (allPerps : Fin N_pg → List (Fin M)) (linePG : Fin N_pg → Fin N_pg → Fin N_pg → Bool)
      (hMle : M ≤ N_pg) (ιPG : Fin N_pg ≃ ℙ (GaloisField p e) (Fin d → GaloisField p e)),
      buildAmbientPG_OU? M perpS = some ⟨N_pg, allPerps, linePG⟩ ∧
      (∀ x : Fin M, ιPG ⟨x.1, Nat.lt_of_lt_of_le x.2 hMle⟩ = (ιS x).1) ∧
      (∀ P : Fin N_pg, ∀ s : Fin M, s ∈ allPerps P ↔
        QuadraticMap.polarBilin Q (ιPG P).rep (ιS s).1.rep = 0) ∧
      (∀ P P' R : Fin N_pg, linePG P P' R = true ↔ OnLine (ιPG P) (ιPG P') (ιPG R)) := by
  classical
  let K := GaloisField p e
  let V := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  have hM_eq : M = Nat.card {P : ℙ K V // Q P.rep = 0} := by
    rw [← Nat.card_congr ιS, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hPG_le : Nat.card (ℙ K V) ≤ M * M := by
    rw [hM_eq]; exact card_PG_le_card_S_sq_orth he (by omega) Q hQ
  have hM4 : 4 ≤ M := by
    have hPG_card := card_projectivization_mul_g4 K d
    have hq2 : 2 ≤ Fintype.card K := by
      rw [Fintype.card_eq_nat_card, GaloisField.card p e (by omega)]
      exact le_trans (Fact.out : p.Prime).two_le (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos he)
    have h16 : 16 ≤ Nat.card (ℙ K V) := by
      have hpow : 16 * (Fintype.card K - 1) ≤ Fintype.card K ^ d - 1 := by
        have hq4 : 16 * Fintype.card K ≤ Fintype.card K ^ d := by
          have : 16 ≤ Fintype.card K ^ (d - 1) :=
            (show 16 ≤ 2 ^ 8 by norm_num).trans ((Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 8 ≤ d - 1)).trans
              (Nat.pow_le_pow_left hq2 _))
          calc 16 * Fintype.card K ≤ Fintype.card K ^ (d - 1) * Fintype.card K := Nat.mul_le_mul_right _ this
            _ = Fintype.card K ^ d := by rw [← pow_succ, show d - 1 + 1 = d by omega]
        omega
      rw [← hPG_card] at hpow
      exact Nat.le_of_mul_le_mul_right hpow (by omega)
    nlinarith
  have hspan_codim : ∀ W : Submodule K V, d - 3 ≤ Module.finrank K W →
      Submodule.span K {v : V | v ∈ W ∧ Q v = 0} = W := fun W hdimW => by
    let radW : Submodule K W :=
      { carrier := {w | ∀ x : W, QuadraticMap.polarBilin Q w.1 x.1 = 0}
        add_mem' := fun ha hb x => by simp [ha x, hb x]
        zero_mem' := fun x => by simp
        smul_mem' := fun c _ ha x => by simp [ha x] }
    have hdim_rad : Module.finrank K radW ≤ 3 := by
      let bW := Module.finBasis K W
      let m := Module.finrank K W
      let ev : V →ₗ[K] (Fin m → K) :=
        { toFun := fun v i => QuadraticMap.polarBilin Q (bW i).1 v
          map_add' := fun x y => funext fun i => map_add _ x y
          map_smul' := fun c x => funext fun i => by simp }
      have hrad_le : radW.map W.subtype ≤ LinearMap.ker ev := by
        rintro _ ⟨w, hw, rfl⟩; funext i
        change QuadraticMap.polarBilin Q (bW i).1 w.1 = 0
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]
        exact hw (bW i)
      have hli : LinearIndependent K (fun i : Fin m => QuadraticMap.polarBilin Q (bW i).1) := by
        rw [Fintype.linearIndependent_iff]; intro c hc i
        have h0 : ∑ j : Fin m, c j • (bW j).1 = 0 := hQ.1 _ fun y => by
          have hy := LinearMap.congr_fun hc y
          simpa [LinearMap.sum_apply, map_sum, map_smul] using hy
        exact (Fintype.linearIndependent_iff.1 bW.linearIndependent) _ (Subtype.ext (by simpa using h0)) i
      have hker_le : Module.finrank K (LinearMap.ker ev) ≤ d - m := by
        have hrk := LinearMap.finrank_range_add_finrank_ker ev
        have hrg : Module.finrank K (LinearMap.range ev) = m := by
          by_contra hne
          have hne_top : LinearMap.range ev ≠ ⊤ := fun ht => hne (by rw [ht, finrank_top, Module.finrank_fin_fun])
          have hlt : Module.finrank K (LinearMap.range ev) < m := by
            have := Submodule.finrank_lt hne_top
            simpa [Module.finrank_fin_fun] using this
          obtain ⟨Rc, hRc⟩ := Submodule.exists_isCompl (LinearMap.range ev)
          have hRc_pos : 0 < Module.finrank K Rc := by
            have hsum := Submodule.finrank_add_eq_of_isCompl hRc; rw [Module.finrank_fin_fun] at hsum; omega
          have : Nontrivial Rc := Module.nontrivial_of_finrank_pos (R := K) hRc_pos
          obtain ⟨r0, hr0⟩ := exists_ne (0 : Rc)
          let bR := Module.finBasis K Rc
          obtain ⟨j0, hj0⟩ : ∃ j0 : Fin (Module.finrank K Rc), bR.repr r0 j0 ≠ 0 := by
            by_contra h; push Not at h; exact hr0 (bR.repr.injective (by ext j; simp [h j]))
          let projR : (Fin m → K) →ₗ[K] Rc := Submodule.projectionOnto Rc (LinearMap.range ev) hRc.symm
          let ψ : (Fin m → K) →ₗ[K] K := (Finsupp.lapply j0).comp (bR.repr.toLinearMap.comp projR)
          let coeff : Fin m → K := fun i => ψ (Pi.single i 1)
          have hnz : ∃ i, coeff i ≠ 0 := by
            by_contra h; push Not at h
            have h0 : ψ = 0 := LinearMap.ext fun v => by
              have hv : v = ∑ i, v i • Pi.single i (1 : K) := by funext j; simp [Finset.sum_apply, Pi.single_apply]
              rw [hv, map_sum]; exact Finset.sum_eq_zero fun i _ => by
                rw [map_smul]; change v i • coeff i = 0; rw [h i, smul_zero]
            have hr : ψ r0.1 = bR.repr r0 j0 := by
              change (bR.repr (projR r0.1)) j0 = _; rw [Submodule.projectionOnto_apply_left hRc.symm r0]
            rw [h0] at hr; exact hj0 hr.symm
          have hlin : ∑ i : Fin m, coeff i • QuadraticMap.polarBilin Q (bW i).1 = 0 := by
            apply LinearMap.ext; intro x
            simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
            have hevx : ev x = ∑ i, QuadraticMap.polarBilin Q (bW i).1 x • Pi.single i (1 : K) := by
              funext j; simp [ev, Finset.sum_apply, Pi.single_apply]
            have h0 : ψ (ev x) = 0 := by
              change (bR.repr (projR (ev x))) j0 = 0
              have : projR (ev x) = 0 := Submodule.projectionOnto_apply_right hRc.symm ⟨ev x, ⟨x, rfl⟩⟩
              rw [this, map_zero, Finsupp.zero_apply]
            rw [hevx, map_sum] at h0
            rw [← h0]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, smul_eq_mul, mul_comm]
          obtain ⟨i, hi⟩ := hnz; exact hi ((Fintype.linearIndependent_iff.1 hli) coeff hlin i)
        rw [Module.finrank_fin_fun, hrg] at hrk; omega
      have hmap_fr : Module.finrank K (radW.map W.subtype) = Module.finrank K radW :=
        (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective W.subtype Subtype.val_injective radW)).symm
      have := Submodule.finrank_mono hrad_le; omega
    obtain ⟨W₁, hW₁⟩ := Submodule.exists_isCompl radW
    have hdimW1 : 3 ≤ Module.finrank K W₁ := by
      have hsum := Submodule.finrank_add_eq_of_isCompl hW₁; omega
    let W₁V : Submodule K V := W₁.map W.subtype
    let eW1 : W₁ ≃ₗ[K] W₁V := Submodule.equivMapOfInjective W.subtype Subtype.val_injective W₁
    have hdimW1V : 3 ≤ Module.finrank K W₁V := by rw [← LinearEquiv.finrank_eq eW1]; exact hdimW1
    have hQW1_nd : (QuadraticMap.polarBilin (Q.comp W₁V.subtype)).Nondegenerate := by
      have hsep : ∀ x : W₁V, (∀ y : W₁V, QuadraticMap.polarBilin Q x.1 y.1 = 0) → x = 0 := fun x hx => by
        obtain ⟨x0, rfl⟩ := eW1.surjective x
        have hx0 : x0 = 0 := by
          have hrad : x0.1 ∈ radW := fun z => by
            have hz : z ∈ radW ⊔ W₁ := by rw [hW₁.codisjoint.eq_top]; trivial
            obtain ⟨r, hr, y, hy, rfl⟩ := Submodule.mem_sup.1 hz
            change QuadraticMap.polarBilin Q x0.1.1 (r.1 + y.1) = 0
            rw [map_add, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
              ← QuadraticMap.polarBilin_apply_apply, hr x0.1, zero_add]
            exact hx (eW1 ⟨y, hy⟩)
          exact Subtype.ext (Submodule.disjoint_def.1 hW₁.disjoint x0.1 hrad x0.2)
        exact Subtype.ext (congrArg (fun z : W₁ => z.1.1) hx0)
      exact ⟨hsep, fun x hx => hsep x fun y => by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hx y⟩
    have hspanW1V : Submodule.span K {v : W₁V | Q v.1 = 0} = ⊤ :=
      span_sing_nondeg_orth (Q.comp W₁V.subtype) hQW1_nd hdimW1V
    refine le_antisymm (Submodule.span_le.2 fun v hv => hv.1) fun w hw => ?_
    have hw_sup : (⟨w, hw⟩ : W) ∈ radW ⊔ W₁ := by rw [hW₁.codisjoint.eq_top]; trivial
    obtain ⟨r, hr, y, hy, hry⟩ := Submodule.mem_sup.1 hw_sup
    have hW1V_le : W₁V ≤ W := by rintro _ ⟨v, -, rfl⟩; exact v.2
    have hmap_W1 : (Submodule.span K {v : W₁V | Q v.1 = 0}).map W₁V.subtype ≤
        Submodule.span K {v : V | v ∈ W ∧ Q v = 0} := by
      rw [Submodule.map_span]
      exact Submodule.span_mono (by rintro _ ⟨v, hv, rfl⟩; exact ⟨hW1V_le v.2, hv⟩)
    have hy_in : y.1 ∈ Submodule.span K {v : V | v ∈ W ∧ Q v = 0} :=
      hmap_W1 ⟨eW1 ⟨y, hy⟩, by rw [hspanW1V]; trivial, rfl⟩
    have hr_in : r.1 ∈ Submodule.span K {v : V | v ∈ W ∧ Q v = 0} := by
      have hcard := PhaseC_HA.card_quad_eq_c_ge (Q.comp W₁V.subtype) hQW1_nd hdimW1V (-Q r.1)
      have hpos : 0 < (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K W₁V - 2) := by
        have := Fintype.one_lt_card (α := K); exact Nat.mul_pos (by omega) (pow_pos Fintype.card_pos _)
      obtain ⟨⟨zV, -, hQzV⟩⟩ := Nat.card_pos_iff.1 (lt_of_lt_of_le hpos hcard)
      obtain ⟨z, rfl⟩ := eW1.surjective zV
      have hQz : Q z.1.1 = -Q r.1 := hQzV
      have hz_in : z.1.1 ∈ Submodule.span K {v : V | v ∈ W ∧ Q v = 0} :=
        hmap_W1 ⟨eW1 z, by rw [hspanW1V]; trivial, rfl⟩
      have hQrz : Q (r.1 + z.1.1) = 0 := by
        rw [QuadraticMap.map_add Q, ← QuadraticMap.polarBilin_apply_apply, hr z.1, hQz]; ring
      have hrz_in : r.1 + z.1.1 ∈ Submodule.span K {v : V | v ∈ W ∧ Q v = 0} :=
        Submodule.subset_span ⟨W.add_mem r.2 z.1.2, hQrz⟩
      have heq : r.1 = (r.1 + z.1.1) - z.1.1 := by abel
      rw [heq]; exact Submodule.sub_mem _ hrz_in hz_in
    have hweq : w = r.1 + y.1 := (congrArg Subtype.val hry).symm
    rw [hweq]; exact Submodule.add_mem _ hr_in hy_in
  have hex_triple : ∀ u : V, u ≠ 0 → Q u ≠ 0 →
      ∃ x z w : V, x ≠ 0 ∧ z ≠ 0 ∧ w ≠ 0 ∧ Q x = 0 ∧ Q z = 0 ∧ Q w = 0 ∧
        QuadraticMap.polarBilin Q x z ≠ 0 ∧ QuadraticMap.polarBilin Q x w ≠ 0 ∧
        QuadraticMap.polarBilin Q z w ≠ 0 ∧ QuadraticMap.polarBilin Q u w = 0 ∧
        ∃ a b : K, a • x + b • z = u := fun u hu0 hQu => by
    by_cases hp2 : p = 2
    · have h20 : (2 : K) = 0 := by
        have : CharP K 2 := hp2 ▸ (inferInstance : CharP (GaloisField p e) p)
        exact CharP.cast_eq_zero K 2
      have hBself : ∀ v : V, QuadraticMap.polarBilin Q v v = 0 := fun v => by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat, h20, zero_mul]
      have hex_e : ∃ e0 : V, QuadraticMap.polarBilin Q u e0 = 1 := by
        have hex : ∃ z, QuadraticMap.polarBilin Q u z ≠ 0 := by by_contra h; push Not at h; exact hu0 (hQ.1 u h)
        obtain ⟨z, hz⟩ := hex; exact ⟨(QuadraticMap.polarBilin Q u z)⁻¹ • z, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hz]⟩
      obtain ⟨e0, hue⟩ := hex_e
      let W0 : Submodule K V := LinearMap.ker (QuadraticMap.polarBilin Q u) ⊓ LinearMap.ker (QuadraticMap.polarBilin Q e0)
      have hdimW0 : d - 2 ≤ Module.finrank K W0 := by
        have h1 := LinearMap.finrank_range_add_finrank_ker (QuadraticMap.polarBilin Q u)
        change Module.finrank K (LinearMap.range (QuadraticMap.polarBilin Q u)) +
          Module.finrank K (LinearMap.ker (QuadraticMap.polarBilin Q u)) = Module.finrank K V at h1
        have hrg1 : Module.finrank K (LinearMap.range (QuadraticMap.polarBilin Q u)) ≤ 1 := by
          simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range (QuadraticMap.polarBilin Q u))
        let φ : LinearMap.ker (QuadraticMap.polarBilin Q u) →ₗ[K] K := (QuadraticMap.polarBilin Q e0).comp (LinearMap.ker _).subtype
        have h2 := LinearMap.finrank_range_add_finrank_ker φ
        change Module.finrank K (LinearMap.range φ) + Module.finrank K (LinearMap.ker φ) =
          Module.finrank K (LinearMap.ker (QuadraticMap.polarBilin Q u)) at h2
        have hrg2 : Module.finrank K (LinearMap.range φ) ≤ 1 := by
          simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range φ)
        have hker : Module.finrank K (LinearMap.ker φ) = Module.finrank K W0 :=
          LinearEquiv.finrank_eq
            { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩, invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩,
              map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [Module.finrank_fin_fun] at h1; omega
      have hW0_nd : (QuadraticMap.polarBilin (Q.comp W0.subtype)).Nondegenerate := by
        have hsep : ∀ x : W0, (∀ y : W0, QuadraticMap.polarBilin Q x.1 y.1 = 0) → x = 0 := fun x hx => by
          apply Subtype.ext; apply hQ.1 x.1; intro v
          let a := QuadraticMap.polarBilin Q u v
          let b := QuadraticMap.polarBilin Q e0 v
          let v0 : W0 := ⟨v - b • u - a • e0, ⟨by
            change QuadraticMap.polarBilin Q u (v - b • u - a • e0) = 0
            rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hBself u, hue]
            simp only [a]; ring, by
            change QuadraticMap.polarBilin Q e0 (v - b • u - a • e0) = 0
            have heu : QuadraticMap.polarBilin Q e0 u = 1 := by
              rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply, hue]
            rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, heu, hBself e0]
            simp only [b]; ring⟩⟩
          have hv : v = v0.1 + b • u + a • e0 := by simp [v0]; abel
          have hxu : QuadraticMap.polarBilin Q x.1 u = 0 := by
            rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]; exact x.2.1
          have hxe : QuadraticMap.polarBilin Q x.1 e0 = 0 := by
            rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]; exact x.2.2
          rw [hv, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hxu, hxe, mul_zero, mul_zero,
            add_zero, add_zero]; exact hx v0
        exact ⟨hsep, fun x hx => hsep x fun y => by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hx y⟩
      have hcard0 := PhaseC_HA.card_quad_eq_c_ge (Q.comp W0.subtype) hW0_nd (by change 3 ≤ Module.finrank K W0; omega) 0
      have hpos0 : 0 < (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K W0 - 2) := by
        have := Fintype.one_lt_card (α := K); exact Nat.mul_pos (by omega) (pow_pos Fintype.card_pos _)
      obtain ⟨⟨w, hw0, hQw⟩⟩ := Nat.card_pos_iff.1 (lt_of_lt_of_le hpos0 hcard0)
      have hQw_val : Q w.1 = 0 := hQw
      have hex_w' : ∃ w' : W0, Q w'.1 = 0 ∧ QuadraticMap.polarBilin Q w.1 w'.1 = 1 := by
        have hex : ∃ z : W0, QuadraticMap.polarBilin Q w.1 z.1 ≠ 0 := by
          by_contra h; push Not at h; exact hw0 (hW0_nd.1 w h)
        obtain ⟨z, hz⟩ := hex
        let z' : W0 := (QuadraticMap.polarBilin Q w.1 z.1)⁻¹ • z
        have hBz' : QuadraticMap.polarBilin Q w.1 z'.1 = 1 := by
          change QuadraticMap.polarBilin Q w.1 ((QuadraticMap.polarBilin Q w.1 z.1)⁻¹ • z.1) = 1
          rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hz]
        refine ⟨z' - Q z'.1 • w, ?_, ?_⟩
        · change Q (z'.1 - Q z'.1 • w.1) = 0
          have h1 : z'.1 - Q z'.1 • w.1 = z'.1 + (-Q z'.1) • w.1 := by rw [sub_eq_add_neg, neg_smul]
          rw [h1, QuadraticMap.map_add Q, QuadraticMap.map_smul Q (-Q z'.1) w.1, hQw_val, smul_zero, add_zero,
            ← QuadraticMap.polarBilin_apply_apply, map_smul, smul_eq_mul, QuadraticMap.polarBilin_apply_apply,
            QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply, hBz']; ring
        · change QuadraticMap.polarBilin Q w.1 (z'.1 - Q z'.1 • w.1) = 1
          rw [map_sub, hBz', map_smul, smul_eq_mul, hBself w.1, mul_zero, sub_zero]
      obtain ⟨w', hQw', hBww'⟩ := hex_w'
      let W3 : Submodule (GaloisField p e) W0 :=
        LinearMap.ker ((QuadraticMap.polarBilin (Q.comp W0.subtype)) w) ⊓
        LinearMap.ker ((QuadraticMap.polarBilin (Q.comp W0.subtype)) w')
      have hdimW3 : Module.finrank K W0 - 2 ≤ Module.finrank K W3 := by
        let ev : W0 →ₗ[GaloisField p e] (GaloisField p e × GaloisField p e) :=
          LinearMap.prod ((QuadraticMap.polarBilin (Q.comp W0.subtype)) w)
            ((QuadraticMap.polarBilin (Q.comp W0.subtype)) w')
        have h1 := LinearMap.finrank_range_add_finrank_ker ev
        have hrg : Module.finrank (GaloisField p e) (LinearMap.range ev) ≤ 2 := by
          simpa [Module.finrank_prod, Module.finrank_self] using Submodule.finrank_le (LinearMap.range ev)
        have hker : LinearMap.ker ev = W3 := by ext x; exact Prod.ext_iff
        rw [hker] at h1
        change Module.finrank K (LinearMap.range ev) + Module.finrank K W3 = Module.finrank K W0 at h1
        change Module.finrank K (LinearMap.range ev) ≤ 2 at hrg; omega
      let W3V : Submodule K V := W3.map W0.subtype
      let eW3 : W3 ≃ₗ[K] W3V := Submodule.equivMapOfInjective W0.subtype Subtype.val_injective W3
      have hW3_nd : (QuadraticMap.polarBilin (Q.comp W3V.subtype)).Nondegenerate := by
        have hsep : ∀ xV : W3V, (∀ yV : W3V, QuadraticMap.polarBilin Q xV.1 yV.1 = 0) → xV = 0 := fun xV hxV => by
          obtain ⟨x, rfl⟩ := eW3.surjective xV
          have hx0 : x = 0 := by
            apply Subtype.ext; apply hW0_nd.1 x.1; intro v
            let a := QuadraticMap.polarBilin Q w.1 v.1
            let b := QuadraticMap.polarBilin Q w'.1 v.1
            let v0 : W3 := ⟨v - b • w - a • w', ⟨by
              change QuadraticMap.polarBilin Q w.1 (v.1 - b • w.1 - a • w'.1) = 0
              rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hBself w.1, hBww']
              simp only [a]; ring, by
              change QuadraticMap.polarBilin Q w'.1 (v.1 - b • w.1 - a • w'.1) = 0
              have hw'w : QuadraticMap.polarBilin Q w'.1 w.1 = 1 := by
                rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply, hBww']
              rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hw'w, hBself w'.1]
              simp only [b]; ring⟩⟩
            have hv : v.1 = v0.1.1 + b • w.1 + a • w'.1 := by simp [v0]; abel
            have hxw : QuadraticMap.polarBilin Q x.1.1 w.1 = 0 := by
              rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]; exact x.2.1
            have hxw' : QuadraticMap.polarBilin Q x.1.1 w'.1 = 0 := by
              rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]; exact x.2.2
            change QuadraticMap.polarBilin Q x.1.1 v.1 = 0
            rw [hv, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hxw, hxw', mul_zero, mul_zero,
              add_zero, add_zero]; exact hxV (eW3 v0)
          exact Subtype.ext (congrArg (fun z : W3 => z.1.1) hx0)
        exact ⟨hsep, fun x hx => hsep x fun y => by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hx y⟩
      have hdimW3V : 3 ≤ Module.finrank K W3V := by rw [← LinearEquiv.finrank_eq eW3]; omega
      have hcard_e := PhaseC_HA.card_quad_eq_c_ge (Q.comp W3V.subtype) hW3_nd hdimW3V (Q e0)
      have hpos3 : 0 < (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K W3V - 2) := by
        have := Fintype.one_lt_card (α := K); exact Nat.mul_pos (by omega) (pow_pos Fintype.card_pos _)
      obtain ⟨⟨yV, -, hQyV⟩⟩ := Nat.card_pos_iff.1 (lt_of_lt_of_le hpos3 hcard_e)
      obtain ⟨y, rfl⟩ := eW3.surjective yV
      have hQy : Q y.1.1 = Q e0 := hQyV
      let x : V := e0 + y.1.1 + w'.1
      let z : V := u + Q u • x
      have hchar2_add : ∀ a : K, a + a = 0 := fun a => by rw [← two_mul, h20, zero_mul]
      have hQx : Q x = 0 := by
        have hey : QuadraticMap.polarBilin Q e0 y.1.1 = 0 := y.1.2.2
        have hew' : QuadraticMap.polarBilin Q e0 w'.1 = 0 := w'.2.2
        have hyw' : QuadraticMap.polarBilin Q y.1.1 w'.1 = 0 := by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]; exact y.2.2
        simp only [x, QuadraticMap.map_add Q, ← QuadraticMap.polarBilin_apply_apply, map_add, LinearMap.add_apply,
          hey, hew', hyw', hQw', add_zero, hQy]
        exact hchar2_add (Q e0)
      have hBux : QuadraticMap.polarBilin Q u x = 1 := by
        simp only [x, map_add, hue, show QuadraticMap.polarBilin Q u y.1.1 = 0 from y.1.2.1,
          show QuadraticMap.polarBilin Q u w'.1 = 0 from w'.2.1, add_zero]
      have hBwx : QuadraticMap.polarBilin Q w.1 x = 1 := by
        have hwe : QuadraticMap.polarBilin Q w.1 e0 = 0 := by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]; exact w.2.2
        simp only [x, map_add, hwe, show QuadraticMap.polarBilin Q w.1 y.1.1 = 0 from y.2.1, hBww', zero_add]
      have hQz : Q z = 0 := by
        simp only [z, QuadraticMap.map_add Q, QuadraticMap.map_smul Q, hQx,
          ← QuadraticMap.polarBilin_apply_apply, map_smul, smul_eq_mul, hBux, mul_one, mul_zero, add_zero]
        exact hchar2_add (Q u)
      have hBxz : QuadraticMap.polarBilin Q x z = 1 := by
        have hxu : QuadraticMap.polarBilin Q x u = 1 := by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply, hBux]
        simp only [z, map_add, map_smul, smul_eq_mul, hxu, hBself x, mul_zero, add_zero]
      have hBxw : QuadraticMap.polarBilin Q x w.1 = 1 := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply, hBwx]
      have hBzw : QuadraticMap.polarBilin Q z w.1 = Q u := by
        simp only [z, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          show QuadraticMap.polarBilin Q u w.1 = 0 from w.2.1, hBxw, zero_add, mul_one]
      have hx0 : x ≠ 0 := fun h0 => one_ne_zero (by rw [← hBux, h0, map_zero])
      have hz0 : z ≠ 0 := fun h0 => one_ne_zero (by rw [← hBxz, h0, map_zero])
      refine ⟨x, z, w.1, hx0, hz0, fun h0 => hw0 (Subtype.ext h0), hQx, hQz, hQw,
        by rw [hBxz]; exact one_ne_zero, by rw [hBxw]; exact one_ne_zero, by rw [hBzw]; exact hQu,
        w.2.1, -Q u, 1, by simp [z]⟩
    · have h2ne : (2 : K) ≠ 0 := by
        intro h20; have hdvd := (CharP.cast_eq_zero_iff K p 2).1 (by simpa using h20)
        rcases (Nat.dvd_prime Nat.prime_two).1 hdvd with h1 | h2'
        · exact (Fact.out : p.Prime).ne_one h1
        · exact hp2 h2'
      have hBuu : QuadraticMap.polarBilin Q u u ≠ 0 := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat]
        exact mul_ne_zero h2ne hQu
      let uP : Submodule K V := LinearMap.ker (QuadraticMap.polarBilin Q u)
      have hdimUp : d - 1 ≤ Module.finrank K uP := by
        have h1 := LinearMap.finrank_range_add_finrank_ker (QuadraticMap.polarBilin Q u)
        change Module.finrank K (LinearMap.range (QuadraticMap.polarBilin Q u)) +
          Module.finrank K uP = Module.finrank K V at h1
        have hrg : Module.finrank K (LinearMap.range (QuadraticMap.polarBilin Q u)) ≤ 1 := by
          simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range (QuadraticMap.polarBilin Q u))
        rw [Module.finrank_fin_fun] at h1; omega
      have huP_nd : (QuadraticMap.polarBilin (Q.comp uP.subtype)).Nondegenerate := by
        have hsep : ∀ x : uP, (∀ y : uP, QuadraticMap.polarBilin Q x.1 y.1 = 0) → x = 0 := fun x hx => by
          apply Subtype.ext; apply hQ.1 x.1; intro v
          let a := QuadraticMap.polarBilin Q u v / QuadraticMap.polarBilin Q u u
          let v0 : uP := ⟨v - a • u, by change QuadraticMap.polarBilin Q u _ = 0; rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hBuu, sub_self]⟩
          have hv : v = v0.1 + a • u := by simp [v0]
          have hxu : QuadraticMap.polarBilin Q x.1 u = 0 := by
            rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]; exact x.2
          rw [hv, map_add, map_smul, smul_eq_mul, hxu, mul_zero, add_zero]; exact hx v0
        exact ⟨hsep, fun x hx => hsep x fun y => by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hx y⟩
      have hcard0 := PhaseC_HA.card_quad_eq_c_ge (Q.comp uP.subtype) huP_nd (by change 3 ≤ Module.finrank K uP; omega) 0
      have hpos0 : 0 < (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K uP - 2) := by
        have := Fintype.one_lt_card (α := K); exact Nat.mul_pos (by omega) (pow_pos Fintype.card_pos _)
      obtain ⟨⟨w, hw0, hQw⟩⟩ := Nat.card_pos_iff.1 (lt_of_lt_of_le hpos0 hcard0)
      have hQw_val : Q w.1 = 0 := hQw
      have hex_w' : ∃ w' : uP, Q w'.1 = 0 ∧ QuadraticMap.polarBilin Q w.1 w'.1 = 1 := by
        have hex : ∃ z : uP, QuadraticMap.polarBilin Q w.1 z.1 ≠ 0 := by
          by_contra h; push Not at h; exact hw0 (huP_nd.1 w h)
        obtain ⟨z, hz⟩ := hex
        let z' : uP := (QuadraticMap.polarBilin Q w.1 z.1)⁻¹ • z
        have hBz' : QuadraticMap.polarBilin Q w.1 z'.1 = 1 := by
          change QuadraticMap.polarBilin Q w.1 ((QuadraticMap.polarBilin Q w.1 z.1)⁻¹ • z.1) = 1
          rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hz]
        refine ⟨z' - Q z'.1 • w, ?_, ?_⟩
        · change Q (z'.1 - Q z'.1 • w.1) = 0
          have h1 : z'.1 - Q z'.1 • w.1 = z'.1 + (-Q z'.1) • w.1 := by rw [sub_eq_add_neg, neg_smul]
          rw [h1, QuadraticMap.map_add Q, QuadraticMap.map_smul Q (-Q z'.1) w.1, hQw_val, smul_zero, add_zero,
            ← QuadraticMap.polarBilin_apply_apply, map_smul, smul_eq_mul, QuadraticMap.polarBilin_apply_apply,
            QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply, hBz']; ring
        · change QuadraticMap.polarBilin Q w.1 (z'.1 - Q z'.1 • w.1) = 1
          rw [map_sub, hBz', map_smul, smul_eq_mul, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self,
            hQw_val, smul_zero, mul_zero, sub_zero]
      obtain ⟨w', hQw', hBww'⟩ := hex_w'
      let W3 : Submodule (GaloisField p e) uP :=
        LinearMap.ker ((QuadraticMap.polarBilin (Q.comp uP.subtype)) w) ⊓
        LinearMap.ker ((QuadraticMap.polarBilin (Q.comp uP.subtype)) w')
      have hdimW3 : Module.finrank K uP - 2 ≤ Module.finrank K W3 := by
        let ev : uP →ₗ[GaloisField p e] (GaloisField p e × GaloisField p e) :=
          LinearMap.prod ((QuadraticMap.polarBilin (Q.comp uP.subtype)) w)
            ((QuadraticMap.polarBilin (Q.comp uP.subtype)) w')
        have h1 := LinearMap.finrank_range_add_finrank_ker ev
        have hrg : Module.finrank (GaloisField p e) (LinearMap.range ev) ≤ 2 := by
          simpa [Module.finrank_prod, Module.finrank_self] using Submodule.finrank_le (LinearMap.range ev)
        have hker : LinearMap.ker ev = W3 := by ext x; exact Prod.ext_iff
        rw [hker] at h1
        change Module.finrank K (LinearMap.range ev) + Module.finrank K W3 = Module.finrank K uP at h1
        change Module.finrank K (LinearMap.range ev) ≤ 2 at hrg; omega
      let W3V : Submodule K V := W3.map uP.subtype
      let eW3 : W3 ≃ₗ[K] W3V := Submodule.equivMapOfInjective uP.subtype Subtype.val_injective W3
      have hW3_nd : (QuadraticMap.polarBilin (Q.comp W3V.subtype)).Nondegenerate := by
        have hsep : ∀ xV : W3V, (∀ yV : W3V, QuadraticMap.polarBilin Q xV.1 yV.1 = 0) → xV = 0 := fun xV hxV => by
          obtain ⟨x, rfl⟩ := eW3.surjective xV
          have hx0 : x = 0 := by
            apply Subtype.ext; apply huP_nd.1 x.1; intro v
            let a := QuadraticMap.polarBilin Q w.1 v.1
            let b := QuadraticMap.polarBilin Q w'.1 v.1
            have hBww0 : QuadraticMap.polarBilin Q w.1 w.1 = 0 := by
              rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hQw_val, smul_zero]
            have hBw'w'0 : QuadraticMap.polarBilin Q w'.1 w'.1 = 0 := by
              rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hQw', smul_zero]
            let v0 : W3 := ⟨v - b • w - a • w', ⟨by
              change QuadraticMap.polarBilin Q w.1 (v.1 - b • w.1 - a • w'.1) = 0
              rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hBww0, hBww']
              simp only [a]; ring, by
              change QuadraticMap.polarBilin Q w'.1 (v.1 - b • w.1 - a • w'.1) = 0
              have hw'w : QuadraticMap.polarBilin Q w'.1 w.1 = 1 := by
                rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply, hBww']
              rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hw'w, hBw'w'0]
              simp only [b]; ring⟩⟩
            have hv : v.1 = v0.1.1 + b • w.1 + a • w'.1 := by simp [v0]; abel
            have hxw : QuadraticMap.polarBilin Q x.1.1 w.1 = 0 := by
              rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]; exact x.2.1
            have hxw' : QuadraticMap.polarBilin Q x.1.1 w'.1 = 0 := by
              rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]; exact x.2.2
            change QuadraticMap.polarBilin Q x.1.1 v.1 = 0
            rw [hv, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hxw, hxw', mul_zero, mul_zero,
              add_zero, add_zero]; exact hxV (eW3 v0)
          exact Subtype.ext (congrArg (fun z : W3 => z.1.1) hx0)
        exact ⟨hsep, fun x hx => hsep x fun y => by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hx y⟩
      have hdimW3V : 3 ≤ Module.finrank K W3V := by rw [← LinearEquiv.finrank_eq eW3]; omega
      have hcard_u := PhaseC_HA.card_quad_eq_c_ge (Q.comp W3V.subtype) hW3_nd hdimW3V (-Q u)
      have hpos3 : 0 < (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K W3V - 2) := by
        have := Fintype.one_lt_card (α := K); exact Nat.mul_pos (by omega) (pow_pos Fintype.card_pos _)
      obtain ⟨⟨yV, -, hQyV⟩⟩ := Nat.card_pos_iff.1 (lt_of_lt_of_le hpos3 hcard_u)
      obtain ⟨y, rfl⟩ := eW3.surjective yV
      have hQy : Q y.1.1 = -Q u := hQyV
      let x : V := u + y.1.1 + w'.1
      let z : V := u - y.1.1 - w'.1
      have hyw' : QuadraticMap.polarBilin Q y.1.1 w'.1 = 0 := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]; exact y.2.2
      have hQx : Q x = 0 := by
        simp only [x, QuadraticMap.map_add Q, ← QuadraticMap.polarBilin_apply_apply, map_add, LinearMap.add_apply,
          show QuadraticMap.polarBilin Q u y.1.1 = 0 from y.1.2,
          show QuadraticMap.polarBilin Q u w'.1 = 0 from w'.2, hyw', hQw', hQy]; ring
      have hQz : Q z = 0 := by
        have h1 : z = u + (-(y.1.1 + w'.1)) := by simp [z]; abel
        rw [h1, QuadraticMap.map_add Q, QuadraticMap.map_neg Q, QuadraticMap.map_add Q,
          ← QuadraticMap.polarBilin_apply_apply, ← QuadraticMap.polarBilin_apply_apply,
          map_neg, map_add, show QuadraticMap.polarBilin Q u y.1.1 = 0 from y.1.2,
          show QuadraticMap.polarBilin Q u w'.1 = 0 from w'.2, hyw', hQw', hQy]; ring
      have hBxz : QuadraticMap.polarBilin Q x z ≠ 0 := by
        have h1 : QuadraticMap.polarBilin Q x z = 4 * Q u := by
          have hyy : QuadraticMap.polarBilin Q y.1.1 y.1.1 = 2 * Q y.1.1 := by
            rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat]
          have hw'w' : QuadraticMap.polarBilin Q w'.1 w'.1 = 0 := by
            rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hQw', smul_zero]
          have huu' : QuadraticMap.polarBilin Q u u = 2 * Q u := by
            rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat]
          have hyu : QuadraticMap.polarBilin Q y.1.1 u = 0 := by
            rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]; exact y.1.2
          have hw'u : QuadraticMap.polarBilin Q w'.1 u = 0 := by
            rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]; exact w'.2
          simp only [x, z, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
            huu', hyy, hw'w', show QuadraticMap.polarBilin Q u y.1.1 = 0 from y.1.2,
            show QuadraticMap.polarBilin Q u w'.1 = 0 from w'.2, hyu, hw'u, hyw',
            show QuadraticMap.polarBilin Q w'.1 y.1.1 = 0 from y.2.2, hQy]; ring
        rw [h1]
        exact mul_ne_zero (show (4 : K) ≠ 0 by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2ne h2ne) hQu
      have hBxw : QuadraticMap.polarBilin Q x w.1 = 1 := by
        have hw'w : QuadraticMap.polarBilin Q w'.1 w.1 = 1 := by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply, hBww']
        have hyw : QuadraticMap.polarBilin Q y.1.1 w.1 = 0 := by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]; exact y.2.1
        simp only [x, map_add, LinearMap.add_apply, show QuadraticMap.polarBilin Q u w.1 = 0 from w.2, hyw, hw'w]; ring
      have hBzw : QuadraticMap.polarBilin Q z w.1 = -1 := by
        have hw'w : QuadraticMap.polarBilin Q w'.1 w.1 = 1 := by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply, hBww']
        have hyw : QuadraticMap.polarBilin Q y.1.1 w.1 = 0 := by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]; exact y.2.1
        simp only [z, map_sub, LinearMap.sub_apply, show QuadraticMap.polarBilin Q u w.1 = 0 from w.2, hyw, hw'w]; ring
      have hx0 : x ≠ 0 := fun h0 => one_ne_zero (by rw [← hBxw, h0, map_zero, LinearMap.zero_apply])
      have hz0 : z ≠ 0 := fun h0 => neg_ne_zero.2 one_ne_zero (by rw [← hBzw, h0, map_zero, LinearMap.zero_apply])
      refine ⟨x, z, w.1, hx0, hz0, fun h0 => hw0 (Subtype.ext h0), hQx, hQz, hQw, hBxz,
        by rw [hBxw]; exact one_ne_zero, by rw [hBzw]; exact neg_ne_zero.2 one_ne_zero, w.2,
        (2 : K)⁻¹, (2 : K)⁻¹, ?_⟩
      simp only [x, z, ← smul_add]
      have hsum : (u + y.1.1 + w'.1) + (u - y.1.1 - w'.1) = (2 : K) • u := by rw [two_smul]; abel
      rw [hsum, smul_smul, inv_mul_cancel₀ h2ne, one_smul]
  let ctx : PolarAmbientCtx K d M :=
    { σ := RingEquiv.refl K
      B := fun x y => QuadraticMap.polarBilin Q x y
      isSing := fun x => Q x = 0
      ιS := ιS, perpS := perpS
      B_add_right := fun x y z => map_add _ y z
      B_smul_right := fun c x y => by simp
      B_add_left := fun x y z => by simp
      B_smul_left := fun c x y => by simp
      B_symm_zero := fun x y => by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]
      B_nondeg := hQ.1
      sing_smul := fun c x hx => by rw [QuadraticMap.map_smul, hx, smul_zero]
      sing_add_of_orth := fun x y hx hy hxy => by rw [QuadraticMap.map_add Q, hx, hy, ← QuadraticMap.polarBilin_apply_apply, hxy]; ring
      sing_sub_of_orth := fun x y hx hy hxy => by
        rw [sub_eq_add_neg, QuadraticMap.map_add Q, QuadraticMap.map_neg Q, hx, hy,
          ← QuadraticMap.polarBilin_apply_apply, map_neg, hxy]; ring
      sing_self_orth := fun x hx => by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hx, smul_zero]
      perpS_iff := hperp
      span_sing_codim_le3 := hspan_codim
      exists_triple_of_aniso := hex_triple }
  exact ctx.buildAmbientPG_OU?_complete hd9 hM4 hPG_le

/-- Completeness of `buildAmbientPG_OU?` for any nondegenerate unitary polar space (`d ≥ 9`). -/
theorem buildAmbientPG_OU?_complete_su {p f d M : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd9 : 9 ≤ d)
    (σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f)) (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl _)
    (B : (Fin d → GaloisField p (2 * f)) → (Fin d → GaloisField p (2 * f)) → GaloisField p (2 * f))
    (hB : IsHermitianForm σ B)
    {perpS : Fin M → Fin M → Bool}
    (ιS : Fin M ≃ {P : ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) // B P.rep P.rep = 0})
    (hperp : ∀ x y : Fin M, perpS x y = true ↔ B (ιS x).1.rep (ιS y).1.rep = 0) :
    ∃ (N_pg : ℕ) (allPerps : Fin N_pg → List (Fin M)) (linePG : Fin N_pg → Fin N_pg → Fin N_pg → Bool)
      (hMle : M ≤ N_pg) (ιPG : Fin N_pg ≃ ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f))),
      buildAmbientPG_OU? M perpS = some ⟨N_pg, allPerps, linePG⟩ ∧
      (∀ x : Fin M, ιPG ⟨x.1, Nat.lt_of_lt_of_le x.2 hMle⟩ = (ιS x).1) ∧
      (∀ P : Fin N_pg, ∀ s : Fin M, s ∈ allPerps P ↔ B (ιPG P).rep (ιS s).1.rep = 0) ∧
      (∀ P P' R : Fin N_pg, linePG P P' R = true ↔ OnLine (ιPG P) (ιPG P') (ιPG R)) := by
  classical
  let K := GaloisField p (2 * f)
  let V := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  have hM_eq : M = Nat.card {P : ℙ K V // B P.rep P.rep = 0} := by
    rw [← Nat.card_congr ιS, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hPG_le : Nat.card (ℙ K V) ≤ M * M := by
    rw [hM_eq]; exact card_PG_le_card_S_sq_su hf (by omega) σ hσ hne B hB
  have hM4 : 4 ≤ M := by
    have hPG_card := card_projectivization_mul_g4 K d
    have hq2 : 2 ≤ Fintype.card K := by
      rw [Fintype.card_eq_nat_card, GaloisField.card p (2 * f) (by omega)]
      exact le_trans (Fact.out : p.Prime).two_le (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega : 1 ≤ 2 * f))
    have h16 : 16 ≤ Nat.card (ℙ K V) := by
      have hpow : 16 * (Fintype.card K - 1) ≤ Fintype.card K ^ d - 1 := by
        have hq4 : 16 * Fintype.card K ≤ Fintype.card K ^ d := by
          have : 16 ≤ Fintype.card K ^ (d - 1) :=
            (show 16 ≤ 2 ^ 8 by norm_num).trans ((Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 8 ≤ d - 1)).trans
              (Nat.pow_le_pow_left hq2 _))
          calc 16 * Fintype.card K ≤ Fintype.card K ^ (d - 1) * Fintype.card K := Nat.mul_le_mul_right _ this
            _ = Fintype.card K ^ d := by rw [← pow_succ, show d - 1 + 1 = d by omega]
        omega
      rw [← hPG_card] at hpow; exact Nat.le_of_mul_le_mul_right hpow (by omega)
    nlinarith
  have hspan_codim : ∀ W : Submodule K V, d - 3 ≤ Module.finrank K W →
      Submodule.span K {v : V | v ∈ W ∧ B v v = 0} = W := fun W hdimW => by
    let radW : Submodule K W :=
      { carrier := {w | ∀ x : W, B w.1 x.1 = 0}
        add_mem' := fun ha hb x => by change B (_ + _) _ = 0; rw [hermitian_add_left hB, ha x, hb x, add_zero]
        zero_mem' := fun x => hermitian_zero_left hB x.1
        smul_mem' := fun c _ ha x => by change B (c • _) _ = 0; rw [hermitian_smul_left hB, ha x, mul_zero] }
    have hdim_rad : Module.finrank K radW ≤ 3 := by
      let bW := Module.finBasis K W
      let m := Module.finrank K W
      let ev : V →ₗ[K] (Fin m → K) :=
        { toFun := fun v i => B (bW i).1 v
          map_add' := fun x y => funext fun i => hB.1 _ x y
          map_smul' := fun c x => funext fun i => hB.2.1 c _ x }
      have hrad_le : radW.map W.subtype ≤ LinearMap.ker ev := by
        rintro _ ⟨w, hw, rfl⟩; funext i
        change B (bW i).1 w.1 = 0; rw [hB.2.2.1, hw (bW i), map_zero]
      have hli : LinearIndependent K (fun i : Fin m =>
          ({ toFun := B (bW i).1, map_add' := hB.1 _, map_smul' := fun c x => hB.2.1 c _ x } : V →ₗ[K] K)) := by
        rw [Fintype.linearIndependent_iff]; intro c hc i
        have hzero : ∀ x, B (∑ j : Fin m, σ.symm (c j) • (bW j).1) x = 0 := fun x => by
          have hx := LinearMap.congr_fun hc x
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at hx
          have hsum : ∀ s : Finset (Fin m),
              B (∑ j ∈ s, σ.symm (c j) • (bW j).1) x = ∑ j ∈ s, c j * B (bW j).1 x := fun s => by
            induction s using Finset.induction_on with
            | empty => simp [hermitian_zero_left hB]
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, hermitian_add_left hB, hermitian_smul_left hB,
                RingEquiv.apply_symm_apply, ih]
          rw [hsum Finset.univ]; exact hx
        have hv0 : ∑ j : Fin m, σ.symm (c j) • bW j = 0 := Subtype.ext (by simpa using hB.2.2.2 _ hzero)
        exact σ.symm.injective (((Fintype.linearIndependent_iff.1 bW.linearIndependent) _ hv0 i).trans (map_zero σ.symm).symm)
      have hker_le : Module.finrank K (LinearMap.ker ev) ≤ d - m := by
        have hrk := LinearMap.finrank_range_add_finrank_ker ev
        have hrg : Module.finrank K (LinearMap.range ev) = m := by
          by_contra hne'
          have hne_top : LinearMap.range ev ≠ ⊤ := fun ht => hne' (by rw [ht, finrank_top, Module.finrank_fin_fun])
          have hlt : Module.finrank K (LinearMap.range ev) < m := by
            have := Submodule.finrank_lt hne_top
            simpa [Module.finrank_fin_fun] using this
          obtain ⟨Rc, hRc⟩ := Submodule.exists_isCompl (LinearMap.range ev)
          have hRc_pos : 0 < Module.finrank K Rc := by
            have hsum := Submodule.finrank_add_eq_of_isCompl hRc; rw [Module.finrank_fin_fun] at hsum; omega
          have : Nontrivial Rc := Module.nontrivial_of_finrank_pos (R := K) hRc_pos
          obtain ⟨r0, hr0⟩ := exists_ne (0 : Rc)
          let bR := Module.finBasis K Rc
          obtain ⟨j0, hj0⟩ : ∃ j0 : Fin (Module.finrank K Rc), bR.repr r0 j0 ≠ 0 := by
            by_contra h; push Not at h; exact hr0 (bR.repr.injective (by ext j; simp [h j]))
          let projR : (Fin m → K) →ₗ[K] Rc := Submodule.projectionOnto Rc (LinearMap.range ev) hRc.symm
          let ψ : (Fin m → K) →ₗ[K] K := (Finsupp.lapply j0).comp (bR.repr.toLinearMap.comp projR)
          let coeff : Fin m → K := fun i => ψ (Pi.single i 1)
          have hnz : ∃ i, coeff i ≠ 0 := by
            by_contra h; push Not at h
            have h0 : ψ = 0 := LinearMap.ext fun v => by
              have hv : v = ∑ i, v i • Pi.single i (1 : K) := by funext j; simp [Finset.sum_apply, Pi.single_apply]
              rw [hv, map_sum]; exact Finset.sum_eq_zero fun i _ => by
                rw [map_smul]; change v i • coeff i = 0; rw [h i, smul_zero]
            have hr : ψ r0.1 = bR.repr r0 j0 := by
              change (bR.repr (projR r0.1)) j0 = _; rw [Submodule.projectionOnto_apply_left hRc.symm r0]
            rw [h0] at hr; exact hj0 hr.symm
          have hlin : ∑ i : Fin m, coeff i •
              ({ toFun := B (bW i).1, map_add' := hB.1 _, map_smul' := fun c x => hB.2.1 c _ x } : V →ₗ[K] K) = 0 := by
            apply LinearMap.ext; intro x
            simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
            have hevx : ev x = ∑ i, B (bW i).1 x • Pi.single i (1 : K) := by
              funext j; simp [ev, Finset.sum_apply, Pi.single_apply]
            have h0 : ψ (ev x) = 0 := by
              change (bR.repr (projR (ev x))) j0 = 0
              have : projR (ev x) = 0 := Submodule.projectionOnto_apply_right hRc.symm ⟨ev x, ⟨x, rfl⟩⟩
              rw [this, map_zero, Finsupp.zero_apply]
            rw [hevx, map_sum] at h0
            have hsum_eq : ∑ i : Fin m, coeff i * B (bW i).1 x =
                ∑ i : Fin m, ψ (B (bW i).1 x • Pi.single i (1 : K)) :=
              Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
            exact hsum_eq.trans h0
          obtain ⟨i, hi⟩ := hnz; exact hi ((Fintype.linearIndependent_iff.1 hli) coeff hlin i)
        rw [Module.finrank_fin_fun, hrg] at hrk; omega
      have hmap_fr : Module.finrank K (radW.map W.subtype) = Module.finrank K radW :=
        (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective W.subtype Subtype.val_injective radW)).symm
      have := Submodule.finrank_mono hrad_le; omega
    obtain ⟨W₁, hW₁⟩ := Submodule.exists_isCompl radW
    have hdimW1 : 3 ≤ Module.finrank K W₁ := by
      have hsum := Submodule.finrank_add_eq_of_isCompl hW₁; omega
    have hBW1 : IsHermitianForm σ (fun x y : W₁ => B x.1.1 y.1.1) :=
      ⟨fun a b c => hB.1 a.1.1 b.1.1 c.1.1, fun c a b => hB.2.1 c a.1.1 b.1.1, fun a b => hB.2.2.1 a.1.1 b.1.1,
       fun x hx => Subtype.ext (Submodule.disjoint_def.1 hW₁.disjoint x.1 (fun z => by
         have hz : z ∈ radW ⊔ W₁ := by rw [hW₁.codisjoint.eq_top]; trivial
         obtain ⟨r, hr, y, hy, rfl⟩ := Submodule.mem_sup.1 hz
         change B x.1.1 (r.1 + y.1) = 0
         rw [hB.1, hB.2.2.1 x.1.1 r.1, hr x.1, map_zero, zero_add]; exact hx ⟨y, hy⟩) x.2)⟩
    have hspanW1 : Submodule.span K {v : W₁ | B v.1.1 v.1.1 = 0} = ⊤ :=
      span_sing_nondeg_su hσ hne hBW1 hdimW1
    have hle_span : Submodule.span K {v : V | v ∈ W ∧ B v v = 0} ≤ W :=
      Submodule.span_le.2 fun v hv => hv.1
    refine le_antisymm hle_span fun w hw => ?_
    have hw_sup : (⟨w, hw⟩ : W) ∈ radW ⊔ W₁ := by rw [hW₁.codisjoint.eq_top]; trivial
    obtain ⟨r, hr, y, hy, hry⟩ := Submodule.mem_sup.1 hw_sup
    have hmap_W1 : (Submodule.span K {v : W₁ | B v.1.1 v.1.1 = 0}).map (W.subtype.comp W₁.subtype) ≤
        Submodule.span K {v : V | v ∈ W ∧ B v v = 0} := by
      rw [Submodule.map_span]
      exact Submodule.span_mono (by rintro _ ⟨v, hv, rfl⟩; exact ⟨v.1.2, hv⟩)
    have hy_in : y.1 ∈ Submodule.span K {v : V | v ∈ W ∧ B v v = 0} :=
      hmap_W1 ⟨⟨y, hy⟩, by rw [hspanW1]; trivial, rfl⟩
    have hr_in : r.1 ∈ Submodule.span K {v : V | v ∈ W ∧ B v v = 0} := by
      have hcard := PhaseC_HA.card_herm_eq_c_ge hσ hne hBW1 (by change 2 ≤ Module.finrank K W₁; omega)
        (by rw [map_neg, hermitian_self_fixed hB] : σ (-B r.1 r.1) = -B r.1 r.1)
      have hpos : 0 < (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K W₁ - 2) := by
        have := Fintype.one_lt_card (α := K); exact Nat.mul_pos (by omega) (pow_pos Fintype.card_pos _)
      obtain ⟨⟨z, -, hBz⟩⟩ := Nat.card_pos_iff.1 (lt_of_lt_of_le hpos hcard)
      have hz_in : z.1.1 ∈ Submodule.span K {v : V | v ∈ W ∧ B v v = 0} :=
        hmap_W1 ⟨z, by rw [hspanW1]; trivial, rfl⟩
      have hBrz : B (r.1 + z.1.1) (r.1 + z.1.1) = 0 := by
        rw [hermitian_add_left hB, hB.1, hB.1, hr z.1, hB.2.2.1 z.1.1 r.1, hr z.1, map_zero, hBz]; ring
      have heq : r.1 = (r.1 + z.1.1) - z.1.1 := by abel
      rw [heq]; exact Submodule.sub_mem _ (Submodule.subset_span ⟨W.add_mem r.2 z.1.2, hBrz⟩) hz_in
    have hweq : w = r.1 + y.1 := (congrArg Subtype.val hry).symm
    rw [hweq]; exact Submodule.add_mem _ hr_in hy_in
  have hex_triple : ∀ u : V, u ≠ 0 → B u u ≠ 0 →
      ∃ x z w : V, x ≠ 0 ∧ z ≠ 0 ∧ w ≠ 0 ∧ B x x = 0 ∧ B z z = 0 ∧ B w w = 0 ∧
        B x z ≠ 0 ∧ B x w ≠ 0 ∧ B z w ≠ 0 ∧ B u w = 0 ∧
        ∃ a b : K, a • x + b • z = u := fun u hu0 hBu => by
    let uP : Submodule K V :=
      { carrier := {v | B u v = 0}
        add_mem' := fun ha hb => by change B u (_ + _) = 0; rw [hB.1, ha, hb, add_zero]
        zero_mem' := hermitian_zero_right hB u
        smul_mem' := fun c _ ha => by change B u (c • _) = 0; rw [hB.2.1, ha, mul_zero] }
    have hdimUp : d - 1 ≤ Module.finrank K uP := by
      let φ : V →ₗ[K] K := { toFun := B u, map_add' := hB.1 u, map_smul' := fun c x => hB.2.1 c u x }
      have h1 := LinearMap.finrank_range_add_finrank_ker φ
      change Module.finrank K (LinearMap.range φ) + Module.finrank K uP = Module.finrank K V at h1
      have hrg : Module.finrank K (LinearMap.range φ) ≤ 1 := by
        simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range φ)
      rw [Module.finrank_fin_fun] at h1; omega
    have huP_B : IsHermitianForm σ (fun x y : uP => B x.1 y.1) :=
      ⟨fun a b c => hB.1 a.1 b.1 c.1, fun c a b => hB.2.1 c a.1 b.1, fun a b => hB.2.2.1 a.1 b.1,
       fun x hx => Subtype.ext (hB.2.2.2 x.1 fun v => by
         let a := B u v / B u u
         let v0 : uP := ⟨v - a • u, by change B u _ = 0; rw [hermitian_sub_right hB, hB.2.1, div_mul_cancel₀ _ hBu, sub_self]⟩
         have hv : v = v0.1 + a • u := by simp [v0]
         have hxu : B x.1 u = 0 := by rw [hB.2.2.1, x.2, map_zero]
         rw [hv, hB.1, hB.2.1, hxu, mul_zero, add_zero]; exact hx v0)⟩
    have hcard0 := PhaseC_HA.card_herm_eq_c_ge hσ hne huP_B (by change 2 ≤ Module.finrank K uP; omega) (map_zero σ)
    have hpos0 : 0 < (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K uP - 2) := by
      have := Fintype.one_lt_card (α := K); exact Nat.mul_pos (by omega) (pow_pos Fintype.card_pos _)
    obtain ⟨⟨w, hw0, hBw⟩⟩ := Nat.card_pos_iff.1 (lt_of_lt_of_le hpos0 hcard0)
    have hex_w' : ∃ w' : uP, B w'.1 w'.1 = 0 ∧ B w.1 w'.1 = 1 := by
      have hex : ∃ z : uP, B w.1 z.1 ≠ 0 := by by_contra h; push Not at h; exact hw0 (huP_B.2.2.2 w h)
      obtain ⟨z, hz⟩ := hex
      let z' : uP := (B w.1 z.1)⁻¹ • z
      have hBz' : B w.1 z'.1 = 1 := by change B w.1 ((B w.1 z.1)⁻¹ • z.1) = 1; rw [hB.2.1, inv_mul_cancel₀ hz]
      have hBz'w : B z'.1 w.1 = 1 := by rw [hB.2.2.1, hBz', map_one]
      obtain ⟨c, hc⟩ := (hermitian_norm_trace_surjective σ hσ hne).2 (-B z'.1 z'.1) (by rw [map_neg, hermitian_self_fixed hB])
      refine ⟨z' + c • w, ?_, ?_⟩
      · change B (z'.1 + c • w.1) (z'.1 + c • w.1) = 0
        simp only [hermitian_add_left hB, hB.1, hermitian_smul_left hB, hB.2.1, hBw, hBz', hBz'w,
          mul_zero, add_zero, mul_one]
        linear_combination hc
      · change B w.1 (z'.1 + c • w.1) = 1; rw [hB.1, hB.2.1, hBz', hBw, mul_zero, add_zero]
    obtain ⟨w', hBw', hBww'⟩ := hex_w'
    let W3 : Submodule K uP :=
      { carrier := {v | B w.1 v.1 = 0 ∧ B w'.1 v.1 = 0}
        add_mem' := fun ha hb => ⟨by change B w.1 (_ + _) = 0; rw [hB.1, ha.1, hb.1, add_zero],
          by change B w'.1 (_ + _) = 0; rw [hB.1, ha.2, hb.2, add_zero]⟩
        zero_mem' := ⟨hermitian_zero_right hB w.1, hermitian_zero_right hB w'.1⟩
        smul_mem' := fun c _ ha => ⟨by change B w.1 (c • _) = 0; rw [hB.2.1, ha.1, mul_zero],
          by change B w'.1 (c • _) = 0; rw [hB.2.1, ha.2, mul_zero]⟩ }
    have hdimW3 : Module.finrank K uP - 2 ≤ Module.finrank K W3 := by
      let ev : uP →ₗ[K] (K × K) :=
        LinearMap.prod
          { toFun := fun v => B w.1 v.1, map_add' := fun a b => hB.1 _ a.1 b.1, map_smul' := fun c a => hB.2.1 c _ a.1 }
          { toFun := fun v => B w'.1 v.1, map_add' := fun a b => hB.1 _ a.1 b.1, map_smul' := fun c a => hB.2.1 c _ a.1 }
      have h1 := LinearMap.finrank_range_add_finrank_ker ev
      change Module.finrank K (LinearMap.range ev) + Module.finrank K (LinearMap.ker ev) = Module.finrank K uP at h1
      have hrg : Module.finrank K (LinearMap.range ev) ≤ 2 := by
        have := Submodule.finrank_le (LinearMap.range ev)
        simpa [Module.finrank_prod, Module.finrank_self] using this
      have hker : Module.finrank K (LinearMap.ker ev) = Module.finrank K W3 :=
        LinearEquiv.finrank_eq
          { toFun := fun x => ⟨x.1, congrArg Prod.fst x.2, congrArg Prod.snd x.2⟩
            invFun := fun x => ⟨x.1, Prod.ext x.2.1 x.2.2⟩
            map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      omega
    have hW3_B : IsHermitianForm σ (fun x y : W3 => B x.1.1 y.1.1) :=
      ⟨fun a b c => hB.1 a.1.1 b.1.1 c.1.1, fun c a b => hB.2.1 c a.1.1 b.1.1, fun a b => hB.2.2.1 a.1.1 b.1.1,
       fun x hx => Subtype.ext (huP_B.2.2.2 x.1 fun v => by
         let a := B w.1 v.1; let b := B w'.1 v.1
         have hw'w : B w'.1 w.1 = 1 := by rw [hB.2.2.1, hBww', map_one]
         let v0 : W3 := ⟨v - b • w - a • w', ⟨by
           change B w.1 (v.1 - b • w.1 - a • w'.1) = 0; simp only [hermitian_sub_right hB, hB.2.1, hBw, hBww']; ring, by
           change B w'.1 (v.1 - b • w.1 - a • w'.1) = 0; simp only [hermitian_sub_right hB, hB.2.1, hw'w, hBw']; ring⟩⟩
         have hv : v.1 = v0.1.1 + b • w.1 + a • w'.1 := by simp [v0]; abel
         have hxw : B x.1.1 w.1 = 0 := by rw [hB.2.2.1, x.2.1, map_zero]
         have hxw' : B x.1.1 w'.1 = 0 := by rw [hB.2.2.1, x.2.2, map_zero]
         change B x.1.1 v.1 = 0
         rw [hv, hB.1, hB.1, hB.2.1, hB.2.1, hxw, hxw', mul_zero, mul_zero, add_zero, add_zero]; exact hx v0)⟩
    have hcard_u := PhaseC_HA.card_herm_eq_c_ge hσ hne hW3_B (by change 2 ≤ Module.finrank K W3; omega)
      (by rw [map_neg, hermitian_self_fixed hB] : σ (-B u u) = -B u u)
    have hpos3 : 0 < (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K W3 - 2) := by
      have := Fintype.one_lt_card (α := K); exact Nat.mul_pos (by omega) (pow_pos Fintype.card_pos _)
    obtain ⟨⟨y, -, hBy⟩⟩ := Nat.card_pos_iff.1 (lt_of_lt_of_le hpos3 hcard_u)
    have hex_lam : ∃ lam : K, σ lam * lam = 1 ∧ lam ≠ 1 := by
      have hex_t : ∃ t : K, σ t ≠ t := by by_contra h; push Not at h; exact hne (RingEquiv.ext h)
      obtain ⟨t, ht⟩ := hex_t
      have ht0 : t ≠ 0 := fun h0 => ht (by rw [h0, map_zero])
      have hσt0 : σ t ≠ 0 := fun h0 => ht0 (σ.injective (h0.trans (map_zero σ).symm))
      have hinv : σ (σ t) = t := by have := congrArg (fun g : K ≃+* K => g (σ t)) hσ.symm; simpa using this
      refine ⟨t / σ t, ?_, fun h1 => ht ((div_eq_one_iff_eq hσt0).1 h1).symm⟩
      rw [map_div₀, hinv]; field_simp [ht0, hσt0]
    obtain ⟨lam, hlam_norm, hlam_ne1⟩ := hex_lam
    have hlam0 : lam ≠ 0 := fun h0 => one_ne_zero (by rw [← hlam_norm, h0, mul_zero])
    let x : V := u + y.1.1 + w'.1
    let z : V := u + lam • (y.1.1 + w'.1)
    have hyw' : B y.1.1 w'.1 = 0 := by rw [hB.2.2.1, y.2.2, map_zero]
    have hyu : B y.1.1 u = 0 := by rw [hB.2.2.1, y.1.2, map_zero]
    have hw'u : B w'.1 u = 0 := by rw [hB.2.2.1, w'.2, map_zero]
    have hBx : B x x = 0 := by
      simp only [x, hermitian_add_left hB, hB.1, show B u y.1.1 = 0 from y.1.2,
        show B u w'.1 = 0 from w'.2, hyu, hw'u, hyw', show B w'.1 y.1.1 = 0 from y.2.2, hBw', hBy]; ring
    have hBz : B z z = 0 := by
      simp only [z, hermitian_add_left hB, hB.1, hermitian_smul_left hB, hB.2.1,
        show B u y.1.1 = 0 from y.1.2, show B u w'.1 = 0 from w'.2, hyu, hw'u, hyw',
        show B w'.1 y.1.1 = 0 from y.2.2, hBw', hBy, add_zero, mul_zero]
      linear_combination (-B u u) * hlam_norm
    have hBxz : B x z ≠ 0 := by
      have h1 : B x z = (1 - lam) * B u u := by
        simp only [x, z, hermitian_add_left hB, hB.1, hB.2.1, show B u y.1.1 = 0 from y.1.2,
          show B u w'.1 = 0 from w'.2, hyu, hw'u, hyw', show B w'.1 y.1.1 = 0 from y.2.2, hBw', hBy]
        ring
      rw [h1]; exact mul_ne_zero (sub_ne_zero.2 hlam_ne1.symm) hBu
    have hBxw : B x w.1 = 1 := by
      have hw'w : B w'.1 w.1 = 1 := by rw [hB.2.2.1, hBww', map_one]
      have hyw : B y.1.1 w.1 = 0 := by rw [hB.2.2.1, y.2.1, map_zero]
      simp only [x, hermitian_add_left hB, show B u w.1 = 0 from w.2, hyw, hw'w]; ring
    have hBzw : B z w.1 = σ lam := by
      have hw'w : B w'.1 w.1 = 1 := by rw [hB.2.2.1, hBww', map_one]
      have hyw : B y.1.1 w.1 = 0 := by rw [hB.2.2.1, y.2.1, map_zero]
      simp only [z, hermitian_add_left hB, hermitian_smul_left hB, show B u w.1 = 0 from w.2, hyw, hw'w]; ring
    have hx0 : x ≠ 0 := fun h0 => one_ne_zero (by rw [← hBxw, h0, hermitian_zero_left hB])
    have hz0 : z ≠ 0 := fun h0 => hlam0 (σ.injective (by rw [← hBzw, h0, hermitian_zero_left hB, map_zero]))
    have hsub_ne : lam - 1 ≠ 0 := sub_ne_zero.2 hlam_ne1
    refine ⟨x, z, w.1, hx0, hz0, fun h0 => hw0 (Subtype.ext h0), hBx, hBz, hBw, hBxz,
      by rw [hBxw]; exact one_ne_zero,
      by rw [hBzw]; exact fun h0 => hlam0 (σ.injective (h0.trans (map_zero σ).symm)),
      w.2, lam / (lam - 1), -(lam - 1)⁻¹, ?_⟩
    have hcomb : lam • x - z = (lam - 1) • u := by
      simp only [x, z, smul_add, sub_smul, one_smul]; abel
    calc (lam / (lam - 1)) • x + (-(lam - 1)⁻¹) • z
        = (lam - 1)⁻¹ • (lam • x - z) := by
          simp only [div_eq_inv_mul, smul_sub, neg_smul, mul_smul]; abel
      _ = (lam - 1)⁻¹ • ((lam - 1) • u) := by rw [hcomb]
      _ = u := by rw [smul_smul, inv_mul_cancel₀ hsub_ne, one_smul]
  let ctx : PolarAmbientCtx K d M :=
    { σ := σ, B := B, isSing := fun x => B x x = 0, ιS := ιS, perpS := perpS
      B_add_right := hB.1, B_smul_right := hB.2.1
      B_add_left := hermitian_add_left hB, B_smul_left := hermitian_smul_left hB
      B_symm_zero := fun x y => by
        rw [hB.2.2.1]
        exact ⟨fun h => σ.injective (h.trans (map_zero σ).symm), fun h => by rw [h, map_zero]⟩
      B_nondeg := hB.2.2.2
      sing_smul := fun c x hx => by rw [hermitian_smul_left hB, hB.2.1, hx, mul_zero, mul_zero]
      sing_add_of_orth := fun x y hx hy hxy => by
        rw [hermitian_add_left hB, hB.1, hB.1, hx, hy, hxy, hB.2.2.1 y x, hxy, map_zero]; ring
      sing_sub_of_orth := fun x y hx hy hxy => by
        simp only [sub_eq_add_neg, hermitian_add_left hB, hB.1, ← neg_one_smul K y,
          hermitian_smul_left hB, hB.2.1, hx, hy, hxy, hB.2.2.1 y x, map_zero]; ring
      sing_self_orth := fun _ hx => hx
      perpS_iff := hperp
      span_sing_codim_le3 := hspan_codim
      exists_triple_of_aniso := hex_triple }
  exact ctx.buildAmbientPG_OU?_complete hd9 hM4 hPG_le

end G4PolarAmbientComplete

end GaloisGroups.E2E.Primitive
