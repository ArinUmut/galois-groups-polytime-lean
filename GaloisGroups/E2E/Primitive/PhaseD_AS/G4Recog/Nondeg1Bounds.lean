import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Bounds

/-!
# Nondegenerate 1-Subspace (`N_1`) Size Bounds for `O` and `SU`
(`GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Nondeg1Bounds`)

Proves:
- `herm_det_norm_one`: every Hermitian isometry `gL ∈ GUV` satisfies `σ (det gL) * det gL = 1`.
- `card_S_le_six_mul_nondeg1_orth`: for `PΩ ≤ H ≤ PΓO` acting on `Ω_sub ⊆ NondegQuad Q 1`,
  `|S| ≤ |PG| ≤ 6 * |Ω_sub|`.
- `card_S_le_six_mul_nondeg1_su`: for `PSU ≤ H ≤ PΓU` acting on `Ω_sub ⊆ NondegHerm B 1`,
  `|S| ≤ |PG| ≤ 6 * |Ω_sub|`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization

noncomputable section G4Nondeg1Bounds

theorem hermitian_sum_left {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {σ : K ≃+* K} {B : W → W → K} (hB : IsHermitianForm σ B)
    {ι : Type*} (s : Finset ι) (f : ι → W) (y : W) :
    B (∑ i ∈ s, f i) y = ∑ i ∈ s, B (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hermitian_zero_left hB]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hermitian_add_left hB, ih]

private theorem hermitian_sum_right {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {σ : K ≃+* K} {B : W → W → K} (hB : IsHermitianForm σ B)
    {ι : Type*} (x : W) (s : Finset ι) (f : ι → W) :
    B x (∑ i ∈ s, f i) = ∑ i ∈ s, B x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hermitian_zero_right hB]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hB.1, ih]

/-- Every linear isometry `gL` of a nondegenerate `σ`-Hermitian form `B` on `Fin d → K` satisfies
`σ (det gL) * det gL = 1`. -/
theorem herm_det_norm_one {K : Type*} [Field K] {d : ℕ}
    {σ : K ≃+* K} {B : (Fin d → K) → (Fin d → K) → K} (hB : IsHermitianForm σ B)
    (gL : (Fin d → K) ≃ₗ[K] (Fin d → K)) (hgB : ∀ x y, B (gL x) (gL y) = B x y) :
    σ (LinearMap.det (gL : (Fin d → K) →ₗ[K] (Fin d → K))) *
      LinearMap.det (gL : (Fin d → K) →ₗ[K] (Fin d → K)) = 1 := by
  let M : Matrix (Fin d) (Fin d) K := fun i j => B (Pi.single i 1) (Pi.single j 1)
  let A : Matrix (Fin d) (Fin d) K := LinearMap.toMatrix' (gL : (Fin d → K) →ₗ[K] (Fin d → K))
  have hpi_sum : ∀ v : Fin d → K, v = ∑ i : Fin d, v i • Pi.single i (1 : K) := fun v => by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  have hA_col : ∀ j : Fin d, gL (Pi.single j 1) = ∑ r : Fin d, A r j • Pi.single r 1 := fun j => by
    rw [hpi_sum (gL (Pi.single j 1))]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hmul : A.mulVec (Pi.single j 1) = gL (Pi.single j 1) := LinearMap.toMatrix'_mulVec _ _
    have hr : (gL (Pi.single j 1)) r = A r j := by
      rw [← hmul]; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hr]
  have hgram : (A.map σ).transpose * M * A = M := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
    have h1 := hgB (Pi.single i 1) (Pi.single j 1)
    rw [hA_col i, hA_col j, hermitian_sum_left hB] at h1
    change _ = B (Pi.single i 1) (Pi.single j 1)
    rw [← h1]
    simp_rw [hermitian_sum_right hB, hermitian_smul_left hB, hB.2.1, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    simp only [M]; ring
  have hMdet : M.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hv0
    apply hB.2.2.2 v
    intro w
    rw [hB.2.2.1, hpi_sum w, hermitian_sum_left hB]
    have hzero : ∀ i : Fin d, B (Pi.single i 1) v = 0 := fun i => by
      have hi := congrFun hMv i
      rw [hpi_sum v, hermitian_sum_right hB]
      simpa [Matrix.mulVec, dotProduct, M, hB.2.1, mul_comm] using hi
    have hsum0 : ∑ i : Fin d, B (w i • Pi.single i 1) v = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hermitian_smul_left hB, hzero i, mul_zero]
    rw [hsum0, map_zero]
  have hdet_eq : σ A.det * M.det * A.det = M.det := by
    have hd := congrArg Matrix.det hgram
    have hmap : (A.map σ).det = σ A.det := by
      change (σ.toRingHom.mapMatrix A).det = σ.toRingHom A.det
      exact (RingHom.map_det σ.toRingHom A).symm
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hmap] at hd
    exact hd
  have hAdet : LinearMap.det (gL : (Fin d → K) →ₗ[K] (Fin d → K)) = A.det := by
    rw [← LinearMap.det_toMatrix']
  rw [hAdet]
  have hmul : (σ A.det * A.det) * M.det = 1 * M.det := by linear_combination hdet_eq
  exact mul_right_cancel₀ hMdet hmul

/-- Helper: index-2 subgroup coset cancellation. -/
theorem mul_mem_of_index_two {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} (hN : N.index = 2) {a b : G} (ha : a ∉ N) (hb : b ∉ N) :
    a * b ∈ N := by
  classical
  have : N.Normal := Subgroup.normal_of_index_eq_two hN
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite _
  have hcardQ : Nat.card (G ⧸ N) = 2 := by rw [← Subgroup.index_eq_card, hN]
  have hfc : Fintype.card (G ⧸ N) = 2 := by rw [← Nat.card_eq_fintype_card, hcardQ]
  have ha1 : QuotientGroup.mk (s := N) a ≠ 1 := fun h => ha ((QuotientGroup.eq_one_iff a).1 h)
  have hb1 : QuotientGroup.mk (s := N) b ≠ 1 := fun h => hb ((QuotientGroup.eq_one_iff b).1 h)
  have hinv_b : (QuotientGroup.mk (s := N) b)⁻¹ = QuotientGroup.mk (s := N) b := by
    have h2pow : (QuotientGroup.mk (s := N) b) ^ 2 = 1 := by
      rw [← hfc]; exact pow_card_eq_one
    exact inv_eq_of_mul_eq_one_right (by simpa [sq] using h2pow)
  have heq : QuotientGroup.mk (s := N) a = QuotientGroup.mk (s := N) b := by
    by_contra hne
    have h3 : ({1, QuotientGroup.mk (s := N) a, QuotientGroup.mk (s := N) b} : Finset (G ⧸ N)).card ≤ 2 := by
      rw [← hfc]; exact Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem (by simp [ha1.symm, hb1.symm]),
      Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton] at h3
    omega
  have hprod1 : QuotientGroup.mk (s := N) (a * b) = 1 := by
    calc QuotientGroup.mk (s := N) (a * b)
        = QuotientGroup.mk (s := N) a * QuotientGroup.mk (s := N) b := (QuotientGroup.mk' N).map_mul a b
      _ = QuotientGroup.mk (s := N) b * QuotientGroup.mk (s := N) b := by rw [heq]
      _ = (QuotientGroup.mk (s := N) b)⁻¹ * QuotientGroup.mk (s := N) b := by rw [hinv_b]
      _ = 1 := inv_mul_cancel _
  exact (QuotientGroup.eq_one_iff (a * b)).1 hprod1

/-- For a projective subset `Ω_sub` of `NondegQuad Q 1` (`5 ≤ d`) invariant under `PΩ`,
`|S| ≤ |PG| ≤ 6 * |Ω_sub|`. -/
theorem card_S_le_six_mul_nondeg1_orth (hPrimLit : PrimitiveLiterature)
    {p e d n : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hd5 : 5 ≤ d)
    [Nontrivial (Fin d → GaloisField p e)]
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e))))
    (hOm : POmega (GaloisField p e) (Fin d → GaloisField p e) Q ≤ H)
    (hH_le : H ≤ PGammaO (GaloisField p e) (Fin d → GaloisField p e) Q)
    (Ω_sub : Set (SubspaceK (GaloisField p e) (Fin d → GaloisField p e) 1))
    (hΩ_sub : Ω_sub ⊆ NondegQuad Q 1) (hne : Ω_sub.Nonempty)
    {G : Subgroup (Perm (Fin n))}
    (h2 : 2 ≤ Module.finrank (GaloisField p e) (Fin d → GaloisField p e))
    (hM : MatchesSubspaceAction h2 H (hH_le.trans (PGammaO_le_PGammaL Q)) 1 Ω_sub G) :
    Nat.card {P : ℙ (GaloisField p e) (Fin d → GaloisField p e) // Q P.rep = 0} ≤ 6 * n := by
  classical
  let K := GaloisField p e
  let V := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = p ^ e := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p e (by omega)]
  obtain ⟨hinv, eΩ, _, _⟩ := hM
  have hn_eq : n = Nat.card {W : SubspaceK K V 1 // W ∈ Ω_sub} := by
    rw [← Nat.card_congr eΩ, Nat.card_eq_fintype_card, Fintype.card_fin]
  obtain ⟨W₀, hW₀⟩ := hne
  have hntW0 : Nontrivial W₀.1 := Module.nontrivial_of_finrank_pos (R := K) (by rw [W₀.2]; omega)
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : W₀.1)
  have hu₀0 : u₀.1 ≠ 0 := fun h => hu₀ (Subtype.ext h)
  have hQu₀ : Q u₀.1 ≠ 0 := fun h0 => by
    have hsp : K ∙ u₀.1 = W₀.1 := Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem u₀.1 W₀.1).2 u₀.2) (by rw [finrank_span_singleton hu₀0, W₀.2])
    exact hu₀0 (hΩ_sub hW₀ u₀.1 u₀.2 (fun v hv => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hsp.symm ▸ hv)
      rw [map_smul, smul_eq_mul, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, h0, smul_zero, mul_zero]) h0)
  have hW₀_eq : W₀.1 = K ∙ u₀.1 := (Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem u₀.1 W₀.1).2 u₀.2) (by rw [finrank_span_singleton hu₀0, W₀.2])).symm
  have horb_all : ∀ (w : V) (hw0 : w ≠ 0), Q w = Q u₀.1 →
      (⟨K ∙ w, finrank_span_singleton hw0⟩ : SubspaceK K V 1) ∈ Ω_sub := by
    intro w hw0 hQw
    let eUW : (K ∙ u₀.1) ≃ₗ[K] (K ∙ w) :=
      (LinearEquiv.toSpanNonzeroSingleton K V u₀.1 hu₀0).symm.trans
        (LinearEquiv.toSpanNonzeroSingleton K V w hw0)
    have heUW_u0 : eUW ⟨u₀.1, Submodule.mem_span_singleton_self _⟩ =
        ⟨w, Submodule.mem_span_singleton_self _⟩ := by
      have h1 : LinearEquiv.toSpanNonzeroSingleton K V u₀.1 hu₀0 1 =
          ⟨u₀.1, Submodule.mem_span_singleton_self _⟩ := Subtype.ext (one_smul K u₀.1)
      rw [← h1]
      change LinearEquiv.toSpanNonzeroSingleton K V w hw0
        ((LinearEquiv.toSpanNonzeroSingleton K V u₀.1 hu₀0).symm
          (LinearEquiv.toSpanNonzeroSingleton K V u₀.1 hu₀0 1)) = _
      rw [LinearEquiv.symm_apply_apply]
      exact Subtype.ext (one_smul K w)
    have heUW_Q : ∀ x : (K ∙ u₀.1), Q (eUW x).1 = Q x.1 := fun x => by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 x.2
      have hx : x = c • (⟨u₀.1, Submodule.mem_span_singleton_self _⟩ : K ∙ u₀.1) := Subtype.ext hc.symm
      rw [hx, map_smul, heUW_u0]
      change Q (c • w) = Q (c • u₀.1)
      rw [QuadraticMap.map_smul, QuadraticMap.map_smul, hQw]
    obtain ⟨gL, hgQ, hgu⟩ := hPrimLit.wittGeneral.2 K d Q hQ (K ∙ u₀.1) (K ∙ w) eUW heUW_Q
    have hg_u0 : gL u₀.1 = w := by
      have h1 := hgu ⟨u₀.1, Submodule.mem_span_singleton_self _⟩
      rw [heUW_u0] at h1
      exact h1
    have hgGOV : gL.toEquiv ∈ GOV K V Q := ⟨gL, rfl, hgQ⟩
    have hex_om : ∃ g ∈ OmegaV K V Q, g u₀.1 = w := by
      let uPerp : Submodule K V := LinearMap.ker (QuadraticMap.polarBilin Q u₀.1)
      have hdimUp : d - 1 ≤ Module.finrank K uPerp := by
        have hrk := LinearMap.finrank_range_add_finrank_ker (QuadraticMap.polarBilin Q u₀.1)
        have hrg : Module.finrank K (LinearMap.range (QuadraticMap.polarBilin Q u₀.1)) ≤ 1 := by
          have := Submodule.finrank_le (LinearMap.range (QuadraticMap.polarBilin Q u₀.1))
          simpa [Module.finrank_self] using this
        have hdimV : Module.finrank K V = d := Module.finrank_fin_fun K
        change Module.finrank K (LinearMap.range (QuadraticMap.polarBilin Q u₀.1)) +
          Module.finrank K (LinearMap.ker (QuadraticMap.polarBilin Q u₀.1)) = Module.finrank K V at hrk
        rw [hdimV] at hrk
        change d - 1 ≤ Module.finrank K (LinearMap.ker (QuadraticMap.polarBilin Q u₀.1))
        omega
      have htrans := hPrimLit.classicalPolarTrans.2 p e d Q he hd5 hQ
      by_cases hp2 : p = 2
      · by_cases hmem : gL.toEquiv ∈ OmegaV K V Q
        · exact ⟨gL.toEquiv, hmem, hg_u0⟩
        · have hidx2 : ((OmegaV K V Q).subgroupOf (GOV K V Q)).index = 2 := (htrans.2.2.2.2.1 hp2).1
          have hex_v : ∃ v : V, QuadraticMap.polarBilin Q u₀.1 v = 0 ∧ Q v ≠ 0 := by
            by_contra hall; push Not at hall
            have hB0 : ∀ x y : V, x ∈ uPerp → y ∈ uPerp → QuadraticMap.polarBilin Q x y = 0 := fun x y hx hy => by
              rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hall x hx, hall y hy,
                hall (x + y) (uPerp.add_mem hx hy)]; ring
            have hle_u0 : uPerp ≤ K ∙ u₀.1 := fun x hx => by
              by_cases hxu : QuadraticMap.polarBilin Q u₀.1 = 0
              · exact absurd (hQ.1 u₀.1 fun y => LinearMap.congr_fun hxu y) hu₀0
              · obtain ⟨z, hz⟩ : ∃ z : V, QuadraticMap.polarBilin Q u₀.1 z ≠ 0 := by
                  by_contra h; push Not at h; exact hxu (LinearMap.ext h)
                let c := QuadraticMap.polarBilin Q x z / QuadraticMap.polarBilin Q u₀.1 z
                have hdiff : x - c • u₀.1 = 0 := hQ.1 _ fun y => by
                  let a := QuadraticMap.polarBilin Q u₀.1 y / QuadraticMap.polarBilin Q u₀.1 z
                  let y₀ : V := y - a • z
                  have hy0 : QuadraticMap.polarBilin Q u₀.1 y₀ = 0 := by
                    change QuadraticMap.polarBilin Q u₀.1 (y - a • z) = 0
                    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hz, sub_self]
                  have hy_eq : y = y₀ + a • z := by simp [y₀]
                  rw [hy_eq, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
                    map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
                    hB0 x y₀ hx hy0, hy0, zero_add, zero_add]
                  simp only [c]; field_simp [hz]; ring
                exact Submodule.mem_span_singleton.2 ⟨c, (sub_eq_zero.1 hdiff).symm⟩
            have hdim1 : Module.finrank K uPerp ≤ 1 :=
              (Submodule.finrank_mono hle_u0).trans (by rw [finrank_span_singleton hu₀0])
            omega
          obtain ⟨v, hvu, hQv⟩ := hex_v
          obtain ⟨t, htGOV, htOm, htv⟩ := (htrans.2.2.2.2.1 hp2).2 v hQv
          have htu : t u₀.1 = u₀.1 := by rw [htv u₀.1, hvu, zero_div, zero_smul, add_zero]
          have hmul_om : gL.toEquiv * t ∈ OmegaV K V Q :=
            mul_mem_of_index_two hidx2 (a := ⟨gL.toEquiv, hgGOV⟩) (b := ⟨t, htGOV⟩) hmem htOm
          exact ⟨gL.toEquiv * t, hmul_om, by simp [Perm.mul_apply, htu, hg_u0]⟩
      · have h2ne : (2 : K) ≠ 0 := by
          intro h20
          have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).1 (by simpa using h20)
          rcases (Nat.dvd_prime Nat.prime_two).1 hdvd with h1 | h2'
          · exact (Fact.out : p.Prime).ne_one h1
          · exact hp2 h2'
        have hBu0 : QuadraticMap.polarBilin Q u₀.1 u₀.1 ≠ 0 := by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul]
          exact mul_ne_zero h2ne hQu₀
        have hUp_nd : (QuadraticMap.polarBilin (Q.comp uPerp.subtype)).Nondegenerate := by
          have hsep : ∀ x : uPerp, (∀ y : uPerp, QuadraticMap.polarBilin Q x.1 y.1 = 0) → x = 0 := fun x hx => by
            apply Subtype.ext; apply hQ.1 x.1; intro z
            let a := QuadraticMap.polarBilin Q u₀.1 z / QuadraticMap.polarBilin Q u₀.1 u₀.1
            let z0 : uPerp := ⟨z - a • u₀.1, by
              change QuadraticMap.polarBilin Q u₀.1 (z - a • u₀.1) = 0
              rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hBu0, sub_self]⟩
            have hz : z = z0.1 + a • u₀.1 := by simp [z0]
            have hxu : QuadraticMap.polarBilin Q x.1 u₀.1 = 0 := by
              rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact x.2
            rw [hz, map_add, map_smul, smul_eq_mul, hxu, mul_zero, add_zero]; exact hx z0
          exact ⟨hsep, fun x hx => hsep x fun y => by
            rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hx y⟩
        have hrc_ne2 : ringChar K ≠ 2 := by
          rw [ringChar.eq K p]; exact hp2
        obtain ⟨η, hηnsq⟩ := FiniteField.exists_nonsquare (F := K) hrc_ne2
        have hη0 : η ≠ 0 := fun h0 => hηnsq (h0 ▸ ⟨0, by simp⟩)
        have h3Up : 3 ≤ Module.finrank (GaloisField p e) uPerp := by change 3 ≤ Module.finrank K uPerp; omega
        have hUp_card1 := PhaseC_HA.card_quad_eq_c_ge (Q.comp uPerp.subtype) hUp_nd h3Up (1 : K)
        have hUp_cardη := PhaseC_HA.card_quad_eq_c_ge (Q.comp uPerp.subtype) hUp_nd h3Up η
        have hq1_pos : 0 < (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K uPerp - 2) := by
          have := Fintype.one_lt_card (α := K); exact Nat.mul_pos (by omega) (pow_pos Fintype.card_pos _)
        obtain ⟨⟨v₁, -, hv₁Q⟩⟩ := Nat.card_pos_iff.1 (lt_of_lt_of_le hq1_pos hUp_card1)
        obtain ⟨⟨v₂, -, hv₂Q⟩⟩ := Nat.card_pos_iff.1 (lt_of_lt_of_le hq1_pos hUp_cardη)
        have hQv1 : Q v₁.1 = 1 := hv₁Q
        have hQv2 : Q v₂.1 = η := hv₂Q
        let r₁L : V ≃ₗ[K] V :=
          { toFun := fun x => x - (QuadraticMap.polarBilin Q x v₁.1 / Q v₁.1) • v₁.1
            invFun := fun x => x - (QuadraticMap.polarBilin Q x v₁.1 / Q v₁.1) • v₁.1
            map_add' := fun x y => by simp [map_add, add_div, add_smul]; abel
            map_smul' := fun c x => by simp [map_smul, mul_div_assoc, smul_smul, smul_sub]
            left_inv := fun x => by
              dsimp only
              have hBv1 : QuadraticMap.polarBilin Q v₁.1 v₁.1 = 2 * Q v₁.1 := by
                rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat]
              have hQ1 : Q v₁.1 ≠ 0 := by rw [hQv1]; exact one_ne_zero
              rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hBv1]
              have hsc : (QuadraticMap.polarBilin Q x v₁.1 -
                  QuadraticMap.polarBilin Q x v₁.1 / Q v₁.1 * (2 * Q v₁.1)) / Q v₁.1 =
                  -(QuadraticMap.polarBilin Q x v₁.1 / Q v₁.1) := by field_simp [hQ1]; ring
              rw [hsc, neg_smul, sub_neg_eq_add, sub_add_cancel]
            right_inv := fun x => by
              dsimp only
              have hBv1 : QuadraticMap.polarBilin Q v₁.1 v₁.1 = 2 * Q v₁.1 := by
                rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat]
              have hQ1 : Q v₁.1 ≠ 0 := by rw [hQv1]; exact one_ne_zero
              rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hBv1]
              have hsc : (QuadraticMap.polarBilin Q x v₁.1 -
                  QuadraticMap.polarBilin Q x v₁.1 / Q v₁.1 * (2 * Q v₁.1)) / Q v₁.1 =
                  -(QuadraticMap.polarBilin Q x v₁.1 / Q v₁.1) := by field_simp [hQ1]; ring
              rw [hsc, neg_smul, sub_neg_eq_add, sub_add_cancel] }
        have hr1_Q : ∀ x, Q (r₁L x) = Q x := fun x => by
          have hQ1 : Q v₁.1 ≠ 0 := by rw [hQv1]; exact one_ne_zero
          change Q (x - (QuadraticMap.polarBilin Q x v₁.1 / Q v₁.1) • v₁.1) = Q x
          rw [sub_eq_add_neg, ← neg_smul, QuadraticMap.map_add Q, QuadraticMap.map_smul Q,
            ← QuadraticMap.polarBilin_apply_apply, map_smul, smul_eq_mul, smul_eq_mul]
          field_simp [hQ1]; ring
        have hr1_GOV : r₁L.toEquiv ∈ GOV K V Q := ⟨r₁L, rfl, hr1_Q⟩
        have hr1_u0 : r₁L u₀.1 = u₀.1 := by
          change u₀.1 - (QuadraticMap.polarBilin Q u₀.1 v₁.1 / Q v₁.1) • v₁.1 = u₀.1
          rw [v₁.2, zero_div, zero_smul, sub_zero]
        have hr1_nSOV : r₁L.toEquiv ∉ SOV K V Q := by
          intro hSOV
          have hdet1 : LinearMap.det (r₁L : V →ₗ[K] V) = 1 := by
            obtain ⟨L, hLdet, hL⟩ := hSOV.2
            have hEq : L = r₁L := linearToPerm_injective K V hL
            rw [← hEq, ← LinearEquiv.coe_det, MonoidHom.mem_ker.1 hLdet, Units.val_one]
          have hv1_ne : v₁.1 ≠ 0 := fun h0 => one_ne_zero (by rw [← hQv1, h0, map_zero])
          let v1P : Submodule K V := LinearMap.ker (QuadraticMap.polarBilin Q v₁.1)
          have hcompl : IsCompl (K ∙ v₁.1) v1P := by
            have hBv1 : QuadraticMap.polarBilin Q v₁.1 v₁.1 ≠ 0 := by
              rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul, hQv1, mul_one]
              exact h2ne
            refine ⟨?_, ?_⟩
            · rw [Submodule.disjoint_def]; intro x hx1 hx2
              obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx1
              have h0 : c * QuadraticMap.polarBilin Q v₁.1 v₁.1 = 0 := by
                have := hx2; change QuadraticMap.polarBilin Q v₁.1 (c • v₁.1) = 0 at this
                rwa [map_smul, smul_eq_mul] at this
              rw [(mul_eq_zero.1 h0).resolve_right hBv1, zero_smul]
            · rw [codisjoint_iff, eq_top_iff]; intro x _
              let a := QuadraticMap.polarBilin Q v₁.1 x / QuadraticMap.polarBilin Q v₁.1 v₁.1
              have hx2 : x - a • v₁.1 ∈ v1P := by
                change QuadraticMap.polarBilin Q v₁.1 (x - a • v₁.1) = 0
                rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hBv1, sub_self]
              rw [show x = a • v₁.1 + (x - a • v₁.1) by abel]
              exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) hx2
          let eSplit : (K × v1P) ≃ₗ[K] V :=
            ((LinearEquiv.toSpanNonzeroSingleton K V v₁.1 hv1_ne).prodCongr (LinearEquiv.refl K v1P)).trans
              (Submodule.prodEquivOfIsCompl (K ∙ v₁.1) v1P hcompl)
          have hr1_conj : eSplit.symm.toLinearMap.comp ((r₁L : V →ₗ[K] V).comp eSplit.toLinearMap) =
              LinearMap.prodMap ((-1 : K) • (LinearMap.id : K →ₗ[K] K)) (LinearMap.id : v1P →ₗ[K] v1P) := by
            apply LinearMap.ext; rintro ⟨c, w'⟩
            apply eSplit.injective
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
              LinearEquiv.apply_symm_apply, LinearMap.prodMap_apply, LinearMap.smul_apply, LinearMap.id_apply]
            have hw1 : QuadraticMap.polarBilin Q w'.1 v₁.1 = 0 := by
              rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact w'.2
            have hBv1 : QuadraticMap.polarBilin Q v₁.1 v₁.1 = 2 * Q v₁.1 := by
              rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat]
            have hQ1 : Q v₁.1 ≠ 0 := by rw [hQv1]; exact one_ne_zero
            change (c • v₁.1 + w'.1) - (QuadraticMap.polarBilin Q (c • v₁.1 + w'.1) v₁.1 / Q v₁.1) • v₁.1 =
              ((-1 : K) • c) • v₁.1 + w'.1
            rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hw1, add_zero, hBv1]
            have hsc : c * (2 * Q v₁.1) / Q v₁.1 = 2 * c := by field_simp [hQ1]
            rw [hsc, two_mul, add_smul, smul_eq_mul, neg_one_mul, neg_smul]; abel
          have hdet_eq : LinearMap.det (r₁L : V →ₗ[K] V) = -1 := by
            have h1 : LinearMap.det (eSplit.symm.toLinearMap.comp ((r₁L : V →ₗ[K] V).comp eSplit.toLinearMap)) =
                LinearMap.det (r₁L : V →ₗ[K] V) := LinearMap.det_conj (r₁L : V →ₗ[K] V) eSplit.symm
            rw [← h1, hr1_conj, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id,
              Module.finrank_self, pow_one, mul_one, LinearMap.det_id, mul_one]
          rw [hdet_eq] at hdet1
          exact h2ne (by linear_combination -hdet1)
        have hSO_idx2 : ((SOV K V Q).subgroupOf (GOV K V Q)).index = 2 := (htrans.2.2.2.2.2 hp2).1
        have hOm_idx2 : ((OmegaV K V Q).subgroupOf (SOV K V Q)).index = 2 := (htrans.2.2.2.2.2 hp2).2.1
        have hex_so : ∃ g1 ∈ SOV K V Q, g1 u₀.1 = w := by
          by_cases hgSO : gL.toEquiv ∈ SOV K V Q
          · exact ⟨gL.toEquiv, hgSO, hg_u0⟩
          · exact ⟨gL.toEquiv * r₁L.toEquiv,
              mul_mem_of_index_two hSO_idx2 (a := ⟨gL.toEquiv, hgGOV⟩) (b := ⟨r₁L.toEquiv, hr1_GOV⟩) hgSO hr1_nSOV,
              by simp [Perm.mul_apply, hr1_u0, hg_u0]⟩
        obtain ⟨g1, hg1SOV, hg1u⟩ := hex_so
        by_cases hg1Om : g1 ∈ OmegaV K V Q
        · exact ⟨g1, hg1Om, hg1u⟩
        · obtain ⟨r12, hr12SOV, hr12_eq, hr12_om⟩ :=
            (htrans.2.2.2.2.2 hp2).2.2 v₁.1 v₂.1 (by rw [hQv1]; exact one_ne_zero) (by rw [hQv2]; exact hη0)
          have hr12_nOm : r12 ∉ OmegaV K V Q := by
            rw [hr12_om, hQv1, hQv2]; rintro ⟨a, ha⟩; apply hηnsq; refine ⟨a⁻¹, ?_⟩
            have ha0 : a ≠ 0 := fun h0 => by rw [h0, mul_zero] at ha; exact (div_ne_zero one_ne_zero hη0) ha
            field_simp [hη0, ha0] at ha ⊢; linear_combination -ha
          have hr12_u0 : r12 u₀.1 = u₀.1 := by
            rw [hr12_eq u₀.1, v₂.2, zero_div, zero_smul, sub_zero, v₁.2, zero_div, zero_smul, sub_zero]
          exact ⟨g1 * r12,
            mul_mem_of_index_two hOm_idx2 (a := ⟨g1, hg1SOV⟩) (b := ⟨r12, hr12SOV⟩) hg1Om hr12_nOm,
            by simp [Perm.mul_apply, hr12_u0, hg1u]⟩
    obtain ⟨g, hgOm, hgu_w⟩ := hex_om
    have hgGL : g ∈ GammaL K V := GLV_le_GammaL K V (OmegaV_le_GLV K V Q hgOm)
    let π := projHom K V ⟨g, hgGL⟩
    have hπH : π ∈ H := hOm ⟨g, hgOm, fun v hv => ⟨fun h0 => hv (g.injective (h0.trans (GammaL_map_zero K V hgGL).symm)), rfl⟩⟩
    have hact_mem : subspaceActHom K V h2 1 ⟨π, (hH_le.trans (PGammaO_le_PGammaL Q)) hπH⟩ W₀ ∈ Ω_sub :=
      (hinv _ (Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 hπH)) W₀).1 hW₀
    have hsub_eq : subspaceActHom K V h2 1 ⟨π, (hH_le.trans (PGammaO_le_PGammaL Q)) hπH⟩ W₀ =
        ⟨K ∙ w, finrank_span_singleton hw0⟩ := by
      apply Subtype.ext; rw [subspaceActHom_apply, hW₀_eq]
      ext z; rw [mem_gammaMapSubspace, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
      have hgL : ∀ (a : K) (x : V), g (a • x) = a • g x := by
        obtain ⟨L, hL⟩ := OmegaV_le_GLV K V Q hgOm
        intro a x; rw [← hL]; exact L.map_smul a x
      constructor
      · rintro ⟨c, hc⟩; refine ⟨c, ?_⟩; have := congrArg g hc; rwa [hgL, hgu_w, perm_apply_inv_self] at this
      · rintro ⟨c, rfl⟩; refine ⟨c, g.injective ?_⟩; rw [hgL, hgu_w, perm_apply_inv_self]
    exact hsub_eq ▸ hact_mem
  let Lev := {w : V // w ≠ 0 ∧ Q w = Q u₀.1}
  let toΩ : Lev → {W : SubspaceK K V 1 // W ∈ Ω_sub} := fun w =>
    ⟨⟨K ∙ w.1, finrank_span_singleton w.2.1⟩, horb_all w.1 w.2.1 w.2.2⟩
  have hfib_le : ∀ W : {W : SubspaceK K V 1 // W ∈ Ω_sub},
      Nat.card {w : Lev // toΩ w = W} ≤ (if p = 2 then 1 else 2) := fun W => by
    by_cases hneW : Nonempty {w : Lev // toΩ w = W}
    · obtain ⟨⟨w₀, hw₀⟩⟩ := hneW
      have hspan_w0 : ∀ w : {w : Lev // toΩ w = W}, ∃ c : K, c • w₀.1 = w.1.1 ∧ c ^ 2 = 1 := fun w => by
        have hsp : K ∙ w.1.1 = K ∙ w₀.1 := congrArg (fun x : {W : SubspaceK K V 1 // W ∈ Ω_sub} => x.1.1) (w.2.trans hw₀.symm)
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hsp ▸ Submodule.mem_span_singleton_self w.1.1)
        refine ⟨c, hc, ?_⟩
        have hq := congrArg Q hc
        rw [QuadraticMap.map_smul, smul_eq_mul, w.1.2.2, w₀.2.2] at hq
        exact mul_right_cancel₀ hQu₀ (by simpa [sq] using hq)
      by_cases hp2 : p = 2
      · simp only [hp2, ↓reduceIte]
        have : CharP K 2 := hp2 ▸ (inferInstance : CharP (GaloisField p e) p)
        have hsub : Subsingleton {w : Lev // toΩ w = W} := ⟨fun a b => by
          obtain ⟨ca, hca, hca2⟩ := hspan_w0 a
          obtain ⟨cb, hcb, hcb2⟩ := hspan_w0 b
          have h1 : ∀ c : K, c ^ 2 = 1 → c = 1 := fun c hc2 => by
            have h0 : (c - 1) ^ 2 = 0 := by
              have h20 : (2 : K) = 0 := CharP.cast_eq_zero K 2
              calc (c - 1) ^ 2 = c ^ 2 - 2 * c + 1 := by ring
                _ = 1 - 0 * c + 1 := by rw [hc2, h20]
                _ = 2 := by ring
                _ = 0 := h20
            exact sub_eq_zero.1 (sq_eq_zero_iff.1 h0)
          rw [h1 ca hca2, one_smul] at hca; rw [h1 cb hcb2, one_smul] at hcb
          exact Subtype.ext (Subtype.ext (hca.symm.trans hcb))⟩
        let _ : Fintype {w : Lev // toΩ w = W} := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_one_iff_subsingleton.2 hsub
      · simp only [hp2, ↓reduceIte]
        have h2ne : (2 : K) ≠ 0 := by
          intro h20; have hdvd := (CharP.cast_eq_zero_iff K p 2).1 (by simpa using h20)
          rcases (Nat.dvd_prime Nat.prime_two).1 hdvd with h1 | h2'
          · exact (Fact.out : p.Prime).ne_one h1
          · exact hp2 h2'
        have hneq : -w₀.1 ≠ w₀.1 := fun h =>
          w₀.2.1 ((smul_eq_zero.1 (show (2 : K) • w₀.1 = 0 by rw [two_smul]; linear_combination -h)).resolve_left h2ne)
        let φ : {w : Lev // toΩ w = W} → Bool := fun w => decide (w.1.1 = w₀.1)
        have hinj : Function.Injective φ := fun a b hab => by
          obtain ⟨ca, hca, hca2⟩ := hspan_w0 a
          obtain ⟨cb, hcb, hcb2⟩ := hspan_w0 b
          rcases sq_eq_one_iff.1 hca2 with rfl | rfl <;> rcases sq_eq_one_iff.1 hcb2 with rfl | rfl
          · rw [one_smul] at hca hcb; exact Subtype.ext (Subtype.ext (hca.symm.trans hcb))
          · rw [one_smul] at hca; rw [neg_one_smul] at hcb; simp [φ, ← hca, ← hcb, hneq] at hab
          · rw [one_smul] at hcb; rw [neg_one_smul] at hca; simp [φ, ← hca, ← hcb, hneq] at hab
          · rw [neg_one_smul] at hca hcb; exact Subtype.ext (Subtype.ext (hca.symm.trans hcb))
        exact (Nat.card_le_card_of_injective φ hinj).trans (by simp)
    · have : IsEmpty {w : Lev // toΩ w = W} := not_nonempty_iff.1 hneW; simp
  have hcard_lev := PhaseC_HA.card_quad_eq_c_ge Q hQ (by rw [Module.finrank_fin_fun]; omega) (Q u₀.1)
  rw [Module.finrank_fin_fun, hK] at hcard_lev
  have hfib_tot : Nat.card Lev ≤ n * (if p = 2 then 1 else 2) := by
    let _ : Fintype Lev := Fintype.ofFinite _
    let _ : Fintype {W : SubspaceK K V 1 // W ∈ Ω_sub} := Fintype.ofFinite _
    have hbij : Lev ≃ Σ W : {W : SubspaceK K V 1 // W ∈ Ω_sub}, {w : Lev // toΩ w = W} :=
      { toFun := fun w => ⟨toΩ w, ⟨w, rfl⟩⟩, invFun := fun s => s.2.1,
        left_inv := fun _ => rfl, right_inv := fun ⟨_, _, h⟩ => by subst h; rfl }
    rw [hn_eq, Nat.card_eq_fintype_card, Fintype.card_congr hbij, Fintype.card_sigma]
    calc ∑ W, Fintype.card {w : Lev // toΩ w = W}
        = ∑ W, Nat.card {w : Lev // toΩ w = W} := Finset.sum_congr rfl fun _ _ => Nat.card_eq_fintype_card.symm
      _ ≤ ∑ _W, (if p = 2 then 1 else 2) := Finset.sum_le_sum fun W _ => hfib_le W
      _ = Nat.card {W : SubspaceK K V 1 // W ∈ Ω_sub} * (if p = 2 then 1 else 2) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  have hS_le_PG : Nat.card {P : ℙ K V // Q P.rep = 0} ≤ Nat.card (ℙ K V) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hPG_mul := card_projectivization_mul_g4 K d; rw [hK] at hPG_mul
  have hq2 : 2 ≤ p ^ e := le_trans (Fact.out : p.Prime).two_le
    (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos he)
  refine hS_le_PG.trans ?_
  by_cases hp2 : p = 2
  · simp only [hp2, ↓reduceIte, mul_one] at hfib_tot
    have hlo : (p ^ e - 1) * (p ^ e) ^ (d - 2) ≤ n := hcard_lev.trans hfib_tot
    have hmul : Nat.card (ℙ K V) * (p ^ e - 1) ≤ (6 * n) * (p ^ e - 1) := by
      rw [hPG_mul]
      have hpow : (p ^ e) ^ d = (p ^ e) ^ 2 * (p ^ e) ^ (d - 2) := by rw [← pow_add, show 2 + (d - 2) = d by omega]
      have hq_sq : (p ^ e) ^ 2 ≤ 6 * (p ^ e - 1) ^ 2 := by
        zify [show 1 ≤ p ^ e by omega]; nlinarith [hq2]
      calc (p ^ e) ^ d - 1 ≤ (p ^ e) ^ d := Nat.sub_le _ _
        _ = (p ^ e) ^ 2 * (p ^ e) ^ (d - 2) := hpow
        _ ≤ (6 * (p ^ e - 1) ^ 2) * (p ^ e) ^ (d - 2) := Nat.mul_le_mul_right _ hq_sq
        _ = 6 * ((p ^ e - 1) * (p ^ e) ^ (d - 2)) * (p ^ e - 1) := by ring
        _ ≤ 6 * n * (p ^ e - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 hlo)
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  · simp only [hp2, ↓reduceIte] at hfib_tot
    have hq3 : 3 ≤ p ^ e := by
      have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
      exact le_trans hp3 (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos he)
    have hlo : (p ^ e - 1) * (p ^ e) ^ (d - 2) ≤ 2 * n := hcard_lev.trans (mul_comm n 2 ▸ hfib_tot)
    have hmul : Nat.card (ℙ K V) * (p ^ e - 1) ≤ (6 * n) * (p ^ e - 1) := by
      rw [hPG_mul]
      have hpow : (p ^ e) ^ d = (p ^ e) ^ 2 * (p ^ e) ^ (d - 2) := by rw [← pow_add, show 2 + (d - 2) = d by omega]
      have hq_sq : (p ^ e) ^ 2 ≤ 3 * (p ^ e - 1) ^ 2 := by
        zify [show 1 ≤ p ^ e by omega]; nlinarith [hq3]
      calc (p ^ e) ^ d - 1 ≤ (p ^ e) ^ d := Nat.sub_le _ _
        _ = (p ^ e) ^ 2 * (p ^ e) ^ (d - 2) := hpow
        _ ≤ (3 * (p ^ e - 1) ^ 2) * (p ^ e) ^ (d - 2) := Nat.mul_le_mul_right _ hq_sq
        _ = 3 * ((p ^ e - 1) * (p ^ e) ^ (d - 2)) * (p ^ e - 1) := by ring
        _ ≤ 3 * (2 * n) * (p ^ e - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hlo)
        _ = 6 * n * (p ^ e - 1) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by omega)

/-- Helper: in `GF(p^{2f})` with involutive Frobenius `σ`, `|{c : σ c * c = 1}| ≤ p^f + 1`. -/
private theorem herm_norm1_card_le {p f : ℕ} [Fact p.Prime] (hf : 1 ≤ f)
    (σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f))
    (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl _) :
    Nat.card {c : GaloisField p (2 * f) // σ c * c = 1} ≤ p ^ f + 1 := by
  classical
  let K := GaloisField p (2 * f)
  let _ : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = (p ^ f) ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p (2 * f) (by omega), mul_comm 2 f, pow_mul]
  let K₀ : Subfield K :=
    { carrier := {x | σ x = x}
      mul_mem' := fun {a b} ha hb => by change σ (a * b) = a * b; rw [map_mul, ha, hb]
      one_mem' := map_one σ
      add_mem' := fun {a b} ha hb => by change σ (a + b) = a + b; rw [map_add, ha, hb]
      zero_mem' := map_zero σ
      neg_mem' := fun {a} ha => by change σ (-a) = -a; rw [map_neg, ha]
      inv_mem' := fun {a} ha => by change σ a⁻¹ = a⁻¹; rw [map_inv₀, ha] }
  have hcardK0 : Fintype.card K₀ = p ^ f := by
    let σA : K ≃ₐ[K₀] K := { toRingEquiv := σ, commutes' := fun a => a.2 }
    have hfix : IntermediateField.fixedField (Subgroup.zpowers σA) = ⊥ := by
      rw [eq_bot_iff]; intro x hx; exact IntermediateField.mem_bot.2 ⟨⟨x, hx ⟨σA, Subgroup.mem_zpowers σA⟩⟩, rfl⟩
    have hord : orderOf σA = 2 := by
      have hsq : σA ^ 2 = 1 := by
        ext x; change σ (σ x) = x
        have := congrArg (fun g : K ≃+* K => g (σ x)) hσ.symm; simpa using this
      have hne1 : σA ≠ 1 := fun h => hne (RingEquiv.ext fun x => congrArg (fun φ : K ≃ₐ[K₀] K => φ x) h)
      rcases (Nat.dvd_prime Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one hsq) with h1 | h2'
      · exact absurd (orderOf_eq_one_iff.1 h1) hne1
      · exact h2'
    have hdim2 : Module.finrank K₀ K = 2 := by
      have h1 := IntermediateField.finrank_fixedField_eq_card (Subgroup.zpowers σA)
      rw [hfix, Nat.card_zpowers, hord] at h1
      have h2' : Module.finrank K₀ (⊥ : IntermediateField K₀ K) * Module.finrank (⊥ : IntermediateField K₀ K) K =
          Module.finrank K₀ K := Module.finrank_mul_finrank K₀ (⊥ : IntermediateField K₀ K) K
      rw [IntermediateField.finrank_bot, one_mul, h1] at h2'
      exact h2'.symm
    have hpow : Fintype.card K = Fintype.card K₀ ^ 2 := by rw [Module.card_eq_pow_finrank (K := K₀) (V := K), hdim2]
    rw [hK] at hpow; exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) hpow.symm
  let nm : Kˣ →* K₀ˣ :=
    { toFun := fun c => Units.mk0 ⟨σ c * c, by
        change σ (σ c * c) = σ c * c
        have hinv : σ (σ (c : K)) = (c : K) := by
          have := congrArg (fun g : K ≃+* K => g (σ (c : K))) hσ.symm; simpa using this
        rw [map_mul, hinv]; exact mul_comm _ _⟩
        (fun h0 => mul_ne_zero (by simp) c.ne_zero (congrArg Subtype.val h0))
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp [map_mul]; ring }
  have hnm_surj : Function.Surjective nm := fun y => by
    obtain ⟨t, ht⟩ := (hermitian_norm_trace_surjective σ hσ hne).1 y.1.1 y.1.2
    have ht0 : t ≠ 0 := fun h0 => y.ne_zero (Subtype.ext (by rw [← ht, h0, map_zero, zero_mul]; rfl))
    exact ⟨Units.mk0 t ht0, Units.ext (Subtype.ext (by simpa [nm, mul_comm] using ht))⟩
  have hker_eq : Nat.card {c : K // σ c * c = 1} = Nat.card nm.ker :=
    Nat.card_congr
      { toFun := fun c => ⟨Units.mk0 c.1 (fun h0 => one_ne_zero (by rw [← c.2, h0, mul_zero])),
          Units.ext (Subtype.ext (by simpa [nm] using c.2))⟩
        invFun := fun u => ⟨u.1.1, congrArg Subtype.val (congrArg Units.val u.2)⟩
        left_inv := fun _ => rfl, right_inv := fun _ => by ext; rfl }
  have hmul_ker : Nat.card nm.ker * Nat.card K₀ˣ = Nat.card Kˣ := by
    have hq := Subgroup.card_mul_index nm.ker
    rw [Subgroup.index_eq_card] at hq
    have hquot : Nat.card (Kˣ ⧸ nm.ker) = Nat.card K₀ˣ :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective nm hnm_surj).toEquiv
    rw [hquot] at hq
    exact hq
  rw [hker_eq]
  rw [Nat.card_eq_fintype_card (α := K₀ˣ), Fintype.card_units, hcardK0,
    Nat.card_eq_fintype_card (α := Kˣ), Fintype.card_units, hK] at hmul_ker
  have hq0_2 : 2 ≤ p ^ f := le_trans (Fact.out : p.Prime).two_le
    (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos hf)
  have hfac : (p ^ f) ^ 2 - 1 = (p ^ f + 1) * (p ^ f - 1) := by
    zify [show 1 ≤ p ^ f by omega, show 1 ≤ (p ^ f) ^ 2 by nlinarith]; ring
  rw [hfac] at hmul_ker
  exact (Nat.eq_of_mul_eq_mul_right (by omega : 0 < p ^ f - 1) hmul_ker).le

/-- For a projective subset `Ω_sub` of `NondegHerm B 1` (`4 ≤ d`) invariant under `PSU`,
`|S| ≤ |PG| ≤ 6 * |Ω_sub|`. -/
theorem card_S_le_six_mul_nondeg1_su (hPrimLit : PrimitiveLiterature)
    {p f d n : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd4 : 4 ≤ d)
    [Nontrivial (Fin d → GaloisField p (2 * f))]
    (σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f))
    (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl _)
    (B : (Fin d → GaloisField p (2 * f)) → (Fin d → GaloisField p (2 * f)) → GaloisField p (2 * f))
    (hB : IsHermitianForm σ B)
    (H : Subgroup (Perm (ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)))))
    (hSU : PSU (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B ≤ H)
    (hH_le : H ≤ PGammaU (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B)
    (Ω_sub : Set (SubspaceK (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) 1))
    (hΩ_sub : Ω_sub ⊆ NondegHerm B 1) (hneΩ : Ω_sub.Nonempty)
    {G : Subgroup (Perm (Fin n))}
    (h2 : 2 ≤ Module.finrank (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)))
    (hM : MatchesSubspaceAction h2 H (hH_le.trans (PGammaU_le_PGammaL B)) 1 Ω_sub G) :
    Nat.card {P : ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) // B P.rep P.rep = 0} ≤ 6 * n := by
  classical
  let K := GaloisField p (2 * f)
  let V := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = (p ^ f) ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p (2 * f) (by omega), mul_comm 2 f, pow_mul]
  obtain ⟨hinv, eΩ, _, _⟩ := hM
  have hn_eq : n = Nat.card {W : SubspaceK K V 1 // W ∈ Ω_sub} := by
    rw [← Nat.card_congr eΩ, Nat.card_eq_fintype_card, Fintype.card_fin]
  obtain ⟨W₀, hW₀⟩ := hneΩ
  have hntW0 : Nontrivial W₀.1 := Module.nontrivial_of_finrank_pos (R := K) (by rw [W₀.2]; omega)
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : W₀.1)
  have hu₀0 : u₀.1 ≠ 0 := fun h => hu₀ (Subtype.ext h)
  have hBu₀ : B u₀.1 u₀.1 ≠ 0 := fun h0 => by
    have hsp : K ∙ u₀.1 = W₀.1 := Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem u₀.1 W₀.1).2 u₀.2) (by rw [finrank_span_singleton hu₀0, W₀.2])
    exact hu₀0 (hΩ_sub hW₀ u₀.1 u₀.2 fun v hv => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hsp.symm ▸ hv)
      rw [hB.2.1, h0, mul_zero])
  have hW₀_eq : W₀.1 = K ∙ u₀.1 := (Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem u₀.1 W₀.1).2 u₀.2) (by rw [finrank_span_singleton hu₀0, W₀.2])).symm
  have horb_all : ∀ (w : V) (hw0 : w ≠ 0), B w w = B u₀.1 u₀.1 →
      (⟨K ∙ w, finrank_span_singleton hw0⟩ : SubspaceK K V 1) ∈ Ω_sub := by
    intro w hw0 hBw
    let eUW : (K ∙ u₀.1) ≃ₗ[K] (K ∙ w) :=
      (LinearEquiv.toSpanNonzeroSingleton K V u₀.1 hu₀0).symm.trans
        (LinearEquiv.toSpanNonzeroSingleton K V w hw0)
    have heUW_u0 : eUW ⟨u₀.1, Submodule.mem_span_singleton_self _⟩ =
        ⟨w, Submodule.mem_span_singleton_self _⟩ := by
      have h1 : LinearEquiv.toSpanNonzeroSingleton K V u₀.1 hu₀0 1 =
          ⟨u₀.1, Submodule.mem_span_singleton_self _⟩ := Subtype.ext (one_smul K u₀.1)
      rw [← h1]
      change LinearEquiv.toSpanNonzeroSingleton K V w hw0
        ((LinearEquiv.toSpanNonzeroSingleton K V u₀.1 hu₀0).symm
          (LinearEquiv.toSpanNonzeroSingleton K V u₀.1 hu₀0 1)) = _
      rw [LinearEquiv.symm_apply_apply]
      exact Subtype.ext (one_smul K w)
    have heUW_B : ∀ x y : (K ∙ u₀.1), B (eUW x).1 (eUW y).1 = B x.1 y.1 := fun x y => by
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 x.2
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 y.2
      have hx : x = a • (⟨u₀.1, Submodule.mem_span_singleton_self _⟩ : K ∙ u₀.1) := Subtype.ext ha.symm
      have hy : y = b • (⟨u₀.1, Submodule.mem_span_singleton_self _⟩ : K ∙ u₀.1) := Subtype.ext hb.symm
      rw [hx, hy, map_smul, map_smul, heUW_u0]
      change B (a • w) (b • w) = B (a • u₀.1) (b • u₀.1)
      rw [hermitian_smul_left hB, hermitian_smul_left hB, hB.2.1, hB.2.1, hBw]
    obtain ⟨gL, hgB, hgu⟩ := hPrimLit.wittGeneral.1 K σ d B hσ hne hB (K ∙ u₀.1) (K ∙ w) eUW heUW_B
    have hg_u0 : gL u₀.1 = w := by
      have h1 := hgu ⟨u₀.1, Submodule.mem_span_singleton_self _⟩
      rw [heUW_u0] at h1
      exact h1
    let uPerp : Submodule K V :=
      { carrier := {x | B u₀.1 x = 0}
        add_mem' := fun hx hy => by change B u₀.1 (_ + _) = 0; rw [hB.1, hx, hy, add_zero]
        zero_mem' := hermitian_zero_right hB u₀.1
        smul_mem' := fun c _ hx => by change B u₀.1 (c • _) = 0; rw [hB.2.1, hx, mul_zero] }
    have hdimUp : Module.finrank K uPerp = d - 1 := by
      let φ : V →ₗ[K] K := { toFun := B u₀.1, map_add' := hB.1 u₀.1, map_smul' := fun c x => hB.2.1 c u₀.1 x }
      have hsurj : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.2 fun a =>
        ⟨(a / B u₀.1 u₀.1) • u₀.1, by change B u₀.1 _ = a; rw [hB.2.1, div_mul_cancel₀ _ hBu₀]⟩
      have hker : LinearMap.ker φ = uPerp := rfl
      have hrk := LinearMap.finrank_range_add_finrank_ker φ
      have hdimV : Module.finrank K V = d := Module.finrank_fin_fun K
      rw [hsurj, hker, finrank_top, Module.finrank_self, hdimV] at hrk; omega
    have hBUp : IsHermitianForm σ (fun x y : uPerp => B x.1 y.1) :=
      ⟨fun a b c => hB.1 a.1 b.1 c.1, fun a b c => hB.2.1 a b.1 c.1, fun a b => hB.2.2.1 a.1 b.1,
       fun u hu => Subtype.ext (hB.2.2.2 u.1 fun x => by
         let c := B u₀.1 x / B u₀.1 u₀.1
         let x0 : uPerp := ⟨x - c • u₀.1, by
           change B u₀.1 (x - c • u₀.1) = 0; rw [hermitian_sub_right hB, hB.2.1, div_mul_cancel₀ _ hBu₀, sub_self]⟩
         have hx : x = x0.1 + c • u₀.1 := by simp [x0]
         have huu : B u.1 u₀.1 = 0 := by rw [hB.2.2.1, u.2, map_zero]
         rw [hx, hB.1, hB.2.1, huu, mul_zero, add_zero]; exact hu x0)⟩
    have hex_aniso : ∃ v : uPerp, B v.1 v.1 ≠ 0 := by
      have h3Up : 3 ≤ Module.finrank (GaloisField p (2 * f)) uPerp := by
        change 3 ≤ Module.finrank K uPerp; omega
      have hcard := PhaseC_HA.card_herm_eq_c_ge hσ hne hBUp (by change 2 ≤ Module.finrank K uPerp; omega) (map_one σ)
      have hpos : 0 < (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K uPerp - 2) := by
        have := Fintype.one_lt_card (α := K); exact Nat.mul_pos (by omega) (pow_pos Fintype.card_pos _)
      obtain ⟨⟨v, -, hv1⟩⟩ := Nat.card_pos_iff.1 (lt_of_lt_of_le hpos hcard)
      exact ⟨v, by rw [hv1]; exact one_ne_zero⟩
    obtain ⟨v, hBv⟩ := hex_aniso
    have hv0 : v.1 ≠ 0 := fun h0 => hBv (by rw [h0, hermitian_zero_left hB])
    have hdet_norm := herm_det_norm_one hB gL hgB
    have hgL_det_ne : LinearMap.det (gL : V →ₗ[K] V) ≠ 0 := by
      have h := LinearMap.det_comp (gL.symm : V →ₗ[K] V) (gL : V →ₗ[K] V)
      simp only [LinearEquiv.comp_coe, LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap,
        LinearMap.det_id] at h
      exact right_ne_zero_of_mul_eq_one h.symm
    let ζ : K := (LinearMap.det (gL : V →ₗ[K] V))⁻¹
    have hζ0 : ζ ≠ 0 := inv_ne_zero hgL_det_ne
    have hζnorm : σ ζ * ζ = 1 := by simp only [ζ, map_inv₀, ← mul_inv, hdet_norm, inv_one]
    let vP : Submodule K V :=
      { carrier := {x | B v.1 x = 0}
        add_mem' := fun hx hy => by change B v.1 (_ + _) = 0; rw [hB.1, hx, hy, add_zero]
        zero_mem' := hermitian_zero_right hB v.1
        smul_mem' := fun c _ hx => by change B v.1 (c • _) = 0; rw [hB.2.1, hx, mul_zero] }
    have hcompl : IsCompl (K ∙ v.1) vP := by
      refine ⟨?_, ?_⟩
      · rw [Submodule.disjoint_def]; intro x hx1 hx2
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx1
        have h0 : c * B v.1 v.1 = 0 := by
          have := hx2; change B v.1 (c • v.1) = 0 at this; rwa [hB.2.1] at this
        rw [(mul_eq_zero.1 h0).resolve_right hBv, zero_smul]
      · rw [codisjoint_iff, eq_top_iff]; intro x _
        let a := B v.1 x / B v.1 v.1
        have hx2 : x - a • v.1 ∈ vP := by
          change B v.1 (x - a • v.1) = 0; rw [hermitian_sub_right hB, hB.2.1, div_mul_cancel₀ _ hBv, sub_self]
        rw [show x = a • v.1 + (x - a • v.1) by abel]
        exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) hx2
    let eSplit : (K × vP) ≃ₗ[K] V :=
      ((LinearEquiv.toSpanNonzeroSingleton K V v.1 hv0).prodCongr (LinearEquiv.refl K vP)).trans
        (Submodule.prodEquivOfIsCompl (K ∙ v.1) vP hcompl)
    let diagL : (K × vP) ≃ₗ[K] (K × vP) :=
      { toFun := fun p => (ζ * p.1, p.2)
        invFun := fun p => (ζ⁻¹ * p.1, p.2)
        map_add' := fun p q => by ext <;> simp [mul_add]
        map_smul' := fun c p => by ext <;> simp [mul_left_comm]
        left_inv := fun ⟨c, w'⟩ => by simp [← mul_assoc, inv_mul_cancel₀ hζ0]
        right_inv := fun ⟨c, w'⟩ => by simp [← mul_assoc, mul_inv_cancel₀ hζ0] }
    let hL : V ≃ₗ[K] V := eSplit.symm.trans (diagL.trans eSplit)
    have hhL_apply : ∀ (c : K) (w' : vP), hL (c • v.1 + w'.1) = (ζ * c) • v.1 + w'.1 := fun c w' => by
      have h1 : eSplit (c, w') = c • v.1 + w'.1 := rfl
      rw [← h1]
      change eSplit (diagL (eSplit.symm (eSplit (c, w')))) = _
      rw [LinearEquiv.symm_apply_apply]; rfl
    have hhL_u0 : hL u₀.1 = u₀.1 := by
      have hu_vP : u₀.1 ∈ vP := by change B v.1 u₀.1 = 0; rw [hB.2.2.1, v.2, map_zero]
      simpa using hhL_apply 0 ⟨u₀.1, hu_vP⟩
    have hhL_B : ∀ x y : V, B (hL x) (hL y) = B x y := fun x y => by
      obtain ⟨⟨cx, wx⟩, rfl⟩ := eSplit.surjective x
      obtain ⟨⟨cy, wy⟩, rfl⟩ := eSplit.surjective y
      change B (hL (cx • v.1 + wx.1)) (hL (cy • v.1 + wy.1)) = B (cx • v.1 + wx.1) (cy • v.1 + wy.1)
      rw [hhL_apply, hhL_apply]
      have hwxv : B wx.1 v.1 = 0 := by rw [hB.2.2.1, wx.2, map_zero]
      have hwyv : B v.1 wy.1 = 0 := wy.2
      simp only [hermitian_add_left hB, hB.1, hermitian_smul_left hB, hB.2.1,
        hwxv, hwyv, mul_zero, zero_add, add_zero, map_mul]
      linear_combination (σ cx * cy * B v.1 v.1) * hζnorm
    have hhL_det : LinearMap.det (hL : V →ₗ[K] V) = ζ := by
      have h1 : (hL : V →ₗ[K] V) = eSplit.toLinearMap.comp ((diagL : (K × vP) →ₗ[K] (K × vP)).comp eSplit.symm.toLinearMap) := rfl
      rw [h1, LinearMap.det_conj]
      have hdm : (diagL : (K × vP) →ₗ[K] (K × vP)) =
          LinearMap.prodMap (ζ • (LinearMap.id : K →ₗ[K] K)) (LinearMap.id : vP →ₗ[K] vP) := by
        apply LinearMap.ext; rintro ⟨c, w'⟩; rfl
      rw [hdm, LinearMap.det_prodMap, LinearMap.det_smul, Module.finrank_self, pow_one,
        LinearMap.det_id, LinearMap.det_id, mul_one, mul_one]
    let kL : V ≃ₗ[K] V := hL.trans gL
    have hk_det : LinearMap.det (kL : V →ₗ[K] V) = 1 := by
      have hc : (kL : V →ₗ[K] V) = (gL : V →ₗ[K] V).comp (hL : V →ₗ[K] V) := rfl
      rw [hc, LinearMap.det_comp, hhL_det]; exact mul_inv_cancel₀ hgL_det_ne
    have hk_SU : kL.toEquiv ∈ SUV K V B :=
      ⟨⟨kL, rfl, fun x y => by simp [kL, hgB, hhL_B]⟩,
        ⟨kL, MonoidHom.mem_ker.2 (Units.ext (by simpa [LinearEquiv.coe_det] using hk_det)), rfl⟩⟩
    have hk_GL : kL.toEquiv ∈ GammaL K V := GLV_le_GammaL K V (SLV_le_GLV K V hk_SU.2)
    let π := projHom K V ⟨kL.toEquiv, hk_GL⟩
    have hπH : π ∈ H := hSU ⟨kL.toEquiv, hk_SU, fun v hv => ⟨fun h0 => hv (kL.toEquiv.injective (h0.trans (map_zero kL).symm)), rfl⟩⟩
    have hact_mem : subspaceActHom K V h2 1 ⟨π, (hH_le.trans (PGammaU_le_PGammaL B)) hπH⟩ W₀ ∈ Ω_sub :=
      (hinv _ (Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 hπH)) W₀).1 hW₀
    have hku0 : kL u₀.1 = w := by simp [kL, hhL_u0, hg_u0]
    have hsub_eq : subspaceActHom K V h2 1 ⟨π, (hH_le.trans (PGammaU_le_PGammaL B)) hπH⟩ W₀ =
        ⟨K ∙ w, finrank_span_singleton hw0⟩ := by
      apply Subtype.ext; rw [subspaceActHom_apply, hW₀_eq]
      ext z; rw [mem_gammaMapSubspace, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨c, hc⟩; refine ⟨c, ?_⟩; have := congrArg kL hc; rw [map_smul, hku0] at this; simpa using this
      · rintro ⟨c, rfl⟩; refine ⟨c, kL.injective ?_⟩; rw [map_smul, hku0]; simp
    exact hsub_eq ▸ hact_mem
  let Lev := {w : V // w ≠ 0 ∧ B w w = B u₀.1 u₀.1}
  let toΩ : Lev → {W : SubspaceK K V 1 // W ∈ Ω_sub} := fun w =>
    ⟨⟨K ∙ w.1, finrank_span_singleton w.2.1⟩, horb_all w.1 w.2.1 w.2.2⟩
  have hnorm1_le : Nat.card {c : K // σ c * c = 1} ≤ p ^ f + 1 :=
    herm_norm1_card_le hf σ hσ hne
  have hfib_le : ∀ W : {W : SubspaceK K V 1 // W ∈ Ω_sub},
      Nat.card {w : Lev // toΩ w = W} ≤ p ^ f + 1 := fun W => by
    by_cases hneW : Nonempty {w : Lev // toΩ w = W}
    · obtain ⟨⟨w₀, hw₀⟩⟩ := hneW
      have hex_c : ∀ w : {w : Lev // toΩ w = W}, ∃ c : K, c • w₀.1 = w.1.1 ∧ σ c * c = 1 := fun w => by
        have hsp : K ∙ w.1.1 = K ∙ w₀.1 := congrArg (fun x : {W : SubspaceK K V 1 // W ∈ Ω_sub} => x.1.1) (w.2.trans hw₀.symm)
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hsp ▸ Submodule.mem_span_singleton_self w.1.1)
        refine ⟨c, hc, ?_⟩
        have hq := congrArg (fun z => B z z) hc
        rw [hermitian_smul_left hB, hB.2.1, w.1.2.2, w₀.2.2] at hq
        exact mul_right_cancel₀ hBu₀ (by linear_combination hq)
      let φ : {w : Lev // toΩ w = W} → {c : K // σ c * c = 1} := fun w =>
        ⟨Classical.choose (hex_c w), (Classical.choose_spec (hex_c w)).2⟩
      have hinj : Function.Injective φ := fun a b hab => by
        have hc : Classical.choose (hex_c a) = Classical.choose (hex_c b) := congrArg Subtype.val hab
        have ha := (Classical.choose_spec (hex_c a)).1
        have hb := (Classical.choose_spec (hex_c b)).1
        rw [hc] at ha; exact Subtype.ext (Subtype.ext (ha.symm.trans hb))
      exact (Nat.card_le_card_of_injective φ hinj).trans hnorm1_le
    · have : IsEmpty {w : Lev // toΩ w = W} := not_nonempty_iff.1 hneW; simp
  have hcard_lev := card_herm_eq_c_ge_sharp hf hσ hne hB (by rw [Module.finrank_fin_fun]; omega)
    (hermitian_self_fixed hB u₀.1)
  rw [Module.finrank_fin_fun] at hcard_lev
  have hfib_tot : Nat.card Lev ≤ n * (p ^ f + 1) := by
    let _ : Fintype Lev := Fintype.ofFinite _
    let _ : Fintype {W : SubspaceK K V 1 // W ∈ Ω_sub} := Fintype.ofFinite _
    have hbij : Lev ≃ Σ W : {W : SubspaceK K V 1 // W ∈ Ω_sub}, {w : Lev // toΩ w = W} :=
      { toFun := fun w => ⟨toΩ w, ⟨w, rfl⟩⟩, invFun := fun s => s.2.1,
        left_inv := fun _ => rfl, right_inv := fun ⟨_, _, h⟩ => by subst h; rfl }
    rw [hn_eq, Nat.card_eq_fintype_card, Fintype.card_congr hbij, Fintype.card_sigma]
    calc ∑ W, Fintype.card {w : Lev // toΩ w = W}
        = ∑ W, Nat.card {w : Lev // toΩ w = W} := Finset.sum_congr rfl fun _ _ => Nat.card_eq_fintype_card.symm
      _ ≤ ∑ _W, (p ^ f + 1) := Finset.sum_le_sum fun W _ => hfib_le W
      _ = Nat.card {W : SubspaceK K V 1 // W ∈ Ω_sub} * (p ^ f + 1) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  have hq0_2 : 2 ≤ p ^ f := le_trans (Fact.out : p.Prime).two_le
    (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos hf)
  have hfac : (p ^ f) ^ 2 - 1 = (p ^ f - 1) * (p ^ f + 1) := by
    zify [show 1 ≤ p ^ f by omega, show 1 ≤ (p ^ f) ^ 2 by nlinarith [hq0_2]]; ring
  have hlo : (p ^ f - 1) * (p ^ f) ^ (2 * d - 3) ≤ n := by
    have h1 := hcard_lev.trans hfib_tot
    rw [hfac, mul_assoc, mul_comm (p ^ f + 1), ← mul_assoc] at h1
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  have hS_le_PG : Nat.card {P : ℙ K V // B P.rep P.rep = 0} ≤ Nat.card (ℙ K V) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hPG_mul := card_projectivization_mul_g4 K d; rw [hK] at hPG_mul
  refine hS_le_PG.trans ?_
  have hmul : Nat.card (ℙ K V) * ((p ^ f) ^ 2 - 1) ≤ (6 * n) * ((p ^ f) ^ 2 - 1) := by
    rw [hPG_mul]
    have hpow : ((p ^ f) ^ 2) ^ d = (p ^ f) ^ 3 * (p ^ f) ^ (2 * d - 3) := by
      rw [← pow_mul, ← pow_add, show 3 + (2 * d - 3) = 2 * d by omega]
    have hcube : (p ^ f) ^ 3 ≤ 6 * (p ^ f - 1) * ((p ^ f) ^ 2 - 1) := by
      rcases (show p ^ f = 2 ∨ 3 ≤ p ^ f by omega) with h2' | h3
      · rw [h2']; norm_num
      · zify [show 1 ≤ p ^ f by omega, show 1 ≤ (p ^ f) ^ 2 by nlinarith [hq0_2]]
        nlinarith [sq_nonneg ((p ^ f : ℤ) - 3), h3]
    calc ((p ^ f) ^ 2) ^ d - 1 ≤ ((p ^ f) ^ 2) ^ d := Nat.sub_le _ _
      _ = (p ^ f) ^ 3 * (p ^ f) ^ (2 * d - 3) := hpow
      _ ≤ (6 * (p ^ f - 1) * ((p ^ f) ^ 2 - 1)) * (p ^ f) ^ (2 * d - 3) := Nat.mul_le_mul_right _ hcube
      _ = 6 * ((p ^ f - 1) * (p ^ f) ^ (2 * d - 3)) * ((p ^ f) ^ 2 - 1) := by ring
      _ ≤ 6 * n * ((p ^ f) ^ 2 - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 hlo)
  have hpos_q : 0 < (p ^ f) ^ 2 - 1 := by
    have : 4 ≤ (p ^ f) ^ 2 := by nlinarith [hq0_2]
    omega
  exact Nat.le_of_mul_le_mul_right hmul hpos_q

end G4Nondeg1Bounds

end GaloisGroups.E2E.Primitive
