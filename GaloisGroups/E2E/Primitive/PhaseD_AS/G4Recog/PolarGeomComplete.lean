import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.PolarAmbientComplete
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.PolarCoordComplete
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.AltFormComplete
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.PolarGeomSound
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Prog
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Coord
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.OrbitGeom

/-!
# Completeness of `buildProjPolarData?` for `Sp`, `O`, and `U`
(`GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.PolarGeomComplete`)
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization

noncomputable section G4PolarGeomComplete

/-! ## 3. Completeness of `buildProjPolarData?` for `Sp`, `O`, and `U` -/

/-- Symplectic completeness of `buildProjPolarData?` (covers BOTH char-2 `q ≥ 4` via `G5` and
odd-`q` / `q = 2` via `coordinatizePG?` + `solveAltForm?`). -/
theorem buildProjPolarData?_complete_sp {n M p e d : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hd10 : 10 ≤ d)
    (hEven : Even d) (hM4 : 4 ≤ M) (hM6n : M ≤ 6 * n)
    (B : LinearMap.BilinForm (GaloisField p e) (Fin d → GaloisField p e))
    (hAlt : B.IsAlt) (hNd : B.Nondegenerate)
    {perpS : Fin M → Fin M → Bool}
    (φ : Fin M ≃ ℙ (GaloisField p e) (Fin d → GaloisField p e))
    (hperp : ∀ x y : Fin M, perpS x y = true ↔ B (φ x).rep (φ y).rep = 0) :
    ∃ D ∈ buildProjPolarData? n M perpS,
      verifyProjPolarB n M perpS D = true ∧ D.kind = .sp ∧ D.p = p ∧ D.e = e ∧ D.d = d := by
  classical
  let K := GaloisField p e
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = p ^ e := by rw [Fintype.card_eq_nat_card, GaloisField.card p e (by omega)]
  have hline : ∀ x y z : Fin M, buildLineRelM perpS x y z = true ↔ OnLine (φ x) (φ y) (φ z) :=
    buildLineRelM_complete_sp B hAlt hNd φ hperp
  have hM_card : M * (p ^ e - 1) = (p ^ e) ^ d - 1 := by
    have hmul := card_projectivization_mul_g4 K d; rw [hcardK] at hmul
    have hMeq : M = Nat.card (ℙ K (Fin d → K)) := by rw [← Nat.card_congr φ, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hMeq]; exact hmul
  have hq2 : 2 ≤ p ^ e := le_trans (Fact.out : p.Prime).two_le
    (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos he)
  by_cases hchar2 : p = 2 ∧ 4 ≤ p ^ e
  · -- Branch A: char-2 `q ≥ 4` delegated to `G5.Coord.buildSympSpaceData?_complete`.
    obtain ⟨hp2, hq4⟩ := hchar2
    subst hp2
    have he2 : 2 ≤ e := by
      by_contra hlt; have : e = 1 := by omega
      subst this; norm_num at hq4
    obtain ⟨m, rfl⟩ : ∃ m, d = 2 * m := ⟨d / 2, by rcases hEven with ⟨m, rfl⟩; omega⟩
    have hm5 : 5 ≤ m := by omega
    obtain ⟨eL, heL⟩ := exists_symp_basis m B hAlt hNd
    let φStd : Fin M ≃ ℙ (GaloisField 2 e) (Fin (2 * m) → GaloisField 2 e) :=
      φ.trans
        { toFun := Projectivization.map eL.toLinearMap eL.injective
          invFun := Projectivization.map eL.symm.toLinearMap eL.symm.injective
          left_inv := fun P => by induction P using Projectivization.ind with | h v hv => simp [Projectivization.map_mk]
          right_inv := fun P => by induction P using Projectivization.ind with | h v hv => simp [Projectivization.map_mk] }
    have hφStd_mk : ∀ x : Fin M, φStd x =
        Projectivization.mk (GaloisField 2 e) (eL (φ x).rep) (eL.map_ne_zero_iff.2 (φ x).rep_ne_zero) := fun x => by
      change Projectivization.map eL.toLinearMap eL.injective (φ x) = _
      conv_lhs => rw [← Projectivization.mk_rep (φ x)]
      exact Projectivization.map_mk _ _ _ _
    have hrep_std : ∀ x : Fin M, ∃ c : (GaloisField 2 e)ˣ, (φStd x).rep = (c : GaloisField 2 e) • eL (φ x).rep := fun x => by
      have hmk : Projectivization.mk (GaloisField 2 e) (φStd x).rep (φStd x).rep_ne_zero =
          Projectivization.mk (GaloisField 2 e) (eL (φ x).rep) (eL.map_ne_zero_iff.2 (φ x).rep_ne_zero) :=
        (Projectivization.mk_rep (φStd x)).trans (hφStd_mk x)
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).1 hmk; exact ⟨c, hc.symm⟩
    have hperp_std : ∀ x y : Fin M, perpS x y = true ↔ stdSympEven (GaloisField 2 e) m (φStd x).rep (φStd y).rep = 0 := fun x y => by
      obtain ⟨cx, hcx⟩ := hrep_std x; obtain ⟨cy, hcy⟩ := hrep_std y
      rw [hperp x y, hcx, hcy, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, heL]
      simp [cx.ne_zero, cy.ne_zero]
    have hline_std : ∀ x y z : Fin M, buildLineRelM perpS x y z = true ↔ OnLine (φStd x) (φStd y) (φStd z) := fun x y z => by
      rw [hline x y z, hφStd_mk x, hφStd_mk y, hφStd_mk z]
      conv_lhs => rw [← Projectivization.mk_rep (φ x), ← Projectivization.mk_rep (φ y),
        ← Projectivization.mk_rep (φ z)]
      rw [onLine_mk_iff, onLine_mk_iff]
      exact ⟨fun ⟨s, t, hst⟩ => ⟨s, t, by rw [← map_smul, ← map_smul, ← map_add, hst]⟩,
        fun ⟨s, t, hst⟩ => ⟨s, t, eL.injective (by rw [map_add, map_smul, map_smul, hst])⟩⟩
    obtain ⟨S, hS_eq, hS_ver⟩ := buildSympSpaceData?_complete (n := 6 * n) he2 hm5 hM6n φStd hperp_std hline_std
    obtain ⟨fS, hfS2, hSq, hmS5, -, -, -, instF, instC2, eFS_finF, haddT, hmulT, hzeroQ, honeQ, -,
      ιS, hcS_rev, hperpS, hlineS, -, -, -⟩ := verifySympSpaceB_geom hS_ver
    have hSq_eq : S.q = 2 ^ e := by
      have hL1 := line_size_PG (p := 2) (e := e) (by omega) (by omega : 2 ≤ M) φ hline
      have hL2 := line_size_PG (p := 2) (e := fS) (by omega) (by omega : 2 ≤ M) ιS hlineS
      rw [hSq]; omega
    have hfS_eq : fS = e := Nat.pow_right_injective (by norm_num : 1 < 2) (hSq.symm.trans hSq_eq)
    subst fS
    have hSm : S.m = m := by
      have hcardS := card_projectivization_mul_g4 (GaloisField 2 e) (2 * S.m)
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [Fintype.card_eq_nat_card, GaloisField.card 2 e (by omega)] at hcardS
      have hMeqS : M = Nat.card (ℙ (GaloisField 2 e) (Fin (2 * S.m) → GaloisField 2 e)) := by
        rw [← Nat.card_congr ιS, Nat.card_eq_fintype_card, Fintype.card_fin]
      rw [← hMeqS, hM_card] at hcardS
      have hpow : (2 ^ e) ^ (2 * m) = (2 ^ e) ^ (2 * S.m) := by
        have h1 : 1 ≤ (2 ^ e) ^ (2 * m) := Nat.one_le_pow _ _ (by omega)
        have h2 : 1 ≤ (2 ^ e) ^ (2 * S.m) := Nat.one_le_pow _ _ (by omega)
        omega
      have h2m := Nat.pow_right_injective (show 1 < 2 ^ e by omega) hpow
      omega
    let ops := ffOpsOfSymp S
    have h2K : (2 : GaloisField 2 e) = 0 := CharP.cast_eq_zero (GaloisField 2 e) 2
    have hSops : PhaseC_HA.checkFieldOps S.q ops = true := by
      refine PhaseC_HA.checkFieldOps_of_equiv (K := GaloisField 2 e) ops (fun a => eFS_finF ⟨a⟩)
        (fun a b h => congrArg FinF.val (eFS_finF.injective h)) hzeroQ honeQ haddT
        (fun x => by
          change eFS_finF ⟨x⟩ = -eFS_finF ⟨x⟩
          have : eFS_finF ⟨x⟩ + eFS_finF ⟨x⟩ = 0 := by rw [← two_mul, h2K, zero_mul]
          exact eq_neg_of_add_eq_zero_left this)
        hmulT (fun x hx => ?_)
      have hxS : x ≠ S.zeroQ := hx
      have hx0 : eFS_finF ⟨x⟩ ≠ 0 := fun h0 => hxS (congrArg FinF.val (eFS_finF.injective (h0.trans hzeroQ.symm)))
      let b0 : Fin S.q := (eFS_finF.symm (eFS_finF ⟨x⟩)⁻¹).val
      have hb0 : S.mulT x b0 = S.oneQ :=
        congrArg FinF.val (eFS_finF.injective (by
          change eFS_finF ⟨S.mulT x b0⟩ = eFS_finF ⟨S.oneQ⟩
          rw [hmulT, show (⟨b0⟩ : FinF S.q) = eFS_finF.symm (eFS_finF ⟨x⟩)⁻¹ from rfl,
            RingEquiv.apply_symm_apply, mul_inv_cancel₀ hx0, honeQ]))
      change eFS_finF ⟨if x == S.zeroQ then S.zeroQ
        else ((List.finRange S.q).find? fun b => S.mulT x b == S.oneQ).getD S.zeroQ⟩ = (eFS_finF ⟨x⟩)⁻¹
      rw [if_neg (by simp [hxS])]
      cases hfd : (List.finRange S.q).find? fun b => S.mulT x b == S.oneQ with
      | none =>
        exfalso; have := List.find?_eq_none.1 hfd b0 (List.mem_finRange b0); simp [hb0] at this
      | some b =>
        have hb : S.mulT x b = S.oneQ := by have h1 := List.find?_some hfd; exact beq_iff_eq.1 h1
        have hmul1 : eFS_finF ⟨x⟩ * eFS_finF ⟨b⟩ = 1 := by rw [← hmulT, hb, honeQ]
        exact eq_inv_of_mul_eq_one_right hmul1
    let _ : Field (PhaseC_HA.FFCarrier S.q ops) := ops.toField hSops
    let eFS : PhaseC_HA.FFCarrier S.q ops ≃+* GaloisField 2 e :=
      { toFun := fun x => eFS_finF ⟨x.val⟩
        invFun := fun y => ⟨(eFS_finF.symm y).val⟩
        left_inv := fun x => PhaseC_HA.FFCarrier.ext (congrArg FinF.val (eFS_finF.symm_apply_apply ⟨x.val⟩))
        right_inv := fun y => eFS_finF.apply_symm_apply y
        map_mul' := fun x y => hmulT x.val y.val
        map_add' := fun x y => haddT x.val y.val }
    have hcS : ∀ x : Fin M, ∃ c : (GaloisField 2 e)ˣ,
        (fun k => eFS ⟨S.cvec x k⟩) = (c : GaloisField 2 e) • (ιS x).rep := fun x => by
      obtain ⟨c, hc⟩ := hcS_rev x
      refine ⟨c⁻¹, ?_⟩
      rw [← hc, smul_smul, Units.inv_mul, one_smul]; rfl
    let aMat := stdSympChar2Mat S.zeroQ S.oneQ S.m
    let D : ProjPolarData M :=
      { kind := .sp, p := 2, e := e, q := S.q, q0 := S.q, d := 2 * S.m, N_pg := M,
        ops := ops, frob := id, coordPG := S.cvec, linePG := buildLineRelM perpS,
        allPerps := fun x => (List.finRange M).filter (perpS x), formMat := aMat, sympG5? := some S }
    -- Prove `verifyProjPolarB n M perpS D = true` directly from `verifySympSpaceB_geom`.
    have hD_ver : verifyProjPolarB n M perpS D = true := by
      have hvCoords : verifyProjCoordsB ops (buildLineRelM perpS) S.cvec = true := by
        unfold verifyProjCoordsB
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, true_implies,
          List.any_eq_true, true_and, bne_iff_ne, ne_eq, beq_iff_eq]
        have hcollin_iff : ∀ (u v : Fin (2 * S.m) → Fin S.q), (∃ k, u k ≠ ops.zero) →
            (collinOps ops u v = true ↔ ∃ c : (GaloisField 2 e)ˣ,
              (fun k => eFS ⟨v k⟩) = (c : GaloisField 2 e) • (fun k => eFS ⟨u k⟩)) := by
          intro u v ⟨k0, hk0⟩; unfold collinOps
          cases hfd : (List.finRange (2 * S.m)).find? (fun i => u i != ops.zero) with
          | none => exfalso; have := List.find?_eq_none.1 hfd k0 (List.mem_finRange k0); simp [hk0] at this
          | some i0 =>
            have hi0 : u i0 ≠ ops.zero := by simpa using List.find?_some hfd
            have hi0K : eFS ⟨u i0⟩ ≠ 0 := fun h0 => hi0 (congrArg PhaseC_HA.FFCarrier.val (eFS.injective (h0.trans (map_zero eFS).symm)))
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
            constructor
            · rintro ⟨hv0, hall⟩
              have hv0K : eFS ⟨v i0⟩ ≠ 0 := fun h0 => hv0 (congrArg PhaseC_HA.FFCarrier.val (eFS.injective (h0.trans (map_zero eFS).symm)))
              refine ⟨Units.mk0 (eFS ⟨v i0⟩ / eFS ⟨u i0⟩) (div_ne_zero hv0K hi0K), funext fun k => ?_⟩
              have hk : eFS (⟨v i0⟩ * ⟨u k⟩) = eFS (⟨u i0⟩ * ⟨v k⟩) := congrArg (fun a => eFS ⟨a⟩) (hall k)
              rw [map_mul, map_mul] at hk
              simp only [Pi.smul_apply, smul_eq_mul, Units.val_mk0]; field_simp [hi0K]; linear_combination -hk
            · rintro ⟨c, hc⟩
              have hvi0 : eFS ⟨v i0⟩ = (c : GaloisField 2 e) * eFS ⟨u i0⟩ := congrFun hc i0
              refine ⟨fun h0 => mul_ne_zero c.ne_zero hi0K (by rw [← hvi0, h0]; exact map_zero eFS), fun k =>
                congrArg PhaseC_HA.FFCarrier.val (eFS.injective ?_)⟩
              change eFS (⟨v i0⟩ * ⟨u k⟩) = eFS (⟨u i0⟩ * ⟨v k⟩)
              rw [map_mul, map_mul, hvi0, congrFun hc k]; simp only [Pi.smul_apply, smul_eq_mul]; ring
        have hvec_ne : ∀ x : Fin M, ∃ k : Fin (2 * S.m), S.cvec x k ≠ ops.zero := fun x => by
          obtain ⟨cx, hcx⟩ := hcS x
          by_contra hall; push Not at hall
          have h0 : (fun k => eFS ⟨S.cvec x k⟩) = 0 := funext fun k => by rw [hall k]; exact map_zero eFS
          rw [h0] at hcx
          exact (ιS x).rep_ne_zero ((smul_eq_zero.1 hcx.symm).resolve_left cx.ne_zero)
        refine ⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by rw [hSq, hSm]; exact hM_card⟩, hSops⟩, hvec_ne⟩, fun x y => ?_⟩, fun x y z => ?_⟩
        · apply Bool.eq_iff_iff.2; rw [hcollin_iff _ _ (hvec_ne x), beq_iff_eq]
          obtain ⟨cx, hcx⟩ := hcS x; obtain ⟨cy, hcy⟩ := hcS y
          constructor
          · rintro ⟨c, hc⟩; apply ιS.injective
            rw [← Projectivization.mk_rep (ιS x), ← Projectivization.mk_rep (ιS y)]
            exact (Projectivization.mk_eq_mk_iff _ _ _ _ _).2 ⟨cx⁻¹ * c⁻¹ * cy, by
              funext k
              have hx := congrFun hcx k; have hy := congrFun hcy k; have hck := congrFun hc k
              simp only [Units.smul_def, Units.val_mul, Units.val_inv_eq_inv_val, Pi.smul_apply, smul_eq_mul] at hx hy hck ⊢
              rw [hx, hy] at hck
              field_simp [cx.ne_zero, c.ne_zero]
              linear_combination hck⟩
          · rintro rfl; exact ⟨1, by simp⟩
        · apply Bool.eq_iff_iff.2; rw [hlineS x y z]
          obtain ⟨cx, hcx⟩ := hcS x; obtain ⟨cy, hcy⟩ := hcS y; obtain ⟨cz, hcz⟩ := hcS z
          rw [← Projectivization.mk_rep (ιS x), ← Projectivization.mk_rep (ιS y),
            ← Projectivization.mk_rep (ιS z), onLine_mk_iff]
          unfold onLineOps
          simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and, hcollin_iff _ _ (hvec_ne z)]
          constructor
          · rintro ⟨s, t, hst⟩
            have hst' : (s * (cx : GaloisField 2 e)⁻¹) • (fun k => eFS ⟨S.cvec x k⟩) +
                (t * (cy : GaloisField 2 e)⁻¹) • (fun k => eFS ⟨S.cvec y k⟩) =
                (cz : GaloisField 2 e)⁻¹ • (fun k => eFS ⟨S.cvec z k⟩) := by
              rw [hcx, hcy, hcz, smul_smul, smul_smul, smul_smul, mul_assoc, mul_assoc,
                inv_mul_cancel₀ cx.ne_zero, mul_one, inv_mul_cancel₀ cy.ne_zero, mul_one,
                inv_mul_cancel₀ cz.ne_zero, one_smul, hst]
            set s' := s * (cx : GaloisField 2 e)⁻¹ * (cz : GaloisField 2 e)
            set t' := t * (cy : GaloisField 2 e)⁻¹ * (cz : GaloisField 2 e)
            have hcomb : s' • (fun k => eFS ⟨S.cvec x k⟩) + t' • (fun k => eFS ⟨S.cvec y k⟩) =
                (fun k => eFS ⟨S.cvec z k⟩) := by
              have h1 := congrArg (fun v : Fin (2 * S.m) → GaloisField 2 e => (cz : GaloisField 2 e) • v) hst'
              rw [smul_add, smul_smul, smul_smul, smul_smul, mul_inv_cancel₀ cz.ne_zero, one_smul] at h1
              simpa only [s', t', mul_comm (cz : GaloisField 2 e)] using h1
            by_cases hs0 : s' = 0
            · rw [hs0, zero_smul, zero_add] at hcomb
              have ht0 : t' ≠ 0 := fun h0 => by
                rw [h0, zero_smul] at hcomb; obtain ⟨k, hk⟩ := hvec_ne z
                exact hk (congrArg PhaseC_HA.FFCarrier.val (eFS.injective ((congrFun hcomb.symm k).trans (map_zero eFS).symm)))
              left; right; exact ⟨Units.mk0 t'⁻¹ (inv_ne_zero ht0), by rw [← hcomb, Units.val_mk0, smul_smul, inv_mul_cancel₀ ht0, one_smul]⟩
            · by_cases ht0 : t' = 0
              · rw [ht0, zero_smul, add_zero] at hcomb
                left; left; exact ⟨Units.mk0 s'⁻¹ (inv_ne_zero hs0), by rw [← hcomb, Units.val_mk0, smul_smul, inv_mul_cancel₀ hs0, one_smul]⟩
              · right
                let tq : Fin S.q := (eFS.symm (t' / s')).val
                have htq : eFS ⟨tq⟩ = t' / s' := eFS.apply_symm_apply _
                refine ⟨tq, Units.mk0 s'⁻¹ (inv_ne_zero hs0), funext fun k => ?_⟩
                have hk := congrFun hcomb k
                change eFS (⟨S.cvec x k⟩ + ⟨tq⟩ * ⟨S.cvec y k⟩) = _
                rw [map_add, map_mul, htq]
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Units.val_mk0] at hk ⊢
                rw [← hk]; field_simp [hs0]
          · rintro ((⟨c, hc⟩ | ⟨c, hc⟩) | ⟨tq, c, hc⟩)
            · refine ⟨(c : GaloisField 2 e)⁻¹ * (cx : GaloisField 2 e) * (cz : GaloisField 2 e)⁻¹, 0, ?_⟩
              rw [zero_smul, add_zero]; funext k
              have hx := congrFun hcx k; have hz := congrFun hcz k; have hck := congrFun hc k
              simp only [Pi.smul_apply, smul_eq_mul] at hx hz hck ⊢
              rw [hx, hz] at hck; field_simp [c.ne_zero, cz.ne_zero]; linear_combination hck
            · refine ⟨0, (c : GaloisField 2 e)⁻¹ * (cy : GaloisField 2 e) * (cz : GaloisField 2 e)⁻¹, ?_⟩
              rw [zero_smul, zero_add]; funext k
              have hy := congrFun hcy k; have hz := congrFun hcz k; have hck := congrFun hc k
              simp only [Pi.smul_apply, smul_eq_mul] at hy hz hck ⊢
              rw [hy, hz] at hck; field_simp [c.ne_zero, cz.ne_zero]; linear_combination hck
            · refine ⟨(c : GaloisField 2 e)⁻¹ * (cx : GaloisField 2 e) * (cz : GaloisField 2 e)⁻¹,
                (c : GaloisField 2 e)⁻¹ * eFS ⟨tq⟩ * (cy : GaloisField 2 e) * (cz : GaloisField 2 e)⁻¹, ?_⟩
              funext k
              have hxk := congrFun hcx k; have hyk := congrFun hcy k; have hzk := congrFun hcz k
              have hck : eFS (⟨S.cvec x k⟩ + ⟨tq⟩ * ⟨S.cvec y k⟩) = (c : GaloisField 2 e) * eFS ⟨S.cvec z k⟩ := congrFun hc k
              rw [map_add, map_mul] at hck
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxk hyk hzk ⊢
              rw [hxk, hyk, hzk] at hck
              field_simp [c.ne_zero, cz.ne_zero]; linear_combination hck
      have haltB : isAltMatB ops aMat = true := by
        unfold isAltMatB
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
        refine ⟨fun i => by simp [aMat, stdSympChar2Mat, ops, ffOpsOfSymp], fun i j => ?_⟩
        apply congrArg PhaseC_HA.FFCarrier.val; apply eFS.injective
        change eFS (⟨aMat i j⟩ + ⟨aMat j i⟩) = eFS 0
        rw [map_add, map_zero]
        have hsym : aMat i j = aMat j i := by
          unfold aMat stdSympChar2Mat
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
          split_ifs <;> first | rfl | omega
        rw [hsym, ← two_mul, h2K, zero_mul]
      have haMat_eq_std : ∀ u v : Fin (2 * S.m) → GaloisField 2 e,
          altFormOfMat (fun a => eFS ⟨a⟩) aMat u v = stdSympEven (GaloisField 2 e) S.m u v := by
        intro u v
        have hchar2_sub : ∀ a b : GaloisField 2 e, a - b = a + b := fun a b => by
          have : b + b = 0 := by rw [← two_mul, h2K, zero_mul]
          linear_combination -this
        change ∑ i : Fin (2 * S.m), ∑ j : Fin (2 * S.m), eFS ⟨aMat i j⟩ * (u i * v j) =
          ∑ k : Fin S.m, (u ⟨2 * k.1, by omega⟩ * v ⟨2 * k.1 + 1, by omega⟩ -
            u ⟨2 * k.1 + 1, by omega⟩ * v ⟨2 * k.1, by omega⟩)
        have hrow : ∀ i : Fin (2 * S.m),
            ∑ j : Fin (2 * S.m), eFS ⟨aMat i j⟩ * (u i * v j) =
              if h : i.1 % 2 = 0 then u i * v ⟨i.1 + 1, by omega⟩ else u i * v ⟨i.1 - 1, by omega⟩ := fun i => by
          by_cases hev : i.1 % 2 = 0
          · rw [dif_pos hev]
            let j0 : Fin (2 * S.m) := ⟨i.1 + 1, by omega⟩
            rw [Finset.sum_eq_single j0]
            · have h1 : aMat i j0 = S.oneQ := by simp [aMat, stdSympChar2Mat, j0, hev]
              rw [h1]; change eFS 1 * _ = _; rw [map_one, one_mul]
            · intro j _ hj
              have h0 : aMat i j = S.zeroQ := by
                unfold aMat stdSympChar2Mat
                simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
                split_ifs with h
                · rcases h with ⟨_, hEq⟩ | ⟨hodd, _⟩
                  · exact absurd (Fin.ext hEq) hj
                  · omega
                · rfl
              rw [h0]; change eFS 0 * _ = _; rw [map_zero, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [dif_neg hev]
            let j0 : Fin (2 * S.m) := ⟨i.1 - 1, by omega⟩
            rw [Finset.sum_eq_single j0]
            · have h1 : aMat i j0 = S.oneQ := by
                unfold aMat stdSympChar2Mat
                simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
                rw [if_pos (Or.inr ⟨by omega, by simp [j0]; omega⟩)]
              rw [h1]; change eFS 1 * _ = _; rw [map_one, one_mul]
            · intro j _ hj
              have h0 : aMat i j = S.zeroQ := by
                unfold aMat stdSympChar2Mat
                simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
                split_ifs with h
                · rcases h with ⟨h0', _⟩ | ⟨_, hEq⟩
                  · omega
                  · exact absurd (Fin.ext (by dsimp [j0]; omega)) hj
                · rfl
              rw [h0]; change eFS 0 * _ = _; rw [map_zero, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hrow, hchar2_sub]
        have hpair : ∀ k : Fin S.m,
            (if h : (2 * k.1) % 2 = 0 then u ⟨2 * k.1, by omega⟩ * v ⟨2 * k.1 + 1, by omega⟩ else u ⟨2 * k.1, by omega⟩ * v ⟨2 * k.1 - 1, by omega⟩) +
            (if h : (2 * k.1 + 1) % 2 = 0 then u ⟨2 * k.1 + 1, by omega⟩ * v ⟨2 * k.1 + 1 + 1, by omega⟩ else u ⟨2 * k.1 + 1, by omega⟩ * v ⟨2 * k.1 + 1 - 1, by omega⟩) =
            u ⟨2 * k.1, by omega⟩ * v ⟨2 * k.1 + 1, by omega⟩ + u ⟨2 * k.1 + 1, by omega⟩ * v ⟨2 * k.1, by omega⟩ := fun k => by
          simp [Nat.mul_mod_right]
        let e2 : Fin S.m × Fin 2 ≃ Fin (2 * S.m) :=
          { toFun := fun ⟨k, b⟩ => ⟨2 * k.1 + b.1, by omega⟩
            invFun := fun i => (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, by omega⟩)
            left_inv := fun ⟨k, b⟩ => by ext <;> simp <;> omega
            right_inv := fun i => Fin.ext (by dsimp only; omega) }
        rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Fin.sum_univ_two]; simpa [e2] using hpair k
      have hrk : PhaseC_HA.matRank ops (2 * S.m) (altRows (2 * S.m) aMat) = 2 * S.m := by
        refine (PhaseC_HA.matRank_full_iff ops hSops (altRows (2 * S.m) aMat)).2 fun u hu => ?_
        have huK : (fun k => eFS (u k)) = 0 := (stdSympEven_nondeg (GaloisField 2 e) S.m).1 _ fun v => by
          rw [← haMat_eq_std]; change ∑ i, ∑ j, eFS ⟨aMat i j⟩ * (eFS (u i) * v j) = 0
          rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ => ?_
          have hj := congrArg eFS (hu (Array.ofFn fun i : Fin (2 * S.m) => aMat j i) (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩))
          rw [map_sum, map_zero] at hj
          have hrow : ∑ i : Fin (2 * S.m), eFS ⟨aMat i j⟩ * (eFS (u i) * v j) =
              v j * ∑ i : Fin (2 * S.m), eFS (⟨(Array.ofFn fun k : Fin (2 * S.m) => aMat j k).getD i.1 ops.zero⟩ * u i) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            have hg : (Array.ofFn fun k : Fin (2 * S.m) => aMat j k).getD i.1 ops.zero = aMat j i := by
              rw [Array.getD]; simp [i.2]
            have hsym : aMat i j = aMat j i := by
              unfold aMat stdSympChar2Mat
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
              split_ifs <;> first | rfl | omega
            rw [hg, hsym, map_mul]; ring
          rw [hrow, hj, mul_zero]
        funext k; exact eFS.injective ((congrFun huK k).trans (map_zero eFS).symm)
      have hperp_ev : ∀ x y : Fin M, perpS x y = (evalAltMat ops aMat (S.cvec x) (S.cvec y) == ops.zero) := fun x y => by
        apply Bool.eq_iff_iff.2
        have hev := evalAltMat_eq ops eFS.toRingHom (map_zero eFS)
          (fun a b => map_add eFS ⟨a⟩ ⟨b⟩) (fun a b => map_mul eFS ⟨a⟩ ⟨b⟩) aMat (S.cvec x) (S.cvec y)
        obtain ⟨cx, hcx⟩ := hcS x; obtain ⟨cy, hcy⟩ := hcS y
        rw [hperpS x y, beq_iff_eq]
        have hzeq : evalAltMat ops aMat (S.cvec x) (S.cvec y) = ops.zero ↔ eFS.toRingHom ⟨evalAltMat ops aMat (S.cvec x) (S.cvec y)⟩ = 0 :=
          ⟨fun h => by rw [h]; exact map_zero eFS.toRingHom, fun h => congrArg PhaseC_HA.FFCarrier.val (eFS.injective (h.trans (map_zero eFS).symm))⟩
        rw [hzeq, hev]
        change ((stdSympEven (GaloisField 2 e) S.m) (ιS x).rep) (ιS y).rep = 0 ↔
          altFormOfMat (fun a => eFS ⟨a⟩) aMat (fun i => eFS ⟨S.cvec x i⟩) (fun j => eFS ⟨S.cvec y j⟩) = 0
        rw [haMat_eq_std, hcx, hcy, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
        simp [cx.ne_zero, cy.ne_zero]
      have hfacS : PhaseC_HA.factorPrimePow? S.q = some (2, e) := by
        rw [hSq]; exact PhaseC_HA.factorPrimePow?_complete Nat.prime_two he
      unfold verifyProjPolarB
      simp only [D, Bool.and_eq_true, decide_eq_true_eq, ↓reduceDIte, List.all_eq_true, List.mem_finRange,
        true_implies, beq_iff_eq, Fin.eta, hM4, hM6n, le_rfl, Nat.le_mul_self M, hvCoords, haltB, hrk,
        hperp_ev, hfacS, hS_ver, show 9 ≤ 2 * S.m by omega, show (2 * S.m) % 2 = 0 by omega,
        show 4 ≤ S.q by omega, beq_self_eq_true, decide_true, Bool.and_self, ↓reduceIte,
        implies_true, true_and, and_true]
    refine ⟨D, ?_, hD_ver, rfl, rfl, rfl, by dsimp [D]; omega⟩
    unfold buildProjPolarData?
    simp only [show ¬ M < 4 by omega, ↓reduceDIte]
    simp only [List.mem_append]; left; left
    rw [hS_eq]; dsimp only; rw [hS_ver]
    simp only [↓reduceIte]
    have hfac : PhaseC_HA.factorPrimePow? S.q = some (2, e) := by
      rw [hSq]; exact PhaseC_HA.factorPrimePow?_complete Nat.prime_two he
    rw [hfac]; dsimp only
    rw [show verifyProjPolarB n M perpS D = true from hD_ver]; simp [D, ops, aMat]
  · -- Branch B: odd-`q` or `q = 2` `Sp` via `coordinatizePG?` + `solveAltForm?`.
    have hnot2 : ¬ (p = 2 ∧ 4 ≤ p ^ e) := hchar2
    have hline_len := line_size_PG he (by omega : 2 ≤ M) φ hline
    obtain ⟨ops, coord, hOps, eF, g, hcoord_eq, hvCoords, hcoord_vec⟩ :=
      coordinatizePG?_complete he rfl (by omega) φ hline
    let _ : Field (PhaseC_HA.FFCarrier (p ^ e) ops) := ops.toField hOps
    let B' : LinearMap.BilinForm K (Fin d → K) := B.comp g.toLinearMap g.toLinearMap
    have hB'alt : B'.IsAlt := fun u => hAlt (g u)
    have hB'nd : B'.Nondegenerate :=
      ⟨fun u hu => g.injective ((hNd.1 (g u) fun v => by simpa [B'] using hu (g.symm v)).trans (map_zero g).symm),
       fun u hu => g.injective ((hNd.2 (g u) fun v => by simpa [B'] using hu (g.symm v)).trans (map_zero g).symm)⟩
    have hsurj : ∀ v : Fin d → K, v ≠ 0 → ∃ (x : Fin M) (c : Kˣ), (fun k => eF ⟨coord x k⟩) = (c : K) • v := fun v hv0 => by
      let P : ℙ K (Fin d → K) := Projectivization.mk K (g v) (g.map_ne_zero_iff.2 hv0)
      let x := φ.symm P
      obtain ⟨c1, hc1⟩ := hcoord_vec x
      obtain ⟨c2, hc2⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1
        ((Projectivization.mk_rep (φ x)).trans (φ.apply_symm_apply P))
      refine ⟨x, c1 * c2, ?_⟩
      have hrep : (φ x).rep = (c2 : K) • g v := hc2.symm
      rw [hc1, hrep, map_smul, LinearEquiv.symm_apply_apply, smul_smul, Units.val_mul]
    have hperp_B' : ∀ x y : Fin M, perpS x y = true ↔ B' (fun k => eF ⟨coord x k⟩) (fun k => eF ⟨coord y k⟩) = 0 := fun x y => by
      obtain ⟨cx, hcx⟩ := hcoord_vec x; obtain ⟨cy, hcy⟩ := hcoord_vec y
      rw [hperp x y, hcx, hcy, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
      simp [B', cx.ne_zero, cy.ne_zero]
    obtain ⟨aMat, hsolve, haltB, hrk, hperp_ev⟩ :=
      solveAltForm?_complete (by omega) ops hOps coord perpS eF B' hB'alt hB'nd hsurj hperp_B'
    let D : ProjPolarData M :=
      { kind := .sp, p := p, e := e, q := p ^ e, q0 := p ^ e, d := d, N_pg := M,
        ops := ops, frob := id, coordPG := coord, linePG := buildLineRelM perpS,
        allPerps := fun x => (List.finRange M).filter (perpS x), formMat := aMat, sympG5? := none }
    have hD_ver : verifyProjPolarB n M perpS D = true := by
      have hd_even : d % 2 = 0 := by rcases hEven with ⟨m, rfl⟩; omega
      have hcond_false : ((p == 2) && decide (4 ≤ p ^ e)) = false := by
        cases h : (p == 2) && decide (4 ≤ p ^ e) with
        | false => rfl
        | true => simp [Bool.and_eq_true, beq_iff_eq] at h; exact absurd h hnot2
      unfold verifyProjPolarB
      simp only [D, Bool.and_eq_true, decide_eq_true_eq, ↓reduceDIte, List.all_eq_true, List.mem_finRange,
        true_implies, beq_iff_eq, Fin.eta, hM4, hM6n, le_rfl, Nat.le_mul_self M, hvCoords, haltB, hrk,
        hperp_ev, PhaseC_HA.factorPrimePow?_complete Fact.out he, show 9 ≤ d by omega, hd_even,
        hcond_false, Bool.false_eq_true, ↓reduceIte, implies_true, true_and, and_true]
    refine ⟨D, ?_, hD_ver, rfl, rfl, rfl, rfl⟩
    unfold buildProjPolarData?
    simp only [show ¬ M < 4 by omega, ↓reduceDIte]
    simp only [List.mem_append]; left; right
    rw [hline_len, PhaseC_HA.factorPrimePow?_complete Fact.out he, findDimFromPG?_complete hq2 (by omega) hM_card]
    dsimp only
    rw [if_neg (by simp [hnot2]), hcoord_eq]; dsimp only; rw [hsolve]; dsimp only
    rw [show verifyProjPolarB n M perpS D = true from hD_ver]; simp [D]


/-- Orthogonal completeness of `buildProjPolarData?` (`d ≥ 9`). -/
theorem buildProjPolarData?_complete_orth {n M p e d : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hd9 : 9 ≤ d)
    (hM4 : 4 ≤ M) (hM6n : M ≤ 6 * n)
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    {perpS : Fin M → Fin M → Bool}
    (ιS : Fin M ≃ {P : ℙ (GaloisField p e) (Fin d → GaloisField p e) // Q P.rep = 0})
    (hperp : ∀ x y : Fin M, perpS x y = true ↔ QuadraticMap.polarBilin Q (ιS x).1.rep (ιS y).1.rep = 0) :
    ∃ D ∈ buildProjPolarData? n M perpS,
      verifyProjPolarB n M perpS D = true ∧ D.kind = .orth ∧ D.p = p ∧ D.e = e ∧ D.d = d := by
  classical
  let K := GaloisField p e; let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = p ^ e := by rw [Fintype.card_eq_nat_card, GaloisField.card p e (by omega)]
  have hq2 : 2 ≤ p ^ e := le_trans (Fact.out : p.Prime).two_le
    (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos he)
  obtain ⟨N_pg, allPerps, linePG, hMle, ιPG, hamb, hιPG_S, hallPerps, hlinePG⟩ :=
    buildAmbientPG_OU?_complete_orth he hd9 Q hQ ιS hperp
  have hN_card : N_pg * (p ^ e - 1) = (p ^ e) ^ d - 1 := by
    have hmul := card_projectivization_mul_g4 K d; rw [hcardK] at hmul
    have hNeq : N_pg = Nat.card (ℙ K (Fin d → K)) := by rw [← Nat.card_congr ιPG, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hNeq]; exact hmul
  have hNleM2 : N_pg ≤ M * M := by
    have hMeq : M = Nat.card {P : ℙ K (Fin d → K) // Q P.rep = 0} := by
      rw [← Nat.card_congr ιS, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hNeq : N_pg = Nat.card (ℙ K (Fin d → K)) := by
      rw [← Nat.card_congr ιPG, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hNeq, hMeq]; exact card_PG_le_card_S_sq_orth he (by omega) Q hQ
  have hline_len := line_size_PG he (by omega : 2 ≤ N_pg) ιPG hlinePG
  obtain ⟨ops, coord, hOps, eF, g, hcoord_eq, hvCoords, hcoord_vec⟩ :=
    coordinatizePG?_complete he rfl (by omega) ιPG hlinePG
  let _ : Field (PhaseC_HA.FFCarrier (p ^ e) ops) := ops.toField hOps
  let Z_S : List (Fin N_pg) := (List.finRange M).map fun x => ⟨x.1, Nat.lt_of_lt_of_le x.2 hMle⟩
  let Q' : QuadraticForm K (Fin d → K) := Q.comp g.toLinearMap
  have hQ'nd : (QuadraticMap.polarBilin Q').Nondegenerate :=
    ⟨fun u hu => g.injective ((hQ.1 (g u) fun v => by
      have h1 := hu (g.symm v)
      simpa [Q', QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar] using h1).trans (map_zero g).symm),
     fun u hu => g.injective ((hQ.2 (g u) fun v => by
      have h1 := hu (g.symm v)
      simpa [Q', QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar] using h1).trans (map_zero g).symm)⟩
  have hQ'Z : ∀ z ∈ Z_S, Q' (fun j => eF ⟨coord z j⟩) = 0 := fun z hz => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hz
    obtain ⟨cx, hcx⟩ := hcoord_vec ⟨x.1, Nat.lt_of_lt_of_le x.2 hMle⟩
    rw [hcx, QuadraticMap.map_smul, smul_eq_mul]
    dsimp only [Q']
    rw [QuadraticMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hιPG_S x, (ιS x).2, mul_zero]
  have hQ'uniq : ∀ Q'' : QuadraticForm K (Fin d → K), (∀ z ∈ Z_S, Q'' (fun j => eF ⟨coord z j⟩) = 0) →
      ∃ c : K, ∀ v, Q'' v = c * Q' v := fun Q'' hvan => by
    refine PhaseC_HA.quadForm_unique_of_vanish_singular Q' hQ'nd (by rw [Module.finrank_fin_fun]; omega) Q'' fun v hv => ?_
    by_cases hv0 : v = 0
    · rw [hv0, map_zero]
    · let P : ℙ K (Fin d → K) := Projectivization.mk K (g v) (g.map_ne_zero_iff.2 hv0)
      obtain ⟨cp, hcp⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 (Projectivization.mk_rep P)
      have hPs : Q P.rep = 0 := by
        have h1 : P.rep = (cp : K) • g v := hcp.symm
        rw [h1, QuadraticMap.map_smul, smul_eq_mul, show Q (g v) = Q' v from rfl, hv, mul_zero]
      let x := ιS.symm ⟨P, hPs⟩
      have hx_eq : (ιS x).1 = P := congrArg Subtype.val (ιS.apply_symm_apply ⟨P, hPs⟩)
      obtain ⟨cx, hcx⟩ := hcoord_vec ⟨x.1, Nat.lt_of_lt_of_le x.2 hMle⟩
      have h0 := hvan ⟨x.1, Nat.lt_of_lt_of_le x.2 hMle⟩ (List.mem_map.2 ⟨x, List.mem_finRange x, rfl⟩)
      have hrep : (ιPG ⟨x.1, Nat.lt_of_lt_of_le x.2 hMle⟩).rep = (cp : K) • g v := by
        rw [hιPG_S x, hx_eq]; exact hcp.symm
      rw [hcx, hrep, LinearEquiv.map_smul, LinearEquiv.symm_apply_apply, smul_smul, QuadraticMap.map_smul, smul_eq_mul] at h0
      exact (mul_eq_zero.1 h0).resolve_left (mul_ne_zero (mul_ne_zero cx.ne_zero cp.ne_zero)
        (mul_ne_zero cx.ne_zero cp.ne_zero))
  obtain ⟨qMat, hqMat⟩ := PhaseC_HA.solveOrthForm?_complete (by omega) ops hOps coord Z_S eF Q' hQ'nd hQ'Z hQ'uniq
  obtain ⟨hQmat_nd, hQmat_Z, hQmat_uniq⟩ := PhaseC_HA.solveOrthForm?_sound he rfl (by omega) ops hOps coord Z_S qMat hqMat eF
  -- `quadFormOfMat ρ qMat = c0 * Q'` with `c0 ≠ 0`.
  obtain ⟨c0, hc0⟩ := hQ'uniq (PhaseC_HA.quadFormOfMat (fun a => eF ⟨a⟩) qMat) hQmat_Z
  have hc0_ne : c0 ≠ 0 := fun h0 => by
    have hzero : ∀ v, PhaseC_HA.quadFormOfMat (fun a => eF ⟨a⟩) qMat v = 0 := fun v => by rw [hc0 v, h0, zero_mul]
    let e0 : Fin d → K := fun i => if i.1 = 0 then (1 : K) else 0
    have he0 : e0 ≠ 0 := fun h => (one_ne_zero : (1 : K) ≠ 0) (by have h1 := congrFun h ⟨0, by omega⟩; simp [e0] at h1)
    exact he0 (hQmat_nd.1 e0 fun v => by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hzero, hzero, hzero]; ring)
  let D : ProjPolarData M :=
    { kind := .orth, p := p, e := e, q := p ^ e, q0 := p ^ e, d := d, N_pg := N_pg,
      ops := ops, frob := id, coordPG := coord, linePG := linePG,
      allPerps := allPerps, formMat := qMat, sympG5? := none }
  have hD_ver : verifyProjPolarB n M perpS D = true := by
    unfold verifyProjPolarB
    have hsolve_eq : PhaseC_HA.solveOrthForm? ops d coord
        ((List.finRange M).map fun x => ⟨x.1, Nat.lt_of_lt_of_le x.2 hMle⟩) = some qMat := hqMat
    simp only [D, Bool.and_eq_true, decide_eq_true_eq, hamb, ↓reduceDIte, hM4, hM6n, hMle, hNleM2, hd9,
      PhaseC_HA.factorPrimePow?_complete Fact.out he, hvCoords, hsolve_eq, List.all_eq_true,
      List.mem_finRange, true_implies, beq_iff_eq, Fin.eta, implies_true, true_and, and_true]
    refine ⟨fun P => ?_, fun P s => ?_⟩
    · apply Bool.eq_iff_iff.2; rw [beq_iff_eq, decide_eq_true_eq]
      obtain ⟨cP, hcP⟩ := hcoord_vec P
      have hev : eF ⟨PhaseC_HA.evalQuadMat ops d qMat (coord P)⟩ =
          PhaseC_HA.quadFormOfMat (fun a => eF ⟨a⟩) qMat (fun k => eF ⟨coord P k⟩) := by
        have hrow : ∀ i : Fin d, ∀ (l : List (Fin d)) (init : Fin (p ^ e)),
            eF ⟨l.foldl (fun acc2 j =>
              if i.1 ≤ j.1 then ops.add acc2 (ops.mul (qMat i j) (ops.mul (coord P i) (coord P j)))
              else acc2) init⟩ =
            eF ⟨init⟩ + (l.map fun j =>
              if i.1 ≤ j.1 then eF ⟨qMat i j⟩ * (eF ⟨coord P i⟩ * eF ⟨coord P j⟩) else 0).sum := by
          intro i l; induction l with
          | nil => intro init; simp
          | cons j t ih =>
            intro init; rw [List.foldl_cons, List.map_cons, List.sum_cons]; split_ifs
            · rw [ih]; change eF (⟨init⟩ + ⟨qMat i j⟩ * (⟨coord P i⟩ * ⟨coord P j⟩)) + _ = _
              rw [map_add, map_mul, map_mul, add_assoc]
            · rw [ih, zero_add]
        have houter : ∀ (l : List (Fin d)) (init : Fin (p ^ e)),
            eF ⟨l.foldl (fun acc i => (List.finRange d).foldl (fun acc2 j =>
              if i.1 ≤ j.1 then ops.add acc2 (ops.mul (qMat i j) (ops.mul (coord P i) (coord P j)))
              else acc2) acc) init⟩ =
            eF ⟨init⟩ + (l.map fun i => ∑ j : Fin d,
              if i.1 ≤ j.1 then eF ⟨qMat i j⟩ * (eF ⟨coord P i⟩ * eF ⟨coord P j⟩) else 0).sum := by
          intro l; induction l with
          | nil => intro init; simp
          | cons i t ih =>
            intro init; rw [List.foldl_cons, List.map_cons, List.sum_cons, ih, hrow i (List.finRange d) init,
              Fin.sum_univ_def, add_assoc]
        rw [PhaseC_HA.evalQuadMat, houter (List.finRange d) ops.zero]; change eF 0 + _ = _
        rw [map_zero, zero_add, ← Fin.sum_univ_def]; rfl
      have h0_iff : PhaseC_HA.evalQuadMat ops d qMat (coord P) = ops.zero ↔ Q (ιPG P).rep = 0 := by
        have h1 : PhaseC_HA.evalQuadMat ops d qMat (coord P) = ops.zero ↔
            eF ⟨PhaseC_HA.evalQuadMat ops d qMat (coord P)⟩ = 0 :=
          ⟨fun h => by rw [h]; exact map_zero eF, fun h => congrArg PhaseC_HA.FFCarrier.val (eF.injective (h.trans (map_zero eF).symm))⟩
        rw [h1, hev, hc0, hcP, QuadraticMap.map_smul, smul_eq_mul]
        dsimp only [Q']
        rw [QuadraticMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, mul_eq_zero,
          or_iff_right hc0_ne, mul_eq_zero, or_iff_right (mul_ne_zero cP.ne_zero cP.ne_zero)]
      rw [h0_iff]
      constructor
      · intro hQP
        let x := ιS.symm ⟨ιPG P, hQP⟩
        have hx : ιPG ⟨x.1, Nat.lt_of_lt_of_le x.2 hMle⟩ = ιPG P := by
          rw [hιPG_S x]; exact congrArg Subtype.val (ιS.apply_symm_apply ⟨ιPG P, hQP⟩)
        have hPx : P = ⟨x.1, Nat.lt_of_lt_of_le x.2 hMle⟩ := (ιPG.injective hx).symm
        rw [hPx]; exact x.2
      · intro hlt
        have h1 := hιPG_S ⟨P.1, hlt⟩
        have hP : (⟨P.1, Nat.lt_of_lt_of_le hlt hMle⟩ : Fin N_pg) = P := Fin.ext rfl
        rw [hP] at h1; rw [h1]; exact (ιS ⟨P.1, hlt⟩).2
    · apply Bool.eq_iff_iff.2; rw [decide_eq_true_eq, beq_iff_eq, hallPerps P s]
      obtain ⟨cP, hcP⟩ := hcoord_vec P
      obtain ⟨cs, hcs⟩ := hcoord_vec ⟨s.1, Nat.lt_of_lt_of_le s.2 hMle⟩
      have hev := evalPolarQuadMat_eq ops hOps eF qMat (coord P) (coord ⟨s.1, Nat.lt_of_lt_of_le s.2 hMle⟩)
      have hpol_eq : ∀ u v, QuadraticMap.polarBilin (PhaseC_HA.quadFormOfMat (fun a => eF ⟨a⟩) qMat) u v =
          c0 * QuadraticMap.polarBilin Q' u v := fun u v => by
        simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hc0]; ring
      have h1 : evalPolarQuadMat ops qMat (coord P) (coord ⟨s.1, Nat.lt_of_lt_of_le s.2 hMle⟩) = ops.zero ↔
          eF ⟨evalPolarQuadMat ops qMat (coord P) (coord ⟨s.1, Nat.lt_of_lt_of_le s.2 hMle⟩)⟩ = 0 :=
        ⟨fun h => by rw [h]; exact map_zero eF, fun h => congrArg PhaseC_HA.FFCarrier.val (eF.injective (h.trans (map_zero eF).symm))⟩
      rw [h1, hev, hpol_eq, hcP, hcs, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
      have hQ'pol : QuadraticMap.polarBilin Q' (g.symm (ιPG P).rep) (g.symm (ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 hMle⟩).rep) =
          QuadraticMap.polarBilin Q (ιPG P).rep (ιS s).1.rep := by
        simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, Q', QuadraticMap.comp_apply,
          LinearEquiv.coe_coe, map_add, LinearEquiv.apply_symm_apply, hιPG_S s]
      rw [hQ'pol]; simp [hc0_ne, cP.ne_zero, cs.ne_zero]
  refine ⟨D, ?_, hD_ver, rfl, rfl, rfl, rfl⟩
  unfold buildProjPolarData?
  simp only [show ¬ M < 4 by omega, ↓reduceDIte]
  simp only [List.mem_append]; right
  rw [hamb]; dsimp only
  rw [dif_pos hMle, hline_len, PhaseC_HA.factorPrimePow?_complete Fact.out he,
    findDimFromPG?_complete hq2 hd9 hN_card]
  dsimp only; rw [hcoord_eq]
  dsimp only; simp only [List.mem_append]; left
  have hsolve_eq : PhaseC_HA.solveOrthForm? ops d coord
      ((List.finRange M).map fun x => ⟨x.1, Nat.lt_of_lt_of_le x.2 hMle⟩) = some qMat := hqMat
  rw [hsolve_eq]; dsimp only
  rw [show verifyProjPolarB n M perpS D = true from hD_ver]; simp [D]

/-- Unitary completeness of `buildProjPolarData?` (`d ≥ 9`). -/
theorem buildProjPolarData?_complete_su {n M p f d : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd9 : 9 ≤ d)
    (hM4 : 4 ≤ M) (hM6n : M ≤ 6 * n)
    (σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f)) (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl _)
    (B : (Fin d → GaloisField p (2 * f)) → (Fin d → GaloisField p (2 * f)) → GaloisField p (2 * f))
    (hB : IsHermitianForm σ B)
    {perpS : Fin M → Fin M → Bool}
    (ιS : Fin M ≃ {P : ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) // B P.rep P.rep = 0})
    (hperp : ∀ x y : Fin M, perpS x y = true ↔ B (ιS x).1.rep (ιS y).1.rep = 0) :
    ∃ D ∈ buildProjPolarData? n M perpS,
      verifyProjPolarB n M perpS D = true ∧ D.kind = .su ∧ D.p = p ∧ D.e = 2 * f ∧ D.d = d := by
  classical
  let K := GaloisField p (2 * f); let _ : Fintype K := Fintype.ofFinite K
  have he : 1 ≤ 2 * f := by omega
  have hcardK : Fintype.card K = p ^ (2 * f) := by rw [Fintype.card_eq_nat_card, GaloisField.card p (2 * f) (by omega)]
  have hq2 : 2 ≤ p ^ (2 * f) := le_trans (Fact.out : p.Prime).two_le
    (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos he)
  obtain ⟨N_pg, allPerps, linePG, hMle, ιPG, hamb, hιPG_S, hallPerps, hlinePG⟩ :=
    buildAmbientPG_OU?_complete_su hf hd9 σ hσ hne B hB ιS hperp
  have hN_card : N_pg * (p ^ (2 * f) - 1) = (p ^ (2 * f)) ^ d - 1 := by
    have hmul := card_projectivization_mul_g4 K d; rw [hcardK] at hmul
    have hNeq : N_pg = Nat.card (ℙ K (Fin d → K)) := by rw [← Nat.card_congr ιPG, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hNeq]; exact hmul
  have hNleM2 : N_pg ≤ M * M := by
    have hMeq : M = Nat.card {P : ℙ K (Fin d → K) // B P.rep P.rep = 0} := by
      rw [← Nat.card_congr ιS, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hNeq : N_pg = Nat.card (ℙ K (Fin d → K)) := by
      rw [← Nat.card_congr ιPG, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hNeq, hMeq]; exact card_PG_le_card_S_sq_su hf (by omega) σ hσ hne B hB
  have hline_len := line_size_PG he (by omega : 2 ≤ N_pg) ιPG hlinePG
  obtain ⟨ops, coord, hOps, eF, g, hcoord_eq, hvCoords, hcoord_vec⟩ :=
    coordinatizePG?_complete he rfl (by omega) ιPG hlinePG
  let _ : Field (PhaseC_HA.FFCarrier (p ^ (2 * f)) ops) := ops.toField hOps
  let frob : Fin (p ^ (2 * f)) → Fin (p ^ (2 * f)) := fun x => ops.pow x (p ^ f)
  obtain ⟨hFrob, hσρ_all⟩ := PhaseC_HA.checkFrobAut_pow_q0 hf ops hOps eF
  have hσρ : ∀ x, σ (eF ⟨x⟩) = eF ⟨frob x⟩ := hσρ_all σ hσ hne
  let Z_S : List (Fin N_pg) := (List.finRange M).map fun x => ⟨x.1, Nat.lt_of_lt_of_le x.2 hMle⟩
  let B' : (Fin d → K) → (Fin d → K) → K := fun u v => B (g u) (g v)
  have hB' : IsHermitianForm σ B' :=
    ⟨fun x y z => by simp only [B', map_add, hB.1],
     fun c x y => by simp only [B', map_smul, hB.2.1],
     fun x y => hB.2.2.1 (g x) (g y),
     fun u hu => g.injective ((hB.2.2.2 (g u) fun v => by simpa [B'] using hu (g.symm v)).trans (map_zero g).symm)⟩
  have hB'Z : ∀ z ∈ Z_S, B' (fun j => eF ⟨coord z j⟩) (fun j => eF ⟨coord z j⟩) = 0 := fun z hz => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hz
    obtain ⟨cx, hcx⟩ := hcoord_vec ⟨x.1, Nat.lt_of_lt_of_le x.2 hMle⟩
    rw [hcx, hermitian_smul_left hB', hB'.2.1]
    dsimp only [B']
    rw [LinearEquiv.apply_symm_apply, hιPG_S x, (ιS x).2, mul_zero, mul_zero]
  have hB'uniq : ∀ B'' : (Fin d → K) → (Fin d → K) → K,
      (∀ x y z, B'' x (y + z) = B'' x y + B'' x z) → (∀ c x y, B'' x (c • y) = c * B'' x y) →
      (∀ x y, B'' x y = σ (B'' y x)) →
      (∀ z ∈ Z_S, B'' (fun j => eF ⟨coord z j⟩) (fun j => eF ⟨coord z j⟩) = 0) →
      ∃ c : K, σ c = c ∧ ∀ u v, B'' u v = c * B' u v := fun B'' h1 h2 h3 hvan => by
    refine PhaseC_HA.hermForm_unique_of_vanish_isotropic hσ hne hB' (by rw [Module.finrank_fin_fun]; omega)
      B'' h1 h2 h3 fun v hv => ?_
    by_cases hv0 : v = 0
    · rw [hv0]; have := h2 0 0 0; simpa using this
    · let P : ℙ K (Fin d → K) := Projectivization.mk K (g v) (g.map_ne_zero_iff.2 hv0)
      obtain ⟨cp, hcp⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 (Projectivization.mk_rep P)
      have hPs : B P.rep P.rep = 0 := by
        have hrep : P.rep = (cp : K) • g v := hcp.symm
        rw [hrep, hermitian_smul_left hB, hB.2.1, show B (g v) (g v) = B' v v from rfl, hv, mul_zero, mul_zero]
      let x := ιS.symm ⟨P, hPs⟩
      have hx_eq : (ιS x).1 = P := congrArg Subtype.val (ιS.apply_symm_apply ⟨P, hPs⟩)
      obtain ⟨cx, hcx⟩ := hcoord_vec ⟨x.1, Nat.lt_of_lt_of_le x.2 hMle⟩
      have h0 := hvan ⟨x.1, Nat.lt_of_lt_of_le x.2 hMle⟩ (List.mem_map.2 ⟨x, List.mem_finRange x, rfl⟩)
      have hrep : (ιPG ⟨x.1, Nat.lt_of_lt_of_le x.2 hMle⟩).rep = (cp : K) • g v := by
        rw [hιPG_S x, hx_eq]; exact hcp.symm
      have hsmul_l : ∀ (a : K) x y, B'' (a • x) y = σ a * B'' x y := fun a x y => by
        rw [h3 (a • x) y, h2, map_mul, ← h3]
      rw [hcx, hrep, map_smul, LinearEquiv.symm_apply_apply, smul_smul, hsmul_l, h2] at h0
      have hprod_ne : ((cx : K) * (cp : K)) ≠ 0 := mul_ne_zero cx.ne_zero cp.ne_zero
      have hσ_ne : σ ((cx : K) * (cp : K)) ≠ 0 := fun h => hprod_ne (σ.injective (h.trans (map_zero σ).symm))
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hσ_ne)).resolve_left hprod_ne
  obtain ⟨hMat, hhMat⟩ :=
    PhaseC_HA.solveUnitaryForm?_complete (by omega) ops hOps frob hFrob coord Z_S eF σ hσ hσρ B' hB' hB'Z hB'uniq
  obtain ⟨σ', hσ'σ', hσ'ne, hσ'ρ, hBmat, hBmat_Z, -⟩ :=
    PhaseC_HA.solveUnitaryForm?_sound he rfl (by omega) ops hOps frob hFrob coord Z_S hMat hhMat eF
  have hσ'_eq : σ' = σ := RingEquiv.ext fun x => by
    obtain ⟨a, rfl⟩ := eF.surjective x
    exact (hσ'ρ a.val).trans (hσρ a.val).symm
  subst σ'
  obtain ⟨c0, -, hc0⟩ := hB'uniq (PhaseC_HA.hermFormOfMat σ (fun a => eF ⟨a⟩) hMat)
    hBmat.1 hBmat.2.1 hBmat.2.2.1 hBmat_Z
  have hc0_ne : c0 ≠ 0 := fun h0 => by
    let e0 : Fin d → K := fun i => if i.1 = 0 then (1 : K) else 0
    have he0 : e0 ≠ 0 := fun h => (one_ne_zero : (1 : K) ≠ 0) (by have h1 := congrFun h ⟨0, by omega⟩; simp [e0] at h1)
    exact he0 (hBmat.2.2.2 e0 fun v => by rw [hc0, h0, zero_mul])
  let D : ProjPolarData M :=
    { kind := .su, p := p, e := 2 * f, q := p ^ (2 * f), q0 := p ^ f, d := d, N_pg := N_pg,
      ops := ops, frob := frob, coordPG := coord, linePG := linePG,
      allPerps := allPerps, formMat := hMat, sympG5? := none }
  have hσ_nz : ∀ c : Kˣ, σ c ≠ 0 := fun c h => c.ne_zero (σ.injective (h.trans (map_zero σ).symm))
  have hD_ver : verifyProjPolarB n M perpS D = true := by
    unfold verifyProjPolarB
    have hsolve_eq : PhaseC_HA.solveUnitaryForm? ops frob d coord
        ((List.finRange M).map fun x => ⟨x.1, Nat.lt_of_lt_of_le x.2 hMle⟩) = some hMat := hhMat
    have hFrob' : PhaseC_HA.checkFrobAut (p ^ (2 * f)) ops frob = true := hFrob
    simp only [D, Bool.and_eq_true, decide_eq_true_eq, hamb, ↓reduceDIte, hM4, hM6n, hMle, hNleM2, hd9,
      PhaseC_HA.factorPrimePow?_complete Fact.out he, hvCoords, hFrob', hsolve_eq, List.all_eq_true,
      List.mem_finRange, true_implies, beq_iff_eq, Fin.eta, implies_true, true_and, and_true,
      show (2 * f) % 2 = 0 by omega, show 2 * f / 2 = f by omega]
    refine ⟨fun P => ?_, fun P s => ?_⟩
    · apply Bool.eq_iff_iff.2; rw [beq_iff_eq, decide_eq_true_eq]
      obtain ⟨cP, hcP⟩ := hcoord_vec P
      have hev := evalHermBilinMat_eq ops hOps frob eF σ hσρ hMat (coord P) (coord P)
      have heq_ev : PhaseC_HA.evalHermMat ops frob d hMat (coord P) = evalHermBilinMat ops frob hMat (coord P) (coord P) := rfl
      have h1 : PhaseC_HA.evalHermMat ops frob d hMat (coord P) = ops.zero ↔
          eF ⟨evalHermBilinMat ops frob hMat (coord P) (coord P)⟩ = 0 := by
        rw [heq_ev]
        exact ⟨fun h => by rw [h]; exact map_zero eF, fun h => congrArg PhaseC_HA.FFCarrier.val (eF.injective (h.trans (map_zero eF).symm))⟩
      rw [h1, hev, hc0, hcP, hermitian_smul_left hB', hB'.2.1]
      dsimp only [B']
      rw [LinearEquiv.apply_symm_apply]
      simp only [mul_eq_zero, hc0_ne, hσ_nz cP, cP.ne_zero, false_or]
      constructor
      · intro hBP
        let x := ιS.symm ⟨ιPG P, hBP⟩
        have hx : ιPG ⟨x.1, Nat.lt_of_lt_of_le x.2 hMle⟩ = ιPG P := by
          rw [hιPG_S x]; exact congrArg Subtype.val (ιS.apply_symm_apply ⟨ιPG P, hBP⟩)
        have hPx : P = ⟨x.1, Nat.lt_of_lt_of_le x.2 hMle⟩ := (ιPG.injective hx).symm
        rw [hPx]; exact x.2
      · intro hlt
        have h1 := hιPG_S ⟨P.1, hlt⟩
        have hP : (⟨P.1, Nat.lt_of_lt_of_le hlt hMle⟩ : Fin N_pg) = P := Fin.ext rfl
        rw [hP] at h1; rw [h1]; exact (ιS ⟨P.1, hlt⟩).2
    · apply Bool.eq_iff_iff.2; rw [decide_eq_true_eq, beq_iff_eq, hallPerps P s]
      obtain ⟨cP, hcP⟩ := hcoord_vec P
      obtain ⟨cs, hcs⟩ := hcoord_vec ⟨s.1, Nat.lt_of_lt_of_le s.2 hMle⟩
      have hev := evalHermBilinMat_eq ops hOps frob eF σ hσρ hMat (coord P) (coord ⟨s.1, Nat.lt_of_lt_of_le s.2 hMle⟩)
      have h1 : evalHermBilinMat ops frob hMat (coord P) (coord ⟨s.1, Nat.lt_of_lt_of_le s.2 hMle⟩) = ops.zero ↔
          eF ⟨evalHermBilinMat ops frob hMat (coord P) (coord ⟨s.1, Nat.lt_of_lt_of_le s.2 hMle⟩)⟩ = 0 :=
        ⟨fun h => by rw [h]; exact map_zero eF, fun h => congrArg PhaseC_HA.FFCarrier.val (eF.injective (h.trans (map_zero eF).symm))⟩
      rw [h1, hev, hc0, hcP, hcs, hermitian_smul_left hB', hB'.2.1]
      dsimp only [B']
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hιPG_S s]
      simp [hc0_ne, hσ_nz cP, cs.ne_zero]
  refine ⟨D, ?_, hD_ver, rfl, rfl, rfl, rfl⟩
  unfold buildProjPolarData?
  simp only [show ¬ M < 4 by omega, ↓reduceDIte]
  simp only [List.mem_append]; right
  rw [hamb]; dsimp only
  rw [dif_pos hMle, hline_len, PhaseC_HA.factorPrimePow?_complete Fact.out he,
    findDimFromPG?_complete hq2 hd9 hN_card]
  dsimp only; rw [hcoord_eq]
  dsimp only; simp only [List.mem_append]; right
  have hFrob' : PhaseC_HA.checkFrobAut (p ^ (2 * f)) ops frob = true := hFrob
  simp only [show ((2 * f) % 2 == 0) = true by simp, ↓reduceIte, show 2 * f / 2 = f by omega,
    show (fun x => ops.pow x (p ^ f)) = frob from rfl, hFrob']
  have hsolve_eq : PhaseC_HA.solveUnitaryForm? ops frob d coord
      ((List.finRange M).map fun x => ⟨x.1, Nat.lt_of_lt_of_le x.2 hMle⟩) = some hMat := hhMat
  rw [hsolve_eq]; dsimp only
  rw [show verifyProjPolarB n M perpS D = true from hD_ver]; simp [D]

end G4PolarGeomComplete

end GaloisGroups.E2E.Primitive
