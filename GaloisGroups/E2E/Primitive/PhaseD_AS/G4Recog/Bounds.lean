import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Preds
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Recog.ClassicalUpper
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Recog.ClassicalLower
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Recog.OrbitGeom

/-!
# Dimension, Order, and Subspace-Count Bounds for Family `G4`
(`GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Bounds`)

Reuses `PhaseC_HA.{card_GammaOV_any_le, card_GammaUV_any_le, card_GammaSp_any_le,
card_GOV_ge_pow, card_SUV_ge_pow, card_Sp_ge_pow, card_quad_eq_c_ge, card_isom_le_pow_tri}`
and `ClassicalCert.{card_PG_ge, card_S_unitary_ge, card_S_orth_ge, lift_PGammaL_card_and_proj}`
to derive all dimension, cardinality, and subspace bounds required by `G4` completeness:
1. `card_PGammaSp_le`, `card_PGammaO_le`, `card_PGammaU_le`.
2. `card_PG_le_card_S_sq_orth`, `card_PG_le_card_S_sq_su` (`|PG| ≤ |S|^2` for `d ≥ 9`).
3. `dim_ge_14_of_large_{sp,su,orth}` (from `g4Cutoff n < |PΓX|` when `|S| ≤ 6 * n`).
4. `card_S_le_six_mul_nondeg1_{orth,su}` (`|S| ≤ |PG| ≤ 6 * |Ω_sub|` for `N_1`).
5. Unified stabilizer upper bounds (`card_stab_nondeg_le`, `card_stab_ts_le`) yielding
   `ts_bounds_of_large` (`14 ≤ d`, `3 * k + 6 ≤ d`, `|TS_{j-1}| < |TS_j|`, `|S| ≤ n`) and
   `nondeg_bounds_of_large` (`14 ≤ d`, `4 * k + 10 ≤ d`, `|S| ≤ 6 * n`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization

noncomputable section G4Bounds

/-! ## 1. Projective Group Order Upper Bounds (via `PhaseC_HA.ClassicalUpper`) -/

theorem lift_le_of_proj_le_g4 {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Nontrivial V] (hd : 2 ≤ Module.finrank K V)
    {M : Subgroup (Perm V)} (hML : M ≤ GammaL K V)
    (hSc : ∀ c : Kˣ, ((scalarHom K V c : GammaL K V) : Perm V) ∈ M)
    {H : Subgroup (Perm (ℙ K V))}
    (hH : H ≤ projImage K V M (fun _ hg => GammaL_map_zero K V (hML hg))) :
    ((H.comap (projHom K V)).map (GammaL K V).subtype) ≤ M := by
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨m, hm, hmg⟩ := hH hg
  have heq : projHom K V ⟨m, hML hm⟩ = projHom K V g := by
    apply Equiv.ext; intro P
    rw [← Projectivization.mk_rep P]
    obtain ⟨_, hP⟩ := hmg P.rep P.rep_ne_zero
    exact hP.symm
  have hker : ⟨m, hML hm⟩⁻¹ * g ∈ (projHom K V).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, heq, inv_mul_cancel]
  rw [gammaL_ker_projHom_eq_scalars hd] at hker
  obtain ⟨c, hc⟩ := hker
  have hg_eq : (g : Perm V) = m * ((scalarHom K V c : GammaL K V) : Perm V) := by
    have h1 : g = ⟨m, hML hm⟩ * scalarHom K V c := by rw [hc]; group
    exact congrArg Subtype.val h1
  change (g : Perm V) ∈ M
  rw [hg_eq]
  exact M.mul_mem hm (hSc c)

theorem card_PGammaSp_le {p e d : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hd : 2 ≤ d)
    (B : LinearMap.BilinForm (GaloisField p e) (Fin d → GaloisField p e))
    (hAlt : B.IsAlt) (hNd : B.Nondegenerate) :
    Nat.card (PGammaSp (GaloisField p e) (Fin d → GaloisField p e) B) ≤
      e * (p ^ e) ^ (d * (d + 1) / 2) := by
  classical
  let K := GaloisField p e
  let V := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  have hK : Fintype.card K = p ^ e := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p e (by omega)]
  have hdim : 2 ≤ Module.finrank K V := by rw [Module.finrank_fin_fun]; exact hd
  have hlift := lift_PGammaL_card_and_proj hdim (PGammaSp_le_PGammaL B)
  have hG_le : ((PGammaSp K V B).comap (projHom K V)).map (GammaL K V).subtype ≤ GammaSp K V B :=
    lift_le_of_proj_le_g4 (M := GammaSp K V B) hdim (GammaSp_le_GammaL B)
      (fun c => ⟨RingEquiv.refl K, (c : K) ^ 2, pow_ne_zero 2 c.ne_zero,
        fun x y => smul_add (c : K) x y, fun a x => smul_comm (c : K) a x,
        fun x y => by
          change B ((c : K) • x) ((c : K) • y) = (c : K) ^ 2 * B x y
          rw [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, sq]; ring⟩) le_rfl
  have hup := PhaseC_HA.card_GammaSp_any_le B hAlt hNd
  rw [Module.finrank_fin_fun, hK, card_ringAut_galoisField p (by omega)] at hup
  have hq1 : 1 ≤ p ^ e - 1 := by
    have hp2 : 2 ≤ p ^ e := le_trans (Fact.out : p.Prime).two_le
      (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos he)
    omega
  have hmul : (p ^ e - 1) * Nat.card (PGammaSp K V B) ≤
      (p ^ e - 1) * (e * (p ^ e) ^ (d * (d + 1) / 2)) := by
    calc (p ^ e - 1) * Nat.card (PGammaSp K V B)
        = Nat.card (((PGammaSp K V B).comap (projHom K V)).map (GammaL K V).subtype) := by
            rw [← hK]; exact hlift.1.symm
      _ ≤ Nat.card (GammaSp K V B) := Nat.card_le_card_of_injective
            (Subgroup.inclusion hG_le) (Subgroup.inclusion_injective hG_le)
      _ ≤ e * (p ^ e - 1) * (p ^ e) ^ (d * (d + 1) / 2) := hup
      _ = (p ^ e - 1) * (e * (p ^ e) ^ (d * (d + 1) / 2)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hq1

theorem card_PGammaO_le {p e d : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hd : 2 ≤ d)
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) :
    Nat.card (PGammaO (GaloisField p e) (Fin d → GaloisField p e) Q) ≤
      e * (p ^ e) ^ (d * (d + 1) / 2) := by
  classical
  let K := GaloisField p e
  let V := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  have hK : Fintype.card K = p ^ e := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p e (by omega)]
  have hdim : 2 ≤ Module.finrank K V := by rw [Module.finrank_fin_fun]; exact hd
  have hlift := lift_PGammaL_card_and_proj hdim (PGammaO_le_PGammaL Q)
  have hG_le : ((PGammaO K V Q).comap (projHom K V)).map (GammaL K V).subtype ≤ GammaOV K V Q :=
    lift_le_of_proj_le_g4 (M := GammaOV K V Q) hdim (fun _ h => h.1)
      (fun c => ⟨(scalarHom K V c).2, RingEquiv.refl K, (c : K) ^ 2, pow_ne_zero 2 c.ne_zero,
        fun a x => smul_comm (c : K) a x,
        fun v => by
          change Q ((c : K) • v) = (c : K) ^ 2 * Q v
          rw [QuadraticMap.map_smul, smul_eq_mul, sq]⟩) le_rfl
  have hup := PhaseC_HA.card_GammaOV_any_le Q hQ
  rw [Module.finrank_fin_fun, hK, card_ringAut_galoisField p (by omega)] at hup
  have hq1 : 1 ≤ p ^ e - 1 := by
    have hp2 : 2 ≤ p ^ e := le_trans (Fact.out : p.Prime).two_le
      (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos he)
    omega
  have hmul : (p ^ e - 1) * Nat.card (PGammaO K V Q) ≤
      (p ^ e - 1) * (e * (p ^ e) ^ (d * (d + 1) / 2)) := by
    calc (p ^ e - 1) * Nat.card (PGammaO K V Q)
        = Nat.card (((PGammaO K V Q).comap (projHom K V)).map (GammaL K V).subtype) := by
            rw [← hK]; exact hlift.1.symm
      _ ≤ Nat.card (GammaOV K V Q) := Nat.card_le_card_of_injective
            (Subgroup.inclusion hG_le) (Subgroup.inclusion_injective hG_le)
      _ ≤ e * (p ^ e - 1) * (p ^ e) ^ (d * (d + 1) / 2) := hup
      _ = (p ^ e - 1) * (e * (p ^ e) ^ (d * (d + 1) / 2)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hq1

theorem card_PGammaU_le {p f d : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd : 2 ≤ d)
    {σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f)}
    (B : (Fin d → GaloisField p (2 * f)) → (Fin d → GaloisField p (2 * f)) → GaloisField p (2 * f))
    (hB : IsHermitianForm σ B) :
    Nat.card (PGammaU (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B) ≤
      (2 * f) * (p ^ f) ^ (d * (d + 1)) := by
  classical
  let K := GaloisField p (2 * f)
  let V := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  have hK : Fintype.card K = p ^ (2 * f) := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p (2 * f) (by omega)]
  have hdim : 2 ≤ Module.finrank K V := by rw [Module.finrank_fin_fun]; exact hd
  have hlift := lift_PGammaL_card_and_proj hdim (PGammaU_le_PGammaL B)
  have hG_le : ((PGammaU K V B).comap (projHom K V)).map (GammaL K V).subtype ≤ GammaUV K V B :=
    lift_le_of_proj_le_g4 (M := GammaUV K V B) hdim (fun _ h => h.1)
      (fun c => ⟨(scalarHom K V c).2, RingEquiv.refl K, σ c * c,
        mul_ne_zero (by simp) c.ne_zero,
        fun a x => smul_comm (c : K) a x,
        fun x y => by
          change B ((c : K) • x) ((c : K) • y) = σ c * c * B x y
          rw [hermitian_smul_left hB, hB.2.1]; ring⟩) le_rfl
  have hup := PhaseC_HA.card_GammaUV_any_le hB
  rw [Module.finrank_fin_fun, hK, card_ringAut_galoisField p (by omega)] at hup
  have hpow : (p ^ (2 * f)) ^ (d * (d + 1) / 2) = (p ^ f) ^ (d * (d + 1)) := by
    rw [mul_comm 2 f, pow_mul, ← pow_mul]
    congr 1
    have hev : Even (d * (d + 1)) := Nat.even_mul_succ_self d
    exact Nat.mul_div_cancel' (even_iff_two_dvd.1 hev)
  rw [hpow] at hup
  have hq1 : 1 ≤ p ^ (2 * f) - 1 := by
    have hp2 : 2 ≤ p ^ (2 * f) := le_trans (Fact.out : p.Prime).two_le
      (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega : 1 ≤ 2 * f))
    omega
  have hmul : (p ^ (2 * f) - 1) * Nat.card (PGammaU K V B) ≤
      (p ^ (2 * f) - 1) * (2 * f * (p ^ f) ^ (d * (d + 1))) := by
    calc (p ^ (2 * f) - 1) * Nat.card (PGammaU K V B)
        = Nat.card (((PGammaU K V B).comap (projHom K V)).map (GammaL K V).subtype) := by
            rw [← hK]; exact hlift.1.symm
      _ ≤ Nat.card (GammaUV K V B) := Nat.card_le_card_of_injective
            (Subgroup.inclusion hG_le) (Subgroup.inclusion_injective hG_le)
      _ ≤ 2 * f * (p ^ (2 * f) - 1) * (p ^ f) ^ (d * (d + 1)) := hup
      _ = (p ^ (2 * f) - 1) * (2 * f * (p ^ f) ^ (d * (d + 1))) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hq1

/-! ## 2. Projective Point Bounds (`|PG| ≤ |S|^2` and `14 ≤ d` from `g4Cutoff`) -/

theorem card_projectivization_mul_g4 (K : Type*) [Field K] [Fintype K] (d : ℕ) :
    Nat.card (ℙ K (Fin d → K)) * (Fintype.card K - 1) = Fintype.card K ^ d - 1 := by
  classical
  let φ : ℙ K (Fin d → K) × Kˣ → {v : Fin d → K // v ≠ 0} := fun ⟨P, c⟩ =>
    ⟨(c : K) • P.rep, smul_ne_zero c.ne_zero P.rep_ne_zero⟩
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨P₁, c₁⟩ ⟨P₂, c₂⟩ h
      have hv : (c₁ : K) • P₁.rep = (c₂ : K) • P₂.rep := congrArg Subtype.val h
      have hP : P₁ = P₂ := by
        rw [← Projectivization.mk_rep P₁, ← Projectivization.mk_rep P₂, Projectivization.mk_eq_mk_iff]
        refine ⟨c₁⁻¹ * c₂, ?_⟩
        change ((c₁⁻¹ * c₂ : Kˣ) : K) • P₂.rep = P₁.rep
        rw [Units.val_mul, mul_smul, ← hv, Units.val_inv_eq_inv_val, inv_smul_smul₀ c₁.ne_zero]
      subst hP
      have hc : c₁ = c₂ := Units.ext (sub_eq_zero.1 ((smul_eq_zero.1 (by
        rw [sub_smul, hv, sub_self])).resolve_right P₁.rep_ne_zero))
      rw [hc]
    · rintro ⟨v, hv⟩
      let P := Projectivization.mk K v hv
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K P.rep v P.rep_ne_zero hv).1 (Projectivization.mk_rep P)
      exact ⟨⟨P, c⁻¹⟩, Subtype.ext (by
        change ((c⁻¹ : Kˣ) : K) • P.rep = v
        have h1 : (c : K) • v = P.rep := hc
        rw [← h1, Units.val_inv_eq_inv_val, inv_smul_smul₀ c.ne_zero])⟩
  have hcard := Nat.card_congr (Equiv.ofBijective φ hbij)
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Kˣ), Fintype.card_units] at hcard
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h0 : Fintype.card {x : Fin d → K // x = 0} = 1 := Fintype.card_unique
  rw [h0]

theorem card_PG_le_pow {K : Type*} [Field K] [Fintype K] {d : ℕ} :
    Nat.card (ℙ K (Fin d → K)) ≤ Fintype.card K ^ d := by
  have hmul := card_projectivization_mul_g4 K d
  have hq1 : 1 ≤ Fintype.card K - 1 := by have := Fintype.one_lt_card (α := K); omega
  have hle : Nat.card (ℙ K (Fin d → K)) * (Fintype.card K - 1) ≤ Fintype.card K ^ d * (Fintype.card K - 1) := by
    rw [hmul]
    calc Fintype.card K ^ d - 1 ≤ Fintype.card K ^ d := Nat.sub_le _ _
      _ ≤ Fintype.card K ^ d * (Fintype.card K - 1) := Nat.le_mul_of_pos_right _ hq1
  exact Nat.le_of_mul_le_mul_right hle hq1

theorem card_PG_le_card_S_sq_orth {p e d : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hd4 : 4 ≤ d)
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) :
    Nat.card (ℙ (GaloisField p e) (Fin d → GaloisField p e)) ≤
      Nat.card {P : ℙ (GaloisField p e) (Fin d → GaloisField p e) // Q P.rep = 0} *
        Nat.card {P : ℙ (GaloisField p e) (Fin d → GaloisField p e) // Q P.rep = 0} := by
  let K := GaloisField p e
  let _ : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = p ^ e := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p e (by omega)]
  have hS := card_S_orth_ge he (by omega) Q hQ
  have hPG : Nat.card (ℙ K (Fin d → K)) ≤ (p ^ e) ^ d := by rw [← hK]; exact card_PG_le_pow
  calc Nat.card (ℙ K (Fin d → K))
      ≤ (p ^ e) ^ d := hPG
    _ ≤ (p ^ e) ^ ((d - 2) + (d - 2)) :=
        Nat.pow_le_pow_right (pow_pos (Fact.out : p.Prime).pos e) (by omega)
    _ = (p ^ e) ^ (d - 2) * (p ^ e) ^ (d - 2) := pow_add _ _ _
    _ ≤ _ := Nat.mul_le_mul hS hS

theorem card_PG_le_card_S_sq_su {p f d : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd3 : 3 ≤ d)
    (σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f))
    (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl _)
    (B : (Fin d → GaloisField p (2 * f)) → (Fin d → GaloisField p (2 * f)) → GaloisField p (2 * f))
    (hB : IsHermitianForm σ B) :
    Nat.card (ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f))) ≤
      Nat.card {P : ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) // B P.rep P.rep = 0} *
        Nat.card {P : ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) // B P.rep P.rep = 0} := by
  let K := GaloisField p (2 * f)
  let _ : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = (p ^ f) ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p (2 * f) (by omega), mul_comm 2 f, pow_mul]
  have hS := card_S_unitary_ge hf (by omega) σ hσ hne B hB
  have hPG : Nat.card (ℙ K (Fin d → K)) ≤ (p ^ f) ^ (2 * d) := by
    have h1 := card_PG_le_pow (K := K) (d := d)
    rwa [hK, ← pow_mul] at h1
  calc Nat.card (ℙ K (Fin d → K))
      ≤ (p ^ f) ^ (2 * d) := hPG
    _ ≤ (p ^ f) ^ ((2 * d - 3) + (2 * d - 3)) :=
        Nat.pow_le_pow_right (pow_pos (Fact.out : p.Prime).pos f) (by omega)
    _ = (p ^ f) ^ (2 * d - 3) * (p ^ f) ^ (2 * d - 3) := pow_add _ _ _
    _ ≤ _ := Nat.mul_le_mul hS hS

/-- If `|S| ≤ 6 * n` and `g4Cutoff n < |PΓSp_d(𝔽_q)|`, then `24 ≤ d`. -/
theorem dim_ge_24_of_large_sp {p e d n : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hd2 : 2 ≤ d)
    (B : LinearMap.BilinForm (GaloisField p e) (Fin d → GaloisField p e))
    (hAlt : B.IsAlt) (hNd : B.Nondegenerate)
    (hSn : Nat.card (ℙ (GaloisField p e) (Fin d → GaloisField p e)) ≤ 6 * n)
    (hbig : g4Cutoff n < Nat.card (PGammaSp (GaloisField p e) (Fin d → GaloisField p e) B)) :
    24 ≤ d := by
  let K := GaloisField p e
  let _ : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = p ^ e := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p e (by omega)]
  have hq2 : 2 ≤ p ^ e := le_trans (Fact.out : p.Prime).two_le
    (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos he)
  have he_lt : e < p ^ e := by have := le_prime_pow_sub_one (Fact.out : p.Prime).two_le he; omega
  have hPG : (p ^ e) ^ (d - 1) ≤ Nat.card (ℙ K (Fin d → K)) := by rw [← hK]; exact card_PG_ge (by omega)
  have hord := card_PGammaSp_le he hd2 B hAlt hNd
  by_contra hlt
  have hd23 : d ≤ 23 := by omega
  have hexp : d * (d + 1) / 2 + 1 ≤ 16 * (d - 1) := by
    have : d * (d + 1) ≤ 32 * (d - 1) - 2 := by interval_cases d <;> norm_num
    omega
  have hup : Nat.card (PGammaSp K (Fin d → K) B) < (p ^ e) ^ (16 * (d - 1)) :=
    calc Nat.card (PGammaSp K (Fin d → K) B)
        ≤ e * (p ^ e) ^ (d * (d + 1) / 2) := hord
      _ < (p ^ e) * (p ^ e) ^ (d * (d + 1) / 2) := Nat.mul_lt_mul_of_pos_right he_lt (pow_pos (by omega) _)
      _ = (p ^ e) ^ (d * (d + 1) / 2 + 1) := by rw [← pow_succ']
      _ ≤ (p ^ e) ^ (16 * (d - 1)) := Nat.pow_le_pow_right (by omega) hexp
  have hlo : (p ^ e) ^ (16 * (d - 1)) ≤ g4Cutoff n := by
    unfold g4Cutoff; rw [mul_comm 16, pow_mul]
    exact Nat.pow_le_pow_left (hPG.trans hSn) 16
  exact absurd (lt_of_le_of_lt hlo hbig) (not_lt_of_ge hup.le)

/-- If `|S| ≤ 6 * n` and `g4Cutoff n < |PΓO_d(𝔽_q)|`, then `24 ≤ d`. -/
theorem dim_ge_24_of_large_orth {p e d n : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hd3 : 3 ≤ d)
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (hSn : Nat.card {P : ℙ (GaloisField p e) (Fin d → GaloisField p e) // Q P.rep = 0} ≤ 6 * n)
    (hbig : g4Cutoff n < Nat.card (PGammaO (GaloisField p e) (Fin d → GaloisField p e) Q)) :
    24 ≤ d := by
  have hq2 : 2 ≤ p ^ e := le_trans (Fact.out : p.Prime).two_le
    (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos he)
  have he_lt : e < p ^ e := by have := le_prime_pow_sub_one (Fact.out : p.Prime).two_le he; omega
  have hS := card_S_orth_ge he hd3 Q hQ
  have hord := card_PGammaO_le he (by omega) Q hQ
  by_contra hlt
  have hd23 : d ≤ 23 := by omega
  have hexp : d * (d + 1) / 2 + 1 ≤ 16 * (d - 2) := by
    have : d * (d + 1) ≤ 32 * (d - 2) - 2 := by interval_cases d <;> norm_num
    omega
  have hup : Nat.card (PGammaO (GaloisField p e) (Fin d → GaloisField p e) Q) < (p ^ e) ^ (16 * (d - 2)) :=
    calc Nat.card (PGammaO (GaloisField p e) (Fin d → GaloisField p e) Q)
        ≤ e * (p ^ e) ^ (d * (d + 1) / 2) := hord
      _ < (p ^ e) * (p ^ e) ^ (d * (d + 1) / 2) := Nat.mul_lt_mul_of_pos_right he_lt (pow_pos (by omega) _)
      _ = (p ^ e) ^ (d * (d + 1) / 2 + 1) := by rw [← pow_succ']
      _ ≤ (p ^ e) ^ (16 * (d - 2)) := Nat.pow_le_pow_right (by omega) hexp
  have hlo : (p ^ e) ^ (16 * (d - 2)) ≤ g4Cutoff n := by
    unfold g4Cutoff; rw [mul_comm 16, pow_mul]
    exact Nat.pow_le_pow_left (hS.trans hSn) 16
  exact absurd (lt_of_le_of_lt hlo hbig) (not_lt_of_ge hup.le)

/-- If `|S| ≤ 6 * n` and `g4Cutoff n < |PΓU_d(𝔽_{q₀²})|`, then `24 ≤ d`. -/
theorem dim_ge_24_of_large_su {p f d n : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd2 : 2 ≤ d)
    (σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f))
    (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl _)
    (B : (Fin d → GaloisField p (2 * f)) → (Fin d → GaloisField p (2 * f)) → GaloisField p (2 * f))
    (hB : IsHermitianForm σ B)
    (hSn : Nat.card {P : ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) // B P.rep P.rep = 0} ≤ 6 * n)
    (hbig : g4Cutoff n < Nat.card (PGammaU (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B)) :
    24 ≤ d := by
  have hq0_2 : 2 ≤ p ^ f := le_trans (Fact.out : p.Prime).two_le
    (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos hf)
  have h2f_lt : 2 * f < (p ^ f) ^ 2 := by
    have hf1 : f < p ^ f := by have := le_prime_pow_sub_one (Fact.out : p.Prime).two_le hf; omega
    nlinarith
  have hS := card_S_unitary_ge hf hd2 σ hσ hne B hB
  have hord := card_PGammaU_le hf hd2 B hB
  by_contra hlt
  have hd23 : d ≤ 23 := by omega
  have hexp : d * (d + 1) + 2 ≤ 16 * (2 * d - 3) := by interval_cases d <;> norm_num
  have hup : Nat.card (PGammaU (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B) <
      (p ^ f) ^ (16 * (2 * d - 3)) :=
    calc Nat.card (PGammaU (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B)
        ≤ 2 * f * (p ^ f) ^ (d * (d + 1)) := hord
      _ < (p ^ f) ^ 2 * (p ^ f) ^ (d * (d + 1)) := Nat.mul_lt_mul_of_pos_right h2f_lt (pow_pos (by omega) _)
      _ = (p ^ f) ^ (d * (d + 1) + 2) := by rw [← pow_add, add_comm]
      _ ≤ (p ^ f) ^ (16 * (2 * d - 3)) := Nat.pow_le_pow_right (by omega) hexp
  have hlo : (p ^ f) ^ (16 * (2 * d - 3)) ≤ g4Cutoff n := by
    unfold g4Cutoff; rw [mul_comm 16, pow_mul]
    exact Nat.pow_le_pow_left (hS.trans hSn) 16
  exact absurd (lt_of_le_of_lt hlo hbig) (not_lt_of_ge hup.le)

/-! ## 3. Sharper Hermitian Level-Set Bound & `N_1` Size Bounds (`|S| ≤ 6 * |Ω_sub|`) -/

/-- For a nondegenerate `σ`-Hermitian form `B` on `W` (`dim W ≥ 2`, `|K| = q₀²`), every `σ`-fixed
value `c : K` is attained by at least `(q₀² - 1) * q₀^(2 * dim W - 3)` nonzero vectors. -/
theorem card_herm_eq_c_ge_sharp {p f : ℕ} [Fact p.Prime] (hf : 1 ≤ f)
    {W : Type*} [AddCommGroup W] [Module (GaloisField p (2 * f)) W] [Finite W]
    {σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f)}
    (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl _)
    {B : W → W → GaloisField p (2 * f)} (hB : IsHermitianForm σ B)
    (h2 : 2 ≤ Module.finrank (GaloisField p (2 * f)) W)
    {c : GaloisField p (2 * f)} (hc : σ c = c) :
    ((p ^ f) ^ 2 - 1) * (p ^ f) ^ (2 * Module.finrank (GaloisField p (2 * f)) W - 3) ≤
      Nat.card {w : W // w ≠ 0 ∧ B w w = c} := by
  classical
  let K := GaloisField p (2 * f)
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Module.Finite K W := Module.Finite.of_finite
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
  let trMap : K →ₗ[K₀] K₀ :=
    { toFun := fun x => ⟨x + σ x, by
        change σ (x + σ x) = x + σ x
        have hinv : σ (σ x) = x := by have := congrArg (fun g : K ≃+* K => g (σ x)) hσ.symm; simpa using this
        rw [map_add, hinv, add_comm]⟩
      map_add' := fun x y => Subtype.ext (by simp [map_add]; ring)
      map_smul' := fun a x => Subtype.ext (by
        change (a : K) * x + σ ((a : K) * x) = (a : K) * (x + σ x)
        rw [map_mul, a.2]; ring) }
  have htr_surj : Function.Surjective trMap := fun y => by
    obtain ⟨t, ht⟩ := (hermitian_norm_trace_surjective σ hσ hne).2 y.1 y.2
    exact ⟨t, Subtype.ext ht⟩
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
  have hcardKer : Nat.card (LinearMap.ker trMap) = p ^ f := by
    have hrk := LinearMap.finrank_range_add_finrank_ker trMap
    have hdimK : Module.finrank K₀ K = 2 := by
      have hpow : Fintype.card K = Fintype.card K₀ ^ Module.finrank K₀ K :=
        Module.card_eq_pow_finrank (K := K₀) (V := K)
      rw [hK, hcardK0] at hpow
      exact Nat.pow_right_injective (le_trans (Fact.out : p.Prime).two_le
        (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos hf)) hpow.symm
    rw [LinearMap.range_eq_top.2 htr_surj, finrank_top, Module.finrank_self, hdimK] at hrk
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K₀), show Module.finrank K₀ (LinearMap.ker trMap) = 1 by omega,
      pow_one, hcardK0]
  obtain ⟨e, f0, -, hee, hff, hef⟩ := exists_hyperbolic_pair_hermitian hσ hne hB h2
  have hfe : B f0 e = 1 := by rw [hB.2.2.1, hef, map_one]
  let U : Submodule K W :=
    { carrier := {w | B e w = 0 ∧ B f0 w = 0}
      add_mem' := fun hx hy => ⟨by rw [hB.1, hx.1, hy.1, add_zero], by rw [hB.1, hx.2, hy.2, add_zero]⟩
      zero_mem' := ⟨hermitian_zero_right hB e, hermitian_zero_right hB f0⟩
      smul_mem' := fun a _ hx => ⟨by rw [hB.2.1, hx.1, mul_zero], by rw [hB.2.1, hx.2, mul_zero]⟩ }
  have hUdim : Module.finrank K W - 2 ≤ Module.finrank K U := by
    let φ : W →ₗ[K] (K × K) :=
      { toFun := fun w => (B e w, B f0 w)
        map_add' := fun _ _ => by simp [hB.1]
        map_smul' := fun _ _ => by simp [hB.2.1] }
    have hker : LinearMap.ker φ = U := by ext w; simp [φ, U, LinearMap.mem_ker]
    have hrn := LinearMap.finrank_range_add_finrank_ker φ; rw [hker] at hrn
    have hrg : Module.finrank K (LinearMap.range φ) ≤ 2 := by
      have := Submodule.finrank_le (LinearMap.range φ)
      simpa [Module.finrank_prod, Module.finrank_self] using this
    omega
  have hcardU : (p ^ f) ^ (2 * (Module.finrank K W - 2)) ≤ Nat.card U := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := U), Nat.card_eq_fintype_card, hK, ← pow_mul (p ^ f) 2]
    exact Nat.pow_le_pow_right (pow_pos (Fact.out : p.Prime).pos f) (by omega)
  let t0 : U → K := fun u =>
    Classical.choose ((hermitian_norm_trace_surjective σ hσ hne).2 (c - B u.1 u.1)
      (by rw [map_sub, hc, hermitian_self_fixed hB u.1]))
  have ht0 : ∀ u : U, t0 u + σ (t0 u) = c - B u.1 u.1 := fun u =>
    Classical.choose_spec ((hermitian_norm_trace_surjective σ hσ hne).2 (c - B u.1 u.1)
      (by rw [map_sub, hc, hermitian_self_fixed hB u.1]))
  let ψ : Kˣ × LinearMap.ker trMap × U → {w : W // w ≠ 0 ∧ B w w = c} := fun ⟨a, s, u⟩ =>
    let b : K := (σ a)⁻¹ * (t0 u + s.1)
    ⟨(a : K) • e + b • f0 + u.1, by
      have hpf : B f0 ((a : K) • e + b • f0 + u.1) = (a : K) := by
        rw [hB.1, hB.1, hB.2.1, hB.2.1, hfe, hff, u.2.2]; ring
      refine ⟨fun h0 => a.ne_zero (by rw [h0, hermitian_zero_right hB] at hpf; exact hpf.symm), ?_⟩
      have hue : B u.1 e = 0 := by rw [hB.2.2.1, u.2.1, map_zero]
      have huf : B u.1 f0 = 0 := by rw [hB.2.2.1, u.2.2, map_zero]
      have hσa : σ a ≠ 0 := by simp
      have htr_s : s.1 + σ s.1 = 0 := congrArg Subtype.val s.2
      have hinv_a : σ (σ a) = a := by have := congrArg (fun g : K ≃+* K => g (σ a)) hσ.symm; simpa using this
      simp only [hermitian_add_left hB, hB.1, hermitian_smul_left hB, hB.2.1,
        hee, hff, hef, hfe, u.2.1, u.2.2, hue, huf, mul_zero, mul_one, add_zero, zero_add]
      have hb1 : σ a * b = t0 u + s.1 := by simp only [b]; field_simp [hσa]
      have hb2 : σ b * a = σ (t0 u) + σ s.1 := by
        simp only [b, map_mul, map_inv₀, map_add, hinv_a]
        field_simp [a.ne_zero]
      rw [hb1, hb2]
      linear_combination ht0 u + htr_s⟩
  have hinj : Function.Injective ψ := by
    rintro ⟨a₁, s₁, u₁⟩ ⟨a₂, s₂, u₂⟩ h
    have hval := congrArg Subtype.val h
    have hpf : ∀ (a : Kˣ) (s : LinearMap.ker trMap) (u : U),
        B f0 ((a : K) • e + ((σ a)⁻¹ * (t0 u + s.1)) • f0 + u.1) = (a : K) := fun a s u => by
      rw [hB.1, hB.1, hB.2.1, hB.2.1, hfe, hff, u.2.2]; ring
    have ha_eq : a₁ = a₂ := Units.ext (by have := congrArg (B f0) hval; rwa [hpf, hpf] at this)
    subst ha_eq
    have hpe : ∀ (s : LinearMap.ker trMap) (u : U),
        B e ((a₁ : K) • e + ((σ a₁)⁻¹ * (t0 u + s.1)) • f0 + u.1) = (σ a₁)⁻¹ * (t0 u + s.1) := fun s u => by
      rw [hB.1, hB.1, hB.2.1, hB.2.1, hee, hef, u.2.1]; ring
    have hb_eq : (σ a₁)⁻¹ * (t0 u₁ + s₁.1) = (σ a₁)⁻¹ * (t0 u₂ + s₂.1) := by
      have := congrArg (B e) hval; rwa [hpe, hpe] at this
    have hu_eq : u₁ = u₂ := Subtype.ext (by dsimp only [ψ] at hval; rw [hb_eq] at hval; exact add_left_cancel hval)
    subst hu_eq
    have hσa : (σ a₁)⁻¹ ≠ 0 := inv_ne_zero (by simp)
    have hs_eq : s₁ = s₂ := Subtype.ext (add_left_cancel (mul_left_cancel₀ hσa hb_eq))
    rw [hs_eq]
  have hle := Nat.card_le_card_of_injective ψ hinj
  rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := Kˣ), Fintype.card_units, hK, hcardKer] at hle
  have h2K : 2 ≤ Module.finrank K W := h2
  have hexp : 1 + 2 * (Module.finrank K W - 2) = 2 * Module.finrank K W - 3 := by omega
  calc ((p ^ f) ^ 2 - 1) * (p ^ f) ^ (2 * Module.finrank K W - 3)
      = ((p ^ f) ^ 2 - 1) * ((p ^ f) ^ 1 * (p ^ f) ^ (2 * (Module.finrank K W - 2))) := by
          rw [← pow_add, hexp]
    _ = ((p ^ f) ^ 2 - 1) * (p ^ f * (p ^ f) ^ (2 * (Module.finrank K W - 2))) := by rw [pow_one]
    _ ≤ ((p ^ f) ^ 2 - 1) * (p ^ f * Nat.card U) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcardU)
    _ ≤ Nat.card {w : W // w ≠ 0 ∧ B w w = c} := hle

end G4Bounds

end GaloisGroups.E2E.Primitive
