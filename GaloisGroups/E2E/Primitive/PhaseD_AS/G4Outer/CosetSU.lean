import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.CosetDefs

/-!
# `G4` Outer Cosets for `.su` (`PhaseD_AS.G4Outer.CosetSU`)

Proves `g4CosetsM?_su`: computable `g4CosetsSU?` produces `≤ 8 * M * M` elements of
`pullbackS G (PGammaU K V B)` covering all cosets of `PSU K V B` in `PGammaU K V B`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer

open Equiv Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.PhaseC_HA
open scoped LinearAlgebra.Projectivization

noncomputable section

lemma g4_su_sigma_is_q0 {p f : ℕ} [Fact p.Prime] (hf : 1 ≤ f)
    (σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f))
    (hσ2 : σ.symm = σ) (hσne : σ ≠ RingEquiv.refl _) :
    ∀ x : GaloisField p (2 * f), σ x = x ^ (p ^ f) := by
  classical
  let K := GaloisField p (2 * f)
  letI : Fintype K := Fintype.ofFinite K
  have he2 : 1 ≤ 2 * f := by omega
  obtain ⟨k, hk_lt, hk_eq⟩ := ringAut_eq_frobPow_lt p (2 * f) he2 σ
  have hk_ne0 : k ≠ 0 := by
    intro h0; subst h0; apply hσne; ext x; simpa using hk_eq x
  have hcard : Fintype.card K = p ^ (2 * f) := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p (2 * f) (by omega)]
  let q := p ^ (2 * f)
  have hp2 : 2 ≤ p := Fact.out (p := p.Prime) |>.two_le
  have hq2 : 2 ≤ q := by
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (2 * f) := Nat.pow_le_pow_right (by omega) he2
  obtain ⟨α, hα_prim⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf α = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hα_prim, Nat.card_eq_fintype_card, Fintype.card_units, hcard]
  have hσσ : σ (σ (α : K)) = (α : K) := by
    have h1 := σ.symm_apply_apply (α : K)
    rwa [hσ2] at h1
  have hpow2k : (α : K) ^ (p ^ (2 * k)) = (α : K) := by
    have h1 : σ (σ (α : K)) = (α : K) ^ p ^ (2 * k) := by
      rw [hk_eq, hk_eq, ← pow_mul, ← pow_add, show k + k = 2 * k by omega]
    exact h1.symm.trans hσσ
  have hdvd : (q - 1) ∣ (p ^ (2 * k) - 1) := by
    rw [← hord, orderOf_dvd_iff_pow_eq_one]
    apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_one]
    have hge1 : 1 ≤ p ^ (2 * k) := Nat.one_le_pow _ _ (by omega)
    apply mul_right_cancel₀ α.ne_zero
    rw [← pow_succ, Nat.sub_add_cancel hge1, one_mul]
    exact hpow2k
  have hk_eq_f : k = f := by
    rcases lt_trichotomy k f with hlt | heq | hgt
    · have hpos : 0 < p ^ (2 * k) - 1 := by
        have : 1 < p ^ (2 * k) := Nat.one_lt_pow (by omega) (by omega)
        omega
      have hltp : p ^ (2 * k) < q := Nat.pow_lt_pow_right (by omega) (by omega)
      have := Nat.le_of_dvd hpos hdvd
      omega
    · exact heq
    · have hm : 0 < k - f := by omega
      have hsplit : p ^ (2 * k) - 1 = (q - 1) * p ^ (2 * (k - f)) + (p ^ (2 * (k - f)) - 1) := by
        have h1 : 1 ≤ q := by omega
        have h2 : 1 ≤ p ^ (2 * (k - f)) := Nat.one_le_pow _ _ (by omega)
        have hexp : p ^ (2 * k) = q * p ^ (2 * (k - f)) := by
          dsimp [q]; rw [← pow_add]; congr 1; omega
        zify [h1, h2, Nat.one_le_pow (2 * k) p (by omega)] at hexp ⊢
        linarith
      rw [hsplit, Nat.dvd_add_right (dvd_mul_right _ _)] at hdvd
      have hpos : 0 < p ^ (2 * (k - f)) - 1 := by
        have : 1 < p ^ (2 * (k - f)) := Nat.one_lt_pow (by omega) (by omega)
        omega
      have hltp : p ^ (2 * (k - f)) < q := Nat.pow_lt_pow_right (by omega) (by omega)
      have := Nat.le_of_dvd hpos hdvd
      omega
  subst hk_eq_f
  exact hk_eq

lemma g4_su_norm_surj {p f q q0 : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hq : p ^ (2 * f) = q)
    (hq0 : p ^ f = q0) {ops : FFOps q} (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p (2 * f))
    (σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f))
    (hσ : ∀ x, σ x = x ^ q0) (c : GaloisField p (2 * f)) (hc : c ≠ 0) (hσc : σ c = c) :
    ∃ a : (GaloisField p (2 * f))ˣ, (a : GaloisField p (2 * f)) * σ a = c := by
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  let K := GaloisField p (2 * f)
  obtain ⟨hpnz, hpord, hpgen⟩ := ffFindPrim_spec (by omega : 1 ≤ 2 * f) hq hOps eF
  let pU : Kˣ := Units.mk0 (eF ⟨ffFindPrim q ops⟩) hpnz
  let cU : Kˣ := Units.mk0 c hc
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hpgen ▸ Subgroup.mem_top cU)
  have hq0_2 : 2 ≤ q0 := by
    rw [← hq0]; exact (Fact.out (p := p.Prime) |>.two_le).trans (Nat.le_self_pow (by omega) p)
  have hq_sq : q = q0 * q0 := by rw [← hq, ← hq0, two_mul, pow_add]
  have hcm : (cU ^ (q0 - 1)) = 1 := by
    apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_one]
    have hc_pow : c ^ q0 = c := by rw [← hσ c, hσc]
    apply mul_right_cancel₀ hc
    change c ^ (q0 - 1) * c = 1 * c
    rw [← pow_succ, Nat.sub_add_cancel (by omega), hc_pow, one_mul]
  have hdvd : ((q - 1 : ℕ) : ℤ) ∣ m * ((q0 - 1 : ℕ) : ℤ) := by
    rw [← hpord, orderOf_dvd_iff_zpow_eq_one, zpow_mul]
    change (pU ^ m) ^ ((q0 - 1 : ℕ) : ℤ) = 1
    rw [hm, zpow_natCast]
    exact hcm
  have hq_fac : ((q - 1 : ℕ) : ℤ) = ((q0 + 1 : ℕ) : ℤ) * ((q0 - 1 : ℕ) : ℤ) := by
    have hq_ge1 : 1 ≤ q := by rw [hq_sq]; nlinarith [hq0_2]
    zify [hq_ge1, show 1 ≤ q0 by omega]; rw [hq_sq]; push_cast; ring
  rw [hq_fac] at hdvd
  have hq0_pos : ((q0 - 1 : ℕ) : ℤ) ≠ 0 := by omega
  have hdvd2 : ((q0 + 1 : ℕ) : ℤ) ∣ m := Int.dvd_of_mul_dvd_mul_right hq0_pos hdvd
  obtain ⟨k, hk⟩ := hdvd2
  refine ⟨pU ^ k, ?_⟩
  rw [hσ, ← pow_succ']
  have hpow : ((pU ^ k : Kˣ) : K) ^ (q0 + 1) = c := by
    have h1 : (pU ^ k) ^ ((q0 + 1 : ℕ) : ℤ) = cU := by
      rw [← zpow_mul, mul_comm k _, ← hk, ← hm]
    rw [zpow_natCast] at h1
    simpa [cU] using congrArg Units.val h1
  exact hpow

private lemma g4_su_sigma_is_q0_data {p e f : ℕ} [Fact p.Prime] (hf : e = 2 * f) (hf1 : 1 ≤ f)
    (σ : GaloisField p e ≃+* GaloisField p e)
    (hσ2 : σ.symm = σ) (hσne : σ ≠ RingEquiv.refl _) :
    ∀ x : GaloisField p e, σ x = x ^ (p ^ f) := by
  subst hf; exact g4_su_sigma_is_q0 hf1 σ hσ2 hσne

private lemma g4_su_norm_surj_data {p e f q q0 : ℕ} [Fact p.Prime] (hf : e = 2 * f)
    (hf1 : 1 ≤ f) (hq : p ^ e = q) (hq0 : p ^ f = q0) {ops : FFOps q}
    (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p e)
    (σ : GaloisField p e ≃+* GaloisField p e)
    (hσ : ∀ x, σ x = x ^ q0) (c : GaloisField p e) (hc : c ≠ 0) (hσc : σ c = c) :
    ∃ a : (GaloisField p e)ˣ, (a : GaloisField p e) * σ a = c := by
  subst hf; exact g4_su_norm_surj hf1 hq hq0 hOps eF σ hσ c hc hσc

private lemma g4_su_norm_one_gen_data {p e f q q0 : ℕ} [Fact p.Prime] (hf : e = 2 * f)
    (hf1 : 1 ≤ f) (hq : p ^ e = q) (hq0 : p ^ f = q0) {ops : FFOps q}
    (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p e)
    (σ : GaloisField p e ≃+* GaloisField p e)
    (hσ : ∀ x, σ x = x ^ q0) :
    let _ : Field (FFCarrier q ops) := ops.toField hOps
    let lam0 := ffNormOneGen q q0 ops
    ∃ hnz : eF ⟨lam0⟩ ≠ 0,
      eF ⟨lam0⟩ * σ (eF ⟨lam0⟩) = 1 ∧
      orderOf (Units.mk0 (eF ⟨lam0⟩) hnz) = q0 + 1 ∧
      ∀ u : (GaloisField p e)ˣ, (u : GaloisField p e) * σ u = 1 →
        u ∈ Subgroup.zpowers (Units.mk0 (eF ⟨lam0⟩) hnz) := by
  subst hf
  obtain ⟨hnz, h1, h2, h3⟩ := ffNormOneGen_spec hf1 hq hq0 hOps eF σ hσ
  exact ⟨hnz, h1, h2, h3⟩

private lemma g4_su_herm_form_basis {p e q d : ℕ} [Fact p.Prime] {ops : FFOps q}
    (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p e)
    (σ : GaloisField p e ≃+* GaloisField p e)
    (B : (Fin d → GaloisField p e) → (Fin d → GaloisField p e) → GaloisField p e)
    (E : List (Fin d → Fin q))
    (LB : (Fin d → GaloisField p e) ≃ₗ[GaloisField p e] (Fin d → GaloisField p e))
    (hLB_std : ∀ j : Fin d, LB (Pi.single j (1 : GaloisField p e)) =
      fun r => eF ⟨(E.getD j.1 (fun _ => ops.zero)) r⟩)
    (hEGram : ∀ i j : Fin d,
      B (fun k => eF ⟨(E.getD i.1 (fun _ => ops.zero)) k⟩)
        (fun k => eF ⟨(E.getD j.1 (fun _ => ops.zero)) k⟩) =
      if i = j then (1 : GaloisField p e) else 0)
    (hBherm : IsHermitianForm σ B)
    (x y : Fin d → GaloisField p e) :
    B (LB x) (LB y) = ∑ i : Fin d, σ (x i) * y i := by
  have hB_left_smul : ∀ (c : GaloisField p e) u v, B (c • u) v = σ c * B u v := fun c u v => by
    rw [hBherm.2.2.1 (c • u) v, hBherm.2.1 c v u, map_mul, ← hBherm.2.2.1 u v]
  have hB_left_add : ∀ u v w, B (u + v) w = B u w + B v w := fun u v w => by
    rw [hBherm.2.2.1 (u + v) w, hBherm.1 w u v, map_add, ← hBherm.2.2.1 u w, ← hBherm.2.2.1 v w]
  have hB_sum_left : ∀ (S : Finset (Fin d)) (u : Fin d → (Fin d → GaloisField p e))
      (v : Fin d → GaloisField p e), B (∑ i ∈ S, u i) v = ∑ i ∈ S, B (u i) v := by
    intro S u v; classical
    induction S using Finset.induction_on with
    | empty =>
      have h0 : B 0 v = 0 := by
        have h := hBherm.1 v 0 0
        have hsym := hBherm.2.2.1 0 v
        rw [add_zero] at h
        have hv0 : B v 0 = 0 := (add_eq_left.1 h.symm)
        rw [hsym, hv0, map_zero]
      simp [h0]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hB_left_add, ih]
  have hB_sum_right : ∀ (S : Finset (Fin d)) (u : Fin d → GaloisField p e)
      (v : Fin d → (Fin d → GaloisField p e)), B u (∑ i ∈ S, v i) = ∑ i ∈ S, B u (v i) := by
    intro S u v; classical
    induction S using Finset.induction_on with
    | empty =>
      have h0 : B u 0 = 0 := by
        have := hBherm.2.1 (0 : GaloisField p e) u 0
        simpa using this
      simp [h0]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hBherm.1, ih]
  have hB_univ_left : ∀ (u : Fin d → (Fin d → GaloisField p e)) (v : Fin d → GaloisField p e),
      B (∑ i, u i) v = ∑ i, B (u i) v := fun u v => hB_sum_left Finset.univ u v
  have hB_univ_right : ∀ (u : Fin d → GaloisField p e) (v : Fin d → (Fin d → GaloisField p e)),
      B u (∑ i, v i) = ∑ i, B u (v i) := fun u v => hB_sum_right Finset.univ u v
  have hx : x = ∑ i : Fin d, x i • Pi.single i (1 : GaloisField p e) := by
    ext r; rw [Finset.sum_apply]; simp [Pi.single_apply]
  have hy : y = ∑ j : Fin d, y j • Pi.single j (1 : GaloisField p e) := by
    ext r; rw [Finset.sum_apply]; simp [Pi.single_apply]
  conv_lhs => rw [hx, hy]
  rw [map_sum, map_sum, hB_univ_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hB_univ_right]
  have hterm : ∀ j : Fin d, B (LB (x i • Pi.single i (1 : GaloisField p e)))
      (LB (y j • Pi.single j (1 : GaloisField p e))) =
      if i = j then σ (x i) * y i else 0 := fun j => by
    rw [map_smul, map_smul, hB_left_smul, hBherm.2.1, hLB_std i, hLB_std j, hEGram i j]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  simp_rw [hterm]
  simp

private lemma g4CosetsM?_su_item {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime]
    [Nontrivial (Fin D.d → GaloisField D.p D.e)]
    (σ : GaloisField D.p D.e ≃+* GaloisField D.p D.e)
    (Bmat Binv : Fin D.d → Fin D.d → Fin D.q)
    (LB : (Fin D.d → GaloisField D.p D.e) ≃ₗ[GaloisField D.p D.e] (Fin D.d → GaloisField D.p D.e))
    (hLB_entry : ∀ (u : Fin D.d → GaloisField D.p D.e) i,
      LB u i = ∑ m : Fin D.d, G.eF ⟨Bmat i m⟩ * u m)
    (hLBinv : ∀ v : Fin D.d → Fin D.q,
      (fun i => G.eF ⟨ffMatMulVec D.ops Binv v i⟩) = LB.symm (fun i => G.eF ⟨v i⟩))
    (hB_LB : ∀ x y : Fin D.d → GaloisField D.p D.e,
      hermFormOfMat σ (fun z => G.eF ⟨z⟩) D.formMat (LB x) (LB y) =
        ∑ i : Fin D.d, σ (x i) * y i)
    (hS_gam : ∀ τ ∈ PGammaU (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e)
        (hermFormOfMat σ (fun z => G.eF ⟨z⟩) D.formMat),
      ∀ s : Fin M, ∃ t : Fin M,
        τ (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) = G.ιPG ⟨t.1, Nat.lt_of_lt_of_le t.2 G.hMleN⟩)
    (hlam_nz : letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
      G.eF ⟨ffNormOneGen D.q D.q0 D.ops⟩ ≠ 0)
    (hlam_norm : letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
      G.eF ⟨ffNormOneGen D.q D.q0 D.ops⟩ * σ (G.eF ⟨ffNormOneGen D.q D.q0 D.ops⟩) = 1)
    (r k : ℕ) :
    letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
    let K := GaloisField D.p D.e
    let V := Fin D.d → K
    let B := hermFormOfMat σ (fun z => G.eF ⟨z⟩) D.formMat
    let lam0 := ffNormOneGen D.q D.q0 D.ops
    let Mr := ffDiagMat D.ops fun i : Fin D.d => if i.1 == 0 then D.ops.pow lam0 r else D.ops.one
    let σ_k := frobPowRingAut K D.p k
    ∃ (gFun : Perm V) (hgGL : gFun ∈ GammaL K V) (σm : Perm (Fin M)),
      ffFrobSemilinActionM? D G.hMleN (ffMatMul D.ops Bmat Mr) Binv k = some σm ∧
      MatchesOnS G (projHom K V ⟨gFun, hgGL⟩) σm ∧
      projHom K V ⟨gFun, hgGL⟩ ∈ PGammaU K V B ∧
      (∀ x y, gFun (x + y) = gFun x + gFun y) ∧
      (∀ (c : K) x, gFun (c • x) = σ_k c • gFun x) ∧
      (∀ x y, B (gFun x) (gFun y) = σ_k (B x y)) ∧
      (∀ v, gFun v = LB (fun i => (if i.1 = 0 then G.eF ⟨lam0⟩ ^ r else 1) * σ_k (LB.symm v i))) := by
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let eF := G.eF
  let K := GaloisField D.p D.e
  let V := Fin D.d → K
  let B := hermFormOfMat σ (fun z => eF ⟨z⟩) D.formMat
  let lam0 := ffNormOneGen D.q D.q0 D.ops
  let Mr := ffDiagMat D.ops fun i : Fin D.d => if i.1 == 0 then D.ops.pow lam0 r else D.ops.one
  let σ_k := frobPowRingAut K D.p k
  let LDr : V ≃ₗ[K] V :=
    { toFun := fun v i => (if i.1 = 0 then eF ⟨lam0⟩ ^ r else 1) * v i
      invFun := fun v i => (if i.1 = 0 then (eF ⟨lam0⟩)⁻¹ ^ r else 1) * v i
      left_inv := fun v => by
        ext i; dsimp only; split_ifs
        · rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hlam_nz, one_pow, one_mul]
        · simp
      right_inv := fun v => by
        ext i; dsimp only; split_ifs
        · rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hlam_nz, one_pow, one_mul]
        · simp
      map_add' := fun u v => by ext i; rw [Pi.add_apply, mul_add]; rfl
      map_smul' := fun c v => by
        ext i; change (if i.1 = 0 then eF ⟨lam0⟩ ^ r else 1) * (c * v i) =
          c * ((if i.1 = 0 then eF ⟨lam0⟩ ^ r else 1) * v i)
        ring }
  let gFun : Perm V :=
    { toFun := fun v => (LDr.trans LB) (fun i => σ_k (LB.symm v i))
      invFun := fun w => LB (fun i => σ_k.symm (LDr.symm (LB.symm w) i))
      left_inv := fun v => by
        dsimp only [LinearEquiv.trans_apply]
        have h1 : (fun i => σ_k.symm (LDr.symm (LB.symm (LB (LDr fun j => σ_k (LB.symm v j)))) i)) =
            fun i => LB.symm v i := by
          ext i; simp only [LinearEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
        rw [h1]; exact LB.apply_symm_apply v
      right_inv := fun w => by
        dsimp only [LinearEquiv.trans_apply]
        have h1 : (fun i => σ_k (LB.symm (LB fun j => σ_k.symm (LDr.symm (LB.symm w) j)) i)) =
            fun i => LDr.symm (LB.symm w) i := by
          ext i; simp only [LinearEquiv.symm_apply_apply, RingEquiv.apply_symm_apply]
        rw [h1, LDr.apply_symm_apply, LB.apply_symm_apply] }
  have hLA : ∀ v : Fin D.d → Fin D.q,
      (fun i => eF ⟨ffMatMulVec D.ops (ffMatMul D.ops Bmat Mr) v i⟩) =
      (LDr.trans LB) (fun i => eF ⟨v i⟩) := fun v => by
    ext i
    rw [ffMatMulVec_eq G.hOps eF]
    simp_rw [ffMatMul_eq G.hOps eF]
    change ∑ j : Fin D.d, (∑ m : Fin D.d, eF ⟨Bmat i m⟩ * eF ⟨Mr m j⟩) * eF ⟨v j⟩ =
      LB (LDr fun j => eF ⟨v j⟩) i
    rw [hLB_entry]
    change ∑ j : Fin D.d, (∑ m : Fin D.d, eF ⟨Bmat i m⟩ * eF ⟨Mr m j⟩) * eF ⟨v j⟩ =
      ∑ m : Fin D.d, eF ⟨Bmat i m⟩ * ((if m.1 = 0 then eF ⟨lam0⟩ ^ r else 1) * eF ⟨v m⟩)
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hMd : ∀ j : Fin D.d, eF ⟨Mr m j⟩ = if m = j then (if m.1 = 0 then eF ⟨lam0⟩ ^ r else 1) else 0 := fun j => by
      dsimp only [Mr, ffDiagMat]
      by_cases hmj : m = j
      · subst hmj; simp only [beq_self_eq_true, ↓reduceIte]
        by_cases hm0 : m.1 = 0
        · simp only [hm0, beq_self_eq_true, ↓reduceIte]
          have hp : (⟨D.ops.pow lam0 r⟩ : FFCarrier D.q D.ops) = (⟨lam0⟩ : FFCarrier D.q D.ops) ^ r :=
            FFOps.pow_eq D.ops G.hOps r lam0
          rw [hp, map_pow]
        · have hbe : (m.1 == 0) = false := beq_false_of_ne hm0
          simp only [hm0, hbe, Bool.false_eq_true, ↓reduceIte]
          exact (congrArg eF (show (⟨D.ops.one⟩ : FFCarrier D.q D.ops) = 1 from rfl)).trans (map_one eF)
      · have hne : (m == j) = false := beq_false_of_ne hmj
        rw [ite_eq_right (fun h => by simp [hne] at h), ite_eq_right hmj]
        exact (congrArg eF (show (⟨D.ops.zero⟩ : FFCarrier D.q D.ops) = 0 from rfl)).trans (map_zero eF)
    rw [Finset.sum_eq_single m]
    · simp [hMd m]
    · intro j _ hjm; rw [hMd j, ite_eq_right hjm.symm, zero_mul, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hadd_g : ∀ x y, gFun (x + y) = gFun x + gFun y := fun u v => by
    change (LDr.trans LB) (fun i => σ_k (LB.symm (u + v) i)) =
      (LDr.trans LB) (fun i => σ_k (LB.symm u i)) + (LDr.trans LB) (fun i => σ_k (LB.symm v i))
    rw [← (LDr.trans LB).map_add]; congr 1; ext i; rw [LB.symm.map_add, Pi.add_apply, map_add]; rfl
  have hsm_g : ∀ (c : K) v, gFun (c • v) = σ_k c • gFun v := fun c v => by
    change (LDr.trans LB) (fun i => σ_k (LB.symm (c • v) i)) =
      σ_k c • (LDr.trans LB) (fun i => σ_k (LB.symm v i))
    rw [← (LDr.trans LB).map_smul]; congr 1; ext i; rw [LB.symm.map_smul, Pi.smul_apply, smul_eq_mul, map_mul]; rfl
  have hcomm : σ * σ_k = σ_k * σ := ringAut_mul_comm σ σ_k
  have hσ_sk : ∀ z : K, σ (σ_k z) = σ_k (σ z) := fun z => RingEquiv.congr_fun hcomm z
  have hB_g : ∀ x y, B (gFun x) (gFun y) = σ_k (B x y) := fun x y => by
    change B (LB (LDr (fun i => σ_k (LB.symm x i)))) (LB (LDr (fun i => σ_k (LB.symm y i)))) = σ_k (B x y)
    dsimp only [B]; rw [hB_LB]
    have hBx := hB_LB (LB.symm x) (LB.symm y)
    rw [LB.apply_symm_apply x, LB.apply_symm_apply y] at hBx
    rw [hBx, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change σ ((if i.1 = 0 then eF ⟨lam0⟩ ^ r else 1) * σ_k (LB.symm x i)) *
        ((if i.1 = 0 then eF ⟨lam0⟩ ^ r else 1) * σ_k (LB.symm y i)) =
      σ_k (σ (LB.symm x i) * LB.symm y i)
    rw [map_mul, map_mul, hσ_sk]
    split_ifs with hi0
    · have hnormr : σ (eF ⟨lam0⟩ ^ r) * eF ⟨lam0⟩ ^ r = 1 := by
        rw [map_pow, ← mul_pow, mul_comm (σ _), hlam_norm, one_pow]
      calc σ (eF ⟨lam0⟩ ^ r) * σ_k (σ (LB.symm x i)) * (eF ⟨lam0⟩ ^ r * σ_k (LB.symm y i))
          = (σ (eF ⟨lam0⟩ ^ r) * eF ⟨lam0⟩ ^ r) * (σ_k (σ (LB.symm x i)) * σ_k (LB.symm y i)) := by ring
        _ = 1 * (σ_k (σ (LB.symm x i)) * σ_k (LB.symm y i)) := by rw [hnormr]
        _ = _ := one_mul _
    · simp
  have hgGL : gFun ∈ GammaL K V := ⟨σ_k, hadd_g, hsm_g⟩
  have hgGam : gFun ∈ GammaUV K V B :=
    ⟨hgGL, σ_k, 1, one_ne_zero, hsm_g, fun x y => by rw [one_mul]; exact hB_g x y⟩
  have hmem_PG : projHom K V ⟨gFun, hgGL⟩ ∈ PGammaU K V B :=
    ⟨gFun, hgGam, fun v hv => by
      have hgv : gFun v ≠ 0 := fun h0 => hv (gFun.injective (h0.trans (GammaL_map_zero K V hgGL).symm))
      exact ⟨hgv, projPerm_mk ⟨gFun, hgGL⟩ v hv hgv⟩⟩
  obtain ⟨σm, hσm, hm⟩ := ffFrobSemilinActionM?_spec G (ffMatMul D.ops Bmat Mr) Binv k
    (LDr.trans LB) LB.symm hLA hLBinv σ_k (frobPowRingAut_apply K D.p k) gFun hgGL
    (fun _ => rfl) (hS_gam _ hmem_PG)
  exact ⟨gFun, hgGL, σm, hσm, hm, hmem_PG, hadd_g, hsm_g, hB_g, fun _ => rfl⟩

private lemma g4CosetsM?_su_cover_det {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime]
    (σ : GaloisField D.p D.e ≃+* GaloisField D.p D.e)
    (LB : (Fin D.d → GaloisField D.p D.e) ≃ₗ[GaloisField D.p D.e] (Fin D.d → GaloisField D.p D.e))
    (hB_LB : ∀ x y : Fin D.d → GaloisField D.p D.e,
      hermFormOfMat σ (fun z => G.eF ⟨z⟩) D.formMat (LB x) (LB y) =
        ∑ i : Fin D.d, σ (x i) * y i)
    (hlam_nz : letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
      G.eF ⟨ffNormOneGen D.q D.q0 D.ops⟩ ≠ 0)
    (hlam_ord : letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
      orderOf (Units.mk0 (G.eF ⟨ffNormOneGen D.q D.q0 D.ops⟩) hlam_nz) = D.q0 + 1)
    (hlam_gen : letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
      ∀ u : (GaloisField D.p D.e)ˣ, (u : GaloisField D.p D.e) * σ u = 1 →
        u ∈ Subgroup.zpowers (Units.mk0 (G.eF ⟨ffNormOneGen D.q D.q0 D.ops⟩) hlam_nz))
    (L : (Fin D.d → GaloisField D.p D.e) ≃ₗ[GaloisField D.p D.e] (Fin D.d → GaloisField D.p D.e))
    (hL_B : ∀ x y, hermFormOfMat σ (fun z => G.eF ⟨z⟩) D.formMat (L x) (L y) =
      hermFormOfMat σ (fun z => G.eF ⟨z⟩) D.formMat x y) :
    letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
    ∃ r : ℕ, r < D.q0 + 1 ∧ LinearMap.det L.toLinearMap = (G.eF ⟨ffNormOneGen D.q D.q0 D.ops⟩) ^ r := by
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let K := GaloisField D.p D.e
  let B := hermFormOfMat σ (fun z => G.eF ⟨z⟩) D.formMat
  let lam0 := ffNormOneGen D.q D.q0 D.ops
  let lU : Kˣ := Units.mk0 (G.eF ⟨lam0⟩) hlam_nz
  let ML : Matrix (Fin D.d) (Fin D.d) K := fun i j => LB.symm (L (LB (Pi.single j 1))) i
  have hML_lin : Matrix.toLin' ML = (LB.symm.toLinearMap.comp L.toLinearMap).comp LB.toLinearMap := by
    apply LinearMap.ext; intro v
    have hv : v = ∑ j : Fin D.d, v j • Pi.single j (1 : K) := by
      ext r; rw [Finset.sum_apply]; simp [Pi.single_apply]
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; ext i
    change Matrix.mulVec ML (Pi.single j 1) i = LB.symm (L (LB (Pi.single j 1))) i
    simp [Matrix.mulVec, dotProduct, ML, Pi.single_apply]
  have hML_unitary : ML.transpose.map σ * ML = 1 := by
    ext j l
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.map_apply, Matrix.transpose_apply]
    have h1 := hL_B (LB (Pi.single j 1)) (LB (Pi.single l 1))
    have h2 : B (L (LB (Pi.single j 1))) (L (LB (Pi.single l 1))) = ∑ i : Fin D.d, σ (ML i j) * ML i l := by
      have hB_ML := hB_LB (LB.symm (L (LB (Pi.single j 1)))) (LB.symm (L (LB (Pi.single l 1))))
      rw [LB.apply_symm_apply, LB.apply_symm_apply] at hB_ML
      exact hB_ML
    have h3 : B (LB (Pi.single j 1)) (LB (Pi.single l 1)) = if j = l then 1 else 0 := by
      dsimp only [B]; rw [hB_LB]
      by_cases hjl : j = l
      · subst hjl; rw [ite_eq_left rfl, Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [hij]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hjl, Finset.sum_eq_zero]; intro i _
        by_cases hij : i = j <;> simp [hij, hjl]
    exact h2.symm.trans (h1.trans h3)
  have hdet_norm : σ (ML.det) * ML.det = 1 := by
    have h1 := congrArg Matrix.det hML_unitary
    rw [Matrix.det_mul, Matrix.det_one] at h1
    have hdet_tr : (ML.transpose.map σ).det = σ (ML.det) := by
      change ((σ : K →+* K).mapMatrix ML.transpose).det = (σ : K →+* K) ML.det
      rw [← RingHom.map_det, Matrix.det_transpose]
    rwa [hdet_tr] at h1
  have hdet_ne : ML.det ≠ 0 := fun h0 => by rw [h0, mul_zero] at hdet_norm; exact zero_ne_one hdet_norm
  obtain ⟨m, hm_lam⟩ := Subgroup.mem_zpowers_iff.1 (hlam_gen (Units.mk0 ML.det hdet_ne) (by
    rw [mul_comm]; exact hdet_norm))
  let q1 : ℤ := (D.q0 + 1 : ℕ)
  have hq1_pos : 0 < q1 := by dsimp [q1]; positivity
  let r : ℕ := (m % q1).toNat
  have hr_int : (r : ℤ) = m % q1 := Int.toNat_of_nonneg (Int.emod_nonneg m hq1_pos.ne')
  have hr_lt : r < D.q0 + 1 := by
    have hlt : m % q1 < q1 := Int.emod_lt_of_pos m hq1_pos
    omega
  have hlU_r : lU ^ r = Units.mk0 ML.det hdet_ne := by
    have hm_eq : m = (r : ℤ) + ((D.q0 + 1 : ℕ) : ℤ) * (m / q1) := by
      have hm1 := Int.mul_ediv_add_emod m q1
      rw [← hr_int] at hm1
      change (D.q0 + 1 : ℤ) * (m / q1) + (r : ℤ) = m at hm1
      change m = (r : ℤ) + (D.q0 + 1 : ℤ) * (m / q1)
      linarith
    rw [← hm_lam, hm_eq, zpow_add, zpow_mul]
    have hord : lU ^ ((D.q0 + 1 : ℕ) : ℤ) = 1 := by
      rw [zpow_natCast]
      exact orderOf_dvd_iff_pow_eq_one.1 (hlam_ord ▸ dvd_rfl)
    rw [hord, one_zpow, mul_one, zpow_natCast]
  have hdet_L : LinearMap.det L.toLinearMap = (G.eF ⟨lam0⟩) ^ r := by
    have h1 : LinearMap.det (Matrix.toLin' ML) = LinearMap.det LB.symm.toLinearMap *
        LinearMap.det L.toLinearMap * LinearMap.det LB.toLinearMap := by
      rw [hML_lin, LinearMap.det_comp, LinearMap.det_comp, mul_assoc]
    rw [LinearMap.det_toLin'] at h1
    have hLB_det : LinearMap.det LB.symm.toLinearMap * LinearMap.det LB.toLinearMap = 1 := by
      rw [← LinearMap.det_comp]; convert LinearMap.det_id; ext v; simp
    have hdet_eq : ML.det = LinearMap.det L.toLinearMap := by
      calc ML.det = LinearMap.det L.toLinearMap * (LinearMap.det LB.symm.toLinearMap * LinearMap.det LB.toLinearMap) := by
            rw [h1]; ring
        _ = LinearMap.det L.toLinearMap := by rw [hLB_det, mul_one]
    rw [← hdet_eq]
    simpa [lU] using (congrArg Units.val hlU_r).symm
  exact ⟨r, hr_lt, hdet_L⟩

private lemma g4CosetsM?_su_cover_psu {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime]
    [Nontrivial (Fin D.d → GaloisField D.p D.e)]
    (σ : GaloisField D.p D.e ≃+* GaloisField D.p D.e)
    (LB : (Fin D.d → GaloisField D.p D.e) ≃ₗ[GaloisField D.p D.e] (Fin D.d → GaloisField D.p D.e))
    (hB_LB : ∀ x y : Fin D.d → GaloisField D.p D.e,
      hermFormOfMat σ (fun z => G.eF ⟨z⟩) D.formMat (LB x) (LB y) =
        ∑ i : Fin D.d, σ (x i) * y i)
    (hlam_nz : letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
      G.eF ⟨ffNormOneGen D.q D.q0 D.ops⟩ ≠ 0)
    (hlam_norm : letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
      G.eF ⟨ffNormOneGen D.q D.q0 D.ops⟩ * σ (G.eF ⟨ffNormOneGen D.q D.q0 D.ops⟩) = 1)
    (k r : ℕ)
    (g_sc : Perm (Fin D.d → GaloisField D.p D.e))
    (hg_sc_GL : g_sc ∈ GammaL (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e))
    (gF : Perm (Fin D.d → GaloisField D.p D.e))
    (hgF_eq : ∀ v, gF v = LB (fun i => frobPowRingAut (GaloisField D.p D.e) D.p k (LB.symm v i)))
    (L : (Fin D.d → GaloisField D.p D.e) ≃ₗ[GaloisField D.p D.e] (Fin D.d → GaloisField D.p D.e))
    (hL_perm : L.toEquiv = g_sc * gF⁻¹)
    (hL_B : ∀ x y, hermFormOfMat σ (fun z => G.eF ⟨z⟩) D.formMat (L x) (L y) =
      hermFormOfMat σ (fun z => G.eF ⟨z⟩) D.formMat x y)
    (hdet_L : LinearMap.det L.toLinearMap =
      (letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps; G.eF ⟨ffNormOneGen D.q D.q0 D.ops⟩) ^ r)
    (gC : Perm (Fin D.d → GaloisField D.p D.e))
    (hgC_GL : gC ∈ GammaL (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e))
    (hgC_eq : ∀ v, gC v = LB (fun i =>
      (if i.1 = 0 then (letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
        G.eF ⟨ffNormOneGen D.q D.q0 D.ops⟩) ^ r else 1) *
      frobPowRingAut (GaloisField D.p D.e) D.p k (LB.symm v i))) :
    projHom (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e) ⟨g_sc, hg_sc_GL⟩ *
      (projHom (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e) ⟨gC, hgC_GL⟩)⁻¹ ∈
      PSU (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e)
        (hermFormOfMat σ (fun z => G.eF ⟨z⟩) D.formMat) := by
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let K := GaloisField D.p D.e
  let V := Fin D.d → K
  let B := hermFormOfMat σ (fun z => G.eF ⟨z⟩) D.formMat
  let lam0 := ffNormOneGen D.q D.q0 D.ops
  let LDr : V ≃ₗ[K] V :=
    { toFun := fun v i => (if i.1 = 0 then (G.eF ⟨lam0⟩) ^ r else 1) * v i
      invFun := fun v i => (if i.1 = 0 then ((G.eF ⟨lam0⟩)⁻¹) ^ r else 1) * v i
      left_inv := fun v => by
        ext i; dsimp only; split_ifs
        · rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hlam_nz, one_pow, one_mul]
        · simp
      right_inv := fun v => by
        ext i; dsimp only; split_ifs
        · rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hlam_nz, one_pow, one_mul]
        · simp
      map_add' := fun u v => by ext i; rw [Pi.add_apply, mul_add]; rfl
      map_smul' := fun c v => by
        ext i; change (if i.1 = 0 then (G.eF ⟨lam0⟩) ^ r else 1) * (c * v i) =
          c * ((if i.1 = 0 then (G.eF ⟨lam0⟩) ^ r else 1) * v i)
        ring }
  let LC : V ≃ₗ[K] V := LB.symm.trans (LDr.trans LB)
  have hgC_eq_comp : gC = LC.toEquiv * gF := by
    apply Equiv.ext; intro v
    rw [hgC_eq, Perm.mul_apply, hgF_eq]
    change LB (fun i => (if i.1 = 0 then G.eF ⟨lam0⟩ ^ r else 1) * _) =
      LB (LDr (LB.symm (LB fun i => (frobPowRingAut K D.p k) (LB.symm v i))))
    rw [LB.symm_apply_apply]; rfl
  have hLC_B : ∀ x y, B (LC x) (LC y) = B x y := fun x y => by
    change B (LB (LDr (LB.symm x))) (LB (LDr (LB.symm y))) = B x y
    dsimp only [B]; rw [hB_LB]
    have hBx := hB_LB (LB.symm x) (LB.symm y)
    rw [LB.apply_symm_apply x, LB.apply_symm_apply y] at hBx
    rw [hBx]
    refine Finset.sum_congr rfl fun i _ => ?_
    change σ ((if i.1 = 0 then G.eF ⟨lam0⟩ ^ r else 1) * LB.symm x i) *
        ((if i.1 = 0 then G.eF ⟨lam0⟩ ^ r else 1) * LB.symm y i) = σ (LB.symm x i) * LB.symm y i
    rw [map_mul]; split_ifs with hi0
    · have hnormr : σ (G.eF ⟨lam0⟩ ^ r) * G.eF ⟨lam0⟩ ^ r = 1 := by
        rw [map_pow, ← mul_pow, mul_comm (σ _), hlam_norm, one_pow]
      calc σ (G.eF ⟨lam0⟩ ^ r) * σ (LB.symm x i) * (G.eF ⟨lam0⟩ ^ r * LB.symm y i)
          = (σ (G.eF ⟨lam0⟩ ^ r) * G.eF ⟨lam0⟩ ^ r) * (σ (LB.symm x i) * LB.symm y i) := by ring
        _ = σ (LB.symm x i) * LB.symm y i := by rw [hnormr, one_mul]
    · simp
  let LS : V ≃ₗ[K] V := LC.symm.trans L
  have hLS_det : LinearMap.det LS.toLinearMap = 1 := by
    have hLDr_det : LinearMap.det LDr.toLinearMap = (G.eF ⟨lam0⟩) ^ r := by
      have hdiag : LDr.toLinearMap = Matrix.toLin' (Matrix.diagonal fun i : Fin D.d =>
          if i.1 = 0 then (G.eF ⟨lam0⟩) ^ r else 1) := by
        apply LinearMap.ext; intro v
        have hv : v = ∑ j : Fin D.d, v j • Pi.single j (1 : K) := by
          ext s; rw [Finset.sum_apply]; simp [Pi.single_apply]
        conv_lhs => rw [hv]
        conv_rhs => rw [hv]
        simp only [map_sum, map_smul]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; ext i
        change (if i.1 = 0 then (G.eF ⟨lam0⟩) ^ r else 1) * (Pi.single j (1 : K) : V) i =
          Matrix.mulVec (Matrix.diagonal _) (Pi.single j (1 : K) : V) i
        simp [Matrix.mulVec_diagonal]
      rw [hdiag, LinearMap.det_toLin', Matrix.det_diagonal]
      rw [Finset.prod_eq_single ⟨0, by have := G.hd9; omega⟩]
      · simp
      · intro i _ hi
        have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
        simp [hi0]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hLC_det : LinearMap.det LC.toLinearMap = (G.eF ⟨lam0⟩) ^ r := by
      change LinearMap.det ((LB.toLinearMap.comp LDr.toLinearMap).comp LB.symm.toLinearMap) = _
      rw [LinearMap.det_comp, LinearMap.det_comp, hLDr_det]
      have hLB_det : LinearMap.det LB.toLinearMap * LinearMap.det LB.symm.toLinearMap = 1 := by
        rw [← LinearMap.det_comp]; convert LinearMap.det_id; ext v; simp
      calc LinearMap.det LB.toLinearMap * G.eF ⟨lam0⟩ ^ r * LinearMap.det LB.symm.toLinearMap
          = (LinearMap.det LB.toLinearMap * LinearMap.det LB.symm.toLinearMap) * G.eF ⟨lam0⟩ ^ r := by ring
        _ = G.eF ⟨lam0⟩ ^ r := by rw [hLB_det, one_mul]
    have hLCinv_det : LinearMap.det LC.toLinearMap * LinearMap.det LC.symm.toLinearMap = 1 := by
      rw [← LinearMap.det_comp]; convert LinearMap.det_id; ext v; simp
    change LinearMap.det (L.toLinearMap.comp LC.symm.toLinearMap) = 1
    rw [LinearMap.det_comp, hdet_L, ← hLC_det, hLCinv_det]
  have hLS_B : ∀ x y, B (LS x) (LS y) = B x y := fun x y => by
    change B (L (LC.symm x)) (L (LC.symm y)) = B x y
    dsimp only [B]; rw [hL_B]
    have h1 := hLC_B (LC.symm x) (LC.symm y)
    simpa [LC, B] using h1.symm
  have hgLS_SUV : LS.toEquiv ∈ SUV K V B := by
    refine ⟨⟨LS, rfl, hLS_B⟩, ?_⟩
    change LS.toEquiv ∈ SLV K V
    exact ⟨LS, Units.ext (by rw [LinearEquiv.coe_det, Units.val_one]; exact hLS_det), rfl⟩
  have hSUV_GL : SUV K V B ≤ GammaL K V := fun _ hg => GLV_le_GammaL K V (SLV_le_GLV K V hg.2)
  have hLS_perm : LS.toEquiv = g_sc * gC⁻¹ := by
    rw [hgC_eq_comp, mul_inv_rev, ← mul_assoc, ← hL_perm]
    rfl
  have hτS_eq : projHom K V ⟨g_sc, hg_sc_GL⟩ * (projHom K V ⟨gC, hgC_GL⟩)⁻¹ =
      projHom K V ⟨LS.toEquiv, hSUV_GL hgLS_SUV⟩ := by
    rw [← (projHom K V).map_inv, ← (projHom K V).map_mul]
    congr 1; apply Subtype.ext; exact hLS_perm.symm
  rw [hτS_eq, PSU, projImage_eq_map]
  · exact ⟨⟨LS.toEquiv, hSUV_GL hgLS_SUV⟩, hgLS_SUV, rfl⟩
  · exact hSUV_GL

lemma g4CosetsM?_su {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime] (hk : D.kind = .su) :
    let K := GaloisField D.p D.e
    let V := Fin D.d → K
    ∀ σ : K ≃+* K, (∀ x : Fin D.q, σ (G.eF ⟨x⟩) = G.eF ⟨D.frob x⟩) →
      let B := hermFormOfMat σ (fun x => G.eF ⟨x⟩) D.formMat
      ∃ cosetsM : List (Perm (Fin M)),
        g4CosetsM? D G.hMleN = some cosetsM ∧
        cosetsM.length ≤ 8 * M * M ∧
        (∀ σm ∈ cosetsM, σm ∈ pullbackS G (PGammaU K V B)) ∧
        (∀ τ ∈ PGammaU K V B, ∃ σm ∈ cosetsM, ∃ τc ∈ PGammaU K V B,
          MatchesOnS G τc σm ∧ τ * τc⁻¹ ∈ PSU K V B) := by
  dsimp only
  intro σ hσ_ρ
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let eF : FFCarrier D.q D.ops ≃+* GaloisField D.p D.e := G.eF
  let K := GaloisField D.p D.e
  letI : Fintype K := Fintype.ofFinite K
  let V := Fin D.d → K
  let ρ : Fin D.q → K := fun x => eF ⟨x⟩
  let B := hermFormOfMat σ ρ D.formMat
  haveI : Nontrivial V := g4_nontrivial_V G
  have hspec := G.hKindSpec; rw [hk] at hspec; dsimp only at hspec
  rcases hspec with ⟨f, hf, hf1, hq0_eq, _, σ₀, hσ0_inv, hσ0_ne, hσ0_ρ, hBherm0, hSing_iff0, _, _⟩
  have hσ_eq0 : σ = σ₀ := g4_su_sigma_eq G hσ_ρ hσ0_ρ
  subst hσ_eq0
  have hσ_q0 : ∀ x : K, σ x = x ^ D.q0 := fun x => by
    rw [g4_su_sigma_is_q0_data hf hf1 σ hσ0_inv hσ0_ne x, hq0_eq]
  obtain ⟨E, hE_eq⟩ := buildUnitaryBasis?_complete G hk
  have hE_ver : verifyUnitaryBasisB D.ops D.frob D.d D.formMat E = true := by
    unfold buildUnitaryBasis? at hE_eq; dsimp only at hE_eq; split_ifs at hE_eq with h
    exact Option.some.inj hE_eq ▸ h
  obtain ⟨hElen, hELI, hEGram⟩ := verifyUnitaryBasisB_sound G.hOps D.frob G.eF σ hσ0_ρ D.formMat E hE_ver
  let Bmat := ffColsMat D.ops E
  obtain ⟨Binv, hBinv_eq⟩ := ffColsMat_invert_complete G.hOps G.eF E hElen hELI
  obtain ⟨hBBinv, hBinvB⟩ := ffInvertMat?_sound G.hOps G.eF Bmat Binv hBinv_eq
  let LB : V ≃ₗ[K] V := linEquivOfFFMat G.hOps G.eF Bmat Binv hBBinv hBinvB
  have hLB_entry : ∀ (u : V) i, LB u i = ∑ m : Fin D.d, G.eF ⟨Bmat i m⟩ * u m := fun _ _ => rfl
  have hLBinv : ∀ v : Fin D.d → Fin D.q, (fun i => G.eF ⟨ffMatMulVec D.ops Binv v i⟩) = LB.symm (fun i => G.eF ⟨v i⟩) :=
    fun v => by ext i; exact ffMatMulVec_eq G.hOps G.eF Binv v i
  have hLB_std : ∀ j : Fin D.d, LB (Pi.single j (1 : K)) = fun r => ρ ((E.getD j.1 (fun _ => D.ops.zero)) r) := fun j => by
    ext r; change (∑ k : Fin D.d, eF ⟨Bmat r k⟩ * ((Pi.single j (1 : K) : Fin D.d → K) k)) = _
    simp only [Bmat, ffColsMat, ρ, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hB_LB : ∀ x y : V, B (LB x) (LB y) = ∑ i : Fin D.d, σ (x i) * y i :=
    fun x y => g4_su_herm_form_basis G.hOps G.eF σ B E LB hLB_std hEGram hBherm0 x y
  obtain ⟨hlam_nz, hlam_norm, hlam_ord, hlam_gen⟩ :=
    g4_su_norm_one_gen_data hf hf1 G.hq hq0_eq.symm G.hOps G.eF σ hσ_q0
  have hS_gam : ∀ τ ∈ PGammaU K V B, ∀ s : Fin M, ∃ t : Fin M,
      τ (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) = G.ιPG ⟨t.1, Nat.lt_of_lt_of_le t.2 G.hMleN⟩ := fun τ hτ s => by
    obtain ⟨g, hgGam, hτ_act⟩ := hτ
    rcases hgGam with ⟨hgGL, τ_g, c, hc0, _, hBg⟩
    let s0 : ℙ K V := G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩
    obtain ⟨hv', hmk⟩ := hτ_act s0.rep s0.rep_ne_zero
    have hs0_mk : Projectivization.mk K s0.rep s0.rep_ne_zero = s0 := Projectivization.mk_rep s0
    rw [hs0_mk] at hmk
    obtain ⟨P, hP⟩ := G.ιPG.surjective (Projectivization.mk K (g s0.rep) hv')
    obtain ⟨α, hα⟩ := (Projectivization.mk_eq_mk_iff K _ _ (G.ιPG P).rep_ne_zero hv').1
      ((Projectivization.mk_rep (G.ιPG P)).trans hP)
    have hBs0 : B s0.rep s0.rep = 0 := (hSing_iff0 _).2 s.2
    have hB_left_smul : ∀ (a : K) u v, B (a • u) v = σ a * B u v := fun a u v => by
      dsimp only [B]; rw [hBherm0.2.2.1 (a • u) v, hBherm0.2.1 a v u, map_mul, ← hBherm0.2.2.1 u v]
    have hBP0 : B (G.ιPG P).rep (G.ιPG P).rep = 0 := by
      dsimp only [B, ρ] at hBs0 ⊢
      rw [← hα, Units.smul_def, hBherm0.2.1]
      change (α : K) * B ((α : K) • g s0.rep) (g s0.rep) = 0
      rw [hB_left_smul]
      change (α : K) * (σ (α : K) * B (g s0.rep) (g s0.rep)) = 0
      rw [hBg]; dsimp only [B] at hBs0 ⊢
      rw [hBs0, map_zero, mul_zero, mul_zero, mul_zero]
    exact ⟨⟨P.1, (hSing_iff0 P).1 hBP0⟩, by rw [hmk, ← hP]⟩
  let lam0 := ffNormOneGen D.q D.q0 D.ops
  have hitem_ok := fun r k => g4CosetsM?_su_item G σ Bmat Binv LB hLB_entry hLBinv hB_LB hS_gam hlam_nz hlam_norm r k
  have h_ex_σ : ∀ r k : ℕ, ∃ σm : Perm (Fin M),
      ffFrobSemilinActionM? D G.hMleN (ffMatMul D.ops Bmat (ffDiagMat D.ops fun i : Fin D.d =>
        if i.1 == 0 then D.ops.pow lam0 r else D.ops.one)) Binv k = some σm :=
    fun r k => let ⟨_, _, σm, h, _⟩ := hitem_ok r k; ⟨σm, h⟩
  have hmapM : ∀ l : List (ℕ × ℕ),
      ∃ cosets : List (Perm (Fin M)),
        (l.map fun rk => (ffMatMul D.ops Bmat (ffDiagMat D.ops fun i : Fin D.d =>
          if i.1 == 0 then D.ops.pow lam0 rk.1 else D.ops.one), rk.2)).mapM
          (fun ak => ffFrobSemilinActionM? D G.hMleN ak.1 Binv ak.2) = some cosets ∧
        cosets.length = l.length ∧
        (∀ σm ∈ cosets, ∃ rk ∈ l, ffFrobSemilinActionM? D G.hMleN
          (ffMatMul D.ops Bmat (ffDiagMat D.ops fun i : Fin D.d =>
            if i.1 == 0 then D.ops.pow lam0 rk.1 else D.ops.one)) Binv rk.2 = some σm) ∧
        (∀ rk ∈ l, ∃ σm ∈ cosets, ffFrobSemilinActionM? D G.hMleN
          (ffMatMul D.ops Bmat (ffDiagMat D.ops fun i : Fin D.d =>
            if i.1 == 0 then D.ops.pow lam0 rk.1 else D.ops.one)) Binv rk.2 = some σm) := by
    intro l; induction l with
    | nil => refine ⟨[], rfl, rfl, ?_, ?_⟩ <;> intro _ h <;> cases h
    | cons rk t ih =>
      obtain ⟨σ0, hσ0⟩ := h_ex_σ rk.1 rk.2
      obtain ⟨cs, hcs, hlen, hf_c, hb_c⟩ := ih
      refine ⟨σ0 :: cs, ?_, by simp [hlen], ?_, ?_⟩
      · rw [List.map_cons, List.mapM_cons, hσ0, hcs]; rfl
      · intro x hx; rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨rk, List.mem_cons_self, hσ0⟩
        · obtain ⟨q, hqt, hq⟩ := hf_c x hx; exact ⟨q, List.mem_cons_of_mem _ hqt, hq⟩
      · intro q hq; rcases List.mem_cons.1 hq with rfl | hq
        · exact ⟨σ0, List.mem_cons_self, hσ0⟩
        · obtain ⟨σ', hσ', hm'⟩ := hb_c q hq; exact ⟨σ', List.mem_cons_of_mem _ hσ', hm'⟩
  let pairs := (List.range (D.q0 + 1)).flatMap fun r => (List.range D.e).map fun k => (r, k)
  obtain ⟨cosetsM, hcos_eq, hlen_cos, hf_cos, hb_cos⟩ := hmapM pairs
  have hdef : g4CosetsM? D G.hMleN = some cosetsM := by
    unfold g4CosetsM?; rw [hk]; dsimp only; unfold g4CosetsSU?; dsimp only
    rw [hE_eq]; dsimp only; rw [hBinv_eq]; dsimp only
    have hmap_eq : (pairs.map fun rk => (ffMatMul D.ops Bmat (ffDiagMat D.ops fun i : Fin D.d =>
          if i.1 == 0 then D.ops.pow lam0 rk.1 else D.ops.one), rk.2)) =
        (List.range (D.q0 + 1)).flatMap (fun r => (List.range D.e).map fun k =>
          (ffMatMul D.ops (ffColsMat D.ops E) (ffDiagMat D.ops fun i : Fin D.d =>
            if i.1 == 0 then D.ops.pow (ffNormOneGen D.q D.q0 D.ops) r else D.ops.one), k)) := by
      simp only [pairs, List.map_flatMap, List.map_map]; rfl
    rw [← hmap_eq, hcos_eq]
  refine ⟨cosetsM, hdef, ?_, ?_, ?_⟩
  · have hqM := g4_q_lt_M G
    have hp2 : 2 ≤ D.p := G.hp.out.two_le
    have hq0_ge2 : 2 ≤ D.q0 := by rw [hq0_eq]; exact hp2.trans (Nat.le_self_pow (by omega) D.p)
    have hq_sq : D.q = D.q0 * D.q0 := by rw [← G.hq, hq0_eq, hf, two_mul, pow_add]
    have hq0_le_q : D.q0 + 1 ≤ D.q := by rw [hq_sq]; nlinarith
    have he_le_q : D.e ≤ D.q := by
      calc D.e ≤ 2 ^ D.e := Nat.le_of_lt Nat.lt_two_pow_self
        _ ≤ D.p ^ D.e := Nat.pow_le_pow_left hp2 D.e
        _ = D.q := G.hq
    have hpairs_len : pairs.length = (D.q0 + 1) * D.e := by
      have : ∀ l : List ℕ, (l.flatMap fun r => (List.range D.e).map fun k => (r, k)).length = l.length * D.e := fun l => by
        induction l with
        | nil => simp
        | cons x xs ih => rw [List.flatMap_cons, List.length_append, List.length_map, List.length_range, ih, List.length_cons, Nat.add_one_mul]; omega
      rw [show pairs = (List.range (D.q0 + 1)).flatMap fun r => (List.range D.e).map fun k => (r, k) from rfl, this, List.length_range]
    rw [hlen_cos, hpairs_len]
    calc (D.q0 + 1) * D.e ≤ D.q * D.q := Nat.mul_le_mul hq0_le_q he_le_q
      _ ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ 8 * M * M := by nlinarith
  · intro σm hσm
    obtain ⟨rk, _, hrk⟩ := hf_cos σm hσm
    obtain ⟨gC, hgC_GL, σm', hσm', hm, hmem_PG, _⟩ := hitem_ok rk.1 rk.2
    rw [← Option.some.inj (hrk.symm.trans hσm')] at hm
    exact ⟨_, hmem_PG, hm⟩
  · intro τ hτ
    rcases hτ with ⟨g, hgGam, hτ_act⟩
    have hgGL := hgGam.1
    have hτ_eq : τ = projHom K V ⟨g, hgGL⟩ := by
      ext P; induction P using Projectivization.ind with
      | h v hv =>
        obtain ⟨hv', hmk⟩ := hτ_act v hv
        rw [hmk]; exact (projPerm_mk ⟨g, hgGL⟩ v hv hv').symm
    rcases hgGam with ⟨_, τ_g, c, hc0, hsmul, hBg⟩
    have hadd := GammaL_add K V hgGL
    have hc_fix : σ c = c := by
      let e0 : V := LB (Pi.single ⟨0, by have := G.hd9; omega⟩ (1 : K))
      have he0 : B e0 e0 = 1 := by
        dsimp only [e0]; rw [hB_LB]
        rw [Finset.sum_eq_single ⟨0, by have := G.hd9; omega⟩]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h1 : B (g e0) (g e0) = c := by dsimp only [B]; rw [hBg e0 e0]; dsimp only [B] at he0; rw [he0, map_one, mul_one]
      have h2 := hBherm0.2.2.1 (g e0) (g e0)
      change B (g e0) (g e0) = σ (B (g e0) (g e0)) at h2
      rw [h1] at h2; exact h2.symm
    obtain ⟨a, ha⟩ := g4_su_norm_surj_data hf hf1 G.hq hq0_eq.symm G.hOps G.eF σ hσ_q0 c hc0 hc_fix
    obtain ⟨k, hk_lt, hτk⟩ := ringAut_eq_frobPow_lt D.p D.e G.he τ_g
    let σ_k := frobPowRingAut K D.p k
    have hτk' : ∀ z, τ_g z = σ_k z := fun z => (hτk z).trans (frobPowRingAut_apply K D.p k z).symm
    let g_sc : Perm V :=
      { toFun := fun v => (a⁻¹ : Kˣ) • g v
        invFun := fun v => g⁻¹ ((a : Kˣ) • v)
        left_inv := fun v => by
          change g.symm ((a : Kˣ) • ((a⁻¹ : Kˣ) • g v)) = v
          rw [smul_smul, mul_inv_cancel, one_smul]; exact g.symm_apply_apply v
        right_inv := fun v => by
          change (a⁻¹ : Kˣ) • g (g.symm ((a : Kˣ) • v)) = v
          rw [g.apply_symm_apply, smul_smul, inv_mul_cancel, one_smul] }
    let hg_sc_GL : g_sc ∈ GammaL K V :=
      ⟨τ_g, fun u v => by
        change (a⁻¹ : Kˣ) • g (u + v) = (a⁻¹ : Kˣ) • g u + (a⁻¹ : Kˣ) • g v
        rw [hadd, smul_add], fun r v => by
        change (a⁻¹ : Kˣ) • g (r • v) = τ_g r • ((a⁻¹ : Kˣ) • g v)
        rw [hsmul, smul_comm]⟩
    have hg_sc_eq : projHom K V ⟨g, hgGL⟩ = projHom K V ⟨g_sc, hg_sc_GL⟩ := by
      ext P; induction P using Projectivization.ind with
      | h v hv =>
        have hgv : g v ≠ 0 := fun h0 => hv (g.injective (h0.trans (GammaL_map_zero K V hgGL).symm))
        have hgsv : g_sc v ≠ 0 := fun h0 => hgv (by
          change (a⁻¹ : Kˣ) • g v = 0 at h0
          rw [Units.smul_def] at h0
          exact (smul_eq_zero.1 h0).resolve_left a⁻¹.ne_zero)
        change projPerm ⟨g, hgGL⟩ _ = projPerm ⟨g_sc, hg_sc_GL⟩ _
        rw [projPerm_mk ⟨g, hgGL⟩ v hv hgv, projPerm_mk ⟨g_sc, hg_sc_GL⟩ v hv hgsv]
        exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨a, by
          change (a : Kˣ) • ((a⁻¹ : Kˣ) • g v) = g v
          rw [smul_smul, mul_inv_cancel, one_smul]⟩
    let gF : Perm V :=
      { toFun := fun v => LB (fun i => σ_k (LB.symm v i))
        invFun := fun w => LB (fun i => σ_k.symm (LB.symm w i))
        left_inv := fun v => by
          change LB (fun i => σ_k.symm (LB.symm (LB (fun j => σ_k (LB.symm v j))) i)) = v
          simp_rw [LB.symm_apply_apply, RingEquiv.symm_apply_apply]
          exact LB.apply_symm_apply v
        right_inv := fun w => by
          change LB (fun i => σ_k (LB.symm (LB (fun j => σ_k.symm (LB.symm w j))) i)) = w
          simp_rw [LB.symm_apply_apply, RingEquiv.apply_symm_apply]
          exact LB.apply_symm_apply w }
    have hgF_add : ∀ x y, gF (x + y) = gF x + gF y := fun x y => by
      change LB (fun i => σ_k (LB.symm (x + y) i)) = LB (fun i => σ_k (LB.symm x i)) + LB (fun i => σ_k (LB.symm y i))
      rw [← LB.map_add]; congr 1; ext i; rw [LB.symm.map_add, Pi.add_apply, map_add]; rfl
    have hgF_smul : ∀ (r : K) x, gF (r • x) = σ_k r • gF x := fun r x => by
      change LB (fun i => σ_k (LB.symm (r • x) i)) = σ_k r • LB (fun i => σ_k (LB.symm x i))
      rw [← LB.map_smul]; congr 1; ext i; rw [LB.symm.map_smul, Pi.smul_apply, smul_eq_mul, map_mul]; rfl
    have hgF_B : ∀ x y, B (gF x) (gF y) = σ_k (B x y) := fun x y => by
      change B (LB (fun i => σ_k (LB.symm x i))) (LB (fun i => σ_k (LB.symm y i))) = σ_k (B x y)
      rw [hB_LB]
      have hBx := hB_LB (LB.symm x) (LB.symm y)
      rw [LB.apply_symm_apply x, LB.apply_symm_apply y] at hBx
      rw [hBx, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcomm : σ (σ_k (LB.symm x i)) = σ_k (σ (LB.symm x i)) := RingEquiv.congr_fun (ringAut_mul_comm σ σ_k) _
      rw [hcomm, map_mul]
    let gL_perm : Perm V := g_sc * gF⁻¹
    have hgFinv_add : ∀ x y, gF⁻¹ (x + y) = gF⁻¹ x + gF⁻¹ y := fun x y =>
      gF.injective (by rw [perm_apply_inv_self, hgF_add, perm_apply_inv_self, perm_apply_inv_self])
    have hgFinv_smul : ∀ (r : K) x, gF⁻¹ (r • x) = σ_k.symm r • gF⁻¹ x := fun r x =>
      gF.injective (by rw [perm_apply_inv_self, hgF_smul, perm_apply_inv_self, RingEquiv.apply_symm_apply])
    let L : V ≃ₗ[K] V :=
      { toEquiv := gL_perm
        map_add' := fun x y => by
          change g_sc (gF⁻¹ (x + y)) = g_sc (gF⁻¹ x) + g_sc (gF⁻¹ y)
          rw [hgFinv_add]; simp [g_sc, hadd, smul_add]
        map_smul' := fun r x => by
          change g_sc (gF⁻¹ (r • x)) = r • g_sc (gF⁻¹ x)
          rw [hgFinv_smul]
          change (a⁻¹ : Kˣ) • g (σ_k.symm r • gF⁻¹ x) = r • ((a⁻¹ : Kˣ) • g (gF⁻¹ x))
          rw [hsmul, smul_comm, hτk', RingEquiv.apply_symm_apply] }
    have hL_B : ∀ x y, B (L x) (L y) = B x y := fun x y => by
      change B ((a⁻¹ : Kˣ) • g (gF⁻¹ x)) ((a⁻¹ : Kˣ) • g (gF⁻¹ y)) = B x y
      have hB_left_smul : ∀ (s : K) u v, B (s • u) v = σ s * B u v := fun s u v => by
        dsimp only [B]; rw [hBherm0.2.2.1 (s • u) v, hBherm0.2.1 s v u, map_mul, ← hBherm0.2.2.1 u v]
      dsimp only [B]
      rw [Units.smul_def, Units.smul_def, hBherm0.2.1]
      change ((a⁻¹ : Kˣ) : K) * B (((a⁻¹ : Kˣ) : K) • g (gF⁻¹ x)) (g (gF⁻¹ y)) = _
      rw [hB_left_smul]; dsimp only [B]; rw [hBg]
      have hBxy : B x y = B (gF (gF⁻¹ x)) (gF (gF⁻¹ y)) := by
        rw [perm_apply_inv_self, perm_apply_inv_self]
      change ((a⁻¹ : Kˣ) : K) * (σ ((a⁻¹ : Kˣ) : K) * (c * τ_g (B (gF⁻¹ x) (gF⁻¹ y)))) = B x y
      rw [hBxy, hgF_B, ← hτk']
      have ha' : σ ((a⁻¹ : Kˣ) : K) * ((a⁻¹ : Kˣ) : K) * c = 1 := by
        rw [Units.val_inv_eq_inv_val, map_inv₀]
        have hsa : σ (a : K) ≠ 0 := (map_ne_zero σ).2 a.ne_zero
        field_simp [a.ne_zero, hsa]
        exact ha.symm.trans (mul_comm (a : K) (σ (a : K)))
      calc ((a⁻¹ : Kˣ) : K) * (σ ((a⁻¹ : Kˣ) : K) * (c * τ_g (B (gF⁻¹ x) (gF⁻¹ y))))
          = (σ ((a⁻¹ : Kˣ) : K) * ((a⁻¹ : Kˣ) : K) * c) * τ_g (B (gF⁻¹ x) (gF⁻¹ y)) := by ring
        _ = 1 * τ_g (B (gF⁻¹ x) (gF⁻¹ y)) := by rw [ha']
        _ = τ_g (B (gF⁻¹ x) (gF⁻¹ y)) := one_mul _
    obtain ⟨r, hr_lt, hdet_L⟩ := g4CosetsM?_su_cover_det G σ LB hB_LB hlam_nz hlam_ord hlam_gen L hL_B
    obtain ⟨gC, hgC_GL, σm, hσm, hmC, hC_PG, _, _, _, hgC_eq⟩ := hitem_ok r k
    have hrk_mem : (r, k) ∈ pairs :=
      List.mem_flatMap.2 ⟨r, List.mem_range.2 hr_lt, List.mem_map.2 ⟨k, List.mem_range.2 hk_lt, rfl⟩⟩
    obtain ⟨σc, hσc_mem, hσc_act⟩ := hb_cos (r, k) hrk_mem
    rw [Option.some.inj (hσm.symm.trans hσc_act)] at hmC
    refine ⟨σc, hσc_mem, projHom K V ⟨gC, hgC_GL⟩, hC_PG, hmC, ?_⟩
    rw [hτ_eq, hg_sc_eq]
    exact g4CosetsM?_su_cover_psu G σ LB hB_LB hlam_nz hlam_norm k r g_sc hg_sc_GL gF
      (fun _ => rfl) L rfl hL_B hdet_L gC hgC_GL hgC_eq

end

end GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer
