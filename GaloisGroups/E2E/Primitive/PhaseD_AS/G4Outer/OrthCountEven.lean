import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.OrthCountEvenAux

/-!
# Even-Dimensional Odd-`q` Orthogonal Counting (`PhaseD_AS.G4Outer.OrthCountEven`)

Exact projective non-singular class counts (`N_+`, `N_-`, `N_\pm \cap w^\perp`) and reflection
sign parities on `N_+`, `N_-`, and `\mathbb{P} K V` for `O^\varepsilon_{2m_0}(q)` (`q` odd, `2m_0 \ge 10`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer

open Equiv Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.PhaseC_HA
open GaloisGroups.E2E.Primitive.PhaseB_PA_Classical
open scoped LinearAlgebra.Projectivization

noncomputable section

section EvenDimCounts

set_option maxHeartbeats 600000 in
open Classical in
/-- Exact counts for `N_+ = {P | Q P ≠ 0 ∧ IsSquare (Q P)}`, `N_- = {P | Q P ≠ 0 ∧ ¬ IsSquare (Q P)}`,
and intersections with `wVec c^⊥` (`c ∈ {1, pK}`) for even-dimensional odd-`q` orthogonal forms
`O^ε_{2m₀}(q)` (`m₀ ≥ 5`), plus sign-parity witnesses for `PGO / PΩ` separation. -/
theorem evenDim_witt_NPlus_NMinus_counts {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (hp2 : D.p ≠ 2) (hd_even : D.d % 2 = 0)
    {hyp aniso : List (Fin D.d → Fin D.q)}
    (hv : verifyOrthWittB D.ops D.p D.d D.formMat hyp aniso = true)
    (LB : let _ : Fact D.p.Prime := G.hp
      (Fin D.d → GaloisField D.p D.e) ≃ₗ[GaloisField D.p D.e] (Fin D.d → GaloisField D.p D.e))
    (hLB_std : let _ : Fact D.p.Prime := G.hp
      ∀ i : Fin D.d, LB (Pi.single i 1) =
        fun r => G.eF ⟨((hyp ++ aniso).getD i.1 (fun _ => D.ops.zero)) r⟩)
    (pK_q : Fin D.q)
    (hpK_nsq : letI : Fact D.p.Prime := G.hp; letI := D.ops.toField G.hOps; ¬ IsSquare (G.eF ⟨pK_q⟩))
    (hpK_nz : letI : Fact D.p.Prime := G.hp; letI := D.ops.toField G.hOps; G.eF ⟨pK_q⟩ ≠ 0) :
    letI : Fact D.p.Prime := G.hp
    letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
    let K := GaloisField D.p D.e
    letI : Fintype K := Fintype.ofFinite K
    let V := Fin D.d → K
    letI : Fintype V := Fintype.ofFinite V
    letI : Fintype (ℙ K V) := Fintype.ofFinite _
    letI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by have := G.hd9; omega⟩)⟩⟩
    let Q := quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
    let m₀ := D.d / 2
    let q := Fintype.card K
    let pK : K := G.eF ⟨pK_q⟩
    let ε : ℤ := if aniso.length = 0 then 1 else -1
    let NPlus := Finset.univ.filter (fun P : ℙ K V => Q P.rep ≠ 0 ∧ IsSquare (Q P.rep))
    let NMinus := Finset.univ.filter (fun P : ℙ K V => Q P.rep ≠ 0 ∧ ¬ IsSquare (Q P.rep))
    (aniso.length = 0 ∨ aniso.length = 2) ∧
    5 ≤ m₀ ∧ (q % 4 = 1 ∨ q % 4 = 3) ∧
    (2 * (NPlus.card : ℤ) = (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ m₀ - ε)) ∧
    (2 * (NMinus.card : ℤ) = (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ m₀ - ε)) ∧
    0 < NPlus.card ∧ 0 < NMinus.card ∧ Disjoint NPlus NMinus ∧
    (∃ (w₁ w₂ : V) (hw₁ : Q w₁ ≠ 0) (hw₂ : Q w₂ ≠ 0),
      ((negReflEquiv Q w₁ hw₁).toEquiv ∈ GOV K V Q ∧ (negReflEquiv Q w₁ hw₁).toEquiv ∉ SOV K V Q) ∧
      ((negReflEquiv Q w₂ hw₂).toEquiv ∈ GOV K V Q ∧ (negReflEquiv Q w₂ hw₂).toEquiv ∉ SOV K V Q) ∧
      (projHom K V ⟨(reflEquiv Q w₁ hw₁).toEquiv, reflEquiv_mem_GammaL Q w₁ hw₁⟩ ≠
        projHom K V ⟨(reflEquiv Q w₂ hw₂).toEquiv, reflEquiv_mem_GammaL Q w₂ hw₂⟩) ∧
      (∀ P : ℙ K V,
        (P ∈ NPlus → projHom K V ⟨(reflEquiv Q w₁ hw₁).toEquiv, reflEquiv_mem_GammaL Q w₁ hw₁⟩ P ∈ NPlus) ∧
        (P ∈ NMinus → projHom K V ⟨(reflEquiv Q w₁ hw₁).toEquiv, reflEquiv_mem_GammaL Q w₁ hw₁⟩ P ∈ NMinus) ∧
        (P ∈ NPlus → projHom K V ⟨(reflEquiv Q w₂ hw₂).toEquiv, reflEquiv_mem_GammaL Q w₂ hw₂⟩ P ∈ NPlus) ∧
        (P ∈ NMinus → projHom K V ⟨(reflEquiv Q w₂ hw₂).toEquiv, reflEquiv_mem_GammaL Q w₂ hw₂⟩ P ∈ NMinus)) ∧
      ((aniso.length = 0 ∧ (m₀ % 2 = 0 ∨ q % 4 = 1)) ∨
        (aniso.length = 2 ∧ m₀ % 2 = 1 ∧ q % 4 = 3) →
        ∀ (σ₁P : Equiv.Perm {P : ℙ K V // P ∈ NPlus})
          (σ₁M : Equiv.Perm {P : ℙ K V // P ∈ NMinus})
          (σ₂P : Equiv.Perm {P : ℙ K V // P ∈ NPlus})
          (σ₂M : Equiv.Perm {P : ℙ K V // P ∈ NMinus}),
          (∀ P, (σ₁P P).1 = projHom K V ⟨(reflEquiv Q w₁ hw₁).toEquiv, reflEquiv_mem_GammaL Q w₁ hw₁⟩ P.1) →
          (∀ P, (σ₁M P).1 = projHom K V ⟨(reflEquiv Q w₁ hw₁).toEquiv, reflEquiv_mem_GammaL Q w₁ hw₁⟩ P.1) →
          (∀ P, (σ₂P P).1 = projHom K V ⟨(reflEquiv Q w₂ hw₂).toEquiv, reflEquiv_mem_GammaL Q w₂ hw₂⟩ P.1) →
          (∀ P, (σ₂M P).1 = projHom K V ⟨(reflEquiv Q w₂ hw₂).toEquiv, reflEquiv_mem_GammaL Q w₂ hw₂⟩ P.1) →
          Equiv.Perm.sign σ₁P * Equiv.Perm.sign σ₁M = -1 ∧
          Equiv.Perm.sign σ₂P * Equiv.Perm.sign σ₂M = -1 ∧
          Equiv.Perm.sign σ₁P ≠ Equiv.Perm.sign σ₂P) ∧
      (q % 4 = 3 →
        Equiv.Perm.sign (projHom K V ⟨(reflEquiv Q w₁ hw₁).toEquiv, reflEquiv_mem_GammaL Q w₁ hw₁⟩) = -1) ∧
      (Q w₁ = 1 ∧
        2 * ((Finset.univ.filter (fun P : ℙ K V => P ∈ NMinus ∧
          QuadraticMap.polarBilin Q P.rep w₁ = 0)).card : ℤ) =
          (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ (m₀ - 1) + ε * ((if IsSquare (-pK) then (2 : ℤ) else 0) - 1)))) := by
  classical
  letI : Fact D.p.Prime := G.hp
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let K := GaloisField D.p D.e
  letI : Fintype K := Fintype.ofFinite K
  let V := Fin D.d → K
  letI : Fintype V := Fintype.ofFinite V
  letI : Fintype (ℙ K V) := Fintype.ofFinite _
  let Q := quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
  let B := QuadraticMap.polarBilin Q
  let m₀ := D.d / 2
  let q := Fintype.card K
  let pK : K := G.eF ⟨pK_q⟩
  have h2K : (2 : K) ≠ 0 := by
    intro h0
    have hdvd : D.p ∣ 2 := (CharP.cast_eq_zero_iff K D.p 2).1 (by simpa using h0)
    have hp := G.hp.out
    rcases (Nat.Prime.eq_one_or_self_of_dvd (by norm_num) D.p hdvd) with h1 | h2
    · exact hp.ne_one h1
    · exact hp2 h2
  have hq_ge : 3 ≤ q := by
    have hcard : q = D.p ^ D.e := by
      dsimp [q, K]; rw [Fintype.card_eq_nat_card, GaloisField.card D.p D.e (by have := G.he; omega)]
    have hp3 : 3 ≤ D.p := by have := G.hp.out.two_le; omega
    calc 3 ≤ D.p := hp3
      _ = D.p ^ 1 := (pow_one D.p).symm
      _ ≤ D.p ^ D.e := Nat.pow_le_pow_right (by omega) G.he
      _ = q := hcard.symm
  have hq_mod : q % 4 = 1 ∨ q % 4 = 3 := by
    have hcardU : Fintype.card Kˣ = q - 1 := by simp only [q, Fintype.card_units]
    have hneg_ne : (-1 : Kˣ) ≠ 1 := fun h => h2K (by
      have := congrArg Units.val h; simp only [Units.val_neg, Units.val_one] at this; linear_combination -this)
    have hord : orderOf (-1 : Kˣ) = 2 := orderOf_eq_prime (by ext; simp) hneg_ne
    have h2dvd : 2 ∣ q - 1 := by rw [← hcardU, ← hord]; exact orderOf_dvd_card
    omega
  obtain ⟨heven, han_le, hlen, _, _, _, _, haniso⟩ :=
    verifyOrthWittB_sound G.hOps G.eF D.formMat hyp aniso hv
  obtain ⟨hm, hQ_form, hB_form⟩ := g4Orth_basis_form G.hOps G.eF D.formMat hyp aniso hv LB hLB_std
  let m := hyp.length / 2
  change hyp.length = 2 * m at hm
  have hd9 := G.hd9
  have hd_ge10 : 10 ≤ D.d := by omega
  have hm0_eq : D.d = 2 * m₀ := by omega
  have hm0_ge5 : 5 ≤ m₀ := by omega
  have hlen_add : hyp.length + aniso.length = D.d := by simpa [List.length_append] using hlen
  have han_cases : aniso.length = 0 ∨ aniso.length = 2 := by omega
  haveI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  let ε : ℤ := if aniso.length = 0 then 1 else -1
  let NPlus := Finset.univ.filter (fun P : ℙ K V => Q P.rep ≠ 0 ∧ IsSquare (Q P.rep))
  let NMinus := Finset.univ.filter (fun P : ℙ K V => Q P.rep ≠ 0 ∧ ¬ IsSquare (Q P.rep))
  have hdisj : Disjoint NPlus NMinus := Finset.disjoint_left.2 fun P h1 h2 =>
    (Finset.mem_filter.1 h2).2.2 (Finset.mem_filter.1 h1).2.2
  have hQ_pres : ∀ (w : V) (hw : Q w ≠ 0) (P : ℙ K V),
      let P' := projHom K V ⟨(reflEquiv Q w hw).toEquiv, reflEquiv_mem_GammaL Q w hw⟩ P
      (P ∈ NPlus → P' ∈ NPlus) ∧ (P ∈ NMinus → P' ∈ NMinus) := fun w hw P => by
    let P' := projHom K V ⟨(reflEquiv Q w hw).toEquiv, reflEquiv_mem_GammaL Q w hw⟩ P
    have hQeq : ∃ c : Kˣ, Q P'.rep = (c : K) * (c : K) * Q P.rep := by
      have hmk : P' = Projectivization.mk K (reflEquiv Q w hw P.rep)
          ((reflEquiv Q w hw).map_ne_zero_iff.2 P.rep_ne_zero) := by
        dsimp only [P']; conv_lhs => rw [← P.mk_rep]
        change projPerm ⟨(reflEquiv Q w hw).toEquiv, reflEquiv_mem_GammaL Q w hw⟩
          (Projectivization.mk K P.rep P.rep_ne_zero) = _
        exact projPerm_mk _ _ _ _
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _
        ((reflEquiv Q w hw).map_ne_zero_iff.2 P.rep_ne_zero) P'.rep_ne_zero).1
        (hmk.symm.trans P'.mk_rep.symm)
      refine ⟨c⁻¹, ?_⟩
      have hrep_eq : P'.rep = (c⁻¹ : Kˣ) • reflEquiv Q w hw P.rep := by
        rw [← hc, inv_smul_smul]
      rw [hrep_eq, Units.smul_def, QuadraticMap.map_smul Q, reflEquiv_quad, smul_eq_mul]
    obtain ⟨c, hc⟩ := hQeq
    constructor <;> intro hP <;> simp only [NPlus, NMinus, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
    · refine ⟨by rw [hc]; exact mul_ne_zero (mul_ne_zero c.ne_zero c.ne_zero) hP.1, ?_⟩
      obtain ⟨r, hr⟩ := hP.2
      exact ⟨(c : K) * r, by rw [hc, hr]; ring⟩
    · refine ⟨by rw [hc]; exact mul_ne_zero (mul_ne_zero c.ne_zero c.ne_zero) hP.1, ?_⟩
      rintro ⟨r, hr⟩; apply hP.2
      refine ⟨r / (c : K), ?_⟩
      rw [hc] at hr
      rw [div_mul_div_comm, eq_div_iff (mul_ne_zero c.ne_zero c.ne_zero)]
      linear_combination hr
  have hdet_neg : ∀ (w : V) (hw : Q w ≠ 0),
      (negReflEquiv Q w hw).toEquiv ∈ GOV K V Q ∧ (negReflEquiv Q w hw).toEquiv ∉ SOV K V Q :=
    fun w hw => by
      let Lneg : V ≃ₗ[K] V := negReflEquiv Q w hw
      have hGOV : Lneg.toEquiv ∈ GOV K V Q := ⟨Lneg, rfl, fun v => by
        change Q (-reflEquiv Q w hw v) = Q v
        rw [QuadraticMap.map_neg, reflEquiv_quad]⟩
      refine ⟨hGOV, fun hSOV => ?_⟩
      obtain ⟨_, ⟨L', hL'ker, hL'eq⟩⟩ := hSOV
      have hLeq : L' = Lneg := linearToPerm_injective K V hL'eq
      rw [hLeq, SetLike.mem_coe, MonoidHom.mem_ker] at hL'ker
      have hdet1 : (LinearEquiv.det Lneg : K) = 1 := by rw [hL'ker, Units.val_one]
      have hsmul : (Lneg : V →ₗ[K] V) = (-1 : K) • (reflEquiv Q w hw : V →ₗ[K] V) := by
        apply LinearMap.ext; intro v; simp [Lneg, negReflEquiv]
      have hdet2 : (LinearEquiv.det Lneg : K) = -1 := by
        rw [LinearEquiv.coe_det, hsmul, LinearMap.det_smul, reflEquiv_det_neg_one h2K Q w hw,
          Module.finrank_fin_fun, Even.neg_one_pow (Nat.even_iff.2 hd_even)]
        ring
      exact h2K (by linear_combination hdet2 - hdet1)
  have hm_ge4 : 4 ≤ m := by dsimp [m]; omega
  let wVec : K → V := fun c => LB (Pi.single (⟨0, by omega⟩ : Fin D.d) (1 : K) + c • Pi.single (⟨1, by omega⟩ : Fin D.d) (1 : K))
  have hQ_wVec : ∀ c : K, Q (wVec c) = c := fun c => by
    dsimp only [wVec]; rw [hQ_form]
    have hsum1 : (∑ r : Fin m, vecAtOr0 (Pi.single (⟨0, by omega⟩ : Fin D.d) (1 : K) + c • Pi.single (⟨1, by omega⟩ : Fin D.d) (1 : K)) (2 * r.1) *
        vecAtOr0 (Pi.single (⟨0, by omega⟩ : Fin D.d) (1 : K) + c • Pi.single (⟨1, by omega⟩ : Fin D.d) (1 : K)) (2 * r.1 + 1)) = c := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · rw [vecAtOr0_lt _ (by omega), vecAtOr0_lt _ (by omega)]; simp [Fin.ext_iff]
      · intro r _ hr; have hr0 : r.1 ≠ 0 := fun h => hr (Fin.ext h)
        rw [vecAtOr0_lt _ (by omega), vecAtOr0_lt _ (by omega)]
        simp [Fin.ext_iff, show 2 * r.1 ≠ 0 by omega, show 2 * r.1 ≠ 1 by omega]
      · intro h; exact absurd (Finset.mem_univ _) h
    have han0 : orthAnisoQuadB D.p (fun x => G.eF ⟨x⟩) Q aniso
        (vecAtOr0 (Pi.single (⟨0, by omega⟩ : Fin D.d) (1 : K) + c • Pi.single (⟨1, by omega⟩ : Fin D.d) (1 : K)) hyp.length)
        (vecAtOr0 (Pi.single (⟨0, by omega⟩ : Fin D.d) (1 : K) + c • Pi.single (⟨1, by omega⟩ : Fin D.d) (1 : K)) (hyp.length + 1)) = 0 := by
      rcases aniso with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨_, _⟩⟩⟩
      · rfl
      · simp at han_cases
      · simp only [List.length_cons, List.length_nil] at hlen_add
        rw [vecAtOr0_lt _ (by omega), vecAtOr0_lt _ (by omega)]
        dsimp only [orthAnisoQuadB]; rw [ite_eq_right hp2]
        simp [Fin.ext_iff, show hyp.length ≠ 0 by omega, show hyp.length ≠ 1 by omega,
          show hyp.length + 1 ≠ 0 by omega, show hyp.length + 1 ≠ 1 by omega]
      · simp at han_cases
    rw [hsum1, han0, add_zero]
  have hw₁ : Q (wVec 1) ≠ 0 := by rw [hQ_wVec]; exact one_ne_zero
  have hw₂ : Q (wVec pK) ≠ 0 := by rw [hQ_wVec]; exact hpK_nz
  have hP1 : Projectivization.mk K (wVec 1) (fun h => hw₁ (by rw [h, QuadraticMap.map_zero])) ∈ NPlus := by
    simp only [NPlus, Finset.mem_filter, Finset.mem_univ, true_and]
    let P0 := Projectivization.mk K (wVec 1) (fun h => hw₁ (by rw [h, QuadraticMap.map_zero]))
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K (wVec 1) P0.rep _ P0.rep_ne_zero).1 (Projectivization.mk_rep P0).symm
    have hrep_eq : P0.rep = (c⁻¹ : Kˣ) • wVec 1 := by rw [← hc, inv_smul_smul]
    have hrep : Q P0.rep = (c⁻¹ : Kˣ) * (c⁻¹ : Kˣ) * 1 := by
      rw [hrep_eq, Units.smul_def, QuadraticMap.map_smul Q, hQ_wVec, smul_eq_mul]
    exact ⟨by rw [hrep]; exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)) one_ne_zero,
      ⟨((c⁻¹ : Kˣ) : K), by rw [hrep]; ring⟩⟩
  have hP2 : Projectivization.mk K (wVec pK) (fun h => hw₂ (by rw [h, QuadraticMap.map_zero])) ∈ NMinus := by
    simp only [NMinus, Finset.mem_filter, Finset.mem_univ, true_and]
    let P0 := Projectivization.mk K (wVec pK) (fun h => hw₂ (by rw [h, QuadraticMap.map_zero]))
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K (wVec pK) P0.rep _ P0.rep_ne_zero).1 (Projectivization.mk_rep P0).symm
    have hrep_eq : P0.rep = (c⁻¹ : Kˣ) • wVec pK := by rw [← hc, inv_smul_smul]
    have hrep : Q P0.rep = (c⁻¹ : Kˣ) * (c⁻¹ : Kˣ) * pK := by
      rw [hrep_eq, Units.smul_def, QuadraticMap.map_smul Q, hQ_wVec, smul_eq_mul]
    refine ⟨by rw [hrep]; exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)) hpK_nz, ?_⟩
    rintro ⟨r, hr⟩; apply hpK_nsq
    have hcc : ((c : Kˣ) : K) * ((c : Kˣ) : K) * (r * r) = pK := by
      rw [← hr, hrep, Units.val_inv_eq_inv_val]; field_simp [(c : Kˣ).ne_zero]
    exact ⟨(c : K) * r, by linear_combination -hcc⟩
  have hproj_ne : projHom K V ⟨(reflEquiv Q (wVec 1) hw₁).toEquiv, reflEquiv_mem_GammaL Q (wVec 1) hw₁⟩ ≠
      projHom K V ⟨(reflEquiv Q (wVec pK) hw₂).toEquiv, reflEquiv_mem_GammaL Q (wVec pK) hw₂⟩ := by
    intro heq
    let v₀ := LB (Pi.single (⟨0, by omega⟩ : Fin D.d) (1 : K) + Pi.single (⟨2, by omega⟩ : Fin D.d) (1 : K))
    have hv₀_nz : v₀ ≠ 0 := fun h => by
      have h' : LB (Pi.single (⟨0, by omega⟩ : Fin D.d) (1 : K) + Pi.single (⟨2, by omega⟩ : Fin D.d) (1 : K)) = LB 0 := by
        rw [map_zero]; exact h
      have h0 := LB.injective h'
      have h00 := congrFun h0 ⟨0, by omega⟩
      simp only [Pi.add_apply, Pi.single_apply, Pi.zero_apply, Fin.ext_iff,
        show (0 : ℕ) ≠ 2 by omega, ↓reduceIte, add_zero] at h00
      exact one_ne_zero h00
    have hBv₀ : ∀ c : K, B v₀ (wVec c) = c := fun c => by
      dsimp only [v₀, wVec]; rw [hB_form]
      have hsum : (∑ r : Fin m, (vecAtOr0 (Pi.single (⟨0, by omega⟩ : Fin D.d) (1 : K) + Pi.single (⟨2, by omega⟩ : Fin D.d) (1 : K)) (2 * r.1) *
          vecAtOr0 (Pi.single (⟨0, by omega⟩ : Fin D.d) (1 : K) + c • Pi.single (⟨1, by omega⟩ : Fin D.d) (1 : K)) (2 * r.1 + 1) +
          vecAtOr0 (Pi.single (⟨0, by omega⟩ : Fin D.d) (1 : K) + Pi.single (⟨2, by omega⟩ : Fin D.d) (1 : K)) (2 * r.1 + 1) *
          vecAtOr0 (Pi.single (⟨0, by omega⟩ : Fin D.d) (1 : K) + c • Pi.single (⟨1, by omega⟩ : Fin D.d) (1 : K)) (2 * r.1))) = c := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · rw [vecAtOr0_lt _ (by omega), vecAtOr0_lt _ (by omega), vecAtOr0_lt _ (by omega), vecAtOr0_lt _ (by omega)]
          simp [Fin.ext_iff]
        · intro r _ hr; have hr0 : r.1 ≠ 0 := fun h => hr (Fin.ext h)
          rw [vecAtOr0_lt _ (by omega), vecAtOr0_lt _ (by omega), vecAtOr0_lt _ (by omega), vecAtOr0_lt _ (by omega)]
          simp [Fin.ext_iff, show 2 * r.1 ≠ 0 by omega, show 2 * r.1 ≠ 1 by omega]
        · intro h; exact absurd (Finset.mem_univ _) h
      have han0 : orthAnisoBilin D.p (fun x => G.eF ⟨x⟩) Q aniso
          (vecAtOr0 (Pi.single (⟨0, by omega⟩ : Fin D.d) (1 : K) + Pi.single (⟨2, by omega⟩ : Fin D.d) (1 : K)) hyp.length)
          (vecAtOr0 (Pi.single (⟨0, by omega⟩ : Fin D.d) (1 : K) + Pi.single (⟨2, by omega⟩ : Fin D.d) (1 : K)) (hyp.length + 1))
          (vecAtOr0 (Pi.single (⟨0, by omega⟩ : Fin D.d) (1 : K) + c • Pi.single (⟨1, by omega⟩ : Fin D.d) (1 : K)) hyp.length)
          (vecAtOr0 (Pi.single (⟨0, by omega⟩ : Fin D.d) (1 : K) + c • Pi.single (⟨1, by omega⟩ : Fin D.d) (1 : K)) (hyp.length + 1)) = 0 := by
        rcases aniso with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨_, _⟩⟩⟩
        · rfl
        · simp at han_cases
        · simp only [List.length_cons, List.length_nil] at hlen_add
          rw [vecAtOr0_lt _ (by omega), vecAtOr0_lt _ (by omega)]
          dsimp only [orthAnisoBilin]; rw [ite_eq_right hp2]
          simp [Fin.ext_iff, show hyp.length ≠ 0 by omega, show hyp.length ≠ 2 by omega,
            show hyp.length + 1 ≠ 0 by omega, show hyp.length + 1 ≠ 2 by omega]
        · simp at han_cases
      rw [hsum, han0, add_zero]
    have happ := congrArg (· (Projectivization.mk K v₀ hv₀_nz)) heq
    change projPerm ⟨(reflEquiv Q (wVec 1) hw₁).toEquiv, reflEquiv_mem_GammaL Q (wVec 1) hw₁⟩
        (Projectivization.mk K v₀ hv₀_nz) =
      projPerm ⟨(reflEquiv Q (wVec pK) hw₂).toEquiv, reflEquiv_mem_GammaL Q (wVec pK) hw₂⟩
        (Projectivization.mk K v₀ hv₀_nz) at happ
    rw [projPerm_mk, projPerm_mk, Projectivization.mk_eq_mk_iff] at happ
    · obtain ⟨k, hk⟩ := happ
      have hr1 : reflEquiv Q (wVec 1) hw₁ v₀ =
          LB (Pi.single (⟨2, by omega⟩ : Fin D.d) (1 : K) - Pi.single (⟨1, by omega⟩ : Fin D.d) (1 : K)) := by
        change v₀ - (B v₀ (wVec 1) / Q (wVec 1)) • wVec 1 = _
        rw [hBv₀ 1, hQ_wVec 1, div_one, one_smul]
        dsimp only [v₀, wVec]; apply LB.symm.injective
        rw [map_sub LB.symm, LB.symm_apply_apply, LB.symm_apply_apply, LB.symm_apply_apply]
        ext i; simp [Pi.single_apply]
      have hr2 : reflEquiv Q (wVec pK) hw₂ v₀ =
          LB (Pi.single (⟨2, by omega⟩ : Fin D.d) (1 : K) - pK • Pi.single (⟨1, by omega⟩ : Fin D.d) (1 : K)) := by
        change v₀ - (B v₀ (wVec pK) / Q (wVec pK)) • wVec pK = _
        rw [hBv₀ pK, hQ_wVec pK, div_self hpK_nz, one_smul]
        dsimp only [v₀, wVec]; apply LB.symm.injective
        rw [map_sub LB.symm, LB.symm_apply_apply, LB.symm_apply_apply, LB.symm_apply_apply]
        ext i; simp [Pi.single_apply]
      have hk' := congrArg LB.symm hk
      change LB.symm ((k : K) • reflEquiv Q (wVec pK) hw₂ v₀) = LB.symm (reflEquiv Q (wVec 1) hw₁ v₀) at hk'
      rw [LinearEquiv.map_smul, hr1, hr2, LB.symm_apply_apply, LB.symm_apply_apply] at hk'
      have h2_c := congrFun hk' ⟨2, by omega⟩
      have h1_c := congrFun hk' ⟨1, by omega⟩
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.single_apply, Fin.ext_iff,
        smul_eq_mul, mul_one, mul_zero, sub_zero, zero_sub, ↓reduceIte,
        show (2 : ℕ) ≠ 1 by omega, show (1 : ℕ) ≠ 2 by omega] at h2_c h1_c
      have hk1 : (k : K) = 1 := h2_c
      rw [hk1] at h1_c
      apply hpK_nsq; exact ⟨1, by linear_combination -h1_c⟩
    · exact (reflEquiv Q (wVec pK) hw₂).map_ne_zero_iff.2 hv₀_nz
    · exact (reflEquiv Q (wVec 1) hw₁).map_ne_zero_iff.2 hv₀_nz
  have hcomb :
      (2 * (NPlus.card : ℤ) = (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ m₀ - ε)) ∧
      (2 * (NMinus.card : ℤ) = (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ m₀ - ε)) ∧
      (∀ c : K, c ≠ 0 → ∀ t : K, t ≠ 0 →
        ((Finset.univ.filter (fun v : V => B v (wVec c) = 0 ∧ Q v = t)).card : ℤ) =
          (q : ℤ) ^ (m₀ - 1) *
            ((q : ℤ) ^ (m₀ - 1) + ε * ((if IsSquare (-t / c) then (2 : ℤ) else 0) - 1))) := by
    rcases aniso with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨_, _⟩⟩⟩
    · simp only [List.length_nil] at hlen_add
      have hm_m0 : m = m₀ := by omega
      have hε1 : ε = 1 := rfl
      have hQ_u : ∀ u : Fin D.d → K,
          Q (LB u) = ∑ r : Fin m₀, u ⟨2 * r.1, by omega⟩ * u ⟨2 * r.1 + 1, by omega⟩ := fun u => by
        rw [hQ_form]; dsimp only [orthAnisoQuadB]; rw [add_zero]
        rw [← Equiv.sum_comp (finCongr hm_m0)]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [vecAtOr0_lt u (by omega), vecAtOr0_lt u (by omega)]; rfl
      have hB_u : ∀ u v : Fin D.d → K, B (LB u) (LB v) =
          ∑ r : Fin m₀, (u ⟨2 * r.1, by omega⟩ * v ⟨2 * r.1 + 1, by omega⟩ +
            u ⟨2 * r.1 + 1, by omega⟩ * v ⟨2 * r.1, by omega⟩) := fun u v => by
        rw [hB_form]; dsimp only [orthAnisoBilin]; rw [add_zero]
        rw [← Equiv.sum_comp (finCongr hm_m0)]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [vecAtOr0_lt u (by omega), vecAtOr0_lt u (by omega),
          vecAtOr0_lt v (by omega), vecAtOr0_lt v (by omega)]; rfl
      obtain ⟨hV_all, hsub⟩ := evenDim_plus_counts_aux h2K m₀ hm0_ge5 D.d hm0_eq Q LB hQ_u hB_u
      obtain ⟨hNP, hNM⟩ := nplus_nminus_cards_of_hV_all G.he G.hq hp2 G.hOps G.eF h2K (by omega)
        Q pK hpK_nsq hpK_nz m₀ 1 (fun t ht => by convert hV_all t ht)
      refine ⟨by simpa [hε1] using hNP, by simpa [hε1] using hNM, fun c hc t ht => ?_⟩
      have hsub_c := hsub c hc t ht
      rw [hε1, one_mul]
      convert hsub_c
    · simp at han_cases
    · simp only [List.length_cons, List.length_nil] at hlen_add
      have hm_m0 : m = m₀ - 1 := by omega
      have hεn1 : ε = -1 := rfl
      dsimp only at haniso
      rw [ite_eq_right hp2] at haniso
      obtain ⟨hq0, hq1, _, han⟩ := haniso
      let q0 : K := Q (fun k => G.eF ⟨a₀ k⟩)
      let q1 : K := Q (fun k => G.eF ⟨a₁ k⟩)
      have hQ_u : ∀ u : Fin D.d → K,
          Q (LB u) = (∑ r : Fin (m₀ - 1), u ⟨2 * r.1, by omega⟩ * u ⟨2 * r.1 + 1, by omega⟩) +
            u ⟨2 * (m₀ - 1), by omega⟩ * u ⟨2 * (m₀ - 1), by omega⟩ * q0 +
            u ⟨2 * (m₀ - 1) + 1, by omega⟩ * u ⟨2 * (m₀ - 1) + 1, by omega⟩ * q1 := fun u => by
        rw [hQ_form]; dsimp only [orthAnisoQuadB]; rw [ite_eq_right hp2]
        rw [vecAtOr0_lt u (by omega), vecAtOr0_lt u (by omega)]
        have hidx0 : (⟨hyp.length, by omega⟩ : Fin D.d) = ⟨2 * (m₀ - 1), by omega⟩ :=
          Fin.ext (by dsimp; rw [hm, hm_m0])
        have hidx1 : (⟨hyp.length + 1, by omega⟩ : Fin D.d) = ⟨2 * (m₀ - 1) + 1, by omega⟩ :=
          Fin.ext (by dsimp; rw [hm, hm_m0])
        rw [hidx0, hidx1]
        have hs : (∑ r : Fin m, vecAtOr0 u (2 * r.1) * vecAtOr0 u (2 * r.1 + 1)) =
            ∑ r : Fin (m₀ - 1), u ⟨2 * r.1, by omega⟩ * u ⟨2 * r.1 + 1, by omega⟩ := by
          rw [← Equiv.sum_comp (finCongr hm_m0)]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [vecAtOr0_lt u (by omega), vecAtOr0_lt u (by omega)]; rfl
        rw [hs]; change _ = _; ring
      have hB_u : ∀ u v : Fin D.d → K, B (LB u) (LB v) =
          (∑ r : Fin (m₀ - 1), (u ⟨2 * r.1, by omega⟩ * v ⟨2 * r.1 + 1, by omega⟩ +
            u ⟨2 * r.1 + 1, by omega⟩ * v ⟨2 * r.1, by omega⟩)) +
          2 * u ⟨2 * (m₀ - 1), by omega⟩ * v ⟨2 * (m₀ - 1), by omega⟩ * q0 +
          2 * u ⟨2 * (m₀ - 1) + 1, by omega⟩ * v ⟨2 * (m₀ - 1) + 1, by omega⟩ * q1 := fun u v => by
        have h1 := QuadraticMap.map_add Q (LB u) (LB v)
        rw [← LB.map_add, hQ_u, hQ_u, hQ_u, ← QuadraticMap.polarBilin_apply_apply Q] at h1
        have hsum : (∑ r : Fin (m₀ - 1), (u + v) ⟨2 * r.1, by omega⟩ * (u + v) ⟨2 * r.1 + 1, by omega⟩) =
            (∑ r : Fin (m₀ - 1), u ⟨2 * r.1, by omega⟩ * u ⟨2 * r.1 + 1, by omega⟩) +
            (∑ r : Fin (m₀ - 1), v ⟨2 * r.1, by omega⟩ * v ⟨2 * r.1 + 1, by omega⟩) +
            ∑ r : Fin (m₀ - 1), (u ⟨2 * r.1, by omega⟩ * v ⟨2 * r.1 + 1, by omega⟩ +
              u ⟨2 * r.1 + 1, by omega⟩ * v ⟨2 * r.1, by omega⟩) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_; simp only [Pi.add_apply]; ring
        rw [hsum] at h1; change _ = _ + B (LB u) (LB v) at h1
        simp only [Pi.add_apply] at h1; linear_combination h1.symm
      obtain ⟨hV_all, hsub⟩ := evenDim_minus_counts_aux G.he G.hq hp2 G.hOps G.eF h2K m₀ hm0_ge5 hm0_eq Q LB
        q0 q1 hq0 hq1 han hQ_u hB_u
      obtain ⟨hNP, hNM⟩ := nplus_nminus_cards_of_hV_all G.he G.hq hp2 G.hOps G.eF h2K (by omega)
        Q pK hpK_nsq hpK_nz m₀ (-1) (fun t ht => by convert hV_all t ht; ring)
      refine ⟨by simpa [hεn1] using hNP, by simpa [hεn1] using hNM, fun c hc t ht => ?_⟩
      have hsub_c := hsub c hc t ht
      rw [hεn1]
      convert hsub_c using 2; ring
    · simp at han_cases
  obtain ⟨hNP_card, hNM_card, hsub_cnt⟩ := hcomb
  have hpos_rhs : (0 : ℤ) < (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ m₀ - ε) := by
    have hq1 : (1 : ℤ) ≤ q := by omega
    have hpow1 : (0 : ℤ) < (q : ℤ) ^ (m₀ - 1) := pow_pos (by omega) _
    have hpow2 : (2 : ℤ) ≤ (q : ℤ) ^ m₀ := by
      calc (2 : ℤ) ≤ q := by omega
        _ = (q : ℤ) ^ 1 := (pow_one _).symm
        _ ≤ (q : ℤ) ^ m₀ := pow_le_pow_right₀ hq1 (by omega)
    have hε_le : ε ≤ 1 := by dsimp [ε]; split_ifs <;> omega
    exact mul_pos hpow1 (by omega)
  have hNP_pos : 0 < NPlus.card := by omega
  have hNM_pos : 0 < NMinus.card := by omega
  have hperp_rel : ∀ (c : K) (hc : c ≠ 0) (w : V), w = wVec c →
      (2 * ((Finset.univ.filter (fun P : ℙ K V => P ∈ NPlus ∧ B P.rep w = 0)).card : ℤ) =
        (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ (m₀ - 1) + ε * ((if IsSquare (-1 / c) then (2 : ℤ) else 0) - 1))) ∧
      (2 * ((Finset.univ.filter (fun P : ℙ K V => P ∈ NMinus ∧ B P.rep w = 0)).card : ℤ) =
        (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ (m₀ - 1) + ε * ((if IsSquare (-pK / c) then (2 : ℤ) else 0) - 1))) := by
    intro c hc w hw_eq
    let W : Submodule K V :=
      { carrier := {v | B v w = 0}
        zero_mem' := by simp
        add_mem' := fun hx hy => by change B (_ + _) _ = 0; rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
        smul_mem' := fun a _ hx => by change B (_ • _) _ = 0; rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hx, mul_zero] }
    constructor
    · have hrel := nonSing_target_card_rel h2K Q W 1 one_ne_zero
      have heq_P : (Finset.univ.filter (fun P : ℙ K V => P ∈ NPlus ∧ B P.rep w = 0)).card =
          (Finset.univ.filter (fun P : ℙ K V =>
            P.rep ∈ W ∧ Q P.rep ≠ 0 ∧ IsSquare (Q P.rep / 1))).card := by
        refine Finset.card_bij (fun P _ => P) ?_ (fun _ _ _ _ h => h) ?_
        · intro P hP
          obtain ⟨hNP, hBw⟩ := (Finset.mem_filter.1 hP).2
          obtain ⟨hnz, hsq⟩ := (Finset.mem_filter.1 hNP).2
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hBw, hnz, by rwa [div_one]⟩
        · intro P hP
          obtain ⟨hPW, hnz, hsq⟩ := (Finset.mem_filter.1 hP).2
          exact ⟨P, Finset.mem_filter.2 ⟨Finset.mem_univ _,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hnz, by rwa [div_one] at hsq⟩, hPW⟩, rfl⟩
      have heq_V : (Finset.univ.filter (fun v : V => v ∈ W ∧ Q v = 1)).card =
          (Finset.univ.filter (fun v : V => B v (wVec c) = 0 ∧ Q v = 1)).card := by
        refine Finset.card_bij (fun v _ => v) ?_ (fun _ _ _ _ h => h) ?_
        · intro v hv
          obtain ⟨hvW, hvQ⟩ := (Finset.mem_filter.1 hv).2
          have hvB : B v (wVec c) = 0 := by rw [← hw_eq]; exact hvW
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hvB, hvQ⟩
        · intro v hv
          obtain ⟨hvB, hvQ⟩ := (Finset.mem_filter.1 hv).2
          have hvW : v ∈ W := show B v w = 0 by rw [hw_eq]; exact hvB
          exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hvW, hvQ⟩, rfl⟩
      rw [← heq_P, heq_V] at hrel
      have hz : 2 * ((Finset.univ.filter (fun P : ℙ K V => P ∈ NPlus ∧ B P.rep w = 0)).card : ℤ) =
          ((Finset.univ.filter (fun v : V => B v (wVec c) = 0 ∧ Q v = 1)).card : ℤ) := by exact_mod_cast hrel
      rw [hz, hsub_cnt c hc 1 one_ne_zero]
    · have hrel := nonSing_target_card_rel h2K Q W pK hpK_nz
      have heq_P : (Finset.univ.filter (fun P : ℙ K V => P ∈ NMinus ∧ B P.rep w = 0)).card =
          (Finset.univ.filter (fun P : ℙ K V =>
            P.rep ∈ W ∧ Q P.rep ≠ 0 ∧ IsSquare (Q P.rep / pK))).card := by
        refine Finset.card_bij (fun P _ => P) ?_ (fun _ _ _ _ h => h) ?_
        · intro P hP
          obtain ⟨hNM, hBw⟩ := (Finset.mem_filter.1 hP).2
          obtain ⟨hnz, hns⟩ := (Finset.mem_filter.1 hNM).2
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hBw, hnz,
            (isSquare_div_nonsq_iff G.he G.hq hp2 G.hOps G.eF pK hpK_nsq hpK_nz _ hnz).2 hns⟩
        · intro P hP
          obtain ⟨hPW, hnz, hsq⟩ := (Finset.mem_filter.1 hP).2
          exact ⟨P, Finset.mem_filter.2 ⟨Finset.mem_univ _,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hnz,
              fun h => (isSquare_div_nonsq_iff G.he G.hq hp2 G.hOps G.eF pK hpK_nsq hpK_nz _ hnz).1 hsq h⟩,
            hPW⟩, rfl⟩
      have heq_V : (Finset.univ.filter (fun v : V => v ∈ W ∧ Q v = pK)).card =
          (Finset.univ.filter (fun v : V => B v (wVec c) = 0 ∧ Q v = pK)).card := by
        refine Finset.card_bij (fun v _ => v) ?_ (fun _ _ _ _ h => h) ?_
        · intro v hv
          obtain ⟨hvW, hvQ⟩ := (Finset.mem_filter.1 hv).2
          have hvB : B v (wVec c) = 0 := by rw [← hw_eq]; exact hvW
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hvB, hvQ⟩
        · intro v hv
          obtain ⟨hvB, hvQ⟩ := (Finset.mem_filter.1 hv).2
          have hvW : v ∈ W := show B v w = 0 by rw [hw_eq]; exact hvB
          exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hvW, hvQ⟩, rfl⟩
      rw [← heq_P, heq_V] at hrel
      have hz : 2 * ((Finset.univ.filter (fun P : ℙ K V => P ∈ NMinus ∧ B P.rep w = 0)).card : ℤ) =
          ((Finset.univ.filter (fun v : V => B v (wVec c) = 0 ∧ Q v = pK)).card : ℤ) := by exact_mod_cast hrel
      rw [hz, hsub_cnt c hc pK hpK_nz]
  refine ⟨han_cases, hm0_ge5, hq_mod, hNP_card, hNM_card, hNP_pos, hNM_pos, hdisj,
    wVec 1, wVec pK, hw₁, hw₂, hdet_neg (wVec 1) hw₁, hdet_neg (wVec pK) hw₂, hproj_ne,
    fun P => ⟨(hQ_pres (wVec 1) hw₁ P).1, (hQ_pres (wVec 1) hw₁ P).2,
      (hQ_pres (wVec pK) hw₂ P).1, (hQ_pres (wVec pK) hw₂ P).2⟩, ?_, ?_, hQ_wVec 1, ?_⟩
  · intro hcond σ₁P σ₁M σ₂P σ₂M h1P h1M h2P h2M
    have hinv_sub : ∀ {C : Finset (ℙ K V)} (w : V) (hw : Q w ≠ 0) (σ : Equiv.Perm {P : ℙ K V // P ∈ C}),
        (∀ P, (σ P).1 = projHom K V ⟨(reflEquiv Q w hw).toEquiv, reflEquiv_mem_GammaL Q w hw⟩ P.1) →
        σ * σ = 1 := fun w hw σ hσ => by
      ext P
      change (σ (σ P)).1 = P.1
      rw [hσ (σ P), hσ P]
      have hr2 : (⟨(reflEquiv Q w hw).toEquiv, reflEquiv_mem_GammaL Q w hw⟩ : GammaL K V) *
          ⟨(reflEquiv Q w hw).toEquiv, reflEquiv_mem_GammaL Q w hw⟩ = 1 := by
        apply Subtype.ext; apply Equiv.ext; intro v; exact (reflEquiv Q w hw).left_inv v
      have hmap := map_mul (projHom K V) ⟨(reflEquiv Q w hw).toEquiv, reflEquiv_mem_GammaL Q w hw⟩
        ⟨(reflEquiv Q w hw).toEquiv, reflEquiv_mem_GammaL Q w hw⟩
      rw [hr2, map_one] at hmap
      exact congrArg (· P.1) hmap.symm
    obtain ⟨hx1_ev, hsgn1P⟩ := perm_sign_involution_eq σ₁P (hinv_sub (wVec 1) hw₁ σ₁P h1P)
    obtain ⟨hy1_ev, hsgn1M⟩ := perm_sign_involution_eq σ₁M (hinv_sub (wVec 1) hw₁ σ₁M h1M)
    obtain ⟨hx2_ev, hsgn2P⟩ := perm_sign_involution_eq σ₂P (hinv_sub (wVec pK) hw₂ σ₂P h2P)
    obtain ⟨hy2_ev, hsgn2M⟩ := perm_sign_involution_eq σ₂M (hinv_sub (wVec pK) hw₂ σ₂M h2M)
    have hw₁_P := proj_refl_fix_card_on_class h2K Q (wVec 1) hw₁ NPlus σ₁P h1P
    have hw₁_M := proj_refl_fix_card_on_class h2K Q (wVec 1) hw₁ NMinus σ₁M h1M
    have hw₂_P := proj_refl_fix_card_on_class h2K Q (wVec pK) hw₂ NPlus σ₂P h2P
    have hw₂_M := proj_refl_fix_card_on_class h2K Q (wVec pK) hw₂ NMinus σ₂M h2M
    have hP1_notM : Projectivization.mk K (wVec 1) _ ∉ NMinus := Finset.disjoint_left.1 hdisj hP1
    have hP2_notP : Projectivization.mk K (wVec pK) _ ∉ NPlus := Finset.disjoint_right.1 hdisj hP2
    rw [ite_eq_left hP1] at hw₁_P; rw [ite_eq_right hP1_notM] at hw₁_M
    rw [ite_eq_right hP2_notP] at hw₂_P; rw [ite_eq_left hP2] at hw₂_M
    have hcard_P : (Finset.univ (α := {P : ℙ K V // P ∈ NPlus})).card = NPlus.card := by simp
    have hcard_M : (Finset.univ (α := {P : ℙ K V // P ∈ NMinus})).card = NMinus.card := by simp
    obtain ⟨h1P_cnt, h1M_cnt⟩ := hperp_rel 1 one_ne_zero (wVec 1) rfl
    obtain ⟨h2P_cnt, h2M_cnt⟩ := hperp_rel pK hpK_nz (wVec pK) rfl
    have hdiv1 : IsSquare (-pK / 1) ↔ ¬ IsSquare (-1 : K) := by
      have hnsq_inv := isSquare_div_nonsq_iff G.he G.hq hp2 G.hOps G.eF pK hpK_nsq hpK_nz (-1) (neg_ne_zero.2 one_ne_zero)
      have heq : IsSquare (-pK / 1) ↔ IsSquare (-1 / pK) := by
        constructor <;> rintro ⟨r, hr⟩
        · refine ⟨r / pK, ?_⟩
          symm
          rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hpK_nz hpK_nz) hpK_nz]
          have hsq' : -pK = r * r := by simpa using hr
          calc (r * r) * pK = (-pK) * pK := by rw [← hsq']
            _ = -1 * (pK * pK) := by ring
        · refine ⟨r * pK, ?_⟩
          have : -1 = r * r * pK := (div_eq_iff hpK_nz).1 hr
          calc -pK / 1 = -1 * pK := by ring
            _ = (r * r * pK) * pK := by rw [this]
            _ = (r * pK) * (r * pK) := by ring
      exact heq.trans hnsq_inv
    have hdiv2 : IsSquare (-(1 : K) / pK) ↔ ¬ IsSquare (-1 : K) :=
      isSquare_div_nonsq_iff G.he G.hq hp2 G.hOps G.eF pK hpK_nsq hpK_nz (-1) (neg_ne_zero.2 one_ne_zero)
    have hfix1P_le : (Finset.univ.filter (fun P : {P : ℙ K V // P ∈ NPlus} => σ₁P P = P)).card ≤ NPlus.card := by
      rw [← hcard_P]; exact Finset.card_le_univ _
    have hfix1M_le : (Finset.univ.filter (fun P : {P : ℙ K V // P ∈ NMinus} => σ₁M P = P)).card ≤ NMinus.card := by
      rw [← hcard_M]; exact Finset.card_le_univ _
    have hfix2P_le : (Finset.univ.filter (fun P : {P : ℙ K V // P ∈ NPlus} => σ₂P P = P)).card ≤ NPlus.card := by
      rw [← hcard_P]; exact Finset.card_le_univ _
    have hfix2M_le : (Finset.univ.filter (fun P : {P : ℙ K V // P ∈ NMinus} => σ₂M P = P)).card ≤ NMinus.card := by
      rw [← hcard_M]; exact Finset.card_le_univ _
    have hcond' : (ε = 1 ∧ (m₀ % 2 = 0 ∨ q % 4 = 1)) ∨ (ε = -1 ∧ m₀ % 2 = 1 ∧ q % 4 = 3) := by
      rcases hcond with ⟨h0, h⟩ | ⟨h2, hm, hq3⟩
      · left; exact ⟨by simp [ε, h0], h⟩
      · right; exact ⟨by simp [ε, h2], hm, hq3⟩
    have hε_cases : ε = 1 ∨ ε = -1 := by dsimp [ε]; split_ifs <;> simp
    dsimp only [B] at h1P_cnt h1M_cnt h2P_cnt h2M_cnt
    rw [hsgn1P, hsgn1M, hsgn2P, hsgn2M, hcard_P, hcard_M]
    let w1P_c := (Finset.univ.filter (fun P : ℙ K V =>
      P ∈ NPlus ∧ QuadraticMap.polarBilin Q P.rep (wVec 1) = 0)).card
    let w1M_c := (Finset.univ.filter (fun P : ℙ K V =>
      P ∈ NMinus ∧ QuadraticMap.polarBilin Q P.rep (wVec 1) = 0)).card
    let w2P_c := (Finset.univ.filter (fun P : ℙ K V =>
      P ∈ NPlus ∧ QuadraticMap.polarBilin Q P.rep (wVec pK) = 0)).card
    let w2M_c := (Finset.univ.filter (fun P : ℙ K V =>
      P ∈ NMinus ∧ QuadraticMap.polarBilin Q P.rep (wVec pK) = 0)).card
    let f1P := (Finset.univ.filter (fun P : {P : ℙ K V // P ∈ NPlus} => σ₁P P = P)).card
    let f1M := (Finset.univ.filter (fun P : {P : ℙ K V // P ∈ NMinus} => σ₁M P = P)).card
    let f2P := (Finset.univ.filter (fun P : {P : ℙ K V // P ∈ NPlus} => σ₂P P = P)).card
    let f2M := (Finset.univ.filter (fun P : {P : ℙ K V // P ∈ NMinus} => σ₂M P = P)).card
    have hw1P_u : (f1P : ℤ) = 1 + (w1P_c : ℤ) := by convert hw₁_P
    have hw1M_u : (f1M : ℤ) = (w1M_c : ℤ) := by rw [← zero_add (w1M_c : ℤ)]; convert hw₁_M
    have hw2P_u : (f2P : ℤ) = (w2P_c : ℤ) := by rw [← zero_add (w2P_c : ℤ)]; convert hw₂_P
    have hw2M_u : (f2M : ℤ) = 1 + (w2M_c : ℤ) := by convert hw₂_M
    have h1P_u : 2 * (w1P_c : ℤ) =
        (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ (m₀ - 1) + ε * ((if IsSquare (-1 : K) then (2 : ℤ) else 0) - 1)) := by
      rw [← div_one (-1 : K)]; convert h1P_cnt
    have h1M_u : 2 * (w1M_c : ℤ) =
        (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ (m₀ - 1) + ε * ((if IsSquare (-pK / 1) then (2 : ℤ) else 0) - 1)) := by
      convert h1M_cnt
    have h2P_u : 2 * (w2P_c : ℤ) =
        (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ (m₀ - 1) + ε * ((if IsSquare (-(1 : K) / pK) then (2 : ℤ) else 0) - 1)) := by
      convert h2P_cnt
    have h2M_u : 2 * (w2M_c : ℤ) =
        (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ (m₀ - 1) + ε * ((if IsSquare (-pK / pK) then (2 : ℤ) else 0) - 1)) := by
      convert h2M_cnt
    have hx1_u : (NPlus.card - f1P) % 2 = 0 := by rw [← hcard_P]; convert hx1_ev
    have hy1_u : (NMinus.card - f1M) % 2 = 0 := by rw [← hcard_M]; convert hy1_ev
    have hx2_u : (NPlus.card - f2P) % 2 = 0 := by rw [← hcard_P]; convert hx2_ev
    have hy2_u : (NMinus.card - f2M) % 2 = 0 := by rw [← hcard_M]; convert hy2_ev
    have hle1P_u : f1P ≤ NPlus.card := by convert hfix1P_le
    have hle1M_u : f1M ≤ NMinus.card := by convert hfix1M_le
    have hle2P_u : f2P ≤ NPlus.card := by convert hfix2P_le
    have hle2M_u : f2M ≤ NMinus.card := by convert hfix2M_le
    exact evenDim_sign_parity_aux q m₀ hm0_ge5 hq_mod ε hε_cases hcond' rfl h2K pK hpK_nsq hpK_nz
      NPlus.card NMinus.card w1P_c w1M_c w2P_c w2M_c ((NPlus.card - f1P) / 2) ((NMinus.card - f1M) / 2)
      ((NPlus.card - f2P) / 2) ((NMinus.card - f2M) / 2)
      hNP_card hNM_card h1P_u h1M_u h2P_u h2M_u
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (by omega) (by omega) (by omega) (by omega) hdiv1 hdiv2
  · intro hq4
    exact proj_refl_PG_sign_eq_neg_one D.d (by omega) hd_even (LinearEquiv.refl K V) h2K Q (wVec 1) hw₁ hq4
  · have hres := (hperp_rel 1 one_ne_zero (wVec 1) rfl).2
    rw [div_one] at hres
    convert hres using 2

end EvenDimCounts

end

end GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer
