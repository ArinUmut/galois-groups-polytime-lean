import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.CosetSU

/-!
# `G4` Outer Coset Completeness for `.orth` and Unified Coset Specification (`PhaseD_AS.G4Outer.CosetReps`)

Completes coset coverage (`g4CosetsM?_orth`) for orthogonal geometries (`PΩ` in `PΓO`) in both
characteristic `2` and odd characteristic (even and odd dimension), proves the unified specification
`g4CosetsM?_spec` across `.sp`, `.su`, and `.orth`, and establishes `pullbackS G Ambient` generation
and index bounds for `p1OuterP` / `cosetsP`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer

open Equiv Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.PhaseC_HA
open scoped LinearAlgebra.Projectivization

noncomputable section

/-! ## 1. Field & Quadratic-Form Helpers for `.orth` Cosets -/

lemma g4_square_or_nonsq_mul_square {p e q : ℕ} [Fact p.Prime] (hf : 1 ≤ e) (hq : p ^ e = q)
    (hp2 : p ≠ 2) {ops : FFOps q} (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p e)
    (c : GaloisField p e) (hc : c ≠ 0) :
    let _ : Field (FFCarrier q ops) := ops.toField hOps
    ∃ (a : (GaloisField p e)ˣ) (b : Bool),
      c = (if b then eF ⟨ffFindNonSquare q ops⟩ else 1) * ((a : GaloisField p e) * a) := by
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  let K := GaloisField p e
  have hsq := g4_square_or_prim_mul_square hf hq hOps eF c hc
  rw [if_neg hp2] at hsq
  obtain ⟨a₀, b₀, hab⟩ := hsq
  cases b₀
  · exact ⟨a₀, false, by simpa using hab⟩
  · obtain ⟨hpnz, _, hpgen⟩ := ffFindPrim_spec hf hq hOps eF
    obtain ⟨hns_nz, hns_nsq⟩ := ffFindNonSquare_spec hf hq hp2 hOps eF
    let pU : Kˣ := Units.mk0 (eF ⟨ffFindPrim q ops⟩) hpnz
    let nsU : Kˣ := Units.mk0 (eF ⟨ffFindNonSquare q ops⟩) hns_nz
    obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.1 (hpgen ▸ Subgroup.mem_top nsU)
    have hr_odd : ¬ (2 : ℤ) ∣ r := by
      rintro ⟨s, rfl⟩
      apply hns_nsq
      refine ⟨(pU ^ s : Kˣ), ?_⟩
      have h1 : eF ⟨ffFindNonSquare q ops⟩ = ((pU ^ s : Kˣ) : K) * ((pU ^ s : Kˣ) : K) := by
        have hz : nsU = pU ^ s * pU ^ s := by
          rw [hr.symm, show (2 * s : ℤ) = s + s by ring, zpow_add]
        simpa [nsU, Units.val_mul] using congrArg Units.val hz
      rw [h1]
    let s : ℤ := r / 2
    have hrs : r = 2 * s + 1 := by omega
    have hpU_eq : eF ⟨ffFindPrim q ops⟩ =
        eF ⟨ffFindNonSquare q ops⟩ * ((pU ^ (-s) : Kˣ) : K) * (pU ^ (-s) : Kˣ) := by
      have hns_val : eF ⟨ffFindNonSquare q ops⟩ =
          (pU : K) * ((pU ^ s : Kˣ) : K) * ((pU ^ s : Kˣ) : K) := by
        have hz : nsU = pU * (pU ^ s * pU ^ s) := by
          rw [hr.symm, hrs, zpow_add, zpow_one, show (2 * s : ℤ) = s + s by ring, zpow_add, mul_comm _ pU]
        simpa [nsU, Units.val_mul, mul_assoc] using congrArg Units.val hz
      have hinv_s : ((pU ^ (-s) : Kˣ) : K) = ((pU ^ s : Kˣ) : K)⁻¹ := by
        rw [zpow_neg, Units.val_inv_eq_inv_val]
      have hz : ((pU ^ s : Kˣ) : K) ≠ 0 := Units.ne_zero _
      rw [hns_val, hinv_s]
      change (pU : K) = _
      field_simp [hz]
    refine ⟨a₀ * (pU ^ (-s)), true, ?_⟩
    rw [ite_eq_left rfl, hab, ite_eq_left rfl, hpU_eq]
    simp only [Units.val_mul]
    ring

lemma g4Orth_char2_artin_schreier_ex {p fDeg : ℕ} [Fact p.Prime] (hp2 : p = 2)
    (α : GaloisField p fDeg) (k : ℕ) :
    ∃ γK : GaloisField p fDeg, γK * γK + γK = α ^ (p ^ k) + α := by
  let K := GaloisField p fDeg
  have hchar2 : CharP K 2 := by subst hp2; exact inferInstance
  let f : K →+* K := frobenius K 2
  have hf_eq : ∀ x : K, f x = x * x := fun x => by simp [f, frobenius_def, sq]
  have hp_pow : ∀ n : ℕ, α ^ (p ^ n) * α ^ (p ^ n) = α ^ (p ^ (n + 1)) := fun n => by
    rw [← sq, ← pow_mul]
    congr 1
    rw [pow_succ, hp2]
  have hf_pow : ∀ n : ℕ, (f^[n]) α = α ^ (p ^ n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, hf_eq, hp_pow n]
  suffices h : ∃ γK : K, γK * γK + γK = (f^[k]) α + α by
    rcases h with ⟨γK, hγ⟩; exact ⟨γK, by rwa [hf_pow k] at hγ⟩
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    simp only [Function.iterate_zero, id_eq, mul_zero, add_zero]
    exact (CharTwo.add_self_eq_zero α).symm
  | succ k ih =>
    obtain ⟨γ₀, hγ₀⟩ := ih
    refine ⟨γ₀ + (f^[k]) α, ?_⟩
    have hadd : (γ₀ + (f^[k]) α) * (γ₀ + (f^[k]) α) = γ₀ * γ₀ + (f^[k]) α * (f^[k]) α := by
      rw [← hf_eq, map_add, hf_eq, hf_eq]
    rw [hadd, Function.iterate_succ_apply', hf_eq ((f^[k]) α)]
    calc (γ₀ * γ₀ + (f^[k]) α * (f^[k]) α) + (γ₀ + (f^[k]) α)
        = (γ₀ * γ₀ + γ₀) + ((f^[k]) α * (f^[k]) α + (f^[k]) α) := by ring
      _ = ((f^[k]) α + α) + ((f^[k]) α * (f^[k]) α + (f^[k]) α) := by rw [hγ₀]
      _ = ((f^[k]) α * (f^[k]) α + α) + ((f^[k]) α + (f^[k]) α) := by ring
      _ = (f^[k]) α * (f^[k]) α + α := by rw [CharTwo.add_self_eq_zero, add_zero]

lemma quadForm_sum_pairwise_orth {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) {m : ℕ} (w : Fin m → V)
    (horth : ∀ r s : Fin m, r ≠ s → QuadraticMap.polarBilin Q (w r) (w s) = 0) :
    Q (∑ r : Fin m, w r) = ∑ r : Fin m, Q (w r) := by
  have haux : ∀ (s : Finset (Fin m)), Q (∑ r ∈ s, w r) = ∑ r ∈ s, Q (w r) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, QuadraticMap.map_add Q, ih]
      have hb : QuadraticMap.polarBilin Q (w a) (∑ r ∈ s, w r) = 0 := by
        rw [map_sum]
        exact Finset.sum_eq_zero fun r hr => horth a r (fun h => ha (h ▸ hr))
      change Q (w a) + ∑ r ∈ s, Q (w r) + QuadraticMap.polarBilin Q (w a) (∑ r ∈ s, w r) = _
      rw [hb, add_zero]
  exact haux Finset.univ

def orthAnisoQuadB {q d : ℕ} {K : Type*} [Field K] (p : ℕ) (ρ : Fin q → K)
    (Q : QuadraticForm K (Fin d → K)) (aniso : List (Fin d → Fin q)) (x0 x1 : K) : K :=
  match aniso with
  | [] => 0
  | [v₀] => Q (fun k => ρ (v₀ k)) * (x0 * x0)
  | [v₀, v₁] =>
    if p = 2 then x0 * x0 + x0 * x1 + Q (fun k => ρ (v₁ k)) * (x1 * x1)
    else Q (fun k => ρ (v₀ k)) * (x0 * x0) + Q (fun k => ρ (v₁ k)) * (x1 * x1)
  | _ :: _ :: _ :: _ => 0

def orthAnisoBilin {q d : ℕ} {K : Type*} [Field K] (p : ℕ) (ρ : Fin q → K)
    (Q : QuadraticForm K (Fin d → K)) (aniso : List (Fin d → Fin q)) (u0 u1 w0 w1 : K) : K :=
  match aniso with
  | [] => 0
  | [v₀] => 2 * Q (fun k => ρ (v₀ k)) * (u0 * w0)
  | [v₀, v₁] =>
    if p = 2 then u0 * w1 + u1 * w0
    else 2 * Q (fun k => ρ (v₀ k)) * (u0 * w0) + 2 * Q (fun k => ρ (v₁ k)) * (u1 * w1)
  | _ :: _ :: _ :: _ => 0

def vecAtOr0 {d : ℕ} {K : Type*} [Zero K] (u : Fin d → K) (i : ℕ) : K :=
  if h : i < d then u ⟨i, h⟩ else 0

lemma vecAtOr0_lt {d : ℕ} {K : Type*} [Zero K] (u : Fin d → K) {i : ℕ} (hi : i < d) :
    vecAtOr0 u i = u ⟨i, hi⟩ := dif_pos hi

lemma verifyOrthWittB_dims {p fDeg q d : ℕ} [Fact p.Prime] {ops : FFOps q}
    (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg)
    {qMat : Fin d → Fin d → Fin q} {hyp aniso : List (Fin d → Fin q)}
    (hv : verifyOrthWittB ops p d qMat hyp aniso = true) :
    hyp.length % 2 = 0 ∧ aniso.length ≤ 2 ∧ hyp.length + aniso.length = d := by
  obtain ⟨he, ha, hl, _⟩ := verifyOrthWittB_sound hOps eF qMat hyp aniso hv
  exact ⟨he, ha, by simpa [List.length_append] using hl⟩

private lemma sum_fin_two_mul {α : Type*} [AddCommMonoid α] (m : ℕ) (f : ℕ → α) :
    (∑ i : Fin (2 * m), f i.1) = ∑ r : Fin m, (f (2 * r.1) + f (2 * r.1 + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hL : (∑ i : Fin (2 * (m + 1)), f i.1) = (∑ i : Fin (2 * m), f i.1) + (f (2 * m) + f (2 * m + 1)) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, Fin.sum_univ_add]
      congr 1; rw [Fin.sum_univ_two]; simp
    have hR : (∑ r : Fin (m + 1), (f (2 * r.1) + f (2 * r.1 + 1))) =
        (∑ r : Fin m, (f (2 * r.1) + f (2 * r.1 + 1))) + (f (2 * m) + f (2 * m + 1)) := by
      rw [Fin.sum_univ_add, Fin.sum_univ_one]; simp
    rw [hL, hR, ih]

lemma g4Orth_basis_form {p fDeg q d : ℕ} [Fact p.Prime] {ops : FFOps q}
    (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg)
    (qMat : Fin d → Fin d → Fin q) (hyp aniso : List (Fin d → Fin q))
    (hv : verifyOrthWittB ops p d qMat hyp aniso = true)
    (LB : (Fin d → GaloisField p fDeg) ≃ₗ[GaloisField p fDeg] (Fin d → GaloisField p fDeg))
    (hLB_std : ∀ i : Fin d, LB (Pi.single i 1) =
      fun r => eF ⟨((hyp ++ aniso).getD i.1 (fun _ => ops.zero)) r⟩) :
    let _ : Field (FFCarrier q ops) := ops.toField hOps
    let K := GaloisField p fDeg
    let Q := quadFormOfMat (fun x => eF ⟨x⟩) qMat
    let B := QuadraticMap.polarBilin Q
    let m := hyp.length / 2
    hyp.length = 2 * m ∧
    (∀ u : Fin d → K, Q (LB u) =
      (∑ r : Fin m, vecAtOr0 u (2 * r.1) * vecAtOr0 u (2 * r.1 + 1)) +
      orthAnisoQuadB p (fun x => eF ⟨x⟩) Q aniso (vecAtOr0 u hyp.length) (vecAtOr0 u (hyp.length + 1))) ∧
    (∀ u w : Fin d → K, B (LB u) (LB w) =
      (∑ r : Fin m,
        (vecAtOr0 u (2 * r.1) * vecAtOr0 w (2 * r.1 + 1) +
         vecAtOr0 u (2 * r.1 + 1) * vecAtOr0 w (2 * r.1))) +
      orthAnisoBilin p (fun x => eF ⟨x⟩) Q aniso
        (vecAtOr0 u hyp.length) (vecAtOr0 u (hyp.length + 1))
        (vecAtOr0 w hyp.length) (vecAtOr0 w (hyp.length + 1))) := by
  classical
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  let K := GaloisField p fDeg
  let Q := quadFormOfMat (fun x => eF ⟨x⟩) qMat
  let B := QuadraticMap.polarBilin Q
  obtain ⟨heven, han_le, hlen, _, hhyp_pairs, hhyp_gram, hhyp_an, haniso⟩ :=
    verifyOrthWittB_sound hOps eF qMat hyp aniso hv
  set m := hyp.length / 2
  have hm : hyp.length = 2 * m := by omega
  have hlen_add : hyp.length + aniso.length = d := by simpa [List.length_append] using hlen
  let hVec : Fin hyp.length → (Fin d → K) := fun i k => eF ⟨(hyp.getD i.1 (fun _ => ops.zero)) k⟩
  let anVec : Fin aniso.length → (Fin d → K) := fun i k => eF ⟨(aniso.getD i.1 (fun _ => ops.zero)) k⟩
  have hLB_hyp : ∀ i : Fin hyp.length, LB (Pi.single ⟨i.1, by omega⟩ 1) = hVec i := fun i => by
    rw [hLB_std]; ext k; dsimp only [hVec]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left i.2]
  have hLB_an : ∀ j : Fin aniso.length, LB (Pi.single ⟨hyp.length + j.1, by omega⟩ 1) = anVec j := fun j => by
    rw [hLB_std]; ext k; dsimp only [anVec]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
  have hu_split : ∀ u : Fin d → K,
      LB u = (∑ i : Fin hyp.length, u ⟨i.1, by omega⟩ • hVec i) +
             (∑ j : Fin aniso.length, u ⟨hyp.length + j.1, by omega⟩ • anVec j) := fun u => by
    have hu : u = ∑ i : Fin d, u i • Pi.single i (1 : K) := by
      ext r; rw [Finset.sum_apply]; simp [Pi.single_apply]
    conv_lhs => rw [hu, map_sum]
    simp_rw [map_smul]
    have hsum := Fin.sum_univ_add (a := hyp.length) (b := aniso.length)
      (fun k : Fin (hyp.length + aniso.length) => u ⟨k.1, by omega⟩ • LB (Pi.single ⟨k.1, by omega⟩ 1))
    have hd_sum : (∑ i : Fin d, u i • LB (Pi.single i 1)) =
        ∑ k : Fin (hyp.length + aniso.length), u ⟨k.1, by omega⟩ • LB (Pi.single ⟨k.1, by omega⟩ 1) := by
      refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun i₁ i₂ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun k _ => ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => rfl)
    rw [hd_sum, hsum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_; rw [Fin.castAdd_mk, hLB_hyp i]
    · refine Finset.sum_congr rfl fun j _ => ?_; rw [Fin.natAdd_mk, hLB_an j]
  have hQ_base : ∀ u : Fin d → K,
      Q (LB u) =
        (∑ r : Fin m, vecAtOr0 u (2 * r.1) * vecAtOr0 u (2 * r.1 + 1)) +
        Q (∑ j : Fin aniso.length, u ⟨hyp.length + j.1, by omega⟩ • anVec j) := fun u => by
    rw [hu_split u, QuadraticMap.map_add Q]
    have hB_left : ∀ {ι : Type} [Fintype ι] (f : ι → (Fin d → K)) (y : Fin d → K),
        B (∑ i, f i) y = ∑ i, B (f i) y := fun {ι} _ f y => by rw [map_sum, LinearMap.sum_apply]
    have hb_ha : B (∑ i : Fin hyp.length, u ⟨i.1, by omega⟩ • hVec i)
                   (∑ j : Fin aniso.length, u ⟨hyp.length + j.1, by omega⟩ • anVec j) = 0 := by
      rw [hB_left]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [hhyp_an i j]; ring
    change Q (∑ i : Fin hyp.length, u ⟨i.1, by omega⟩ • hVec i) +
        Q (∑ j : Fin aniso.length, u ⟨hyp.length + j.1, by omega⟩ • anVec j) +
        B (∑ i : Fin hyp.length, u ⟨i.1, by omega⟩ • hVec i)
          (∑ j : Fin aniso.length, u ⟨hyp.length + j.1, by omega⟩ • anVec j) = _
    rw [hb_ha, add_zero]
    congr 1
    let w : Fin m → (Fin d → K) := fun r =>
      u ⟨2 * r.1, by omega⟩ • hVec ⟨2 * r.1, by omega⟩ +
      u ⟨2 * r.1 + 1, by omega⟩ • hVec ⟨2 * r.1 + 1, by omega⟩
    have hsum_hyp : (∑ i : Fin hyp.length, u ⟨i.1, by omega⟩ • hVec i) = ∑ r : Fin m, w r := by
      let f_i : ℕ → (Fin d → K) := fun k => if hk : k < hyp.length then u ⟨k, by omega⟩ • hVec ⟨k, hk⟩ else 0
      have h1 : (∑ i : Fin hyp.length, u ⟨i.1, by omega⟩ • hVec i) = ∑ i : Fin (2 * m), f_i i.1 :=
        Finset.sum_bij (fun i _ => (⟨i.1, by omega⟩ : Fin (2 * m))) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (congrArg (@Fin.val (2 * m)) h))
          (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun i _ => by dsimp only [f_i]; rw [dite_eq_left i.2])
      rw [h1, sum_fin_two_mul m f_i]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [f_i, w]
      rw [dite_eq_left (by omega : 2 * r.1 < hyp.length),
        dite_eq_left (by omega : 2 * r.1 + 1 < hyp.length)]
    rw [hsum_hyp, quadForm_sum_pairwise_orth Q w (fun r s hrs => by
      dsimp only [w]
      have hne_rs : r.1 ≠ s.1 := fun h => hrs (Fin.ext h)
      have h00 : B (hVec ⟨2 * r.1, by omega⟩) (hVec ⟨2 * s.1, by omega⟩) = 0 := by
        rw [hhyp_gram, ite_eq_right]; rintro ⟨h, _⟩; dsimp only at h; omega
      have h01 : B (hVec ⟨2 * r.1, by omega⟩) (hVec ⟨2 * s.1 + 1, by omega⟩) = 0 := by
        rw [hhyp_gram, ite_eq_right]; rintro ⟨h, _⟩; dsimp only at h; omega
      have h10 : B (hVec ⟨2 * r.1 + 1, by omega⟩) (hVec ⟨2 * s.1, by omega⟩) = 0 := by
        rw [hhyp_gram, ite_eq_right]; rintro ⟨h, _⟩; dsimp only at h; omega
      have h11 : B (hVec ⟨2 * r.1 + 1, by omega⟩) (hVec ⟨2 * s.1 + 1, by omega⟩) = 0 := by
        rw [hhyp_gram, ite_eq_right]; rintro ⟨h, _⟩; dsimp only at h; omega
      change QuadraticMap.polar Q _ _ = 0 at h00 h01 h10 h11
      simp [map_add, map_smul, h00, h01, h10, h11])]
    refine Finset.sum_congr rfl fun r _ => ?_
    obtain ⟨hq0, hq1, hb01⟩ := hhyp_pairs r.1 (by omega)
    dsimp only [w]
    rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.map_smul, hq0, hq1]
    change _ • (0 : K) + _ • (0 : K) + B _ _ = _
    simp only [smul_eq_mul, mul_zero, zero_add, map_smul, LinearMap.smul_apply,
      vecAtOr0_lt u (by omega : 2 * r.1 < d), vecAtOr0_lt u (by omega : 2 * r.1 + 1 < d)]
    rw [hb01]; ring
  have hQ_final : ∀ u : Fin d → K, Q (LB u) =
      (∑ r : Fin m, vecAtOr0 u (2 * r.1) * vecAtOr0 u (2 * r.1 + 1)) +
      orthAnisoQuadB p (fun x => eF ⟨x⟩) Q aniso (vecAtOr0 u hyp.length) (vecAtOr0 u (hyp.length + 1)) := fun u => by
    rw [hQ_base u]; congr 1
    cases aniso with
    | nil => simp [orthAnisoQuadB]
    | cons v₀ tl =>
      cases tl with
      | nil =>
        dsimp only [List.length_singleton] at hlen_add
        simp only [List.length_singleton, Fin.sum_univ_one, orthAnisoQuadB, Fin.val_zero, Nat.add_zero]
        have han0 : anVec 0 = fun k => eF ⟨v₀ k⟩ := by ext k; simp [anVec]
        rw [han0, QuadraticMap.map_smul, smul_eq_mul, vecAtOr0_lt u (by omega)]
        ring
      | cons v₁ tl2 =>
        cases tl2 with
        | nil =>
          simp only [List.length_cons, List.length_nil] at hlen_add
          simp only [List.length_cons, List.length_nil, orthAnisoQuadB]
          rw [Fin.sum_univ_two]
          have han0 : anVec 0 = fun k => eF ⟨v₀ k⟩ := by ext k; simp [anVec]
          have han1 : anVec 1 = fun k => eF ⟨v₁ k⟩ := by ext k; simp [anVec]
          rw [han0, han1, QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.map_smul]
          simp only [Fin.val_zero, Fin.val_one, Nat.add_zero, smul_eq_mul]
          change _ + _ + B (u ⟨hyp.length, by omega⟩ • _) (u ⟨hyp.length + 1, by omega⟩ • _) = _
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
          rw [vecAtOr0_lt u (by omega : hyp.length < d), vecAtOr0_lt u (by omega : hyp.length + 1 < d)]
          split_ifs at haniso ⊢ with hp2
          · rcases haniso with ⟨hq0, hb01, hq1, _⟩
            rw [hq0, hb01]; ring
          · rcases haniso with ⟨hq0, hq1, hb01, _⟩
            rw [hb01]; ring
        | cons _ _ => simp at haniso
  refine ⟨hm, hQ_final, fun u w => ?_⟩
  have hB_pol : B (LB u) (LB w) = Q (LB (u + w)) - Q (LB u) - Q (LB w) := by
    have haddQ := QuadraticMap.map_add Q (LB u) (LB w)
    rw [← LB.map_add] at haddQ
    change Q (LB (u + w)) = Q (LB u) + Q (LB w) + B (LB u) (LB w) at haddQ
    rw [haddQ]; ring
  rw [hB_pol, hQ_final (u + w), hQ_final u, hQ_final w]
  have hvec_add : ∀ i, vecAtOr0 (u + w) i = vecAtOr0 u i + vecAtOr0 w i := fun i => by
    dsimp only [vecAtOr0]; split_ifs <;> simp [Pi.add_apply]
  have hhyp_b :
      (∑ r : Fin m, vecAtOr0 (u + w) (2 * r.1) * vecAtOr0 (u + w) (2 * r.1 + 1)) -
      (∑ r : Fin m, vecAtOr0 u (2 * r.1) * vecAtOr0 u (2 * r.1 + 1)) -
      (∑ r : Fin m, vecAtOr0 w (2 * r.1) * vecAtOr0 w (2 * r.1 + 1)) =
      ∑ r : Fin m,
        (vecAtOr0 u (2 * r.1) * vecAtOr0 w (2 * r.1 + 1) +
         vecAtOr0 u (2 * r.1 + 1) * vecAtOr0 w (2 * r.1)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hvec_add, hvec_add]; ring
  have han_b :
      orthAnisoQuadB p (fun x => eF ⟨x⟩) Q aniso (vecAtOr0 (u + w) hyp.length) (vecAtOr0 (u + w) (hyp.length + 1)) -
      orthAnisoQuadB p (fun x => eF ⟨x⟩) Q aniso (vecAtOr0 u hyp.length) (vecAtOr0 u (hyp.length + 1)) -
      orthAnisoQuadB p (fun x => eF ⟨x⟩) Q aniso (vecAtOr0 w hyp.length) (vecAtOr0 w (hyp.length + 1)) =
      orthAnisoBilin p (fun x => eF ⟨x⟩) Q aniso
        (vecAtOr0 u hyp.length) (vecAtOr0 u (hyp.length + 1))
        (vecAtOr0 w hyp.length) (vecAtOr0 w (hyp.length + 1)) := by
    rw [hvec_add, hvec_add]
    cases aniso with
    | nil => simp [orthAnisoQuadB, orthAnisoBilin]
    | cons v₀ tl =>
      cases tl with
      | nil => dsimp only [orthAnisoQuadB, orthAnisoBilin]; ring
      | cons v₁ tl2 =>
        cases tl2 with
        | nil =>
          dsimp only [orthAnisoQuadB, orthAnisoBilin]
          split_ifs with hp2
          · have hchar2 : CharP K 2 := by subst hp2; exact inferInstance
            have htwo : (2 : K) = 0 := CharTwo.two_eq_zero
            set a := vecAtOr0 u hyp.length; set b := vecAtOr0 u (hyp.length + 1)
            set c := vecAtOr0 w hyp.length; set d0 := vecAtOr0 w (hyp.length + 1)
            set q1 := Q (fun k => eF ⟨v₁ k⟩)
            have hcalc : ((a + c) * (a + c) + (a + c) * (b + d0) + q1 * ((b + d0) * (b + d0))) -
                (a * a + a * b + q1 * (b * b)) - (c * c + c * d0 + q1 * (d0 * d0)) =
                2 * (a * c + q1 * (b * d0)) + (a * d0 + b * c) := by ring
            rw [hcalc, htwo, zero_mul, zero_add]
          · ring
        | cons _ _ => simp at haniso
  calc _ = ((∑ r : Fin m, vecAtOr0 (u + w) (2 * r.1) * vecAtOr0 (u + w) (2 * r.1 + 1)) -
             (∑ r : Fin m, vecAtOr0 u (2 * r.1) * vecAtOr0 u (2 * r.1 + 1)) -
             (∑ r : Fin m, vecAtOr0 w (2 * r.1) * vecAtOr0 w (2 * r.1 + 1))) +
            (orthAnisoQuadB p (fun x => eF ⟨x⟩) Q aniso (vecAtOr0 (u + w) hyp.length) (vecAtOr0 (u + w) (hyp.length + 1)) -
             orthAnisoQuadB p (fun x => eF ⟨x⟩) Q aniso (vecAtOr0 u hyp.length) (vecAtOr0 u (hyp.length + 1)) -
             orthAnisoQuadB p (fun x => eF ⟨x⟩) Q aniso (vecAtOr0 w hyp.length) (vecAtOr0 w (hyp.length + 1))) := by ring
    _ = _ := by rw [hhyp_b, han_b]

lemma g4_odd_dim_sim_sq {p e d : ℕ} [Fact p.Prime] (hd : d % 2 = 1)
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e))
    (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    (L : (Fin d → GaloisField p e) ≃ₗ[GaloisField p e] (Fin d → GaloisField p e))
    (c : GaloisField p e) (hc : c ≠ 0) (hQL : ∀ x, Q (L x) = c * Q x) :
    ∃ a : (GaloisField p e)ˣ, c = (a : GaloisField p e) * a := by
  let K := GaloisField p e
  let V := Fin d → K
  let B := QuadraticMap.polarBilin Q
  let G : Matrix (Fin d) (Fin d) K := fun i j => B (Pi.single i 1) (Pi.single j 1)
  let A : Matrix (Fin d) (Fin d) K := fun i j => (L (Pi.single j 1)) i
  have hB_sim : ∀ x y : V, B (L x) (L y) = c * B x y := fun x y => by
    have h1 := QuadraticMap.map_add Q (L x) (L y)
    have h2 := QuadraticMap.map_add Q x y
    rw [← L.map_add, hQL, hQL, hQL] at h1
    change c * Q (x + y) = c * Q x + c * Q y + B (L x) (L y) at h1
    change Q (x + y) = Q x + Q y + B x y at h2
    rw [h2] at h1; linear_combination -h1
  have hB_left : ∀ (f : Fin d → V) (y : V), B (∑ i, f i) y = ∑ i, B (f i) y := fun f y => by
    rw [map_sum, LinearMap.sum_apply]
  have hmat : A.transpose * G * A = c • G := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    have hL_exp : ∀ k : Fin d, L (Pi.single k 1) = ∑ r : Fin d, A r k • Pi.single r 1 := fun k => by
      ext m; rw [Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single m]
      · simp [A]
      · intro r _ hr; simp [hr.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcalc : B (L (Pi.single i 1)) (L (Pi.single j 1)) =
        ∑ r : Fin d, (∑ s : Fin d, A s i * G s r) * A r j := by
      rw [hL_exp i, hL_exp j, hB_left]
      simp_rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [LinearMap.map_smul, smul_eq_mul]
      dsimp only [G]; ring
    rw [← hcalc, hB_sim]
  have hG_det : G.det ≠ 0 := by
    intro h0
    obtain ⟨u, hu_ne, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    let v : V := ∑ j : Fin d, u j • Pi.single j 1
    have hv_ne : v ≠ 0 := fun h => hu_ne (funext fun j => by
      have hj := congrFun h j
      have hj' : (∑ k : Fin d, u k • (Pi.single k (1 : K) : V)) j = 0 := hj
      simpa [v, Finset.sum_apply, Pi.single_apply] using hj')
    have hBv : ∀ x : V, B x v = 0 := fun x => by
      have hx : x = ∑ i : Fin d, x i • Pi.single i 1 := by
        ext r; rw [Finset.sum_apply]; simp [Pi.single_apply]
      conv_lhs => rw [hx, hB_left]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      have hrow : B (Pi.single i 1) v = 0 := by
        dsimp only [v]
        rw [map_sum]
        simp_rw [map_smul, smul_eq_mul]
        have h0' := congrFun hu0 i
        simpa [Matrix.mulVec, dotProduct, G, mul_comm] using h0'
      rw [hrow, mul_zero]
    exact hv_ne (hQnd.2 v hBv)
  have hdet : (A.det) * A.det * G.det = c ^ d * G.det := by
    have h := congrArg Matrix.det hmat
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin] at h
    simpa [mul_comm, mul_assoc, mul_left_comm] using h
  have hcd : (A.det) * A.det = c ^ d := mul_right_cancel₀ hG_det hdet
  set m := d / 2
  have hd_eq : d = 2 * m + 1 := by omega
  have hcm0 : c ^ m ≠ 0 := pow_ne_zero m hc
  have hcd' : c ^ d = (c ^ m * c ^ m) * c := by
    rw [hd_eq, pow_add, pow_one, two_mul, pow_add]
  let aK : K := A.det * (c ^ m)⁻¹
  have ha0 : aK ≠ 0 := by
    intro h
    have h0 : aK * aK = 0 := by rw [h, mul_zero]
    have hc0 : c = 0 := by
      have haa : aK * aK * (c ^ m * c ^ m) = A.det * A.det := by
        dsimp only [aK]; field_simp [hcm0]
      rw [h0, zero_mul, hcd, hcd'] at haa
      exact (mul_eq_zero.1 haa.symm).resolve_left (mul_ne_zero hcm0 hcm0)
    exact hc hc0
  refine ⟨Units.mk0 aK ha0, ?_⟩
  rw [Units.val_mk0]
  dsimp only [aK]
  have ha2 : (A.det * (c ^ m)⁻¹) * (A.det * (c ^ m)⁻¹) = c := by
    rw [show (A.det * (c ^ m)⁻¹) * (A.det * (c ^ m)⁻¹) = (A.det * A.det) * ((c ^ m)⁻¹ * (c ^ m)⁻¹) by ring,
      hcd, hcd']
    field_simp [hcm0]
  exact ha2.symm

/-! ## 2. Action of `g4OrthFkMat?`, `mR1`, `mR12`, `mS` -/

lemma g4Orth_fk_spec {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D)
    {hyp aniso : List (Fin D.d → Fin D.q)}
    (hv : verifyOrthWittB D.ops D.p D.d D.formMat hyp aniso = true)
    (LB : let _ : Fact D.p.Prime := G.hp
      (Fin D.d → GaloisField D.p D.e) ≃ₗ[GaloisField D.p D.e] (Fin D.d → GaloisField D.p D.e))
    (hLB_std : let _ : Fact D.p.Prime := G.hp
      ∀ i : Fin D.d, LB (Pi.single i 1) =
        fun r => G.eF ⟨((hyp ++ aniso).getD i.1 (fun _ => D.ops.zero)) r⟩)
    (k : ℕ) :
    letI : Fact D.p.Prime := G.hp
    letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
    let K := GaloisField D.p D.e
    let V := Fin D.d → K
    let Q := quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
    let σ_k := frobPowRingAut K D.p k
    ∃ (Ak : Fin D.d → Fin D.d → Fin D.q) (LAk : V ≃ₗ[K] V) (gFk : Perm V),
      g4OrthFkMat? D hyp aniso k = some Ak ∧
      (∀ v : Fin D.d → Fin D.q,
        (fun i => G.eF ⟨ffMatMulVec D.ops Ak v i⟩) = LAk (fun i => G.eF ⟨v i⟩)) ∧
      (∀ v : V, gFk v = LB (LAk (fun i => σ_k (LB.symm v i)))) ∧
      gFk ∈ GammaL K V ∧
      (∀ x y : V, gFk (x + y) = gFk x + gFk y) ∧
      (∀ (r : K) (x : V), gFk (r • x) = σ_k r • gFk x) ∧
      (∀ x : V, Q (gFk x) = σ_k (Q x)) := by
  classical
  letI : Fact D.p.Prime := G.hp
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let eF := G.eF
  let K := GaloisField D.p D.e
  let V := Fin D.d → K
  let Q := quadFormOfMat (fun x => eF ⟨x⟩) D.formMat
  let σ_k := frobPowRingAut K D.p k
  obtain ⟨heven, han_le, hlen, _, hhyp_pairs, hhyp_gram, hhyp_an, haniso⟩ :=
    verifyOrthWittB_sound G.hOps eF D.formMat hyp aniso hv
  obtain ⟨hm, hQ_form, _⟩ := g4Orth_basis_form G.hOps eF D.formMat hyp aniso hv LB hLB_std
  have hmk : ∀ (LAk : V ≃ₗ[K] V)
      (hQLAk : ∀ u : V, Q (LB (LAk (fun i => σ_k (u i)))) = σ_k (Q (LB u))),
      let gFk : Perm V :=
        { toFun := fun v => LB (LAk (fun i => σ_k (LB.symm v i)))
          invFun := fun w => LB (fun i => σ_k.symm (LAk.symm (LB.symm w) i))
          left_inv := fun v => by
            dsimp only
            have h1 : (fun i => σ_k.symm (LAk.symm (LB.symm (LB (LAk (fun j => σ_k (LB.symm v j))))) i)) =
                fun i => LB.symm v i := by
              ext i; simp only [LinearEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
            rw [h1, LB.apply_symm_apply]
          right_inv := fun w => by
            dsimp only
            have h1 : (fun i => σ_k (LB.symm (LB (fun j => σ_k.symm (LAk.symm (LB.symm w) j))) i)) =
                fun i => LAk.symm (LB.symm w) i := by
              ext i; simp only [LinearEquiv.symm_apply_apply, RingEquiv.apply_symm_apply]
            rw [h1, LAk.apply_symm_apply, LB.apply_symm_apply] }
      (∀ v : V, gFk v = LB (LAk (fun i => σ_k (LB.symm v i)))) ∧
      gFk ∈ GammaL K V ∧
      (∀ x y : V, gFk (x + y) = gFk x + gFk y) ∧
      (∀ (r : K) (x : V), gFk (r • x) = σ_k r • gFk x) ∧
      (∀ x : V, Q (gFk x) = σ_k (Q x)) := fun LAk hQLAk => by
    intro gFk
    have hadd : ∀ x y : V, gFk (x + y) = gFk x + gFk y := fun x y => by
      dsimp only [gFk, Equiv.coe_fn_mk]
      have h1 : (fun i => σ_k (LB.symm (x + y) i)) =
          (fun i => σ_k (LB.symm x i)) + (fun i => σ_k (LB.symm y i)) := by
        ext i; simp [LB.symm.map_add, map_add]
      rw [h1, LAk.map_add, LB.map_add]
    have hsmul : ∀ (r : K) (x : V), gFk (r • x) = σ_k r • gFk x := fun r x => by
      dsimp only [gFk, Equiv.coe_fn_mk]
      have h1 : (fun i => σ_k (LB.symm (r • x) i)) =
          σ_k r • (fun i => σ_k (LB.symm x i)) := by
        ext i; simp [LB.symm.map_smul, map_mul]
      rw [h1, LAk.map_smul, LB.map_smul]
    have hGL : gFk ∈ GammaL K V := ⟨σ_k, hadd, hsmul⟩
    have hQg : ∀ x : V, Q (gFk x) = σ_k (Q x) := fun x => by
      dsimp only [gFk, Equiv.coe_fn_mk]
      simpa [LB.apply_symm_apply] using hQLAk (LB.symm x)
    exact ⟨fun _ => rfl, hGL, hadd, hsmul, hQg⟩
  have hσk_mul : ∀ a b : K, σ_k (a * b) = σ_k a * σ_k b := map_mul σ_k
  have hσk_add : ∀ a b : K, σ_k (a + b) = σ_k a + σ_k b := map_add σ_k
  cases aniso with
  | nil =>
    let Ak := ffIdMat D.ops D.d
    have hAk_def : g4OrthFkMat? D hyp [] k = some Ak := rfl
    let LAk := LinearEquiv.refl K V
    have hLAk : ∀ v : Fin D.d → Fin D.q,
        (fun i => eF ⟨ffMatMulVec D.ops Ak v i⟩) = LAk (fun i => eF ⟨v i⟩) := fun v => by
      ext i; rw [ffMatMulVec_eq G.hOps eF]; dsimp only [Ak, ffIdMat, LAk, LinearEquiv.refl_apply]
      rw [Finset.sum_eq_single i]
      · simp [show (⟨D.ops.one⟩ : FFCarrier D.q D.ops) = 1 from rfl]
      · intro j _ hj; simp [beq_false_of_ne hj.symm, show (⟨D.ops.zero⟩ : FFCarrier D.q D.ops) = 0 from rfl]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hQLAk : ∀ u : V, Q (LB (LAk (fun i => σ_k (u i)))) = σ_k (Q (LB u)) := fun u => by
      have h1 := hQ_form (fun i => σ_k (u i))
      have h2 := hQ_form u
      dsimp only [orthAnisoQuadB] at h1 h2
      rw [LinearEquiv.refl_apply, h1, h2, add_zero, add_zero, map_sum σ_k]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hlt0 : 2 * r.1 < D.d := by have := (verifyOrthWittB_dims G.hOps eF hv).2.2; omega
      have hlt1 : 2 * r.1 + 1 < D.d := by have := (verifyOrthWittB_dims G.hOps eF hv).2.2; omega
      rw [vecAtOr0_lt _ hlt0, vecAtOr0_lt _ hlt1, vecAtOr0_lt _ hlt0, vecAtOr0_lt _ hlt1, hσk_mul]
    obtain ⟨h1, h2, h3, h4, h5⟩ := hmk LAk hQLAk
    exact ⟨Ak, LAk, _, hAk_def, hLAk, h1, h2, h3, h4, h5⟩
  | cons v₀ tl =>
    cases tl with
    | nil =>
      dsimp only at haniso
      rcases haniso with ⟨hp2, hqv0⟩
      have hAk_def : g4OrthFkMat? D hyp [v₀] k = some (ffDiagMat D.ops fun i =>
          if i.1 == hyp.length then D.ops.pow (evalQuadMat D.ops D.d D.formMat v₀) ((D.p ^ k - 1) / 2)
          else D.ops.one) := by
        unfold g4OrthFkMat?; dsimp only; rw [ite_eq_right (by simpa using hp2)]
      set q0_fin := evalQuadMat D.ops D.d D.formMat v₀
      set u0_fin := D.ops.pow q0_fin ((D.p ^ k - 1) / 2)
      set Ak := ffDiagMat D.ops fun i => if i.1 == hyp.length then u0_fin else D.ops.one
      have hq0_eq : eF ⟨q0_fin⟩ = Q (fun r => eF ⟨v₀ r⟩) := evalQuadMat_eq G.hOps eF D.formMat v₀
      have hu0_eq : eF ⟨u0_fin⟩ = (Q (fun r => eF ⟨v₀ r⟩)) ^ ((D.p ^ k - 1) / 2) := by
        dsimp only [u0_fin]
        rw [show (⟨D.ops.pow q0_fin ((D.p ^ k - 1) / 2)⟩ : FFCarrier D.q D.ops) =
          ⟨q0_fin⟩ ^ ((D.p ^ k - 1) / 2) from FFOps.pow_eq D.ops G.hOps _ _, map_pow, hq0_eq]
      have hu0_ne : eF ⟨u0_fin⟩ ≠ 0 := by rw [hu0_eq]; exact pow_ne_zero _ hqv0
      have hu0_sq : eF ⟨u0_fin⟩ * eF ⟨u0_fin⟩ * Q (fun r => eF ⟨v₀ r⟩) = σ_k (Q (fun r => eF ⟨v₀ r⟩)) := by
        have hpk_odd : Odd (D.p ^ k) := (G.hp.out.odd_of_ne_two hp2).pow
        have hpk_pos : 1 ≤ D.p ^ k := Nat.one_le_pow _ _ G.hp.out.pos
        have hexp : (D.p ^ k - 1) / 2 * 2 + 1 = D.p ^ k := by obtain ⟨t, ht⟩ := hpk_odd; omega
        rw [hu0_eq, ← sq, ← pow_mul, ← pow_succ, hexp, frobPowRingAut_apply]
      let diag : Fin D.d → K := fun i => if i.1 = hyp.length then eF ⟨u0_fin⟩ else 1
      have hdiag_nz : ∀ i, diag i ≠ 0 := fun i => by dsimp only [diag]; split_ifs; exact hu0_ne; exact one_ne_zero
      let LAk : V ≃ₗ[K] V :=
        { toFun := fun v i => diag i * v i
          invFun := fun v i => (diag i)⁻¹ * v i
          left_inv := fun v => by ext i; dsimp only; exact inv_mul_cancel_left₀ (hdiag_nz i) _
          right_inv := fun v => by ext i; dsimp only; exact mul_inv_cancel_left₀ (hdiag_nz i) _
          map_add' := fun u v => by ext i; rw [Pi.add_apply, mul_add]; rfl
          map_smul' := fun c v => by ext i; change diag i * (c * v i) = c * (diag i * v i); ring }
      have hLAk : ∀ v : Fin D.d → Fin D.q,
          (fun i => eF ⟨ffMatMulVec D.ops Ak v i⟩) = LAk (fun i => eF ⟨v i⟩) := fun v => by
        ext i; rw [ffMatMulVec_eq G.hOps eF]
        change ∑ j : Fin D.d, eF ⟨Ak i j⟩ * eF ⟨v j⟩ = diag i * eF ⟨v i⟩
        rw [Finset.sum_eq_single i]
        · dsimp only [Ak, ffDiagMat, diag]; rw [ite_eq_left (beq_self_eq_true i)]
          by_cases hi : i.1 = hyp.length
          · simp [hi]
          · simp [hi, show (⟨D.ops.one⟩ : FFCarrier D.q D.ops) = 1 from rfl]
        · intro j _ hj
          dsimp only [Ak, ffDiagMat]; rw [ite_eq_right (by simpa using hj.symm)]
          rw [show (⟨D.ops.zero⟩ : FFCarrier D.q D.ops) = 0 from rfl, map_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hQLAk : ∀ u : V, Q (LB (LAk (fun i => σ_k (u i)))) = σ_k (Q (LB u)) := fun u => by
        have hlen_d : hyp.length + [v₀].length = D.d := (verifyOrthWittB_dims G.hOps eF hv).2.2
        have h1 := hQ_form (LAk (fun i => σ_k (u i)))
        have h2 := hQ_form u
        dsimp only [orthAnisoQuadB] at h1 h2
        rw [h1, h2, hσk_add, map_sum σ_k, hσk_mul, hσk_mul]
        congr 1
        · refine Finset.sum_congr rfl fun r _ => ?_
          have hlt0 : 2 * r.1 < D.d := by omega
          have hlt1 : 2 * r.1 + 1 < D.d := by omega
          rw [vecAtOr0_lt _ hlt0, vecAtOr0_lt _ hlt1, vecAtOr0_lt _ hlt0, vecAtOr0_lt _ hlt1]
          dsimp only [LAk, Equiv.coe_fn_mk, LinearEquiv.coe_mk, diag]
          have hne0 : 2 * r.1 ≠ hyp.length := by omega
          have hne1 : 2 * r.1 + 1 ≠ hyp.length := by omega
          change (if 2 * r.1 = hyp.length then _ else _) * σ_k _ *
              ((if 2 * r.1 + 1 = hyp.length then _ else _) * σ_k _) = _
          rw [ite_eq_right hne0, ite_eq_right hne1, one_mul, one_mul, hσk_mul]
        · have hl_lt : hyp.length < D.d := by simp at hlen_d; omega
          rw [vecAtOr0_lt _ hl_lt, vecAtOr0_lt _ hl_lt]
          dsimp only [LAk, LinearEquiv.coe_mk, diag]
          change _ * (((if hyp.length = hyp.length then _ else _) * σ_k _) *
              ((if hyp.length = hyp.length then _ else _) * σ_k _)) = _
          rw [ite_eq_left rfl, ← hu0_sq]
          ring
      obtain ⟨h1, h2, h3, h4, h5⟩ := hmk LAk hQLAk
      exact ⟨Ak, LAk, _, hAk_def, hLAk, h1, h2, h3, h4, h5⟩
    | cons v₁ tl2 =>
      cases tl2 with
      | nil =>
        dsimp only at haniso
        have hhyp_len2 : hyp.length + 1 < D.d := by
          have : (hyp ++ [v₀, v₁]).length = D.d := hlen; simp at this; omega
        by_cases hp2 : D.p = 2
        · rw [if_pos hp2] at haniso
          rcases haniso with ⟨hq0, hb01, hq1, _⟩
          let α_fin := evalQuadMat D.ops D.d D.formMat v₁
          let αpk_fin := ffPowIter (fun x => D.ops.pow x D.p) k α_fin
          have hα_eq : eF ⟨α_fin⟩ = Q (fun r => eF ⟨v₁ r⟩) := evalQuadMat_eq G.hOps eF D.formMat v₁
          have hαpk_eq : eF ⟨αpk_fin⟩ = (eF ⟨α_fin⟩) ^ (D.p ^ k) := ffFrobPow_eq G.hOps eF k α_fin
          obtain ⟨γK, hγK⟩ := g4Orth_char2_artin_schreier_ex hp2 (eF ⟨α_fin⟩) k
          have hex : ∃ γK' : K, γK' * γK' + γK' = eF ⟨D.ops.add αpk_fin α_fin⟩ := by
            refine ⟨γK, ?_⟩
            rw [show (⟨D.ops.add αpk_fin α_fin⟩ : FFCarrier D.q D.ops) = ⟨αpk_fin⟩ + ⟨α_fin⟩ from rfl,
              map_add, hαpk_eq]
            exact hγK
          obtain ⟨γ_fin, hγ_eq, hγ_rel⟩ := ffArtinSchreier?_spec G.he G.hq G.hOps eF _ hex
          have hγ_form : eF ⟨γ_fin⟩ * eF ⟨γ_fin⟩ + eF ⟨γ_fin⟩ + Q (fun r => eF ⟨v₁ r⟩) =
              σ_k (Q (fun r => eF ⟨v₁ r⟩)) := by
            have hchar2 : CharP K 2 := by rw [← hp2]; exact inferInstance
            rw [hγ_rel, show (⟨D.ops.add αpk_fin α_fin⟩ : FFCarrier D.q D.ops) = ⟨αpk_fin⟩ + ⟨α_fin⟩ from rfl,
              map_add, hαpk_eq, hα_eq, frobPowRingAut_apply]
            calc (Q (fun r => eF ⟨v₁ r⟩)) ^ (D.p ^ k) + Q (fun r => eF ⟨v₁ r⟩) + Q (fun r => eF ⟨v₁ r⟩)
                = (Q (fun r => eF ⟨v₁ r⟩)) ^ (D.p ^ k) + (Q (fun r => eF ⟨v₁ r⟩) + Q (fun r => eF ⟨v₁ r⟩)) := by ring
              _ = (Q (fun r => eF ⟨v₁ r⟩)) ^ (D.p ^ k) := by rw [CharTwo.add_self_eq_zero, add_zero]
          let Ak : Fin D.d → Fin D.d → Fin D.q := fun i j =>
            if i == j then D.ops.one
            else if (i.1 == hyp.length) && (j.1 == hyp.length + 1) then γ_fin
            else D.ops.zero
          have hAk_def : g4OrthFkMat? D hyp [v₀, v₁] k = some Ak := by
            unfold g4OrthFkMat?; dsimp only; rw [ite_eq_left (beq_iff_eq.2 hp2)]
            rw [show ffArtinSchreier? D.q D.ops (D.ops.add αpk_fin α_fin) = some γ_fin from hγ_eq]
          let LAk : V ≃ₗ[K] V :=
            { toFun := fun v i =>
                if i.1 = hyp.length then v i + eF ⟨γ_fin⟩ * v ⟨hyp.length + 1, hhyp_len2⟩ else v i
              invFun := fun v i =>
                if i.1 = hyp.length then v i - eF ⟨γ_fin⟩ * v ⟨hyp.length + 1, hhyp_len2⟩ else v i
              left_inv := fun v => by
                ext i; dsimp only; by_cases hi : i.1 = hyp.length
                · have hne : hyp.length + 1 ≠ hyp.length := by omega
                  simp [hi, hne]
                · simp [hi]
              right_inv := fun v => by
                ext i; dsimp only; by_cases hi : i.1 = hyp.length
                · have hne : hyp.length + 1 ≠ hyp.length := by omega
                  simp [hi, hne]
                · simp [hi]
              map_add' := fun u v => funext fun i => by
                change (if i.1 = hyp.length then (u i + v i) + eF ⟨γ_fin⟩ * (u ⟨hyp.length + 1, hhyp_len2⟩ + v ⟨hyp.length + 1, hhyp_len2⟩) else u i + v i) =
                  (if i.1 = hyp.length then u i + eF ⟨γ_fin⟩ * u ⟨hyp.length + 1, hhyp_len2⟩ else u i) +
                  (if i.1 = hyp.length then v i + eF ⟨γ_fin⟩ * v ⟨hyp.length + 1, hhyp_len2⟩ else v i)
                split_ifs <;> ring
              map_smul' := fun c v => funext fun i => by
                change (if i.1 = hyp.length then c * v i + eF ⟨γ_fin⟩ * (c * v ⟨hyp.length + 1, hhyp_len2⟩) else c * v i) =
                  c * (if i.1 = hyp.length then v i + eF ⟨γ_fin⟩ * v ⟨hyp.length + 1, hhyp_len2⟩ else v i)
                split_ifs <;> ring }
          have hLAk : ∀ v : Fin D.d → Fin D.q,
              (fun i => eF ⟨ffMatMulVec D.ops Ak v i⟩) = LAk (fun i => eF ⟨v i⟩) := fun v => by
            ext i; rw [ffMatMulVec_eq G.hOps eF]
            change _ = if i.1 = hyp.length then _ else _
            by_cases hi : i.1 = hyp.length
            · rw [ite_eq_left hi]
              have hsplit : ∑ j : Fin D.d, eF ⟨Ak i j⟩ * eF ⟨v j⟩ =
                  eF ⟨Ak i i⟩ * eF ⟨v i⟩ + eF ⟨Ak i ⟨hyp.length + 1, hhyp_len2⟩⟩ * eF ⟨v ⟨hyp.length + 1, hhyp_len2⟩⟩ := by
                have hne_i : i ≠ ⟨hyp.length + 1, hhyp_len2⟩ := fun h => by
                  have := congrArg Fin.val h; dsimp at this; omega
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
                  ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne_i.symm, Finset.mem_univ _⟩)]
                have hrem : ∑ j ∈ (Finset.univ.erase i).erase ⟨hyp.length + 1, hhyp_len2⟩,
                    eF ⟨Ak i j⟩ * eF ⟨v j⟩ = 0 := Finset.sum_eq_zero fun j hj => by
                  have hj1 : j ≠ ⟨hyp.length + 1, hhyp_len2⟩ := (Finset.mem_erase.1 hj).1
                  have hj2 : j ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
                  have hAk0 : Ak i j = D.ops.zero := by
                    dsimp only [Ak]
                    rw [ite_eq_right (by simp [hj2.symm]),
                      ite_eq_right (by simp [Fin.ext_iff] at hj1; simp [hj1])]
                  rw [hAk0, show (⟨D.ops.zero⟩ : FFCarrier D.q D.ops) = 0 from rfl, map_zero, zero_mul]
                rw [hrem, add_zero, add_comm]
              rw [hsplit]
              have hii : Ak i i = D.ops.one := by dsimp only [Ak]; rw [ite_eq_left (beq_self_eq_true i)]
              have hi1 : Ak i ⟨hyp.length + 1, hhyp_len2⟩ = γ_fin := by
                dsimp only [Ak]
                have hne : (i == ⟨hyp.length + 1, hhyp_len2⟩) = false := beq_false_of_ne (fun h => by
                  have := congrArg Fin.val h; dsimp at this; omega)
                rw [ite_eq_right (by simp [hne]), ite_eq_left (by simp [hi])]
              rw [hii, hi1, show (⟨D.ops.one⟩ : FFCarrier D.q D.ops) = 1 from rfl, map_one, one_mul]
            · rw [ite_eq_right hi]
              rw [Finset.sum_eq_single i]
              · have hii : Ak i i = D.ops.one := by dsimp only [Ak]; rw [ite_eq_left (beq_self_eq_true i)]
                rw [hii, show (⟨D.ops.one⟩ : FFCarrier D.q D.ops) = 1 from rfl, map_one, one_mul]
              · intro j _ hj
                have hAk0 : Ak i j = D.ops.zero := by
                  dsimp only [Ak]
                  rw [ite_eq_right (by simp [hj.symm]), ite_eq_right (by simp [hi])]
                rw [hAk0, show (⟨D.ops.zero⟩ : FFCarrier D.q D.ops) = 0 from rfl, map_zero, zero_mul]
              · intro h; exact absurd (Finset.mem_univ _) h
          have hQLAk : ∀ u : V, Q (LB (LAk (fun i => σ_k (u i)))) = σ_k (Q (LB u)) := fun u => by
            have h1 := hQ_form (LAk (fun i => σ_k (u i)))
            have h2 := hQ_form u
            dsimp only [orthAnisoQuadB] at h1 h2
            rw [if_pos hp2] at h1 h2
            rw [h1, h2, hσk_add, map_sum σ_k]
            congr 1
            · refine Finset.sum_congr rfl fun r _ => ?_
              have hlt0 : 2 * r.1 < D.d := by omega
              have hlt1 : 2 * r.1 + 1 < D.d := by omega
              rw [vecAtOr0_lt _ hlt0, vecAtOr0_lt _ hlt1, vecAtOr0_lt _ hlt0, vecAtOr0_lt _ hlt1]
              dsimp only [LAk, LinearEquiv.coe_mk]
              have hne0 : 2 * r.1 ≠ hyp.length := by omega
              have hne1 : 2 * r.1 + 1 ≠ hyp.length := by omega
              change (if 2 * r.1 = hyp.length then _ else σ_k _) *
                  (if 2 * r.1 + 1 = hyp.length then _ else σ_k _) = _
              rw [ite_eq_right hne0, ite_eq_right hne1, hσk_mul]
            · have hchar2 : CharP K 2 := by rw [← hp2]; exact inferInstance
              rw [vecAtOr0_lt _ (by omega : hyp.length < D.d), vecAtOr0_lt _ hhyp_len2,
                vecAtOr0_lt _ (by omega : hyp.length < D.d), vecAtOr0_lt _ hhyp_len2]
              dsimp only [LAk, LinearEquiv.coe_mk]
              have hne1 : hyp.length + 1 ≠ hyp.length := by omega
              change ((if hyp.length = hyp.length then _ else _) *
                  (if hyp.length = hyp.length then _ else _) +
                  (if hyp.length = hyp.length then _ else _) *
                  (if hyp.length + 1 = hyp.length then _ else σ_k _) +
                  Q (fun r => eF ⟨v₁ r⟩) *
                  ((if hyp.length + 1 = hyp.length then _ else σ_k _) *
                   (if hyp.length + 1 = hyp.length then _ else σ_k _))) = _
              rw [ite_eq_left rfl, ite_eq_right hne1]
              have hsq_add : ∀ a b : K, (a + b) * (a + b) = a * a + b * b := fun a b => by
                calc (a + b) * (a + b) = a * a + 2 * a * b + b * b := by ring
                  _ = a * a + b * b := by rw [CharTwo.two_eq_zero]; ring
              change (σ_k (u ⟨hyp.length, by omega⟩) + eF ⟨γ_fin⟩ * σ_k (u ⟨hyp.length + 1, hhyp_len2⟩)) *
                    (σ_k (u ⟨hyp.length, by omega⟩) + eF ⟨γ_fin⟩ * σ_k (u ⟨hyp.length + 1, hhyp_len2⟩)) +
                  (σ_k (u ⟨hyp.length, by omega⟩) + eF ⟨γ_fin⟩ * σ_k (u ⟨hyp.length + 1, hhyp_len2⟩)) *
                    σ_k (u ⟨hyp.length + 1, hhyp_len2⟩) +
                  Q (fun r => eF ⟨v₁ r⟩) * (σ_k (u ⟨hyp.length + 1, hhyp_len2⟩) * σ_k (u ⟨hyp.length + 1, hhyp_len2⟩)) =
                σ_k (u ⟨hyp.length, by omega⟩ * u ⟨hyp.length, by omega⟩ +
                    u ⟨hyp.length, by omega⟩ * u ⟨hyp.length + 1, hhyp_len2⟩ +
                    Q (fun r => eF ⟨v₁ r⟩) * (u ⟨hyp.length + 1, hhyp_len2⟩ * u ⟨hyp.length + 1, hhyp_len2⟩))
              rw [hsq_add, add_mul]
              simp only [hσk_add, hσk_mul]
              calc σ_k (u ⟨hyp.length, by omega⟩) * σ_k (u ⟨hyp.length, by omega⟩) +
                    (eF ⟨γ_fin⟩ * σ_k (u ⟨hyp.length + 1, hhyp_len2⟩)) * (eF ⟨γ_fin⟩ * σ_k (u ⟨hyp.length + 1, hhyp_len2⟩)) +
                    (σ_k (u ⟨hyp.length, by omega⟩) * σ_k (u ⟨hyp.length + 1, hhyp_len2⟩) +
                     eF ⟨γ_fin⟩ * σ_k (u ⟨hyp.length + 1, hhyp_len2⟩) * σ_k (u ⟨hyp.length + 1, hhyp_len2⟩)) +
                    Q (fun r => eF ⟨v₁ r⟩) * (σ_k (u ⟨hyp.length + 1, hhyp_len2⟩) * σ_k (u ⟨hyp.length + 1, hhyp_len2⟩))
                  = σ_k (u ⟨hyp.length, by omega⟩) * σ_k (u ⟨hyp.length, by omega⟩) +
                    σ_k (u ⟨hyp.length, by omega⟩) * σ_k (u ⟨hyp.length + 1, hhyp_len2⟩) +
                    (eF ⟨γ_fin⟩ * eF ⟨γ_fin⟩ + eF ⟨γ_fin⟩ + Q (fun r => eF ⟨v₁ r⟩)) *
                      (σ_k (u ⟨hyp.length + 1, hhyp_len2⟩) * σ_k (u ⟨hyp.length + 1, hhyp_len2⟩)) := by ring
                _ = σ_k (u ⟨hyp.length, by omega⟩) * σ_k (u ⟨hyp.length, by omega⟩) +
                    σ_k (u ⟨hyp.length, by omega⟩) * σ_k (u ⟨hyp.length + 1, hhyp_len2⟩) +
                    σ_k (Q (fun r => eF ⟨v₁ r⟩)) * (σ_k (u ⟨hyp.length + 1, hhyp_len2⟩) * σ_k (u ⟨hyp.length + 1, hhyp_len2⟩)) := by rw [hγ_form]
          obtain ⟨h1, h2, h3, h4, h5⟩ := hmk LAk hQLAk
          exact ⟨Ak, LAk, _, hAk_def, hLAk, h1, h2, h3, h4, h5⟩
        · rw [if_neg hp2] at haniso
          rcases haniso with ⟨hq0, hq1, _, _⟩
          have hAk_def : g4OrthFkMat? D hyp [v₀, v₁] k = some (ffDiagMat D.ops fun i =>
              if i.1 == hyp.length then D.ops.pow (evalQuadMat D.ops D.d D.formMat v₀) ((D.p ^ k - 1) / 2)
              else if i.1 == hyp.length + 1 then D.ops.pow (evalQuadMat D.ops D.d D.formMat v₁) ((D.p ^ k - 1) / 2)
              else D.ops.one) := by
            unfold g4OrthFkMat?; dsimp only; rw [ite_eq_right (by simpa using hp2)]
          set q0_fin := evalQuadMat D.ops D.d D.formMat v₀
          set q1_fin := evalQuadMat D.ops D.d D.formMat v₁
          set u0_fin := D.ops.pow q0_fin ((D.p ^ k - 1) / 2)
          set u1_fin := D.ops.pow q1_fin ((D.p ^ k - 1) / 2)
          set Ak := ffDiagMat D.ops fun i =>
            if i.1 == hyp.length then u0_fin else if i.1 == hyp.length + 1 then u1_fin else D.ops.one
          have hq0_eq : eF ⟨q0_fin⟩ = Q (fun r => eF ⟨v₀ r⟩) := evalQuadMat_eq G.hOps eF D.formMat v₀
          have hq1_eq : eF ⟨q1_fin⟩ = Q (fun r => eF ⟨v₁ r⟩) := evalQuadMat_eq G.hOps eF D.formMat v₁
          have hu0_eq : eF ⟨u0_fin⟩ = (Q (fun r => eF ⟨v₀ r⟩)) ^ ((D.p ^ k - 1) / 2) := by
            dsimp only [u0_fin]
            rw [show (⟨D.ops.pow q0_fin ((D.p ^ k - 1) / 2)⟩ : FFCarrier D.q D.ops) =
              ⟨q0_fin⟩ ^ ((D.p ^ k - 1) / 2) from FFOps.pow_eq D.ops G.hOps _ _, map_pow, hq0_eq]
          have hu1_eq : eF ⟨u1_fin⟩ = (Q (fun r => eF ⟨v₁ r⟩)) ^ ((D.p ^ k - 1) / 2) := by
            dsimp only [u1_fin]
            rw [show (⟨D.ops.pow q1_fin ((D.p ^ k - 1) / 2)⟩ : FFCarrier D.q D.ops) =
              ⟨q1_fin⟩ ^ ((D.p ^ k - 1) / 2) from FFOps.pow_eq D.ops G.hOps _ _, map_pow, hq1_eq]
          have hu0_ne : eF ⟨u0_fin⟩ ≠ 0 := by rw [hu0_eq]; exact pow_ne_zero _ hq0
          have hu1_ne : eF ⟨u1_fin⟩ ≠ 0 := by rw [hu1_eq]; exact pow_ne_zero _ hq1
          have hpk_odd : Odd (D.p ^ k) := (G.hp.out.odd_of_ne_two hp2).pow
          have hpk_pos : 1 ≤ D.p ^ k := Nat.one_le_pow _ _ G.hp.out.pos
          have hexp : (D.p ^ k - 1) / 2 * 2 + 1 = D.p ^ k := by obtain ⟨t, ht⟩ := hpk_odd; omega
          have hu0_sq : eF ⟨u0_fin⟩ * eF ⟨u0_fin⟩ * Q (fun r => eF ⟨v₀ r⟩) = σ_k (Q (fun r => eF ⟨v₀ r⟩)) := by
            rw [hu0_eq, ← sq, ← pow_mul, ← pow_succ, hexp, frobPowRingAut_apply]
          have hu1_sq : eF ⟨u1_fin⟩ * eF ⟨u1_fin⟩ * Q (fun r => eF ⟨v₁ r⟩) = σ_k (Q (fun r => eF ⟨v₁ r⟩)) := by
            rw [hu1_eq, ← sq, ← pow_mul, ← pow_succ, hexp, frobPowRingAut_apply]
          let diag : Fin D.d → K := fun i =>
            if i.1 = hyp.length then eF ⟨u0_fin⟩ else if i.1 = hyp.length + 1 then eF ⟨u1_fin⟩ else 1
          have hdiag_nz : ∀ i, diag i ≠ 0 := fun i => by
            dsimp only [diag]; split_ifs; exact hu0_ne; exact hu1_ne; exact one_ne_zero
          let LAk : V ≃ₗ[K] V :=
            { toFun := fun v i => diag i * v i
              invFun := fun v i => (diag i)⁻¹ * v i
              left_inv := fun v => by ext i; dsimp only; exact inv_mul_cancel_left₀ (hdiag_nz i) _
              right_inv := fun v => by ext i; dsimp only; exact mul_inv_cancel_left₀ (hdiag_nz i) _
              map_add' := fun u v => by ext i; rw [Pi.add_apply, mul_add]; rfl
              map_smul' := fun c v => by ext i; change diag i * (c * v i) = c * (diag i * v i); ring }
          have hLAk : ∀ v : Fin D.d → Fin D.q,
              (fun i => eF ⟨ffMatMulVec D.ops Ak v i⟩) = LAk (fun i => eF ⟨v i⟩) := fun v => by
            ext i; rw [ffMatMulVec_eq G.hOps eF]
            change ∑ j : Fin D.d, eF ⟨Ak i j⟩ * eF ⟨v j⟩ = diag i * eF ⟨v i⟩
            rw [Finset.sum_eq_single i]
            · dsimp only [Ak, ffDiagMat, diag]; rw [ite_eq_left (beq_self_eq_true i)]
              by_cases hi0 : i.1 = hyp.length
              · have hi1 : i.1 ≠ hyp.length + 1 := by omega
                simp [hi0, hi1]
              · by_cases hi1 : i.1 = hyp.length + 1
                · simp [hi0, hi1]
                · simp [hi0, hi1, show (⟨D.ops.one⟩ : FFCarrier D.q D.ops) = 1 from rfl]
            · intro j _ hj
              dsimp only [Ak, ffDiagMat]; rw [ite_eq_right (by simpa using hj.symm)]
              rw [show (⟨D.ops.zero⟩ : FFCarrier D.q D.ops) = 0 from rfl, map_zero, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hQLAk : ∀ u : V, Q (LB (LAk (fun i => σ_k (u i)))) = σ_k (Q (LB u)) := fun u => by
            have h1 := hQ_form (LAk (fun i => σ_k (u i)))
            have h2 := hQ_form u
            dsimp only [orthAnisoQuadB] at h1 h2
            rw [if_neg hp2] at h1 h2
            rw [h1, h2, hσk_add, map_sum σ_k, hσk_add, hσk_mul, hσk_mul, hσk_mul, hσk_mul]
            congr 1
            · refine Finset.sum_congr rfl fun r _ => ?_
              have hlt0 : 2 * r.1 < D.d := by omega
              have hlt1 : 2 * r.1 + 1 < D.d := by omega
              rw [vecAtOr0_lt _ hlt0, vecAtOr0_lt _ hlt1, vecAtOr0_lt _ hlt0, vecAtOr0_lt _ hlt1]
              dsimp only [LAk, LinearEquiv.coe_mk, diag]
              have ha0 : 2 * r.1 ≠ hyp.length := by omega
              have ha1 : 2 * r.1 ≠ hyp.length + 1 := by omega
              have hb0 : 2 * r.1 + 1 ≠ hyp.length := by omega
              have hb1 : 2 * r.1 + 1 ≠ hyp.length + 1 := by omega
              change (if 2 * r.1 = hyp.length then _ else if 2 * r.1 = hyp.length + 1 then _ else _) * σ_k _ *
                  ((if 2 * r.1 + 1 = hyp.length then _ else if 2 * r.1 + 1 = hyp.length + 1 then _ else _) * σ_k _) = _
              rw [ite_eq_right ha0, ite_eq_right ha1, ite_eq_right hb0, ite_eq_right hb1, one_mul, one_mul, hσk_mul]
            · rw [vecAtOr0_lt _ (by omega : hyp.length < D.d), vecAtOr0_lt _ hhyp_len2,
                vecAtOr0_lt _ (by omega : hyp.length < D.d), vecAtOr0_lt _ hhyp_len2]
              dsimp only [LAk, LinearEquiv.coe_mk, diag]
              have hne : hyp.length + 1 ≠ hyp.length := by omega
              change _ * ((if hyp.length = hyp.length then _ else _) * σ_k _ *
                  ((if hyp.length = hyp.length then _ else _) * σ_k _)) +
                  _ * ((if hyp.length + 1 = hyp.length then _ else if hyp.length + 1 = hyp.length + 1 then _ else _) * σ_k _ *
                  ((if hyp.length + 1 = hyp.length then _ else if hyp.length + 1 = hyp.length + 1 then _ else _) * σ_k _)) = _
              rw [ite_eq_left rfl, ite_eq_right hne, ite_eq_left rfl]
              rw [← hu0_sq, ← hu1_sq]; ring
          obtain ⟨h1, h2, h3, h4, h5⟩ := hmk LAk hQLAk
          exact ⟨Ak, LAk, _, hAk_def, hLAk, h1, h2, h3, h4, h5⟩
      | cons _ _ => simp at haniso

end

end GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer
