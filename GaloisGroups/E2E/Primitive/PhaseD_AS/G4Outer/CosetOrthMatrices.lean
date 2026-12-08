import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.CosetOrthHelpers

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer

open Equiv Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.PhaseC_HA
open scoped LinearAlgebra.Projectivization

noncomputable section

lemma g4Orth_mR1_even2_spec {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (hPrimLit : PrimitiveLiterature)
    (hk : D.kind = .orth) (hp2 : D.p = 2) {hyp aniso : List (Fin D.d → Fin D.q)}
    (hv : verifyOrthWittB D.ops D.p D.d D.formMat hyp aniso = true)
    (LB : let _ : Fact D.p.Prime := G.hp
      (Fin D.d → GaloisField D.p D.e) ≃ₗ[GaloisField D.p D.e] (Fin D.d → GaloisField D.p D.e))
    (hLB_std : let _ : Fact D.p.Prime := G.hp
      ∀ i : Fin D.d, LB (Pi.single i 1) =
        fun r => G.eF ⟨((hyp ++ aniso).getD i.1 (fun _ => D.ops.zero)) r⟩) :
    letI : Fact D.p.Prime := G.hp
    letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
    let K := GaloisField D.p D.e
    let V := Fin D.d → K
    let Q := quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
    let mR1 : Fin D.d → Fin D.d → Fin D.q := fun i j =>
      if i.1 < 2 && j.1 < 2 then (if i != j then D.ops.one else D.ops.zero)
      else (if i == j then D.ops.one else D.ops.zero)
    ∃ LR1 : V ≃ₗ[K] V,
      (∀ v : Fin D.d → Fin D.q,
        (fun i => G.eF ⟨ffMatMulVec D.ops mR1 v i⟩) = LR1 (fun i => G.eF ⟨v i⟩)) ∧
      let LR1_V : V ≃ₗ[K] V := LB.symm.trans (LR1.trans LB)
      LR1_V.toEquiv ∈ GOV K V Q ∧ LR1_V.toEquiv ∉ OmegaV K V Q ∧
      (∀ x : V, Q (LR1_V x) = Q x) := by
  letI : Fact D.p.Prime := G.hp
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let eF := G.eF
  let K := GaloisField D.p D.e
  let V := Fin D.d → K
  let Q := quadFormOfMat (fun x => eF ⟨x⟩) D.formMat
  have hd9 := G.hd9
  have h2zero : (2 : K) = 0 := by
    have h := (CharP.cast_eq_zero_iff K D.p 2).2 (by rw [hp2])
    simpa using h
  have add_self_zero : ∀ z : K, z + z = 0 := fun z => by rw [← two_mul, h2zero, zero_mul]
  let mR1 : Fin D.d → Fin D.d → Fin D.q := fun i j =>
    if i.1 < 2 && j.1 < 2 then (if i != j then D.ops.one else D.ops.zero)
    else (if i == j then D.ops.one else D.ops.zero)
  let swap01 : Fin D.d → Fin D.d := fun i =>
    if i.1 = 0 then ⟨1, by omega⟩ else if i.1 = 1 then ⟨0, by omega⟩ else i
  have hswap_inv : ∀ i : Fin D.d, swap01 (swap01 i) = i := fun i => by
    dsimp only [swap01]
    by_cases h0 : i.1 = 0
    · simp [h0, Fin.ext_iff]
    · by_cases h1 : i.1 = 1
      · simp [h0, h1, Fin.ext_iff]
      · simp [h0, h1]
  let LR1 : V ≃ₗ[K] V :=
    { toFun := fun v i => v (swap01 i)
      invFun := fun v i => v (swap01 i)
      left_inv := fun v => by ext i; dsimp only; rw [hswap_inv]
      right_inv := fun v => by ext i; dsimp only; rw [hswap_inv]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hLR1 : ∀ v : Fin D.d → Fin D.q,
      (fun i => eF ⟨ffMatMulVec D.ops mR1 v i⟩) = LR1 (fun i => eF ⟨v i⟩) := fun v => by
    ext i; rw [ffMatMulVec_eq G.hOps eF]
    change ∑ j : Fin D.d, eF ⟨mR1 i j⟩ * eF ⟨v j⟩ = eF ⟨v (swap01 i)⟩
    rw [Finset.sum_eq_single (swap01 i)]
    · have hm : mR1 i (swap01 i) = D.ops.one := by
        dsimp only [mR1, swap01]
        by_cases h0 : i.1 = 0
        · have hne : (i != ⟨1, by omega⟩) = true :=
            bne_iff_ne.2 (fun h => by have hv : i.1 = 1 := congrArg Fin.val h; omega)
          simp [h0, hne]
        · by_cases h1 : i.1 = 1
          · have hne : (i != ⟨0, by omega⟩) = true :=
              bne_iff_ne.2 (fun h => by have hv : i.1 = 0 := congrArg Fin.val h; omega)
            simp [h0, h1, hne]
          · have hi2 : ¬ i.1 < 2 := by omega
            simp [h0, h1, hi2]
      rw [hm, show (⟨D.ops.one⟩ : FFCarrier D.q D.ops) = 1 from rfl, map_one, one_mul]
    · intro j _ hj
      have hm0 : mR1 i j = D.ops.zero := by
        dsimp only [mR1, swap01] at hj ⊢
        by_cases hi0 : i.1 = 0
        · rw [if_pos hi0] at hj
          have hi2 : i.1 < 2 := by omega
          by_cases hj2 : j.1 < 2
          · rw [ite_eq_left (by simp [hi2, hj2])]
            have hij : i = j := Fin.ext (by have : j.1 ≠ 1 := fun h => hj (Fin.ext h); omega)
            simp [hij]
          · rw [ite_eq_right (by simp [hj2]), ite_eq_right (by simp [show i ≠ j from fun h => by subst h; omega])]
        · by_cases hi1 : i.1 = 1
          · rw [if_neg hi0, if_pos hi1] at hj
            have hi2 : i.1 < 2 := by omega
            by_cases hj2 : j.1 < 2
            · rw [ite_eq_left (by simp [hi2, hj2])]
              have hij : i = j := Fin.ext (by have : j.1 ≠ 0 := fun h => hj (Fin.ext h); omega)
              simp [hij]
            · rw [ite_eq_right (by simp [hj2]), ite_eq_right (by simp [show i ≠ j from fun h => by subst h; omega])]
          · rw [if_neg hi0, if_neg hi1] at hj
            have hij : i ≠ j := hj.symm
            rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
              ite_eq_right (by simpa [beq_iff_eq] using hij)]
      rw [hm0, show (⟨D.ops.zero⟩ : FFCarrier D.q D.ops) = 0 from rfl, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hlen_d : hyp.length + aniso.length = D.d := (verifyOrthWittB_dims G.hOps eF hv).2.2
  obtain ⟨hm, hQ_form, hB_form⟩ := g4Orth_basis_form G.hOps eF D.formMat hyp aniso hv LB hLB_std
  have hhyp2 : 2 ≤ hyp.length := by
    have : aniso.length ≤ 2 := (verifyOrthWittB_dims G.hOps eF hv).2.1
    omega
  have hm1 : 1 ≤ hyp.length / 2 := by omega
  let LR1_V : V ≃ₗ[K] V := LB.symm.trans (LR1.trans LB)
  have hQ_pres : ∀ x : V, Q (LR1_V x) = Q x := fun x => by
    dsimp only [LR1_V, LinearEquiv.trans_apply]
    conv_rhs => rw [← LB.apply_symm_apply x]
    rw [hQ_form, hQ_form]
    have hs_ge2 : ∀ i : ℕ, 2 ≤ i → vecAtOr0 (LR1 (LB.symm x)) i = vecAtOr0 (LB.symm x) i := fun i hi => by
      dsimp only [vecAtOr0]; split_ifs with hid
      · change (LB.symm x) (if (⟨i, hid⟩ : Fin D.d).1 = 0 then ⟨1, by omega⟩ else
          if (⟨i, hid⟩ : Fin D.d).1 = 1 then ⟨0, by omega⟩ else ⟨i, hid⟩) = (LB.symm x) ⟨i, hid⟩
        have h0 : (⟨i, hid⟩ : Fin D.d).1 ≠ 0 := show i ≠ 0 by omega
        have h1 : (⟨i, hid⟩ : Fin D.d).1 ≠ 1 := show i ≠ 1 by omega
        rw [if_neg h0, if_neg h1]
      · rfl
    congr 1
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hm1⟩ : Fin (hyp.length / 2))),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hm1⟩ : Fin (hyp.length / 2)))]
      congr 1
      · change vecAtOr0 (LR1 (LB.symm x)) 0 * vecAtOr0 (LR1 (LB.symm x)) 1 =
          vecAtOr0 (LB.symm x) 0 * vecAtOr0 (LB.symm x) 1
        rw [vecAtOr0_lt _ (by omega : 0 < D.d), vecAtOr0_lt _ (by omega : 1 < D.d),
          vecAtOr0_lt _ (by omega : 0 < D.d), vecAtOr0_lt _ (by omega : 1 < D.d)]
        change (LB.symm x) (swap01 ⟨0, by omega⟩) * (LB.symm x) (swap01 ⟨1, by omega⟩) =
          (LB.symm x) ⟨0, by omega⟩ * (LB.symm x) ⟨1, by omega⟩
        simp only [swap01, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega]
        ring
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hr0 : 1 ≤ r.1 := Nat.pos_of_ne_zero fun h => (Finset.mem_erase.1 hr).1 (Fin.ext h)
        rw [hs_ge2 _ (by omega), hs_ge2 _ (by omega)]
    · rw [hs_ge2 _ hhyp2, hs_ge2 _ (by omega)]
  have hsp := G.hKindSpec; rw [hk] at hsp; dsimp only at hsp
  rcases hsp with ⟨_, _, hQnd, _⟩
  obtain ⟨_, _, _, _, hev, _⟩ := hPrimLit.classicalPolarTrans.2 D.p D.e D.d Q G.he (by omega) hQnd
  obtain ⟨_, htrans_nonOm⟩ := hev hp2
  let u0 : Fin D.d → K := Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, by omega⟩ 1
  let v0 : V := LB u0
  have hu0_ge2 : ∀ i : ℕ, 2 ≤ i → vecAtOr0 u0 i = 0 := fun i hi => by
    dsimp only [vecAtOr0]; split_ifs with hid
    · have h0 : (⟨i, hid⟩ : Fin D.d) ≠ ⟨0, by omega⟩ := fun h => by
        have hv : i = 0 := congrArg Fin.val h; omega
      have h1 : (⟨i, hid⟩ : Fin D.d) ≠ ⟨1, by omega⟩ := fun h => by
        have hv : i = 1 := congrArg Fin.val h; omega
      change u0 ⟨i, hid⟩ = 0
      simp [u0, Pi.single_apply, h0, h1]
    · rfl
  have hv0_Q : Q v0 = 1 := by
    dsimp only [v0]; rw [hQ_form u0]
    have hhyp_sum : (∑ r : Fin (hyp.length / 2), vecAtOr0 u0 (2 * r.1) * vecAtOr0 u0 (2 * r.1 + 1)) = 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hm1⟩ : Fin (hyp.length / 2)))]
      have hr0 : vecAtOr0 u0 0 * vecAtOr0 u0 1 = 1 := by
        rw [vecAtOr0_lt _ (by omega : 0 < D.d), vecAtOr0_lt _ (by omega : 1 < D.d)]
        have hne : (⟨0, by omega⟩ : Fin D.d) ≠ ⟨1, by omega⟩ := fun h => by
          have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega
        simp [u0, Pi.single_apply, hne, hne.symm]
      have hrem : ∑ r ∈ Finset.univ.erase (⟨0, hm1⟩ : Fin (hyp.length / 2)),
          vecAtOr0 u0 (2 * r.1) * vecAtOr0 u0 (2 * r.1 + 1) = 0 :=
        Finset.sum_eq_zero fun r hr => by
          have hr1 : 1 ≤ r.1 := Nat.pos_of_ne_zero fun h => (Finset.mem_erase.1 hr).1 (Fin.ext h)
          rw [hu0_ge2 (2 * r.1) (by omega), zero_mul]
      simp only [Fin.val_zero, mul_zero, zero_add, hr0, hrem, add_zero]
    rw [hhyp_sum, hu0_ge2 _ hhyp2, hu0_ge2 _ (by omega)]
    cases aniso with
    | nil => simp [orthAnisoQuadB]
    | cons _ tl => cases tl with
      | nil => simp [orthAnisoQuadB]
      | cons _ tl2 => cases tl2 with
        | nil => dsimp [orthAnisoQuadB]; split_ifs <;> simp
        | cons _ _ => simp [orthAnisoQuadB]
  obtain ⟨t, _, ht_nOm, ht_act⟩ := htrans_nonOm v0 (by rw [hv0_Q]; exact one_ne_zero)
  have ht_eq : t = LR1_V.toEquiv := by
    apply Equiv.ext; intro x
    have hx_eq : x = LB (LB.symm x) := (LB.apply_symm_apply x).symm
    conv_lhs => rw [hx_eq]
    rw [ht_act, hv0_Q, div_one]
    have hBx : QuadraticMap.polarBilin Q (LB (LB.symm x)) (LB u0) =
        (LB.symm x) ⟨0, by omega⟩ + (LB.symm x) ⟨1, by omega⟩ := by
      rw [hB_form]
      have hhyp_b : (∑ r : Fin (hyp.length / 2),
          (vecAtOr0 (LB.symm x) (2 * r.1) * vecAtOr0 u0 (2 * r.1 + 1) +
           vecAtOr0 (LB.symm x) (2 * r.1 + 1) * vecAtOr0 u0 (2 * r.1))) =
          (LB.symm x) ⟨0, by omega⟩ + (LB.symm x) ⟨1, by omega⟩ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hm1⟩ : Fin (hyp.length / 2)))]
        have hu0 : u0 ⟨0, by omega⟩ = 1 := by
          have hne : (⟨0, by omega⟩ : Fin D.d) ≠ ⟨1, by omega⟩ := fun h => by
            have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega
          simp [u0, Pi.single_apply, hne, hne.symm]
        have hu1 : u0 ⟨1, by omega⟩ = 1 := by
          have hne : (⟨1, by omega⟩ : Fin D.d) ≠ ⟨0, by omega⟩ := fun h => by
            have hv : (1 : ℕ) = 0 := congrArg Fin.val h; omega
          simp [u0, Pi.single_apply, hne, hne.symm]
        have hrem : ∑ r ∈ Finset.univ.erase (⟨0, hm1⟩ : Fin (hyp.length / 2)),
            (vecAtOr0 (LB.symm x) (2 * r.1) * vecAtOr0 u0 (2 * r.1 + 1) +
             vecAtOr0 (LB.symm x) (2 * r.1 + 1) * vecAtOr0 u0 (2 * r.1)) = 0 :=
          Finset.sum_eq_zero fun r hr => by
            have hr1 : 1 ≤ r.1 := Nat.pos_of_ne_zero fun h => (Finset.mem_erase.1 hr).1 (Fin.ext h)
            rw [hu0_ge2 (2 * r.1 + 1) (by omega), hu0_ge2 (2 * r.1) (by omega), mul_zero, mul_zero, add_zero]
        change (vecAtOr0 (LB.symm x) 0 * vecAtOr0 u0 1 + vecAtOr0 (LB.symm x) 1 * vecAtOr0 u0 0) + _ = _
        rw [vecAtOr0_lt _ (by omega : 0 < D.d), vecAtOr0_lt _ (by omega : 1 < D.d),
          vecAtOr0_lt _ (by omega : 0 < D.d), vecAtOr0_lt _ (by omega : 1 < D.d), hu0, hu1, hrem,
          mul_one, mul_one, add_zero]
      rw [hhyp_b, hu0_ge2 _ hhyp2, hu0_ge2 _ (by omega)]
      cases aniso with
      | nil => simp [orthAnisoBilin]
      | cons _ tl => cases tl with
        | nil => simp [orthAnisoBilin]
        | cons _ tl2 => cases tl2 with
          | nil => dsimp [orthAnisoBilin]; split_ifs <;> simp
          | cons _ _ => simp [orthAnisoBilin]
    dsimp only [v0]
    rw [hBx, ← _root_.map_smul LB, ← _root_.map_add LB]
    change LB _ = LB (LR1 (LB.symm x))
    congr 1; ext i
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u0, LR1, swap01]
    change _ = (LB.symm x) (if i.1 = 0 then ⟨1, by omega⟩ else if i.1 = 1 then ⟨0, by omega⟩ else i)
    by_cases hi0 : i.1 = 0
    · have heq0 : i = ⟨0, by omega⟩ := Fin.ext hi0
      have hne : (⟨0, by omega⟩ : Fin D.d) ≠ ⟨1, by omega⟩ := fun h => by
        have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega
      rw [if_pos hi0, heq0]
      simp only [Pi.add_apply, Pi.single_apply, ↓reduceIte, hne, add_zero, mul_one]
      calc (LB.symm x) ⟨0, by omega⟩ + ((LB.symm x) ⟨0, by omega⟩ + (LB.symm x) ⟨1, by omega⟩)
          = ((LB.symm x) ⟨0, by omega⟩ + (LB.symm x) ⟨0, by omega⟩) + (LB.symm x) ⟨1, by omega⟩ := by ring
        _ = (LB.symm x) ⟨1, by omega⟩ := by rw [add_self_zero, zero_add]
    · by_cases hi1 : i.1 = 1
      · have heq1 : i = ⟨1, by omega⟩ := Fin.ext hi1
        have hne : (⟨1, by omega⟩ : Fin D.d) ≠ ⟨0, by omega⟩ := fun h => by
          have hv : (1 : ℕ) = 0 := congrArg Fin.val h; omega
        rw [if_neg hi0, if_pos hi1, heq1]
        simp only [Pi.add_apply, Pi.single_apply, ↓reduceIte, hne, zero_add, mul_one]
        calc (LB.symm x) ⟨1, by omega⟩ + ((LB.symm x) ⟨0, by omega⟩ + (LB.symm x) ⟨1, by omega⟩)
            = (LB.symm x) ⟨0, by omega⟩ + ((LB.symm x) ⟨1, by omega⟩ + (LB.symm x) ⟨1, by omega⟩) := by ring
          _ = (LB.symm x) ⟨0, by omega⟩ := by rw [add_self_zero, add_zero]
      · have h0 : i ≠ ⟨0, by omega⟩ := fun h => hi0 (congrArg Fin.val h)
        have h1 : i ≠ ⟨1, by omega⟩ := fun h => hi1 (congrArg Fin.val h)
        rw [if_neg hi0, if_neg hi1]
        simp [Pi.single_apply, h0, h1]
  refine ⟨LR1, hLR1, ⟨LR1_V, rfl, hQ_pres⟩, ?_, hQ_pres⟩
  rw [← ht_eq]; exact ht_nOm

lemma g4Orth_mR1_odd_spec {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (hp2 : D.p ≠ 2)
    {hyp aniso : List (Fin D.d → Fin D.q)}
    (hv : verifyOrthWittB D.ops D.p D.d D.formMat hyp aniso = true)
    (LB : let _ : Fact D.p.Prime := G.hp
      (Fin D.d → GaloisField D.p D.e) ≃ₗ[GaloisField D.p D.e] (Fin D.d → GaloisField D.p D.e))
    (hLB_std : let _ : Fact D.p.Prime := G.hp
      ∀ i : Fin D.d, LB (Pi.single i 1) =
        fun r => G.eF ⟨((hyp ++ aniso).getD i.1 (fun _ => D.ops.zero)) r⟩) :
    letI : Fact D.p.Prime := G.hp
    letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
    let K := GaloisField D.p D.e
    let V := Fin D.d → K
    let Q := quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
    let mR1 : Fin D.d → Fin D.d → Fin D.q := fun i j =>
      if i.1 < 2 && j.1 < 2 then (if i != j then D.ops.neg D.ops.one else D.ops.zero)
      else (if i == j then D.ops.one else D.ops.zero)
    ∃ LR1 : V ≃ₗ[K] V,
      (∀ v : Fin D.d → Fin D.q,
        (fun i => G.eF ⟨ffMatMulVec D.ops mR1 v i⟩) = LR1 (fun i => G.eF ⟨v i⟩)) ∧
      let LR1_V : V ≃ₗ[K] V := LB.symm.trans (LR1.trans LB)
      LR1_V.toEquiv ∈ GOV K V Q ∧ LR1_V.toEquiv ∉ SOV K V Q ∧
      (∀ x : V, Q (LR1_V x) = Q x) := by
  letI : Fact D.p.Prime := G.hp
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let eF := G.eF
  let K := GaloisField D.p D.e
  let V := Fin D.d → K
  let Q := quadFormOfMat (fun x => eF ⟨x⟩) D.formMat
  have hd9 := G.hd9
  let mR1 : Fin D.d → Fin D.d → Fin D.q := fun i j =>
    if i.1 < 2 && j.1 < 2 then (if i != j then D.ops.neg D.ops.one else D.ops.zero)
    else (if i == j then D.ops.one else D.ops.zero)
  let swap01 : Fin D.d → Fin D.d := fun i =>
    if i.1 = 0 then ⟨1, by omega⟩ else if i.1 = 1 then ⟨0, by omega⟩ else i
  let sgn01 : Fin D.d → K := fun i => if i.1 < 2 then -1 else 1
  have hswap_inv : ∀ i : Fin D.d, swap01 (swap01 i) = i := fun i => by
    dsimp only [swap01]
    by_cases h0 : i.1 = 0
    · simp [h0, Fin.ext_iff]
    · by_cases h1 : i.1 = 1
      · simp [h0, h1, Fin.ext_iff]
      · simp [h0, h1]
  have hsgn_swap : ∀ i : Fin D.d, sgn01 (swap01 i) * sgn01 i = 1 := fun i => by
    dsimp only [swap01, sgn01]
    by_cases h0 : i.1 = 0
    · simp [h0]
    · by_cases h1 : i.1 = 1
      · simp [h0, h1]
      · simp [h0, h1]; split_ifs <;> norm_num
  let LR1 : V ≃ₗ[K] V :=
    { toFun := fun v i => sgn01 i * v (swap01 i)
      invFun := fun v i => sgn01 i * v (swap01 i)
      left_inv := fun v => by ext i; dsimp only; rw [hswap_inv, ← mul_assoc, mul_comm (sgn01 i), hsgn_swap, one_mul]
      right_inv := fun v => by ext i; dsimp only; rw [hswap_inv, ← mul_assoc, mul_comm (sgn01 i), hsgn_swap, one_mul]
      map_add' := fun u v => funext fun i => by
        change sgn01 i * (u (swap01 i) + v (swap01 i)) = sgn01 i * u (swap01 i) + sgn01 i * v (swap01 i); ring
      map_smul' := fun c v => funext fun i => by
        change sgn01 i * (c * v (swap01 i)) = c * (sgn01 i * v (swap01 i)); ring }
  have hLR1 : ∀ v : Fin D.d → Fin D.q,
      (fun i => eF ⟨ffMatMulVec D.ops mR1 v i⟩) = LR1 (fun i => eF ⟨v i⟩) := fun v => by
    ext i; rw [ffMatMulVec_eq G.hOps eF]
    change ∑ j : Fin D.d, eF ⟨mR1 i j⟩ * eF ⟨v j⟩ = sgn01 i * eF ⟨v (swap01 i)⟩
    rw [Finset.sum_eq_single (swap01 i)]
    · by_cases hi2 : i.1 < 2
      · have hm : mR1 i (swap01 i) = D.ops.neg D.ops.one := by
          have hd9 := G.hd9
          rcases (by omega : i.1 = 0 ∨ i.1 = 1) with h0 | h1
          · have hne : i ≠ ⟨1, by omega⟩ := fun h => by
              have hv : i.1 = 1 := congrArg Fin.val h; omega
            simp [mR1, swap01, h0, hne]
          · have hne : i ≠ ⟨0, by omega⟩ := fun h => by
              have hv : i.1 = 0 := congrArg Fin.val h; omega
            have h0n : i.1 ≠ 0 := by omega
            simp [mR1, swap01, h0n, h1, hne]
        rw [hm, show (⟨D.ops.neg D.ops.one⟩ : FFCarrier D.q D.ops) = -1 from rfl, map_neg, map_one]
        dsimp only [sgn01]; rw [if_pos hi2]
      · have hm : mR1 i (swap01 i) = D.ops.one := by
          have h0 : i.1 ≠ 0 := by omega
          have h1 : i.1 ≠ 1 := by omega
          dsimp only [mR1, swap01]
          rw [if_neg h0, if_neg h1]
          simp [hi2]
        rw [hm, show (⟨D.ops.one⟩ : FFCarrier D.q D.ops) = 1 from rfl, map_one]
        dsimp only [sgn01]; rw [if_neg hi2]
    · intro j _ hj
      have hm0 : mR1 i j = D.ops.zero := by
        dsimp only [mR1, swap01] at hj ⊢
        by_cases hi0 : i.1 = 0
        · rw [if_pos hi0] at hj
          have hi2 : i.1 < 2 := by omega
          by_cases hj2 : j.1 < 2
          · rw [ite_eq_left (by simp [hi2, hj2])]
            have hij : i = j := Fin.ext (by have : j.1 ≠ 1 := fun h => hj (Fin.ext h); omega)
            simp [hij]
          · rw [ite_eq_right (by simp [hj2]), ite_eq_right (by simp [show i ≠ j from fun h => by subst h; omega])]
        · by_cases hi1 : i.1 = 1
          · rw [if_neg hi0, if_pos hi1] at hj
            have hi2 : i.1 < 2 := by omega
            by_cases hj2 : j.1 < 2
            · rw [ite_eq_left (by simp [hi2, hj2])]
              have hij : i = j := Fin.ext (by have : j.1 ≠ 0 := fun h => hj (Fin.ext h); omega)
              simp [hij]
            · rw [ite_eq_right (by simp [hj2]), ite_eq_right (by simp [show i ≠ j from fun h => by subst h; omega])]
          · rw [if_neg hi0, if_neg hi1] at hj
            have hij : i ≠ j := hj.symm
            rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
              ite_eq_right (by simpa [beq_iff_eq] using hij)]
      rw [hm0, show (⟨D.ops.zero⟩ : FFCarrier D.q D.ops) = 0 from rfl, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hlen_d : hyp.length + aniso.length = D.d := (verifyOrthWittB_dims G.hOps eF hv).2.2
  obtain ⟨hm, hQ_form, _⟩ := g4Orth_basis_form G.hOps eF D.formMat hyp aniso hv LB hLB_std
  have hhyp2 : 2 ≤ hyp.length := by
    have : aniso.length ≤ 2 := (verifyOrthWittB_dims G.hOps eF hv).2.1
    omega
  have hm1 : 1 ≤ hyp.length / 2 := by omega
  let LR1_V : V ≃ₗ[K] V := LB.symm.trans (LR1.trans LB)
  have hQ_pres : ∀ x : V, Q (LR1_V x) = Q x := fun x => by
    dsimp only [LR1_V, LinearEquiv.trans_apply]
    conv_rhs => rw [← LB.apply_symm_apply x]
    rw [hQ_form, hQ_form]
    have hs_ge2 : ∀ i : ℕ, 2 ≤ i → vecAtOr0 (LR1 (LB.symm x)) i = vecAtOr0 (LB.symm x) i := fun i hi => by
      dsimp only [vecAtOr0]; split_ifs with hid
      · change sgn01 ⟨i, hid⟩ * (LB.symm x) (if (⟨i, hid⟩ : Fin D.d).1 = 0 then ⟨1, by omega⟩ else
            if (⟨i, hid⟩ : Fin D.d).1 = 1 then ⟨0, by omega⟩ else ⟨i, hid⟩) = (LB.symm x) ⟨i, hid⟩
        have h0 : (⟨i, hid⟩ : Fin D.d).1 ≠ 0 := show i ≠ 0 by omega
        have h1 : (⟨i, hid⟩ : Fin D.d).1 ≠ 1 := show i ≠ 1 by omega
        have hs1 : sgn01 ⟨i, hid⟩ = 1 := if_neg (show ¬ (⟨i, hid⟩ : Fin D.d).1 < 2 from show ¬ i < 2 by omega)
        rw [hs1, one_mul, if_neg h0, if_neg h1]
      · rfl
    congr 1
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hm1⟩ : Fin (hyp.length / 2))),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hm1⟩ : Fin (hyp.length / 2)))]
      congr 1
      · change vecAtOr0 (LR1 (LB.symm x)) 0 * vecAtOr0 (LR1 (LB.symm x)) 1 =
          vecAtOr0 (LB.symm x) 0 * vecAtOr0 (LB.symm x) 1
        rw [vecAtOr0_lt _ (by omega : 0 < D.d), vecAtOr0_lt _ (by omega : 1 < D.d),
          vecAtOr0_lt _ (by omega : 0 < D.d), vecAtOr0_lt _ (by omega : 1 < D.d)]
        change (sgn01 ⟨0, by omega⟩ * (LB.symm x) (swap01 ⟨0, by omega⟩)) *
            (sgn01 ⟨1, by omega⟩ * (LB.symm x) (swap01 ⟨1, by omega⟩)) =
          (LB.symm x) ⟨0, by omega⟩ * (LB.symm x) ⟨1, by omega⟩
        simp only [swap01, sgn01, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (0 : ℕ) < 2 by omega, show (1 : ℕ) < 2 by omega]
        ring
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hr0 : 1 ≤ r.1 := Nat.pos_of_ne_zero fun h => (Finset.mem_erase.1 hr).1 (Fin.ext h)
        rw [hs_ge2 _ (by omega), hs_ge2 _ (by omega)]
    · rw [hs_ge2 _ hhyp2, hs_ge2 _ (by omega)]
  have hdet_LR1 : LinearMap.det (LR1 : V →ₗ[K] V) = -1 := by
    let sw : Equiv.Perm (Fin D.d) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
    have hsw_eq : ∀ i, swap01 i = sw i := fun i => by
      dsimp only [swap01, sw, Equiv.swap_apply_def]
      by_cases h0 : i.1 = 0
      · simp [h0, Fin.ext_iff]
      · by_cases h1 : i.1 = 1
        · simp [h0, h1, Fin.ext_iff]
        · have hne0 : i ≠ ⟨0, by omega⟩ := fun h => h0 (congrArg Fin.val h)
          have hne1 : i ≠ ⟨1, by omega⟩ := fun h => h1 (congrArg Fin.val h)
          simp [h0, h1, hne0, hne1]
    let M : Matrix (Fin D.d) (Fin D.d) K :=
      Matrix.diagonal sgn01 * (1 : Matrix (Fin D.d) (Fin D.d) K).submatrix sw id
    have hmat_eq : LinearMap.toMatrix (Pi.basisFun K (Fin D.d)) (Pi.basisFun K (Fin D.d)) (LR1 : V →ₗ[K] V) = M := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      dsimp only [M, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      change sgn01 i * (Pi.basisFun K (Fin D.d) j) (swap01 i) = sgn01 i * (if sw i = j then 1 else 0)
      rw [Pi.basisFun_apply, Pi.single_apply, hsw_eq i]
    rw [← LinearMap.det_toMatrix (Pi.basisFun K (Fin D.d)) (LR1 : V →ₗ[K] V), hmat_eq, Matrix.det_mul,
      Matrix.det_diagonal, Matrix.det_permute, Matrix.det_one, mul_one]
    have hsw_ne : (⟨0, by omega⟩ : Fin D.d) ≠ ⟨1, by omega⟩ := fun h => by
      have hv := congrArg Fin.val h; dsimp at hv; omega
    have hsign : (Equiv.Perm.sign sw : K) = -1 := by
      rw [Equiv.Perm.sign_swap hsw_ne]; norm_num
    have hprod : (∏ i : Fin D.d, sgn01 i) = 1 := by
      have h01 : sgn01 ⟨0, by omega⟩ = -1 := by dsimp only [sgn01]; rw [if_pos (by omega)]
      have h11 : sgn01 ⟨1, by omega⟩ = -1 := by dsimp only [sgn01]; rw [if_pos (by omega)]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin D.d)),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hsw_ne.symm, Finset.mem_univ _⟩)]
      have hrem : (∏ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, sgn01 i) = 1 :=
        Finset.prod_eq_one fun i hi => by
          have hi1 : i ≠ ⟨1, by omega⟩ := (Finset.mem_erase.1 hi).1
          have hi0 : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
          have h0n : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
          have h1n : i.1 ≠ 1 := fun h => hi1 (Fin.ext h)
          dsimp only [sgn01]; rw [if_neg (by omega)]
      rw [h01, h11, hrem]; norm_num
    rw [hprod, hsign, one_mul]
  have hdet_V : LinearMap.det (LR1_V : V →ₗ[K] V) = -1 := by
    have hcomp : (LR1_V : V →ₗ[K] V) = LB.toLinearMap.comp ((LR1 : V →ₗ[K] V).comp LB.symm.toLinearMap) := rfl
    rw [hcomp, LinearMap.det_comp, LinearMap.det_comp, mul_comm (LinearMap.det LB.toLinearMap),
      mul_assoc, ← LinearMap.det_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, LinearMap.det_id, mul_one, hdet_LR1]
  have hnot_SLV : LR1_V.toEquiv ∉ SLV K V := by
    rintro ⟨L, hLdet, hLeq⟩
    have hL_eq : L = LR1_V := LinearEquiv.ext fun x => DFunLike.congr_fun hLeq x
    have hL_lin : (LR1_V : V →ₗ[K] V) = (L : V →ₗ[K] V) := LinearEquiv.toLinearMap_inj.2 hL_eq.symm
    have hd1 : (LinearMap.det (LR1_V : V →ₗ[K] V)) = 1 := by
      rw [hL_lin, ← LinearEquiv.coe_det]; exact congrArg Units.val hLdet
    rw [hdet_V] at hd1
    have hchar : (2 : K) = 0 := by
      calc (2 : K) = 1 - (-1) := by ring
        _ = 1 - 1 := by rw [hd1]
        _ = 0 := sub_self 1
    have hp_div := CharP.cast_eq_zero_iff K D.p 2 |>.1 (by simpa using hchar)
    have h2eq := (Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 2) G.hp.out.ne_one).1 hp_div
    exact hp2 h2eq.symm
  exact ⟨LR1, hLR1, ⟨LR1_V, rfl, hQ_pres⟩, fun h => hnot_SLV h.2, hQ_pres⟩

lemma g4Orth_mR12_odd_spec {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (hPrimLit : PrimitiveLiterature)
    (hk : D.kind = .orth) (hp2 : D.p ≠ 2) {hyp aniso : List (Fin D.d → Fin D.q)}
    (hv : verifyOrthWittB D.ops D.p D.d D.formMat hyp aniso = true)
    (LB : let _ : Fact D.p.Prime := G.hp
      (Fin D.d → GaloisField D.p D.e) ≃ₗ[GaloisField D.p D.e] (Fin D.d → GaloisField D.p D.e))
    (hLB_std : let _ : Fact D.p.Prime := G.hp
      ∀ i : Fin D.d, LB (Pi.single i 1) =
        fun r => G.eF ⟨((hyp ++ aniso).getD i.1 (fun _ => D.ops.zero)) r⟩) :
    letI : Fact D.p.Prime := G.hp
    letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
    let K := GaloisField D.p D.e
    let V := Fin D.d → K
    let Q := quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
    let prim := ffFindNonSquare D.q D.ops
    let mR12 : Fin D.d → Fin D.d → Fin D.q := ffDiagMat D.ops fun i =>
      if i.1 == 0 then prim else if i.1 == 1 then D.ops.inv prim else D.ops.one
    ∃ LR12 : V ≃ₗ[K] V,
      (∀ v : Fin D.d → Fin D.q,
        (fun i => G.eF ⟨ffMatMulVec D.ops mR12 v i⟩) = LR12 (fun i => G.eF ⟨v i⟩)) ∧
      let LR12_V : V ≃ₗ[K] V := LB.symm.trans (LR12.trans LB)
      LR12_V.toEquiv ∈ SOV K V Q ∧ LR12_V.toEquiv ∉ OmegaV K V Q ∧
      (∀ x : V, Q (LR12_V x) = Q x) := by
  letI : Fact D.p.Prime := G.hp
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let eF := G.eF
  let K := GaloisField D.p D.e
  let V := Fin D.d → K
  let Q := quadFormOfMat (fun x => eF ⟨x⟩) D.formMat
  have hd9 := G.hd9
  obtain ⟨hns_nz, hns_nsq⟩ := ffFindNonSquare_spec G.he G.hq hp2 G.hOps eF
  set prim := ffFindNonSquare D.q D.ops
  let pK : K := eF ⟨prim⟩
  have hinv_eq : eF ⟨D.ops.inv prim⟩ = pK⁻¹ := by
    have hprim0 : prim ≠ D.ops.zero := fun h => hns_nz (by
      have h0 : (⟨prim⟩ : FFCarrier D.q D.ops) = 0 := FFCarrier.ext h
      change eF ⟨prim⟩ = 0; rw [h0, map_zero])
    rw [show (⟨D.ops.inv prim⟩ : FFCarrier D.q D.ops) = (⟨prim⟩ : FFCarrier D.q D.ops)⁻¹ from
      FFCarrier.ext (by change D.ops.inv prim = if prim = D.ops.zero then D.ops.zero else D.ops.inv prim; rw [if_neg hprim0]),
      map_inv₀]
  let diag : Fin D.d → K := fun i => if i.1 = 0 then pK else if i.1 = 1 then pK⁻¹ else 1
  have hdiag_nz : ∀ i, diag i ≠ 0 := fun i => by
    dsimp only [diag]; split_ifs; exact hns_nz; exact inv_ne_zero hns_nz; exact one_ne_zero
  let LR12 : V ≃ₗ[K] V :=
    { toFun := fun v i => diag i * v i
      invFun := fun v i => (diag i)⁻¹ * v i
      left_inv := fun v => by ext i; dsimp only; exact inv_mul_cancel_left₀ (hdiag_nz i) _
      right_inv := fun v => by ext i; dsimp only; exact mul_inv_cancel_left₀ (hdiag_nz i) _
      map_add' := fun u v => funext fun i => by
        change diag i * (u i + v i) = diag i * u i + diag i * v i; ring
      map_smul' := fun c v => funext fun i => by
        change diag i * (c * v i) = c * (diag i * v i); ring }
  let mR12 : Fin D.d → Fin D.d → Fin D.q := ffDiagMat D.ops fun i =>
    if i.1 == 0 then prim else if i.1 == 1 then D.ops.inv prim else D.ops.one
  have hLR12 : ∀ v : Fin D.d → Fin D.q,
      (fun i => eF ⟨ffMatMulVec D.ops mR12 v i⟩) = LR12 (fun i => eF ⟨v i⟩) := fun v => by
    ext i; rw [ffMatMulVec_eq G.hOps eF]
    change ∑ j : Fin D.d, eF ⟨mR12 i j⟩ * eF ⟨v j⟩ = diag i * eF ⟨v i⟩
    rw [Finset.sum_eq_single i]
    · dsimp only [mR12, ffDiagMat, diag]; rw [ite_eq_left (beq_self_eq_true i)]
      by_cases hi0 : i.1 = 0
      · rw [ite_eq_left (beq_iff_eq.2 hi0), if_pos hi0]
      · rw [ite_eq_right (by simpa using hi0), if_neg hi0]
        by_cases hi1 : i.1 = 1
        · rw [ite_eq_left (beq_iff_eq.2 hi1), if_pos hi1, hinv_eq]
        · rw [ite_eq_right (by simpa using hi1), if_neg hi1,
            show (⟨D.ops.one⟩ : FFCarrier D.q D.ops) = 1 from rfl, map_one]
    · intro j _ hj
      dsimp only [mR12, ffDiagMat]
      rw [if_neg (by simpa [beq_iff_eq] using hj.symm),
        show (⟨D.ops.zero⟩ : FFCarrier D.q D.ops) = 0 from rfl, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hlen_d : hyp.length + aniso.length = D.d := (verifyOrthWittB_dims G.hOps eF hv).2.2
  obtain ⟨hm, hQ_form, hB_form⟩ := g4Orth_basis_form G.hOps eF D.formMat hyp aniso hv LB hLB_std
  have hhyp2 : 2 ≤ hyp.length := by
    have : aniso.length ≤ 2 := (verifyOrthWittB_dims G.hOps eF hv).2.1
    omega
  have hm1 : 1 ≤ hyp.length / 2 := by omega
  let LR12_V : V ≃ₗ[K] V := LB.symm.trans (LR12.trans LB)
  have hQ_pres : ∀ x : V, Q (LR12_V x) = Q x := fun x => by
    dsimp only [LR12_V, LinearEquiv.trans_apply]
    conv_rhs => rw [← LB.apply_symm_apply x]
    rw [hQ_form, hQ_form]
    have hs_ge2 : ∀ i : ℕ, 2 ≤ i → vecAtOr0 (LR12 (LB.symm x)) i = vecAtOr0 (LB.symm x) i := fun i hi => by
      dsimp only [vecAtOr0]; split_ifs with hid
      · change diag ⟨i, hid⟩ * (LB.symm x) ⟨i, hid⟩ = (LB.symm x) ⟨i, hid⟩
        have h0 : (⟨i, hid⟩ : Fin D.d).1 ≠ 0 := show i ≠ 0 by omega
        have h1 : (⟨i, hid⟩ : Fin D.d).1 ≠ 1 := show i ≠ 1 by omega
        have hd1 : diag ⟨i, hid⟩ = 1 := by dsimp only [diag]; rw [if_neg h0, if_neg h1]
        rw [hd1, one_mul]
      · rfl
    congr 1
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hm1⟩ : Fin (hyp.length / 2))),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hm1⟩ : Fin (hyp.length / 2)))]
      congr 1
      · change vecAtOr0 (LR12 (LB.symm x)) 0 * vecAtOr0 (LR12 (LB.symm x)) 1 =
          vecAtOr0 (LB.symm x) 0 * vecAtOr0 (LB.symm x) 1
        rw [vecAtOr0_lt _ (by omega : 0 < D.d), vecAtOr0_lt _ (by omega : 1 < D.d),
          vecAtOr0_lt _ (by omega : 0 < D.d), vecAtOr0_lt _ (by omega : 1 < D.d)]
        change (diag ⟨0, by omega⟩ * (LB.symm x) ⟨0, by omega⟩) *
            (diag ⟨1, by omega⟩ * (LB.symm x) ⟨1, by omega⟩) =
          (LB.symm x) ⟨0, by omega⟩ * (LB.symm x) ⟨1, by omega⟩
        have hd0 : diag ⟨0, by omega⟩ = pK := if_pos rfl
        have hd1 : diag ⟨1, by omega⟩ = pK⁻¹ := by
          dsimp only [diag]; rw [if_neg Nat.one_ne_zero, if_pos rfl]
        rw [hd0, hd1]
        calc (pK * (LB.symm x) ⟨0, by omega⟩) * (pK⁻¹ * (LB.symm x) ⟨1, by omega⟩)
            = (pK * pK⁻¹) * ((LB.symm x) ⟨0, by omega⟩ * (LB.symm x) ⟨1, by omega⟩) := by ring
          _ = (LB.symm x) ⟨0, by omega⟩ * (LB.symm x) ⟨1, by omega⟩ := by
              rw [mul_inv_cancel₀ hns_nz, one_mul]
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hr0 : 1 ≤ r.1 := Nat.pos_of_ne_zero fun h => (Finset.mem_erase.1 hr).1 (Fin.ext h)
        rw [hs_ge2 (2 * r.1) (by omega), hs_ge2 (2 * r.1 + 1) (by omega)]
    · rw [hs_ge2 _ hhyp2, hs_ge2 _ (by omega)]
  have hsp := G.hKindSpec; rw [hk] at hsp; dsimp only at hsp
  rcases hsp with ⟨_, _, hQnd, _⟩
  obtain ⟨_, _, _, _, _, hodd⟩ := hPrimLit.classicalPolarTrans.2 D.p D.e D.d Q G.he (by omega) hQnd
  obtain ⟨_, _, hrefl⟩ := hodd hp2
  let uv : Fin D.d → K := Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, by omega⟩ 1
  let uw : Fin D.d → K := Pi.single ⟨0, by omega⟩ 1 + pK • Pi.single ⟨1, by omega⟩ 1
  have hne01 : (⟨0, by omega⟩ : Fin D.d) ≠ ⟨1, by omega⟩ := fun h => by
    have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  have huv0 : uv ⟨0, by omega⟩ = 1 := by simp [uv, Pi.single_apply, hne01, hne01.symm]
  have huv1 : uv ⟨1, by omega⟩ = 1 := by simp [uv, Pi.single_apply, hne01, hne01.symm]
  have huw0 : uw ⟨0, by omega⟩ = 1 := by simp [uw, Pi.single_apply, hne01, hne01.symm]
  have huw1 : uw ⟨1, by omega⟩ = pK := by simp [uw, Pi.single_apply, hne01, hne01.symm]
  have huv_hi : ∀ k : Fin D.d, 2 ≤ k.1 → uv k = 0 := fun k hk2 => by
    have hk0 : k ≠ ⟨0, by omega⟩ := fun h => by have hv : k.1 = 0 := congrArg Fin.val h; omega
    have hk1 : k ≠ ⟨1, by omega⟩ := fun h => by have hv : k.1 = 1 := congrArg Fin.val h; omega
    simp [uv, Pi.single_apply, hk0, hk1]
  have huw_hi : ∀ k : Fin D.d, 2 ≤ k.1 → uw k = 0 := fun k hk2 => by
    have hk0 : k ≠ ⟨0, by omega⟩ := fun h => by have hv : k.1 = 0 := congrArg Fin.val h; omega
    have hk1 : k ≠ ⟨1, by omega⟩ := fun h => by have hv : k.1 = 1 := congrArg Fin.val h; omega
    simp [uw, Pi.single_apply, hk0, hk1]
  have hQ_eval : ∀ z : V, (∀ k : Fin D.d, 2 ≤ k.1 → z k = 0) → Q (LB z) = z ⟨0, by omega⟩ * z ⟨1, by omega⟩ := by
    intro z hz; rw [hQ_form z]
    have hz_ge2 : ∀ i : ℕ, 2 ≤ i → vecAtOr0 z i = 0 := fun i hi => by
      dsimp only [vecAtOr0]; split_ifs with hid
      · exact hz ⟨i, hid⟩ hi
      · rfl
    have hhyp_s : (∑ r : Fin (hyp.length / 2), vecAtOr0 z (2 * r.1) * vecAtOr0 z (2 * r.1 + 1)) =
        z ⟨0, by omega⟩ * z ⟨1, by omega⟩ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hm1⟩ : Fin (hyp.length / 2)))]
      have hrem : ∑ r ∈ Finset.univ.erase (⟨0, hm1⟩ : Fin (hyp.length / 2)),
          vecAtOr0 z (2 * r.1) * vecAtOr0 z (2 * r.1 + 1) = 0 :=
        Finset.sum_eq_zero fun r hr => by
          have hr1 : 1 ≤ r.1 := Nat.pos_of_ne_zero fun h => (Finset.mem_erase.1 hr).1 (Fin.ext h)
          rw [hz_ge2 _ (by omega), zero_mul]
      change vecAtOr0 z 0 * vecAtOr0 z 1 + _ = _
      rw [vecAtOr0_lt _ (by omega : 0 < D.d), vecAtOr0_lt _ (by omega : 1 < D.d), hrem, add_zero]
    rw [hhyp_s, hz_ge2 _ hhyp2, hz_ge2 _ (by omega)]
    cases aniso with
    | nil => simp [orthAnisoQuadB]
    | cons _ tl => cases tl with
      | nil => simp [orthAnisoQuadB]
      | cons _ tl2 => cases tl2 with
        | nil => dsimp [orthAnisoQuadB]; split_ifs <;> simp
        | cons _ _ => simp [orthAnisoQuadB]
  have hQv : Q (LB uv) = 1 := by rw [hQ_eval uv huv_hi, huv0, huv1, one_mul]
  have hQw : Q (LB uw) = pK := by rw [hQ_eval uw huw_hi, huw0, huw1, one_mul]
  obtain ⟨r_vw, hr_SOV, hr_act, hr_Om⟩ := hrefl (LB uv) (LB uw) (by rw [hQv]; exact one_ne_zero) (by rw [hQw]; exact hns_nz)
  have hB_lin : ∀ a b : V, (∀ k : Fin D.d, 2 ≤ k.1 → b k = 0) →
      QuadraticMap.polarBilin Q (LB a) (LB b) =
        a ⟨0, by omega⟩ * b ⟨1, by omega⟩ + a ⟨1, by omega⟩ * b ⟨0, by omega⟩ := by
    intro a b hb; rw [hB_form]
    have hb_ge2 : ∀ i : ℕ, 2 ≤ i → vecAtOr0 b i = 0 := fun i hi => by
      dsimp only [vecAtOr0]; split_ifs with hid
      · exact hb ⟨i, hid⟩ hi
      · rfl
    have hhyp_b : (∑ r : Fin (hyp.length / 2),
        (vecAtOr0 a (2 * r.1) * vecAtOr0 b (2 * r.1 + 1) +
         vecAtOr0 a (2 * r.1 + 1) * vecAtOr0 b (2 * r.1))) =
        a ⟨0, by omega⟩ * b ⟨1, by omega⟩ + a ⟨1, by omega⟩ * b ⟨0, by omega⟩ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hm1⟩ : Fin (hyp.length / 2)))]
      have hrem : ∑ r ∈ Finset.univ.erase (⟨0, hm1⟩ : Fin (hyp.length / 2)),
          (vecAtOr0 a (2 * r.1) * vecAtOr0 b (2 * r.1 + 1) +
           vecAtOr0 a (2 * r.1 + 1) * vecAtOr0 b (2 * r.1)) = 0 :=
        Finset.sum_eq_zero fun r hr => by
          have hr1 : 1 ≤ r.1 := Nat.pos_of_ne_zero fun h => (Finset.mem_erase.1 hr).1 (Fin.ext h)
          rw [hb_ge2 _ (by omega), hb_ge2 _ (by omega), mul_zero, mul_zero, add_zero]
      change (vecAtOr0 a 0 * vecAtOr0 b 1 + vecAtOr0 a 1 * vecAtOr0 b 0) + _ = _
      rw [vecAtOr0_lt _ (by omega : 0 < D.d), vecAtOr0_lt _ (by omega : 1 < D.d),
        vecAtOr0_lt _ (by omega : 0 < D.d), vecAtOr0_lt _ (by omega : 1 < D.d), hrem, add_zero]
    rw [hhyp_b, hb_ge2 _ hhyp2, hb_ge2 _ (by omega)]
    cases aniso with
    | nil => simp [orthAnisoBilin]
    | cons _ tl => cases tl with
      | nil => simp [orthAnisoBilin]
      | cons _ tl2 => cases tl2 with
        | nil => dsimp [orthAnisoBilin]; split_ifs <;> simp
        | cons _ _ => simp [orthAnisoBilin]
  have hr_eq : r_vw = LR12_V.toEquiv := by
    apply Equiv.ext; intro x
    have hx : x = LB (LB.symm x) := (LB.apply_symm_apply x).symm
    conv_lhs => rw [hx, hr_act, hQw, hQv, div_one]
    have hpK_nz : pK ≠ 0 := hns_nz
    set u : Fin D.d → K := LB.symm x
    have hBw : QuadraticMap.polarBilin Q (LB u) (LB uw) = u ⟨0, by omega⟩ * pK + u ⟨1, by omega⟩ := by
      rw [hB_lin u uw huw_hi, huw0, huw1, mul_one]
    rw [hBw, ← _root_.map_smul LB, ← _root_.map_sub LB]
    set u1 : Fin D.d → K := u - ((u ⟨0, by omega⟩ * pK + u ⟨1, by omega⟩) / pK) • uw
    have hu1_0 : u1 ⟨0, by omega⟩ = -pK⁻¹ * u ⟨1, by omega⟩ := by
      dsimp only [u1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; rw [huw0]; field_simp [hpK_nz]; ring
    have hu1_1 : u1 ⟨1, by omega⟩ = -(pK * u ⟨0, by omega⟩) := by
      dsimp only [u1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; rw [huw1]; field_simp [hpK_nz]; ring
    have hu1_hi : ∀ k : Fin D.d, 2 ≤ k.1 → u1 k = u k := fun k hk2 => by
      dsimp only [u1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; rw [huw_hi k hk2, mul_zero, sub_zero]
    have hBv : QuadraticMap.polarBilin Q (LB u1) (LB uv) = -pK⁻¹ * u ⟨1, by omega⟩ - pK * u ⟨0, by omega⟩ := by
      rw [hB_lin u1 uv huv_hi, huv0, huv1, hu1_0, hu1_1]; ring
    rw [hBv, ← _root_.map_smul LB, ← _root_.map_sub LB]
    change LB (u1 - (-pK⁻¹ * u ⟨1, by omega⟩ - pK * u ⟨0, by omega⟩) • uv) = LR12_V x
    dsimp only [LR12_V, LinearEquiv.coe_trans, Equiv.coe_fn_mk, LinearEquiv.coe_coe, Function.comp_apply]
    change LB _ = LB (LR12 u)
    congr 1; ext i
    dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, LR12, diag]
    change _ = (if i.1 = 0 then pK else if i.1 = 1 then pK⁻¹ else 1) * u i
    by_cases hi0 : i.1 = 0
    · rw [if_pos hi0]; have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this, hu1_0, huv0]; ring
    · rw [if_neg hi0]
      by_cases hi1 : i.1 = 1
      · rw [if_pos hi1]; have : i = ⟨1, by omega⟩ := Fin.ext hi1; rw [this, hu1_1, huv1]; ring
      · rw [if_neg hi1, one_mul, huv_hi i (by omega), hu1_hi i (by omega), mul_zero, sub_zero]
  have hnot_Om : LR12_V.toEquiv ∉ OmegaV K V Q := by
    rw [← hr_eq, hr_Om, hQv, hQw, one_div]
    rintro ⟨y, hy⟩
    apply hns_nsq
    refine ⟨y⁻¹, ?_⟩
    have hy0 : y ≠ 0 := fun h => by
      have := inv_ne_zero hns_nz
      rw [hy, h, mul_zero] at this; exact this rfl
    calc pK = (pK⁻¹)⁻¹ := (inv_inv pK).symm
      _ = (y * y)⁻¹ := by rw [← hy]
      _ = y⁻¹ * y⁻¹ := mul_inv_rev y y
  refine ⟨LR12, hLR12, ?_, hnot_Om, hQ_pres⟩
  rw [← hr_eq]; exact hr_SOV

lemma g4Orth_mS_even_odd_spec {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (hp2 : D.p ≠ 2) (hd_even : D.d % 2 = 0)
    {hyp aniso : List (Fin D.d → Fin D.q)}
    (hv : verifyOrthWittB D.ops D.p D.d D.formMat hyp aniso = true)
    (LB : let _ : Fact D.p.Prime := G.hp
      (Fin D.d → GaloisField D.p D.e) ≃ₗ[GaloisField D.p D.e] (Fin D.d → GaloisField D.p D.e))
    (hLB_std : let _ : Fact D.p.Prime := G.hp
      ∀ i : Fin D.d, LB (Pi.single i 1) =
        fun r => G.eF ⟨((hyp ++ aniso).getD i.1 (fun _ => D.ops.zero)) r⟩) :
    letI : Fact D.p.Prime := G.hp
    letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
    let K := GaloisField D.p D.e
    let V := Fin D.d → K
    let Q := quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
    let prim := ffFindNonSquare D.q D.ops
    let mS? : Option (Fin D.d → Fin D.d → Fin D.q) :=
      (fun an : List (Fin D.d → Fin D.q) =>
        match an with
        | [] => some (ffDiagMat D.ops fun i => if i.1 % 2 == 0 then prim else D.ops.one)
        | [v₀, v₁] =>
          let q0 := evalQuadMat D.ops D.d D.formMat v₀
          let q1 := evalQuadMat D.ops D.d D.formMat v₁
          match ffFindBinaryQuadRep? D.ops q0 q1 (D.ops.mul prim q0) with
          | none => none
          | some (x, y) =>
            let c10 := D.ops.neg (D.ops.mul (D.ops.mul q1 y) (D.ops.inv q0))
            some fun i j =>
              if j.1 < hyp.length then
                if i == j then (if j.1 % 2 == 0 then prim else D.ops.one) else D.ops.zero
              else if j.1 == hyp.length then
                if i.1 == hyp.length then x else if i.1 == hyp.length + 1 then y else D.ops.zero
              else if j.1 == hyp.length + 1 then
                if i.1 == hyp.length then c10 else if i.1 == hyp.length + 1 then x else D.ops.zero
              else if i == j then D.ops.one else D.ops.zero
        | _ => none) aniso
    ∃ (mS : Fin D.d → Fin D.d → Fin D.q) (LS : V ≃ₗ[K] V),
      mS? = some mS ∧
      (∀ v : Fin D.d → Fin D.q,
        (fun i => G.eF ⟨ffMatMulVec D.ops mS v i⟩) = LS (fun i => G.eF ⟨v i⟩)) ∧
      (∀ x : V, Q ((LB.symm.trans (LS.trans LB)) x) = G.eF ⟨prim⟩ * Q x) := by
  classical
  letI : Fact D.p.Prime := G.hp
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let eF := G.eF
  let K := GaloisField D.p D.e
  let V := Fin D.d → K
  let Q := quadFormOfMat (fun x => eF ⟨x⟩) D.formMat
  obtain ⟨hns_nz, _⟩ := ffFindNonSquare_spec G.he G.hq hp2 G.hOps eF
  set prim := ffFindNonSquare D.q D.ops
  let pK : K := eF ⟨prim⟩
  obtain ⟨heven, han_le, hlen, _, _, _, _, haniso⟩ :=
    verifyOrthWittB_sound G.hOps eF D.formMat hyp aniso hv
  obtain ⟨hm, hQ_form, _⟩ := g4Orth_basis_form G.hOps eF D.formMat hyp aniso hv LB hLB_std
  have hlen_add : hyp.length + aniso.length = D.d := by simpa [List.length_append] using hlen
  cases aniso with
  | nil =>
    let mS := ffDiagMat D.ops fun i : Fin D.d => if i.1 % 2 == 0 then prim else D.ops.one
    let diag : Fin D.d → K := fun i => if i.1 % 2 = 0 then pK else 1
    have hdiag_nz : ∀ i, diag i ≠ 0 := fun i => by dsimp only [diag]; split_ifs; exact hns_nz; exact one_ne_zero
    let LS : V ≃ₗ[K] V :=
      { toFun := fun v i => diag i * v i
        invFun := fun v i => (diag i)⁻¹ * v i
        left_inv := fun v => by ext i; dsimp only; exact inv_mul_cancel_left₀ (hdiag_nz i) _
        right_inv := fun v => by ext i; dsimp only; exact mul_inv_cancel_left₀ (hdiag_nz i) _
        map_add' := fun u v => funext fun i => by
          change diag i * (u i + v i) = diag i * u i + diag i * v i; ring
        map_smul' := fun c v => funext fun i => by
          change diag i * (c * v i) = c * (diag i * v i); ring }
    refine ⟨mS, LS, rfl, fun v => ?_, fun x => ?_⟩
    · ext i; rw [ffMatMulVec_eq G.hOps eF]
      change ∑ j : Fin D.d, eF ⟨mS i j⟩ * eF ⟨v j⟩ = diag i * eF ⟨v i⟩
      rw [Finset.sum_eq_single i]
      · dsimp only [mS, ffDiagMat, diag]; rw [ite_eq_left (beq_self_eq_true i)]
        by_cases hi : i.1 % 2 = 0
        · rw [ite_eq_left (beq_iff_eq.2 hi), if_pos hi]
        · rw [ite_eq_right (by simpa using hi), if_neg hi,
            show (⟨D.ops.one⟩ : FFCarrier D.q D.ops) = 1 from rfl, map_one]
      · intro j _ hj; dsimp only [mS, ffDiagMat]
        rw [if_neg (by simpa [beq_iff_eq] using hj.symm),
          show (⟨D.ops.zero⟩ : FFCarrier D.q D.ops) = 0 from rfl, map_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · dsimp only [LinearEquiv.trans_apply]
      conv_rhs => rw [← LB.apply_symm_apply x]
      rw [hQ_form, hQ_form]
      dsimp only [orthAnisoQuadB]; rw [add_zero, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h0lt : 2 * r.1 < D.d := by simp at hlen_add; omega
      have h1lt : 2 * r.1 + 1 < D.d := by simp at hlen_add; omega
      rw [vecAtOr0_lt _ h0lt, vecAtOr0_lt _ h1lt, vecAtOr0_lt _ h0lt, vecAtOr0_lt _ h1lt]
      dsimp only [LS, LinearEquiv.coe_mk, diag]
      have he0 : (2 * r.1) % 2 = 0 := Nat.mul_mod_right 2 r.1
      have ho1 : (2 * r.1 + 1) % 2 ≠ 0 := by omega
      change (if (2 * r.1) % 2 = 0 then pK else 1) * _ * ((if (2 * r.1 + 1) % 2 = 0 then pK else 1) * _) = _
      rw [if_pos he0, if_neg ho1, one_mul]; ring
  | cons v₀ tl =>
    cases tl with
    | nil =>
      simp only [List.length_singleton] at hlen_add
      omega
    | cons v₁ tl2 =>
      cases tl2 with
      | nil =>
        dsimp only at haniso; rw [if_neg hp2] at haniso
        rcases haniso with ⟨hq0_nz, hq1_nz, _, _⟩
        have hlen2 : hyp.length + 1 < D.d := by simp at hlen_add; omega
        set q0 := evalQuadMat D.ops D.d D.formMat v₀
        set q1 := evalQuadMat D.ops D.d D.formMat v₁
        have hq0_eq : eF ⟨q0⟩ = Q (fun r => eF ⟨v₀ r⟩) := evalQuadMat_eq G.hOps eF D.formMat v₀
        have hq1_eq : eF ⟨q1⟩ = Q (fun r => eF ⟨v₁ r⟩) := evalQuadMat_eq G.hOps eF D.formMat v₁
        have hq0_ne : eF ⟨q0⟩ ≠ 0 := by rwa [hq0_eq]
        have hq1_ne : eF ⟨q1⟩ ≠ 0 := by rwa [hq1_eq]
        obtain ⟨x_fin, y_fin, hxy_eq, hxy_rel⟩ :=
          ffFindBinaryQuadRep?_spec G.he G.hq hp2 G.hOps eF q0 q1 (D.ops.mul prim q0) hq0_ne hq1_ne
        have hxy_K : eF ⟨q0⟩ * (eF ⟨x_fin⟩ * eF ⟨x_fin⟩) + eF ⟨q1⟩ * (eF ⟨y_fin⟩ * eF ⟨y_fin⟩) =
            pK * eF ⟨q0⟩ := by
          rw [hxy_rel, show (⟨D.ops.mul prim q0⟩ : FFCarrier D.q D.ops) = ⟨prim⟩ * ⟨q0⟩ from rfl, map_mul]
        set c10 := D.ops.neg (D.ops.mul (D.ops.mul q1 y_fin) (D.ops.inv q0))
        have hc10_eq : eF ⟨c10⟩ = -(eF ⟨q1⟩ * eF ⟨y_fin⟩ * (eF ⟨q0⟩)⁻¹) := by
          dsimp only [c10]
          rw [show (⟨D.ops.neg (D.ops.mul (D.ops.mul q1 y_fin) (D.ops.inv q0))⟩ : FFCarrier D.q D.ops) =
            -(⟨q1⟩ * ⟨y_fin⟩ * ⟨D.ops.inv q0⟩) from rfl, map_neg, map_mul, map_mul]
          have hq0_inv : eF ⟨D.ops.inv q0⟩ = (eF ⟨q0⟩)⁻¹ := by
            have hq00 : q0 ≠ D.ops.zero := fun h => hq0_ne (by
              have hz : (⟨q0⟩ : FFCarrier D.q D.ops) = 0 := FFCarrier.ext h
              change eF ⟨q0⟩ = 0; rw [hz, map_zero])
            rw [show (⟨D.ops.inv q0⟩ : FFCarrier D.q D.ops) = (⟨q0⟩ : FFCarrier D.q D.ops)⁻¹ from
              FFCarrier.ext (by change D.ops.inv q0 = if q0 = D.ops.zero then D.ops.zero else D.ops.inv q0; rw [if_neg hq00]),
              map_inv₀]
          rw [hq0_inv]
        let xK := eF ⟨x_fin⟩
        let yK := eF ⟨y_fin⟩
        let c10K := eF ⟨c10⟩
        have hdet_22 : xK * xK - c10K * yK = pK := by
          have h1 : xK * xK - c10K * yK = (eF ⟨q0⟩ * (xK * xK) + eF ⟨q1⟩ * (yK * yK)) / eF ⟨q0⟩ := by
            dsimp only [c10K]; rw [hc10_eq]; field_simp [hq0_ne]; ring
          rw [h1, hxy_K]; field_simp [hq0_ne]
        let mS : Fin D.d → Fin D.d → Fin D.q := fun i j =>
          if j.1 < hyp.length then
            if i == j then (if j.1 % 2 == 0 then prim else D.ops.one) else D.ops.zero
          else if j.1 == hyp.length then
            if i.1 == hyp.length then x_fin else if i.1 == hyp.length + 1 then y_fin else D.ops.zero
          else if j.1 == hyp.length + 1 then
            if i.1 == hyp.length then c10 else if i.1 == hyp.length + 1 then x_fin else D.ops.zero
          else if i == j then D.ops.one else D.ops.zero
        have hpK_nz : pK ≠ 0 := hns_nz
        have hlen_d2 : hyp.length + 2 = D.d := by simpa using hlen_add
        let i0 : Fin D.d := ⟨hyp.length, by omega⟩
        let i1 : Fin D.d := ⟨hyp.length + 1, hlen2⟩
        let LS : V ≃ₗ[K] V :=
          { toFun := fun v i =>
              if i.1 < hyp.length then (if i.1 % 2 = 0 then pK else 1) * v i
              else if i.1 = hyp.length then xK * v i0 + c10K * v i1
              else yK * v i0 + xK * v i1
            invFun := fun v i =>
              if i.1 < hyp.length then (if i.1 % 2 = 0 then pK⁻¹ else 1) * v i
              else if i.1 = hyp.length then pK⁻¹ * (xK * v i0 - c10K * v i1)
              else pK⁻¹ * (-yK * v i0 + xK * v i1)
            left_inv := fun v => by
              ext i; dsimp only
              by_cases h1 : i.1 < hyp.length
              · rw [if_pos h1, if_pos h1]
                by_cases hm : i.1 % 2 = 0
                · rw [if_pos hm, if_pos hm]; exact inv_mul_cancel_left₀ hpK_nz _
                · rw [if_neg hm, if_neg hm, one_mul, one_mul]
              · rw [if_neg h1]
                have hl0 : ¬ hyp.length < hyp.length := Nat.lt_irrefl _
                have hl1 : ¬ hyp.length + 1 < hyp.length := Nat.not_lt.2 (Nat.le_succ _)
                have hl1n : hyp.length + 1 ≠ hyp.length := Nat.succ_ne_self _
                by_cases h2 : i.1 = hyp.length
                · have hi : i = i0 := Fin.ext h2
                  rw [if_pos h2, hi]
                  simp only [i0, i1, hl0, hl1, hl1n, ↓reduceIte]
                  field_simp [hpK_nz]; rw [← hdet_22]; ring
                · have hi_eq : i = i1 := Fin.ext (by dsimp [i1]; omega)
                  rw [if_neg h2, hi_eq]
                  simp only [i0, i1, hl0, hl1, hl1n, ↓reduceIte]
                  field_simp [hpK_nz]; rw [← hdet_22]; ring
            right_inv := fun v => by
              ext i; dsimp only
              by_cases h1 : i.1 < hyp.length
              · rw [if_pos h1, if_pos h1]
                by_cases hm : i.1 % 2 = 0
                · rw [if_pos hm, if_pos hm]; exact mul_inv_cancel_left₀ hpK_nz _
                · rw [if_neg hm, if_neg hm, one_mul, one_mul]
              · rw [if_neg h1]
                have hl0 : ¬ hyp.length < hyp.length := Nat.lt_irrefl _
                have hl1 : ¬ hyp.length + 1 < hyp.length := Nat.not_lt.2 (Nat.le_succ _)
                have hl1n : hyp.length + 1 ≠ hyp.length := Nat.succ_ne_self _
                by_cases h2 : i.1 = hyp.length
                · have hi : i = i0 := Fin.ext h2
                  rw [if_pos h2, hi]
                  simp only [i0, i1, hl0, hl1, hl1n, ↓reduceIte]
                  field_simp [hpK_nz]; rw [← hdet_22]; ring
                · have hi_eq : i = i1 := Fin.ext (by dsimp [i1]; omega)
                  rw [if_neg h2, hi_eq]
                  simp only [i0, i1, hl0, hl1, hl1n, ↓reduceIte]
                  field_simp [hpK_nz]; rw [← hdet_22]; ring
            map_add' := fun u v => by
              ext i
              show (if i.1 < hyp.length then (if i.1 % 2 = 0 then pK else 1) * (u i + v i)
                  else if i.1 = hyp.length then xK * (u i0 + v i0) + c10K * (u i1 + v i1)
                  else yK * (u i0 + v i0) + xK * (u i1 + v i1)) =
                (if i.1 < hyp.length then (if i.1 % 2 = 0 then pK else 1) * u i
                  else if i.1 = hyp.length then xK * u i0 + c10K * u i1
                  else yK * u i0 + xK * u i1) +
                (if i.1 < hyp.length then (if i.1 % 2 = 0 then pK else 1) * v i
                  else if i.1 = hyp.length then xK * v i0 + c10K * v i1
                  else yK * v i0 + xK * v i1)
              split_ifs <;> ring
            map_smul' := fun c v => by
              ext i
              show (if i.1 < hyp.length then (if i.1 % 2 = 0 then pK else 1) * (c * v i)
                  else if i.1 = hyp.length then xK * (c * v i0) + c10K * (c * v i1)
                  else yK * (c * v i0) + xK * (c * v i1)) =
                c * (if i.1 < hyp.length then (if i.1 % 2 = 0 then pK else 1) * v i
                  else if i.1 = hyp.length then xK * v i0 + c10K * v i1
                  else yK * v i0 + xK * v i1)
              split_ifs <;> ring }
        have hmS_def : (match ffFindBinaryQuadRep? D.ops q0 q1 (D.ops.mul prim q0) with
            | none => none
            | some (x, y) => some fun i j =>
                if j.1 < hyp.length then
                  if i == j then (if j.1 % 2 == 0 then prim else D.ops.one) else D.ops.zero
                else if j.1 == hyp.length then
                  if i.1 == hyp.length then x else if i.1 == hyp.length + 1 then y else D.ops.zero
                else if j.1 == hyp.length + 1 then
                  if i.1 == hyp.length then D.ops.neg (D.ops.mul (D.ops.mul q1 y) (D.ops.inv q0))
                  else if i.1 == hyp.length + 1 then x else D.ops.zero
                else if i == j then D.ops.one else D.ops.zero) = some mS := by
          rw [hxy_eq]
        refine ⟨mS, LS, hmS_def, fun v => ?_, fun x => ?_⟩
        · ext i; rw [ffMatMulVec_eq G.hOps eF]
          change ∑ j : Fin D.d, eF ⟨mS i j⟩ * eF ⟨v j⟩ =
            if i.1 < hyp.length then (if i.1 % 2 = 0 then pK else 1) * eF ⟨v i⟩
            else if i.1 = hyp.length then xK * eF ⟨v i0⟩ + c10K * eF ⟨v i1⟩
            else yK * eF ⟨v i0⟩ + xK * eF ⟨v i1⟩
          by_cases hi : i.1 < hyp.length
          · rw [if_pos hi, Finset.sum_eq_single i]
            · have hm_ii : mS i i = if i.1 % 2 == 0 then prim else D.ops.one := by
                dsimp only [mS]; rw [if_pos hi, if_pos (beq_self_eq_true i)]
              rw [hm_ii]
              by_cases him : i.1 % 2 = 0
              · rw [if_pos him, if_pos (beq_iff_eq.2 him)]
              · rw [if_neg him, if_neg (by simpa using him),
                  show (⟨D.ops.one⟩ : FFCarrier D.q D.ops) = 1 from rfl, map_one]
            · intro j _ hj
              have hm_0 : mS i j = D.ops.zero := by
                dsimp only [mS]
                by_cases h1 : j.1 < hyp.length
                · rw [if_pos h1, if_neg (by simpa [beq_iff_eq] using hj.symm)]
                · rw [if_neg h1]
                  by_cases h2 : j.1 = hyp.length
                  · rw [if_pos (beq_iff_eq.2 h2), if_neg (by simp only [beq_iff_eq]; omega),
                      if_neg (by simp only [beq_iff_eq]; omega)]
                  · rw [if_neg (by simpa [beq_iff_eq] using h2)]
                    by_cases h3 : j.1 = hyp.length + 1
                    · rw [if_pos (beq_iff_eq.2 h3), if_neg (by simp only [beq_iff_eq]; omega),
                        if_neg (by simp only [beq_iff_eq]; omega)]
                    · rw [if_neg (by simpa [beq_iff_eq] using h3),
                        if_neg (by simpa [beq_iff_eq] using hj.symm)]
              rw [hm_0, show (⟨D.ops.zero⟩ : FFCarrier D.q D.ops) = 0 from rfl, map_zero, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [if_neg hi]
            have hi_ge : i = i0 ∨ i = i1 := by
              simp only [List.length_cons, List.length_nil] at hlen_add
              by_cases h0 : i.1 = hyp.length
              · exact Or.inl (Fin.ext h0)
              · exact Or.inr (Fin.ext (by dsimp [i1]; omega))
            have hne01 : i0 ≠ i1 := fun h => by
              have hv : hyp.length = hyp.length + 1 := congrArg Fin.val h; omega
            have hsum2 : ∑ j : Fin D.d, eF ⟨mS i j⟩ * eF ⟨v j⟩ =
                eF ⟨mS i i0⟩ * eF ⟨v i0⟩ + eF ⟨mS i i1⟩ * eF ⟨v i1⟩ := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne01.symm, Finset.mem_univ _⟩)]
              have hrem : ∑ j ∈ (Finset.univ.erase i0).erase i1, eF ⟨mS i j⟩ * eF ⟨v j⟩ = 0 :=
                Finset.sum_eq_zero fun j hj => by
                  have hj1 : j ≠ i1 := (Finset.mem_erase.1 hj).1
                  have hj0 : j ≠ i0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
                  have hj_lt : j.1 < hyp.length := by
                    simp at hlen_add
                    have h0' : j.1 ≠ hyp.length := fun h => hj0 (Fin.ext h)
                    have h1' : j.1 ≠ hyp.length + 1 := fun h => hj1 (Fin.ext h)
                    omega
                  have hne_ij : i ≠ j := fun h => by subst h; exact hi hj_lt
                  have hm0 : mS i j = D.ops.zero := by
                    dsimp only [mS]; rw [if_pos hj_lt, if_neg (by simpa [beq_iff_eq] using hne_ij)]
                  rw [hm0, show (⟨D.ops.zero⟩ : FFCarrier D.q D.ops) = 0 from rfl, map_zero, zero_mul]
              rw [hrem, add_zero]
            rw [hsum2]
            rcases hi_ge with rfl | rfl
            · rw [if_pos rfl]
              have hm00 : mS i0 i0 = x_fin := by
                dsimp only [mS]; rw [if_neg (by dsimp [i0]; omega), if_pos (by simp [i0])]
                rw [if_pos (by simp [i0])]
              have hm01 : mS i0 i1 = c10 := by
                dsimp only [mS]; rw [if_neg (by dsimp [i1]; omega), if_neg (by dsimp [i1]; simp)]
                rw [if_pos (by simp [i1]), if_pos (by simp [i0])]
              rw [hm00, hm01]
            · rw [if_neg (by dsimp [i1]; omega)]
              have hm10 : mS i1 i0 = y_fin := by
                dsimp only [mS]; rw [if_neg (by dsimp [i0]; omega), if_pos (by simp [i0])]
                rw [if_neg (by dsimp [i1]; simp), if_pos (by simp [i1])]
              have hm11 : mS i1 i1 = x_fin := by
                dsimp only [mS]; rw [if_neg (by dsimp [i1]; omega), if_neg (by dsimp [i1]; simp)]
                rw [if_pos (by simp [i1]), if_neg (by dsimp [i1]; simp), if_pos (by simp [i1])]
              rw [hm10, hm11]
        · dsimp only [LinearEquiv.trans_apply]
          conv_rhs => rw [← LB.apply_symm_apply x]
          rw [hQ_form, hQ_form]
          dsimp only [orthAnisoQuadB]
          rw [if_neg hp2, if_neg hp2, mul_add, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun r _ => ?_
            have h0lt : 2 * r.1 < hyp.length := by omega
            have h1lt : 2 * r.1 + 1 < hyp.length := by omega
            have h0d : 2 * r.1 < D.d := by omega
            have h1d : 2 * r.1 + 1 < D.d := by omega
            rw [vecAtOr0_lt _ h0d, vecAtOr0_lt _ h1d, vecAtOr0_lt _ h0d, vecAtOr0_lt _ h1d]
            dsimp only [LS, LinearEquiv.coe_mk]
            have he0 : (2 * r.1) % 2 = 0 := Nat.mul_mod_right 2 r.1
            have ho1 : (2 * r.1 + 1) % 2 ≠ 0 := by omega
            change (if 2 * r.1 < hyp.length then _ else _) * (if 2 * r.1 + 1 < hyp.length then _ else _) = _
            rw [if_pos h0lt, if_pos h1lt, if_pos he0, if_neg ho1, one_mul]; ring
          · have h0d : hyp.length < D.d := by simp at hlen_add; omega
            rw [vecAtOr0_lt _ h0d, vecAtOr0_lt _ hlen2, vecAtOr0_lt _ h0d, vecAtOr0_lt _ hlen2]
            dsimp only [LS, LinearEquiv.coe_mk]
            change Q (fun k => eF ⟨v₀ k⟩) * ((if hyp.length < hyp.length then _ else _) * (if hyp.length < hyp.length then _ else _)) +
                Q (fun k => eF ⟨v₁ k⟩) * ((if hyp.length + 1 < hyp.length then _ else _) * (if hyp.length + 1 < hyp.length then _ else _)) = _
            have hl0 : ¬ hyp.length < hyp.length := Nat.lt_irrefl _
            have hl1 : ¬ hyp.length + 1 < hyp.length := Nat.not_lt.2 (Nat.le_succ _)
            have hl1n : hyp.length + 1 ≠ hyp.length := Nat.succ_ne_self _
            rw [if_neg hl0, if_pos rfl, if_neg hl1, if_neg hl1n, ← hq0_eq, ← hq1_eq]
            have hq_an : eF ⟨q0⟩ * ((xK * (LB.symm x) i0 + c10K * (LB.symm x) i1) *
                  (xK * (LB.symm x) i0 + c10K * (LB.symm x) i1)) +
                eF ⟨q1⟩ * ((yK * (LB.symm x) i0 + xK * (LB.symm x) i1) *
                  (yK * (LB.symm x) i0 + xK * (LB.symm x) i1)) =
                pK * (eF ⟨q0⟩ * ((LB.symm x) i0 * (LB.symm x) i0) +
                  eF ⟨q1⟩ * ((LB.symm x) i1 * (LB.symm x) i1)) := by
              set a := (LB.symm x) i0
              set b := (LB.symm x) i1
              have hc : eF ⟨q0⟩ * xK * c10K + eF ⟨q1⟩ * yK * xK = 0 := by
                dsimp only [c10K]; rw [hc10_eq]; field_simp [hq0_ne]; ring
              have hb2 : eF ⟨q0⟩ * (c10K * c10K) + eF ⟨q1⟩ * (xK * xK) = pK * eF ⟨q1⟩ := by
                have h2 : eF ⟨q0⟩ * (c10K * c10K) + eF ⟨q1⟩ * (xK * xK) =
                    (eF ⟨q1⟩ / eF ⟨q0⟩) * (eF ⟨q0⟩ * (xK * xK) + eF ⟨q1⟩ * (yK * yK)) := by
                  dsimp only [c10K]; rw [hc10_eq]; field_simp [hq0_ne]; ring
                rw [h2, hxy_K]; field_simp [hq0_ne]
              calc eF ⟨q0⟩ * ((xK * a + c10K * b) * (xK * a + c10K * b)) +
                    eF ⟨q1⟩ * ((yK * a + xK * b) * (yK * a + xK * b))
                  = (eF ⟨q0⟩ * (xK * xK) + eF ⟨q1⟩ * (yK * yK)) * (a * a) +
                    2 * (eF ⟨q0⟩ * xK * c10K + eF ⟨q1⟩ * yK * xK) * (a * b) +
                    (eF ⟨q0⟩ * (c10K * c10K) + eF ⟨q1⟩ * (xK * xK)) * (b * b) := by ring
                _ = (pK * eF ⟨q0⟩) * (a * a) + 2 * 0 * (a * b) + (pK * eF ⟨q1⟩) * (b * b) := by
                    rw [hxy_K, hc, hb2]
                _ = pK * (eF ⟨q0⟩ * (a * a) + eF ⟨q1⟩ * (b * b)) := by ring
            exact hq_an
      | cons _ _ => simp at haniso

lemma g4Orth_hS_gam {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (hk : D.kind = .orth) :
    letI : Fact D.p.Prime := G.hp
    let K := GaloisField D.p D.e
    let V := Fin D.d → K
    let Q := quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
    ∀ τ ∈ PGammaO K V Q, ∀ s : Fin M, ∃ t : Fin M,
      τ (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) =
        G.ιPG ⟨t.1, Nat.lt_of_lt_of_le t.2 G.hMleN⟩ := fun τ hτ s => by
  letI : Fact D.p.Prime := G.hp
  let K := GaloisField D.p D.e
  let V := Fin D.d → K
  let Q := quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
  have hspec := G.hKindSpec; rw [hk] at hspec; dsimp only at hspec
  rcases hspec with ⟨_, _, _, hSing_iff, _, _⟩
  haveI : Nonempty (Fin D.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
  rw [PGammaO, projImage_eq_map (GammaOV K V Q) (fun _ h => h.1)] at hτ
  rcases hτ with ⟨⟨g, hgGL⟩, ⟨_, σ, c, hc0, _, hQg⟩, hτ_eq⟩
  have hQg' : ∀ x, Q (g x) = c * σ (Q x) := hQg
  subst hτ_eq
  let pt := G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩
  have hv' : g pt.rep ≠ 0 := fun h => pt.rep_ne_zero (g.injective (h.trans (GammaL_map_zero K V hgGL).symm))
  have hQ0 : Q (g pt.rep) = 0 := by
    rw [hQg', (hSing_iff ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩).2 s.2, map_zero, mul_zero]
  obtain ⟨P, hP⟩ := G.ιPG.surjective (Projectivization.mk K (g pt.rep) hv')
  obtain ⟨α, hα⟩ := (Projectivization.mk_eq_mk_iff K _ _ (G.ιPG P).rep_ne_zero hv').1
    ((Projectivization.mk_rep (G.ιPG P)).trans hP)
  have hQP : Q (G.ιPG P).rep = 0 := by
    rw [← hα]; change Q ((α : K) • g pt.rep) = 0
    rw [QuadraticMap.map_smul, smul_eq_mul, hQ0, mul_zero]
  refine ⟨⟨P.1, (hSing_iff P).1 hQP⟩, ?_⟩
  dsimp only [pt] at hv' ⊢
  conv_lhs => rw [← Projectivization.mk_rep (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩)]
  change projPerm ⟨g, hgGL⟩ (Projectivization.mk K _ _) = _
  rw [projPerm_mk ⟨g, hgGL⟩ _ _ hv', ← hP]


end

end GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer
