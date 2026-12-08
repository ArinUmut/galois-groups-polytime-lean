import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.OrthCountEven

/-!
# Even-Dimensional `-Id ∈ Ω` Characterization and `PGO / PΩ` Cosets (`PhaseD_AS.G4Outer.OrthCountNegId`)

Characterization of `-Id ∈ Ω(V, Q)` for `O^ε_{2m₀}(q)` (`q` odd, `2m₀ ≥ 10`) via `ClassicalPolarGeneration`
and explicit Witt-basis factorization, plus complete `PGO / PΩ` coset decomposition.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer

open Equiv Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.PhaseC_HA
open GaloisGroups.E2E.Primitive.PhaseB_PA_Classical
open scoped LinearAlgebra.Projectivization

noncomputable section

section NegIdOmegaCharacterization

private lemma list_prod_mem_subgroup_parity {G : Type*} [Group G] (H : Subgroup G)
    (hidx : H.index = 2) (L : List G)
    (hnot : ∀ g ∈ L, g ∉ H) :
    L.prod ∈ H ↔ L.length % 2 = 0 := by
  induction L with
  | nil => simp [H.one_mem]
  | cons a t ih =>
    have ha : a ∉ H := hnot a (List.mem_cons_self)
    have iht := ih (fun g hg => hnot g (List.mem_cons_of_mem a hg))
    rw [List.prod_cons, index_two_mul_mem_iff H hidx, iht, List.length_cons]
    simp only [ha, false_iff]
    omega

private lemma list_prod_mem_subgroup_all {G : Type*} [Group G] (H : Subgroup G)
    (L : List G) (hall : ∀ g ∈ L, g ∈ H) :
    L.prod ∈ H := by
  induction L with
  | nil => exact H.one_mem
  | cons a t ih =>
    rw [List.prod_cons]
    exact H.mul_mem (hall a List.mem_cons_self) (ih fun g hg => hall g (List.mem_cons_of_mem a hg))

open Classical in
/-- For `O^ε_{2m₀}(q)` (`q` odd, `2m₀ ≥ 10`), `-Id ∈ SO(V, Q)` projects to `1 ∈ PGO(V, Q)` and
lies in `Ω(V, Q)` iff `(ε = +1 ∧ (m₀ % 2 = 0 ∨ q % 4 = 1)) ∨ (ε = -1 ∧ m₀ % 2 = 1 ∧ q % 4 = 3)`. -/
theorem negId_mem_omegaV_iff {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (hk : D.kind = .orth) (hp2 : D.p ≠ 2) (hd_even : D.d % 2 = 0)
    (hTrans : ClassicalPolarGeneration)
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
    letI : Fintype K := Fintype.ofFinite K
    let V := Fin D.d → K
    letI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by have := G.hd9; omega⟩)⟩⟩
    let Q := quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
    let m₀ := D.d / 2
    let q := Fintype.card K
    let negId : V ≃ₗ[K] V := LinearEquiv.smulOfUnit (-1 : Kˣ)
    negId.toEquiv ∈ GOV K V Q ∧
    negId.toEquiv ∈ SOV K V Q ∧
    projHom K V ⟨negId.toEquiv, GLV_le_GammaL K V ⟨negId, rfl⟩⟩ = 1 ∧
    (negId.toEquiv ∈ OmegaV K V Q ↔
      (aniso.length = 0 ∧ (m₀ % 2 = 0 ∨ q % 4 = 1)) ∨
      (aniso.length = 2 ∧ m₀ % 2 = 1 ∧ q % 4 = 3)) := by
  classical
  letI : Fact D.p.Prime := G.hp
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let K := GaloisField D.p D.e
  letI : Fintype K := Fintype.ofFinite K
  let V := Fin D.d → K
  letI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by have := G.hd9; omega⟩)⟩⟩
  let Q := quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
  let B := QuadraticMap.polarBilin Q
  let m₀ := D.d / 2
  let q := Fintype.card K
  let negId : V ≃ₗ[K] V := LinearEquiv.smulOfUnit (-1 : Kˣ)
  have h2K : (2 : K) ≠ 0 := by
    intro h0
    have hdvd : D.p ∣ 2 := (CharP.cast_eq_zero_iff K D.p 2).1 (by simpa using h0)
    have hp := G.hp.out
    rcases (Nat.Prime.eq_one_or_self_of_dvd (by norm_num) D.p hdvd) with h1 | h2
    · exact hp.ne_one h1
    · exact hp2 h2
  have hnegId_GOV : negId.toEquiv ∈ GOV K V Q := ⟨negId, rfl, fun v => by
    change Q (((-1 : Kˣ) : K) • v) = Q v
    rw [QuadraticMap.map_smul Q, smul_eq_mul]
    simp⟩
  have hnegId_SLV : negId.toEquiv ∈ SLV K V := by
    refine ⟨negId, ?_, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, ← Units.val_inj]
    dsimp only [negId]
    rw [det_smulOfUnit, Module.finrank_fin_fun, Units.val_neg, Units.val_one,
      Even.neg_one_pow (Nat.even_iff.2 hd_even)]
  have hnegId_SOV : negId.toEquiv ∈ SOV K V Q := ⟨hnegId_GOV, hnegId_SLV⟩
  have hnegId_proj : projHom K V ⟨negId.toEquiv, GLV_le_GammaL K V ⟨negId, rfl⟩⟩ = 1 :=
    projHom_scalarHom (-1 : Kˣ)
  refine ⟨hnegId_GOV, hnegId_SOV, hnegId_proj, ?_⟩
  obtain ⟨heven, han_le, hlen, _, _, _, _, haniso⟩ :=
    verifyOrthWittB_sound G.hOps G.eF D.formMat hyp aniso hv
  obtain ⟨hm, hQ_form, hB_form⟩ := g4Orth_basis_form G.hOps G.eF D.formMat hyp aniso hv LB hLB_std
  let m := hyp.length / 2
  change hyp.length = 2 * m at hm
  have hd9 := G.hd9
  have hd_ge10 : 10 ≤ D.d := by omega
  have hm0_eq : D.d = 2 * m₀ := by omega
  have hlen_add : hyp.length + aniso.length = D.d := by simpa [List.length_append] using hlen
  have han_cases : aniso.length = 0 ∨ aniso.length = 2 := by omega
  have hm_ge4 : 4 ≤ m := by dsimp [m]; omega
  have hB_nondeg : B.Nondegenerate := by
    have hsp := G.hKindSpec; rw [hk] at hsp; exact hsp.2.2.1
  obtain ⟨_, _, _, _, _, hOdd⟩ := hTrans.2 D.p D.e D.d Q G.he (by omega) hB_nondeg
  obtain ⟨hSOV_idx, hOmega_idx, hr_vw⟩ := hOdd hp2
  have hSOV_idx' : ((OmegaV K V Q).subgroupOf (SOV K V Q)).index = 2 := hOmega_idx
  have hq_nat : Nat.card K = q := (Fintype.card_eq_nat_card (α := K)).symm
  have hsq_neg1 : IsSquare (-1 : K) ↔ q % 4 = 1 := isSquare_neg_one_iff_mod_four h2K
  have hq_mod : q % 4 = 1 ∨ q % 4 = 3 := by
    have hcardU : Fintype.card Kˣ = q - 1 := by simp only [q, Fintype.card_units]
    have hneg_ne : (-1 : Kˣ) ≠ 1 := fun h => h2K (by
      have := congrArg Units.val h; simp only [Units.val_neg, Units.val_one] at this; linear_combination -this)
    have hord : orderOf (-1 : Kˣ) = 2 := orderOf_eq_prime (by ext; simp) hneg_ne
    have h2dvd : 2 ∣ q - 1 := by rw [← hcardU, ← hord]; exact orderOf_dvd_card
    have hq2 : 2 ≤ q := Fintype.one_lt_card
    omega
  -- Construct the hyperbolic pair negating element `pairPerm r ∈ SOV K V Q` for each `r : Fin m`.
  let wPlus : Fin m → V := fun r =>
    LB (Pi.single (⟨2 * r.1, by omega⟩ : Fin D.d) (1 : K) + Pi.single (⟨2 * r.1 + 1, by omega⟩ : Fin D.d) (1 : K))
  let wMinus : Fin m → V := fun r =>
    LB (Pi.single (⟨2 * r.1, by omega⟩ : Fin D.d) (1 : K) - Pi.single (⟨2 * r.1 + 1, by omega⟩ : Fin D.d) (1 : K))
  have hwPlus_Q : ∀ r : Fin m, Q (wPlus r) = 1 := fun r => by
    dsimp only [wPlus]; rw [hQ_form]
    have hsum : (∑ k : Fin m, vecAtOr0 (Pi.single (⟨2 * r.1, by omega⟩ : Fin D.d) (1 : K) +
        Pi.single (⟨2 * r.1 + 1, by omega⟩ : Fin D.d) (1 : K)) (2 * k.1) *
        vecAtOr0 (Pi.single (⟨2 * r.1, by omega⟩ : Fin D.d) (1 : K) +
        Pi.single (⟨2 * r.1 + 1, by omega⟩ : Fin D.d) (1 : K)) (2 * k.1 + 1)) = (1 : K) := by
      rw [Finset.sum_eq_single r]
      · rw [vecAtOr0_lt _ (by omega), vecAtOr0_lt _ (by omega)]; simp [Fin.ext_iff]
      · intro k _ hk; have hk_ne : k.1 ≠ r.1 := fun h => hk (Fin.ext h)
        rw [vecAtOr0_lt _ (by omega), vecAtOr0_lt _ (by omega)]
        simp [Fin.ext_iff, show 2 * k.1 ≠ 2 * r.1 by omega, show 2 * k.1 ≠ 2 * r.1 + 1 by omega]
      · intro h; exact absurd (Finset.mem_univ _) h
    have han0 : orthAnisoQuadB D.p (fun x => G.eF ⟨x⟩) Q aniso
        (vecAtOr0 (Pi.single (⟨2 * r.1, by omega⟩ : Fin D.d) (1 : K) +
          Pi.single (⟨2 * r.1 + 1, by omega⟩ : Fin D.d) (1 : K)) hyp.length)
        (vecAtOr0 (Pi.single (⟨2 * r.1, by omega⟩ : Fin D.d) (1 : K) +
          Pi.single (⟨2 * r.1 + 1, by omega⟩ : Fin D.d) (1 : K)) (hyp.length + 1)) = 0 := by
      rcases aniso with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨_, _⟩⟩⟩
      · rfl
      · simp at han_cases
      · simp only [List.length_cons, List.length_nil] at hlen_add
        rw [vecAtOr0_lt _ (by omega), vecAtOr0_lt _ (by omega)]
        dsimp only [orthAnisoQuadB]; rw [ite_eq_right hp2]
        simp [Fin.ext_iff, show hyp.length ≠ 2 * r.1 by omega, show hyp.length ≠ 2 * r.1 + 1 by omega,
          show hyp.length + 1 ≠ 2 * r.1 by omega, show hyp.length + 1 ≠ 2 * r.1 + 1 by omega]
      · simp at han_cases
    rw [hsum, han0, add_zero]
  have hwMinus_Q : ∀ r : Fin m, Q (wMinus r) = -1 := fun r => by
    dsimp only [wMinus]; rw [hQ_form]
    have hsum : (∑ k : Fin m, vecAtOr0 (Pi.single (⟨2 * r.1, by omega⟩ : Fin D.d) (1 : K) -
        Pi.single (⟨2 * r.1 + 1, by omega⟩ : Fin D.d) (1 : K)) (2 * k.1) *
        vecAtOr0 (Pi.single (⟨2 * r.1, by omega⟩ : Fin D.d) (1 : K) -
        Pi.single (⟨2 * r.1 + 1, by omega⟩ : Fin D.d) (1 : K)) (2 * k.1 + 1)) = (-1 : K) := by
      rw [Finset.sum_eq_single r]
      · rw [vecAtOr0_lt _ (by omega), vecAtOr0_lt _ (by omega)]; simp [Fin.ext_iff]
      · intro k _ hk; have hk_ne : k.1 ≠ r.1 := fun h => hk (Fin.ext h)
        rw [vecAtOr0_lt _ (by omega), vecAtOr0_lt _ (by omega)]
        simp [Fin.ext_iff, show 2 * k.1 ≠ 2 * r.1 by omega, show 2 * k.1 ≠ 2 * r.1 + 1 by omega]
      · intro h; exact absurd (Finset.mem_univ _) h
    have han0 : orthAnisoQuadB D.p (fun x => G.eF ⟨x⟩) Q aniso
        (vecAtOr0 (Pi.single (⟨2 * r.1, by omega⟩ : Fin D.d) (1 : K) -
          Pi.single (⟨2 * r.1 + 1, by omega⟩ : Fin D.d) (1 : K)) hyp.length)
        (vecAtOr0 (Pi.single (⟨2 * r.1, by omega⟩ : Fin D.d) (1 : K) -
          Pi.single (⟨2 * r.1 + 1, by omega⟩ : Fin D.d) (1 : K)) (hyp.length + 1)) = 0 := by
      rcases aniso with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨_, _⟩⟩⟩
      · rfl
      · simp at han_cases
      · simp only [List.length_cons, List.length_nil] at hlen_add
        rw [vecAtOr0_lt _ (by omega), vecAtOr0_lt _ (by omega)]
        dsimp only [orthAnisoQuadB]; rw [ite_eq_right hp2]
        simp [Fin.ext_iff, show hyp.length ≠ 2 * r.1 by omega, show hyp.length ≠ 2 * r.1 + 1 by omega,
          show hyp.length + 1 ≠ 2 * r.1 by omega, show hyp.length + 1 ≠ 2 * r.1 + 1 by omega]
      · simp at han_cases
    rw [hsum, han0, add_zero]
  have hwPlus_nz : ∀ r : Fin m, Q (wPlus r) ≠ 0 := fun r => by rw [hwPlus_Q]; exact one_ne_zero
  have hwMinus_nz : ∀ r : Fin m, Q (wMinus r) ≠ 0 := fun r => by rw [hwMinus_Q]; exact neg_ne_zero.2 one_ne_zero
  let pairSov : Fin m → SOV K V Q := fun r =>
    ⟨(hr_vw (wPlus r) (wMinus r) (hwPlus_nz r) (hwMinus_nz r)).choose,
     (hr_vw (wPlus r) (wMinus r) (hwPlus_nz r) (hwMinus_nz r)).choose_spec.1⟩
  have hpair_apply : ∀ (r : Fin m) (u : Fin D.d → K),
      ((pairSov r : SOV K V Q) : Perm V) (LB u) =
        LB fun i => if i.1 = 2 * r.1 ∨ i.1 = 2 * r.1 + 1 then -u i else u i := fun r u => by
    have hspec := (hr_vw (wPlus r) (wMinus r) (hwPlus_nz r) (hwMinus_nz r)).choose_spec.2.1 (LB u)
    change _ = _ at hspec
    have hBwM : B (LB u) (wMinus r) = u ⟨2 * r.1 + 1, by omega⟩ - u ⟨2 * r.1, by omega⟩ := by
      dsimp only [wMinus]; rw [hB_form]
      have hsum : (∑ k : Fin m, (vecAtOr0 u (2 * k.1) *
          vecAtOr0 (Pi.single (⟨2 * r.1, by omega⟩ : Fin D.d) (1 : K) -
            Pi.single (⟨2 * r.1 + 1, by omega⟩ : Fin D.d) (1 : K)) (2 * k.1 + 1) +
          vecAtOr0 u (2 * k.1 + 1) *
          vecAtOr0 (Pi.single (⟨2 * r.1, by omega⟩ : Fin D.d) (1 : K) -
            Pi.single (⟨2 * r.1 + 1, by omega⟩ : Fin D.d) (1 : K)) (2 * k.1))) =
          u ⟨2 * r.1 + 1, by omega⟩ - u ⟨2 * r.1, by omega⟩ := by
        rw [Finset.sum_eq_single r]
        · rw [vecAtOr0_lt u (by omega), vecAtOr0_lt u (by omega),
            vecAtOr0_lt _ (by omega), vecAtOr0_lt _ (by omega)]
          simp [Fin.ext_iff, show 2 * r.1 ≠ 2 * r.1 + 1 by omega]; ring
        · intro k _ hk; have hk_ne : k.1 ≠ r.1 := fun h => hk (Fin.ext h)
          rw [vecAtOr0_lt u (by omega), vecAtOr0_lt u (by omega),
            vecAtOr0_lt _ (by omega), vecAtOr0_lt _ (by omega)]
          simp [Fin.ext_iff, show 2 * k.1 ≠ 2 * r.1 by omega, show 2 * k.1 ≠ 2 * r.1 + 1 by omega,
            show 2 * k.1 + 1 ≠ 2 * r.1 by omega, show 2 * k.1 + 1 ≠ 2 * r.1 + 1 by omega]
        · intro h; exact absurd (Finset.mem_univ _) h
      have han0 : orthAnisoBilin D.p (fun x => G.eF ⟨x⟩) Q aniso
          (vecAtOr0 u hyp.length) (vecAtOr0 u (hyp.length + 1))
          (vecAtOr0 (Pi.single (⟨2 * r.1, by omega⟩ : Fin D.d) (1 : K) -
            Pi.single (⟨2 * r.1 + 1, by omega⟩ : Fin D.d) (1 : K)) hyp.length)
          (vecAtOr0 (Pi.single (⟨2 * r.1, by omega⟩ : Fin D.d) (1 : K) -
            Pi.single (⟨2 * r.1 + 1, by omega⟩ : Fin D.d) (1 : K)) (hyp.length + 1)) = 0 := by
        rcases aniso with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨_, _⟩⟩⟩
        · rfl
        · simp at han_cases
        · simp only [List.length_cons, List.length_nil] at hlen_add
          rw [vecAtOr0_lt u (by omega), vecAtOr0_lt u (by omega),
            vecAtOr0_lt _ (by omega), vecAtOr0_lt _ (by omega)]
          dsimp only [orthAnisoBilin]; rw [ite_eq_right hp2]
          simp [Fin.ext_iff, show hyp.length ≠ 2 * r.1 by omega, show hyp.length ≠ 2 * r.1 + 1 by omega,
            show hyp.length + 1 ≠ 2 * r.1 by omega, show hyp.length + 1 ≠ 2 * r.1 + 1 by omega]
        · simp at han_cases
      rw [hsum, han0, add_zero]
    let u' : Fin D.d → K := LB.symm (LB u - (B (LB u) (wMinus r) / Q (wMinus r)) • wMinus r)
    have hu' : LB u - (B (LB u) (wMinus r) / Q (wMinus r)) • wMinus r = LB u' := (LB.apply_symm_apply _).symm
    have hu'_eq : u' = u + (u ⟨2 * r.1 + 1, by omega⟩ - u ⟨2 * r.1, by omega⟩) •
        (Pi.single (⟨2 * r.1, by omega⟩ : Fin D.d) (1 : K) -
         Pi.single (⟨2 * r.1 + 1, by omega⟩ : Fin D.d) (1 : K)) := by
      dsimp only [u']
      rw [hBwM, hwMinus_Q, div_neg, div_one, neg_smul, sub_neg_eq_add]
      dsimp only [wMinus]
      rw [map_add LB.symm, map_smul LB.symm, LB.symm_apply_apply, LB.symm_apply_apply]
    have hBwP : B (LB u') (wPlus r) = u ⟨2 * r.1, by omega⟩ + u ⟨2 * r.1 + 1, by omega⟩ := by
      dsimp only [wPlus]; rw [hB_form]
      have hsum : (∑ k : Fin m, (vecAtOr0 u' (2 * k.1) *
          vecAtOr0 (Pi.single (⟨2 * r.1, by omega⟩ : Fin D.d) (1 : K) +
            Pi.single (⟨2 * r.1 + 1, by omega⟩ : Fin D.d) (1 : K)) (2 * k.1 + 1) +
          vecAtOr0 u' (2 * k.1 + 1) *
          vecAtOr0 (Pi.single (⟨2 * r.1, by omega⟩ : Fin D.d) (1 : K) +
            Pi.single (⟨2 * r.1 + 1, by omega⟩ : Fin D.d) (1 : K)) (2 * k.1))) =
          u ⟨2 * r.1, by omega⟩ + u ⟨2 * r.1 + 1, by omega⟩ := by
        rw [Finset.sum_eq_single r]
        · rw [vecAtOr0_lt u' (by omega), vecAtOr0_lt u' (by omega),
            vecAtOr0_lt _ (by omega), vecAtOr0_lt _ (by omega), hu'_eq]
          simp [Fin.ext_iff, show 2 * r.1 ≠ 2 * r.1 + 1 by omega]; ring
        · intro k _ hk; have hk_ne : k.1 ≠ r.1 := fun h => hk (Fin.ext h)
          rw [vecAtOr0_lt u' (by omega), vecAtOr0_lt u' (by omega),
            vecAtOr0_lt _ (by omega), vecAtOr0_lt _ (by omega)]
          simp [Fin.ext_iff, show 2 * k.1 ≠ 2 * r.1 by omega, show 2 * k.1 ≠ 2 * r.1 + 1 by omega,
            show 2 * k.1 + 1 ≠ 2 * r.1 by omega, show 2 * k.1 + 1 ≠ 2 * r.1 + 1 by omega]
        · intro h; exact absurd (Finset.mem_univ _) h
      have han0 : orthAnisoBilin D.p (fun x => G.eF ⟨x⟩) Q aniso
          (vecAtOr0 u' hyp.length) (vecAtOr0 u' (hyp.length + 1))
          (vecAtOr0 (Pi.single (⟨2 * r.1, by omega⟩ : Fin D.d) (1 : K) +
            Pi.single (⟨2 * r.1 + 1, by omega⟩ : Fin D.d) (1 : K)) hyp.length)
          (vecAtOr0 (Pi.single (⟨2 * r.1, by omega⟩ : Fin D.d) (1 : K) +
            Pi.single (⟨2 * r.1 + 1, by omega⟩ : Fin D.d) (1 : K)) (hyp.length + 1)) = 0 := by
        rcases aniso with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨_, _⟩⟩⟩
        · rfl
        · simp at han_cases
        · simp only [List.length_cons, List.length_nil] at hlen_add
          rw [vecAtOr0_lt u' (by omega), vecAtOr0_lt u' (by omega),
            vecAtOr0_lt _ (by omega), vecAtOr0_lt _ (by omega)]
          dsimp only [orthAnisoBilin]; rw [ite_eq_right hp2]
          simp [Fin.ext_iff, show hyp.length ≠ 2 * r.1 by omega, show hyp.length ≠ 2 * r.1 + 1 by omega,
            show hyp.length + 1 ≠ 2 * r.1 by omega, show hyp.length + 1 ≠ 2 * r.1 + 1 by omega]
        · simp at han_cases
      rw [hsum, han0, add_zero]
    rw [hspec, hu', hBwP, hwPlus_Q, div_one]
    dsimp only [wPlus]
    rw [hu'_eq, ← map_smul LB, ← map_sub LB]
    congr 1; ext i
    by_cases h0 : i.1 = 2 * r.1
    · rw [ite_eq_left (Or.inl h0)]
      have hi0 : i = ⟨2 * r.1, by omega⟩ := Fin.ext h0
      rw [hi0]; simp [Fin.ext_iff, show 2 * r.1 ≠ 2 * r.1 + 1 by omega]
    · by_cases h1 : i.1 = 2 * r.1 + 1
      · rw [ite_eq_left (Or.inr h1)]
        have hi1 : i = ⟨2 * r.1 + 1, by omega⟩ := Fin.ext h1
        rw [hi1]; simp [Fin.ext_iff, show 2 * r.1 + 1 ≠ 2 * r.1 by omega]
      · rw [ite_eq_right (not_or.2 ⟨h0, h1⟩)]
        simp [Fin.ext_iff, h0, h1]
  have hpair_mem : ∀ r : Fin m, (pairSov r : SOV K V Q) ∈ (OmegaV K V Q).subgroupOf (SOV K V Q) ↔ q % 4 = 1 :=
    fun r => by
      change (hr_vw (wPlus r) (wMinus r) (hwPlus_nz r) (hwMinus_nz r)).choose ∈ OmegaV K V Q ↔ _
      rw [(hr_vw (wPlus r) (wMinus r) (hwPlus_nz r) (hwMinus_nz r)).choose_spec.2.2,
        hwPlus_Q, hwMinus_Q, div_neg, div_one, hsq_neg1]
  have hlist_prod_nodup : ∀ (L : List (Fin m)), L.Nodup → ∀ (u : Fin D.d → K),
      ((L.map pairSov).prod : SOV K V Q).1 (LB u) =
        LB fun i => if ∃ r ∈ L, i.1 = 2 * r.1 ∨ i.1 = 2 * r.1 + 1 then -u i else u i := by
    intro L hnd
    induction L with
    | nil => intro u; simp
    | cons a t ih =>
      intro u
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.prod_cons]
      change ((pairSov a : SOV K V Q) : Perm V) (((t.map pairSov).prod : SOV K V Q).1 (LB u)) = _
      rw [ih hnd.2 u, hpair_apply]
      congr 1; ext i
      by_cases ha : i.1 = 2 * a.1 ∨ i.1 = 2 * a.1 + 1
      · have hnot_t : ¬ ∃ r ∈ t, i.1 = 2 * r.1 ∨ i.1 = 2 * r.1 + 1 := by
          rintro ⟨r, hr, hri⟩
          have har : a = r := Fin.ext (by rcases ha with h | h <;> rcases hri with h' | h' <;> omega)
          exact hnd.1 (har ▸ hr)
        rw [ite_eq_left ha, ite_eq_right hnot_t, ite_eq_left ⟨a, List.mem_cons_self, ha⟩]
      · have heqv : (∃ r ∈ a :: t, i.1 = 2 * r.1 ∨ i.1 = 2 * r.1 + 1) ↔
            (∃ r ∈ t, i.1 = 2 * r.1 ∨ i.1 = 2 * r.1 + 1) := by
          constructor
          · rintro ⟨r, hr, hri⟩
            rcases List.mem_cons.1 hr with rfl | hrt
            · exact absurd hri ha
            · exact ⟨r, hrt, hri⟩
          · rintro ⟨r, hr, hri⟩; exact ⟨r, List.mem_cons_of_mem a hr, hri⟩
        rw [ite_eq_right ha]
        by_cases ht : ∃ r ∈ t, i.1 = 2 * r.1 ∨ i.1 = 2 * r.1 + 1
        · rw [ite_eq_left ht, ite_eq_left (heqv.2 ht)]
        · rw [ite_eq_right ht, ite_eq_right (fun h => ht (heqv.1 h))]
  let hypProd : SOV K V Q := ((List.finRange m).map pairSov).prod
  have hhypProd_apply : ∀ u : Fin D.d → K,
      (hypProd : Perm V) (LB u) = LB fun i => if i.1 < 2 * m then -u i else u i := fun u => by
    have hnd : (List.finRange m).Nodup := List.nodup_finRange m
    dsimp only [hypProd]
    rw [hlist_prod_nodup (List.finRange m) hnd u]
    congr 1; ext i
    have heqv : (∃ r ∈ List.finRange m, i.1 = 2 * r.1 ∨ i.1 = 2 * r.1 + 1) ↔ i.1 < 2 * m := by
      constructor
      · rintro ⟨r, _, h | h⟩ <;> omega
      · intro hi
        refine ⟨⟨i.1 / 2, by omega⟩, List.mem_finRange _, ?_⟩
        by_cases hev : i.1 % 2 = 0
        · left; dsimp only; omega
        · right; dsimp only; omega
    by_cases hi : i.1 < 2 * m
    · rw [ite_eq_left (heqv.2 hi), ite_eq_left hi]
    · rw [ite_eq_right (fun h => hi (heqv.1 h)), ite_eq_right hi]
  rcases aniso with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨_, _⟩⟩⟩
  · -- Case `ε = +1`: `2 * m = D.d`, `m = m₀`
    simp only [List.length_nil] at hlen_add ⊢
    have hm_eq : m = m₀ := by omega
    have hneg_eq : (⟨negId.toEquiv, hnegId_SOV⟩ : SOV K V Q) = hypProd := by
      apply Subtype.ext; apply Equiv.ext; intro v
      let u := LB.symm v
      have hv_eq : v = LB u := (LB.apply_symm_apply v).symm
      rw [hv_eq, hhypProd_apply]
      have hneg_app : (negId.toEquiv : Perm V) (LB u) = (-1 : K) • LB u := by
        change ((-1 : Kˣ) : K) • LB u = (-1 : K) • LB u
        simp only [Units.val_neg, Units.val_one]
      change (negId.toEquiv : Perm V) (LB u) = _
      rw [hneg_app, ← map_smul LB]
      congr 1; ext i
      have hi : i.1 < 2 * m := by omega
      rw [ite_eq_left hi]; simp
    have hmem_iff : negId.toEquiv ∈ OmegaV K V Q ↔ hypProd ∈ (OmegaV K V Q).subgroupOf (SOV K V Q) := by
      rw [← hneg_eq]; rfl
    rw [hmem_iff]
    by_cases hq1 : q % 4 = 1
    · have hall : ∀ g ∈ (List.finRange m).map pairSov, g ∈ (OmegaV K V Q).subgroupOf (SOV K V Q) := by
        intro g hg; obtain ⟨r, _, rfl⟩ := List.mem_map.1 hg; exact (hpair_mem r).2 hq1
      have hmem : hypProd ∈ (OmegaV K V Q).subgroupOf (SOV K V Q) :=
        list_prod_mem_subgroup_all ((OmegaV K V Q).subgroupOf (SOV K V Q)) _ hall
      have hq1_nat : Nat.card K % 4 = 1 := by rw [hq_nat]; exact hq1
      rw [iff_true_intro hmem, Fintype.card_eq_nat_card, hq1_nat]
      exact ⟨fun _ => Or.inl ⟨by simp, Or.inr rfl⟩, fun _ => trivial⟩
    · have hnot : ∀ g ∈ (List.finRange m).map pairSov, g ∉ (OmegaV K V Q).subgroupOf (SOV K V Q) := by
        intro g hg hmem; obtain ⟨r, _, rfl⟩ := List.mem_map.1 hg; exact hq1 ((hpair_mem r).1 hmem)
      have hmem := list_prod_mem_subgroup_parity ((OmegaV K V Q).subgroupOf (SOV K V Q)) hSOV_idx' _ hnot
      have hlen_m : ((List.finRange m).map pairSov).length = m₀ := by
        rw [List.length_map, List.length_finRange, hm_eq]
      rw [hlen_m] at hmem
      change hypProd ∈ (OmegaV K V Q).subgroupOf (SOV K V Q) ↔ m₀ % 2 = 0 at hmem
      have hq1_nat : Nat.card K % 4 ≠ 1 := by rw [hq_nat]; exact hq1
      rw [hmem, Fintype.card_eq_nat_card]
      exact ⟨fun h => Or.inl ⟨by simp, Or.inl h⟩,
        fun h => by rcases h with ⟨_, h | h⟩ | ⟨h2, _⟩; exact h; exact absurd h hq1_nat; simp at h2⟩
  · simp at han_cases
  · -- Case `ε = -1`: `aniso = [a₀, a₁]`, `2 * m + 2 = D.d`, `m = m₀ - 1`
    simp only [List.length_cons, List.length_nil] at hlen_add ⊢
    have hm_eq : m = m₀ - 1 := by omega
    dsimp only at haniso
    rw [ite_eq_right hp2] at haniso
    obtain ⟨hq0, hq1, _, han⟩ := haniso
    let vA : V := LB (Pi.single (⟨2 * m, by omega⟩ : Fin D.d) (1 : K))
    let wA : V := LB (Pi.single (⟨2 * m + 1, by omega⟩ : Fin D.d) (1 : K))
    have hvA_Q : Q vA = Q (fun k => G.eF ⟨a₀ k⟩) := by
      dsimp only [vA]; rw [hQ_form]
      have hsum : (∑ k : Fin m, vecAtOr0 (Pi.single (⟨2 * m, by omega⟩ : Fin D.d) (1 : K)) (2 * k.1) *
          vecAtOr0 (Pi.single (⟨2 * m, by omega⟩ : Fin D.d) (1 : K)) (2 * k.1 + 1)) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          rw [vecAtOr0_lt _ (by omega), vecAtOr0_lt _ (by omega)]
          simp [Fin.ext_iff, show 2 * k.1 ≠ 2 * m by omega]
      rw [hsum, zero_add, vecAtOr0_lt _ (by omega), vecAtOr0_lt _ (by omega)]
      dsimp only [orthAnisoQuadB]; rw [ite_eq_right hp2]
      rw [show (⟨hyp.length, by omega⟩ : Fin D.d) = ⟨2 * m, by omega⟩ from Fin.ext hm,
        show (⟨hyp.length + 1, by omega⟩ : Fin D.d) = ⟨2 * m + 1, by omega⟩ from Fin.ext (by dsimp only; rw [hm])]
      simp [Fin.ext_iff, show 2 * m + 1 ≠ 2 * m by omega]; rfl
    have hwA_Q : Q wA = Q (fun k => G.eF ⟨a₁ k⟩) := by
      dsimp only [wA]; rw [hQ_form]
      have hsum : (∑ k : Fin m, vecAtOr0 (Pi.single (⟨2 * m + 1, by omega⟩ : Fin D.d) (1 : K)) (2 * k.1) *
          vecAtOr0 (Pi.single (⟨2 * m + 1, by omega⟩ : Fin D.d) (1 : K)) (2 * k.1 + 1)) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          rw [vecAtOr0_lt _ (by omega), vecAtOr0_lt _ (by omega)]
          simp [Fin.ext_iff, show 2 * k.1 + 1 ≠ 2 * m + 1 by omega, show 2 * k.1 ≠ 2 * m + 1 by omega]
      rw [hsum, zero_add, vecAtOr0_lt _ (by omega), vecAtOr0_lt _ (by omega)]
      dsimp only [orthAnisoQuadB]; rw [ite_eq_right hp2]
      rw [show (⟨hyp.length, by omega⟩ : Fin D.d) = ⟨2 * m, by omega⟩ from Fin.ext hm,
        show (⟨hyp.length + 1, by omega⟩ : Fin D.d) = ⟨2 * m + 1, by omega⟩ from Fin.ext (by dsimp only; rw [hm])]
      simp [Fin.ext_iff, show 2 * m ≠ 2 * m + 1 by omega]; rfl
    have hvA_nz : Q vA ≠ 0 := by rw [hvA_Q]; exact hq0
    have hwA_nz : Q wA ≠ 0 := by rw [hwA_Q]; exact hq1
    let anisoSov : SOV K V Q :=
      ⟨(hr_vw vA wA hvA_nz hwA_nz).choose, (hr_vw vA wA hvA_nz hwA_nz).choose_spec.1⟩
    have haniso_apply : ∀ u : Fin D.d → K,
        (anisoSov : Perm V) (LB u) = LB fun i => if i.1 < 2 * m then u i else -u i := fun u => by
      have hspec := (hr_vw vA wA hvA_nz hwA_nz).choose_spec.2.1 (LB u)
      change _ = _ at hspec
      have hBwA : B (LB u) wA = 2 * u ⟨2 * m + 1, by omega⟩ * Q wA := by
        dsimp only [wA]; rw [hB_form]
        have hsum : (∑ k : Fin m, (vecAtOr0 u (2 * k.1) *
            vecAtOr0 (Pi.single (⟨2 * m + 1, by omega⟩ : Fin D.d) (1 : K)) (2 * k.1 + 1) +
            vecAtOr0 u (2 * k.1 + 1) *
            vecAtOr0 (Pi.single (⟨2 * m + 1, by omega⟩ : Fin D.d) (1 : K)) (2 * k.1))) = 0 :=
          Finset.sum_eq_zero fun k _ => by
            rw [vecAtOr0_lt u (by omega), vecAtOr0_lt u (by omega),
              vecAtOr0_lt _ (by omega), vecAtOr0_lt _ (by omega)]
            simp [Fin.ext_iff, k.isLt.ne, show 2 * k.1 ≠ 2 * m + 1 by omega]
        rw [hsum, zero_add, vecAtOr0_lt u (by omega), vecAtOr0_lt u (by omega),
          vecAtOr0_lt _ (by omega), vecAtOr0_lt _ (by omega)]
        dsimp only [orthAnisoBilin]; rw [ite_eq_right hp2, hwA_Q]
        rw [show (⟨hyp.length, by omega⟩ : Fin D.d) = ⟨2 * m, by omega⟩ from Fin.ext hm,
          show (⟨hyp.length + 1, by omega⟩ : Fin D.d) = ⟨2 * m + 1, by omega⟩ from Fin.ext (by dsimp only; rw [hm])]
        simp [Fin.ext_iff, show 2 * m ≠ 2 * m + 1 by omega]; ring
      let u' : Fin D.d → K :=
        LB.symm (LB u - (B (LB u) wA / Q wA) • wA)
      have hu' : LB u - (B (LB u) wA / Q wA) • wA = LB u' := (LB.apply_symm_apply _).symm
      have hu'_eq : u' = u - (2 * u ⟨2 * m + 1, by omega⟩) • Pi.single (⟨2 * m + 1, by omega⟩ : Fin D.d) (1 : K) := by
        dsimp only [u']
        rw [hBwA, mul_div_cancel_right₀ _ hwA_nz]
        dsimp only [wA]
        rw [map_sub LB.symm, map_smul LB.symm, LB.symm_apply_apply, LB.symm_apply_apply]
      have hBvA : B (LB u') vA = 2 * u ⟨2 * m, by omega⟩ * Q vA := by
        dsimp only [vA]; rw [hB_form]
        have hsum : (∑ k : Fin m, (vecAtOr0 u' (2 * k.1) *
            vecAtOr0 (Pi.single (⟨2 * m, by omega⟩ : Fin D.d) (1 : K)) (2 * k.1 + 1) +
            vecAtOr0 u' (2 * k.1 + 1) *
            vecAtOr0 (Pi.single (⟨2 * m, by omega⟩ : Fin D.d) (1 : K)) (2 * k.1))) = 0 :=
          Finset.sum_eq_zero fun k _ => by
            rw [vecAtOr0_lt u' (by omega), vecAtOr0_lt u' (by omega),
              vecAtOr0_lt _ (by omega), vecAtOr0_lt _ (by omega)]
            simp [Fin.ext_iff, show 2 * k.1 + 1 ≠ 2 * m by omega, show 2 * k.1 ≠ 2 * m by omega]
        rw [hsum, zero_add, vecAtOr0_lt u' (by omega), vecAtOr0_lt u' (by omega),
          vecAtOr0_lt _ (by omega), vecAtOr0_lt _ (by omega), hu'_eq]
        dsimp only [orthAnisoBilin]; rw [ite_eq_right hp2, hvA_Q]
        rw [show (⟨hyp.length, by omega⟩ : Fin D.d) = ⟨2 * m, by omega⟩ from Fin.ext hm,
          show (⟨hyp.length + 1, by omega⟩ : Fin D.d) = ⟨2 * m + 1, by omega⟩ from Fin.ext (by dsimp only; rw [hm])]
        simp [Fin.ext_iff, show 2 * m ≠ 2 * m + 1 by omega]; ring
      rw [hspec, hu', hBvA, mul_div_cancel_right₀ _ hvA_nz]
      dsimp only [vA]
      rw [hu'_eq, ← map_smul LB, ← map_sub LB]
      congr 1; ext i
      by_cases hi : i.1 < 2 * m
      · rw [ite_eq_left hi]
        simp [Fin.ext_iff, show i.1 ≠ 2 * m by omega, show i.1 ≠ 2 * m + 1 by omega]
      · rw [ite_eq_right hi]
        have hic : i.1 = 2 * m ∨ i.1 = 2 * m + 1 := by omega
        rcases hic with h2m | h2m1
        · have hi2m : i = ⟨2 * m, by omega⟩ := Fin.ext h2m
          rw [hi2m]; simp [Fin.ext_iff, show 2 * m ≠ 2 * m + 1 by omega]; ring
        · have hi2m1 : i = ⟨2 * m + 1, by omega⟩ := Fin.ext h2m1
          rw [hi2m1]; simp [Fin.ext_iff, show 2 * m + 1 ≠ 2 * m by omega]; ring
    have hneg_eq : (⟨negId.toEquiv, hnegId_SOV⟩ : SOV K V Q) = anisoSov * hypProd := by
      apply Subtype.ext; apply Equiv.ext; intro v
      let u := LB.symm v
      have hv_eq : v = LB u := (LB.apply_symm_apply v).symm
      rw [hv_eq]
      have hneg_app : (negId.toEquiv : Perm V) (LB u) = (-1 : K) • LB u := by
        change ((-1 : Kˣ) : K) • LB u = (-1 : K) • LB u
        simp only [Units.val_neg, Units.val_one]
      change (negId.toEquiv : Perm V) (LB u) = (anisoSov : Perm V) ((hypProd : Perm V) (LB u))
      rw [hneg_app, hhypProd_apply, haniso_apply, ← map_smul LB]
      congr 1; ext i
      by_cases hi : i.1 < 2 * m
      · rw [ite_eq_left hi, ite_eq_left hi]; simp
      · rw [ite_eq_right hi, ite_eq_right hi]; simp
    have han_mem : anisoSov ∈ (OmegaV K V Q).subgroupOf (SOV K V Q) ↔ q % 4 = 3 := by
      have hneg_q : ¬ IsSquare (-Q (fun k => G.eF ⟨a₁ k⟩) / Q (fun k => G.eF ⟨a₀ k⟩)) := by
        rintro ⟨y, hy⟩
        have h1 := (div_eq_iff hq0).1 hy
        exact han y h1.symm
      have hne_neg : (-Q (fun k => G.eF ⟨a₁ k⟩) / Q (fun k => G.eF ⟨a₀ k⟩)) ≠ 0 :=
        div_ne_zero (neg_ne_zero.2 hq1) hq0
      have hisq_iff := isSquare_div_nonsq_iff G.he G.hq hp2 G.hOps G.eF
        (-Q (fun k => G.eF ⟨a₁ k⟩) / Q (fun k => G.eF ⟨a₀ k⟩)) hneg_q hne_neg (-1) (neg_ne_zero.2 one_ne_zero)
      have heq_div : (-1 : K) / (-Q (fun k => G.eF ⟨a₁ k⟩) / Q (fun k => G.eF ⟨a₀ k⟩)) = Q vA / Q wA := by
        rw [hvA_Q, hwA_Q]; field_simp [hq0, hq1]
      rw [heq_div, hsq_neg1] at hisq_iff
      have hspec_mem : anisoSov ∈ (OmegaV K V Q).subgroupOf (SOV K V Q) ↔ IsSquare (Q vA / Q wA) :=
        (hr_vw vA wA hvA_nz hwA_nz).choose_spec.2.2
      rw [hspec_mem, hisq_iff]
      rcases hq_mod with hq1' | hq3'
      · simp [hq1', show q % 4 ≠ 3 by omega]
      · simp [hq3', show q % 4 ≠ 1 by omega]
    have hmem_iff : negId.toEquiv ∈ OmegaV K V Q ↔
        anisoSov * hypProd ∈ (OmegaV K V Q).subgroupOf (SOV K V Q) := by
      rw [← hneg_eq]; rfl
    rw [hmem_iff, index_two_mul_mem_iff ((OmegaV K V Q).subgroupOf (SOV K V Q)) hSOV_idx' anisoSov hypProd,
      han_mem]
    by_cases hq1 : q % 4 = 1
    · have hall : ∀ g ∈ (List.finRange m).map pairSov, g ∈ (OmegaV K V Q).subgroupOf (SOV K V Q) := by
        intro g hg; obtain ⟨r, _, rfl⟩ := List.mem_map.1 hg; exact (hpair_mem r).2 hq1
      have hmem : hypProd ∈ (OmegaV K V Q).subgroupOf (SOV K V Q) :=
        list_prod_mem_subgroup_all ((OmegaV K V Q).subgroupOf (SOV K V Q)) _ hall
      have hq1_nat : Nat.card K % 4 = 1 := by rw [hq_nat]; exact hq1
      dsimp only [q] at *
      rw [iff_true_intro hmem, Fintype.card_eq_nat_card]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · exfalso
        have h3 : (1 : ℕ) = 3 := by rw [← hq1_nat]; exact h.2 trivial
        omega
      · exfalso; rcases h with ⟨h0, _⟩ | ⟨_, _, hq3⟩
        · simp at h0
        · rw [hq1_nat] at hq3; exact absurd hq3 (by decide)
    · have hq3 : q % 4 = 3 := by omega
      have hnot : ∀ g ∈ (List.finRange m).map pairSov, g ∉ (OmegaV K V Q).subgroupOf (SOV K V Q) := by
        intro g hg hmem; obtain ⟨r, _, rfl⟩ := List.mem_map.1 hg; exact hq1 ((hpair_mem r).1 hmem)
      have hmem := list_prod_mem_subgroup_parity ((OmegaV K V Q).subgroupOf (SOV K V Q)) hSOV_idx' _ hnot
      have hlen_m : ((List.finRange m).map pairSov).length = m₀ - 1 := by
        rw [List.length_map, List.length_finRange, hm_eq]
      rw [hlen_m] at hmem
      have hmod_iff : (m₀ - 1) % 2 = 0 ↔ m₀ % 2 = 1 := by omega
      change hypProd ∈ (OmegaV K V Q).subgroupOf (SOV K V Q) ↔ (m₀ - 1) % 2 = 0 at hmem
      have hq3_nat : Nat.card K % 4 = 3 := by rw [hq_nat]; exact hq3
      dsimp only [q] at *
      rw [hmem, Fintype.card_eq_nat_card, hq3_nat]
      refine ⟨fun h => Or.inr ⟨by simp, ?_, by simp⟩, ?_⟩
      · have : (m₀ - 1) % 2 = 0 := h.1 rfl; omega
      · rintro (⟨h0, _⟩ | ⟨_, hm1, _⟩)
        · simp at h0
        · exact ⟨fun _ => by omega, fun _ => rfl⟩
  · simp at han_cases

open Classical in
/-- Complete `PGO / PΩ` coset decomposition for `O^ε_{2m₀}(q)` (`q` odd, `2m₀ ≥ 10`). -/
theorem evenDim_PGO_coset_cases {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (hk : D.kind = .orth) (hp2 : D.p ≠ 2) (hd_even : D.d % 2 = 0)
    (hTrans : ClassicalPolarGeneration)
    {hyp aniso : List (Fin D.d → Fin D.q)}
    (hv : verifyOrthWittB D.ops D.p D.d D.formMat hyp aniso = true)
    (LB : let _ : Fact D.p.Prime := G.hp
      (Fin D.d → GaloisField D.p D.e) ≃ₗ[GaloisField D.p D.e] (Fin D.d → GaloisField D.p D.e))
    (hLB_std : let _ : Fact D.p.Prime := G.hp
      ∀ i : Fin D.d, LB (Pi.single i 1) =
        fun r => G.eF ⟨((hyp ++ aniso).getD i.1 (fun _ => D.ops.zero)) r⟩)
    (w₁ w₂ : let _ : Fact D.p.Prime := G.hp; Fin D.d → GaloisField D.p D.e)
    (hw₁_nz : let _ : Fact D.p.Prime := G.hp;
      quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat w₁ ≠ 0)
    (hw₂_nz : let _ : Fact D.p.Prime := G.hp;
      quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat w₂ ≠ 0)
    (hw₁_sq : let _ : Fact D.p.Prime := G.hp;
      IsSquare (quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat w₁))
    (hw₂_nsq : let _ : Fact D.p.Prime := G.hp;
      ¬ IsSquare (quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat w₂)) :
    letI : Fact D.p.Prime := G.hp
    letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
    let K := GaloisField D.p D.e
    letI : Fintype K := Fintype.ofFinite K
    let V := Fin D.d → K
    letI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by have := G.hd9; omega⟩)⟩⟩
    let Q := quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
    let m₀ := D.d / 2
    let q := Fintype.card K
    let r₁ := projHom K V ⟨(reflEquiv Q w₁ hw₁_nz).toEquiv, reflEquiv_mem_GammaL Q w₁ hw₁_nz⟩
    let r₂ := projHom K V ⟨(reflEquiv Q w₂ hw₂_nz).toEquiv, reflEquiv_mem_GammaL Q w₂ hw₂_nz⟩
    ∀ g ∈ PGO K V Q,
      if (aniso.length = 0 ∧ (m₀ % 2 = 0 ∨ q % 4 = 1)) ∨
          (aniso.length = 2 ∧ m₀ % 2 = 1 ∧ q % 4 = 3)
      then g ∈ POmega K V Q ∨ (∃ h ∈ POmega K V Q, g = h * r₁) ∨
        (∃ h ∈ POmega K V Q, g = h * r₂) ∨ (∃ h ∈ POmega K V Q, g = h * (r₁ * r₂))
      else g ∈ POmega K V Q ∨ (∃ h ∈ POmega K V Q, g = h * r₁) := by
  classical
  letI : Fact D.p.Prime := G.hp
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let K := GaloisField D.p D.e
  letI : Fintype K := Fintype.ofFinite K
  let V := Fin D.d → K
  letI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by have := G.hd9; omega⟩)⟩⟩
  let Q := quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
  let B := QuadraticMap.polarBilin Q
  let m₀ := D.d / 2
  let q := Fintype.card K
  have h2K : (2 : K) ≠ 0 := by
    intro h0
    have hdvd : D.p ∣ 2 := (CharP.cast_eq_zero_iff K D.p 2).1 (by simpa using h0)
    have hp := G.hp.out
    rcases (Nat.Prime.eq_one_or_self_of_dvd (by norm_num) D.p hdvd) with h1 | h2
    · exact hp.ne_one h1
    · exact hp2 h2
  have hd_ge10 : 10 ≤ D.d := by have := G.hd9; omega
  have hB_nondeg : B.Nondegenerate := by
    have hsp := G.hKindSpec; rw [hk] at hsp; exact hsp.2.2.1
  obtain ⟨_, _, _, _, _, hOdd⟩ := hTrans.2 D.p D.e D.d Q G.he (by omega) hB_nondeg
  obtain ⟨hSOV_idx, hOmega_idx, hr_vw⟩ := hOdd hp2
  obtain ⟨hnegId_GOV, hnegId_SOV, hnegId_proj, hnegId_iff⟩ :=
    negId_mem_omegaV_iff G hk hp2 hd_even hTrans hv LB hLB_std
  let negId : V ≃ₗ[K] V := LinearEquiv.smulOfUnit (-1 : Kˣ)
  let r₁V : Perm V := (reflEquiv Q w₁ hw₁_nz).toEquiv
  let r₂V : Perm V := (reflEquiv Q w₂ hw₂_nz).toEquiv
  have hr₁_GOV : r₁V ∈ GOV K V Q := reflEquiv_mem_GOV Q w₁ hw₁_nz
  have hr₂_GOV : r₂V ∈ GOV K V Q := reflEquiv_mem_GOV Q w₂ hw₂_nz
  have hr₁_nSOV : r₁V ∉ SOV K V Q := by
    intro hSOV
    obtain ⟨_, ⟨L', hL'ker, hL'eq⟩⟩ := hSOV
    have hLeq : L' = reflEquiv Q w₁ hw₁_nz := linearToPerm_injective K V hL'eq
    rw [hLeq, SetLike.mem_coe, MonoidHom.mem_ker] at hL'ker
    have hdet1 : (LinearEquiv.det (reflEquiv Q w₁ hw₁_nz) : K) = 1 := by rw [hL'ker, Units.val_one]
    have hdet2 : (LinearEquiv.det (reflEquiv Q w₁ hw₁_nz) : K) = -1 := by
      rw [LinearEquiv.coe_det, reflEquiv_det_neg_one h2K Q w₁ hw₁_nz]
    exact h2K (by linear_combination hdet2 - hdet1)
  have hr₁_inv : r₁V * r₁V = 1 := by apply Equiv.ext; intro v; exact (reflEquiv Q w₁ hw₁_nz).left_inv v
  have hr₂_inv : r₂V * r₂V = 1 := by apply Equiv.ext; intro v; exact (reflEquiv Q w₂ hw₂_nz).left_inv v
  have hr₁₂_SOV : r₁V * r₂V ∈ SOV K V Q ∧ (r₁V * r₂V) ∉ OmegaV K V Q := by
    obtain ⟨r_vw, hr_SOV, hr_act, hr_mem⟩ := hr_vw w₁ w₂ hw₁_nz hw₂_nz
    have heq : r_vw = r₁V * r₂V := by
      apply Equiv.ext; intro x; rw [hr_act x]
      change _ = reflEquiv Q w₁ hw₁_nz (reflEquiv Q w₂ hw₂_nz x)
      rfl
    rw [← heq]
    refine ⟨hr_SOV, fun hOm => ?_⟩
    obtain ⟨s, hs⟩ := hr_mem.1 hOm
    obtain ⟨a, ha⟩ := hw₁_sq
    apply hw₂_nsq
    have hs0 : s ≠ 0 := fun h0 => by
      have : Q w₁ / Q w₂ = 0 := by rw [hs, h0, mul_zero]
      exact hw₁_nz ((div_eq_zero_iff.1 this).resolve_right hw₂_nz)
    refine ⟨a / s, ?_⟩
    have hdiv : Q w₁ = s * s * Q w₂ := (div_eq_iff hw₂_nz).1 hs
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hs0 hs0)]
    linear_combination ha - hdiv
  have hinv₁₂_SOV : (r₁V * r₂V)⁻¹ ∈ SOV K V Q ∧ (r₁V * r₂V)⁻¹ ∉ OmegaV K V Q :=
    ⟨(SOV K V Q).inv_mem hr₁₂_SOV.1, fun h => hr₁₂_SOV.2 (by simpa using (OmegaV K V Q).inv_mem h)⟩
  let projOf : ∀ {M_v : Perm V}, M_v ∈ GOV K V Q → Perm (ℙ K V) := fun {M_v} hM =>
    projHom K V ⟨M_v, GLV_le_GammaL K V (by obtain ⟨LM, rfl, -⟩ := hM; exact ⟨LM, rfl⟩)⟩
  have hmem_POmega : ∀ {M_v : Perm V} (hM_GOV : M_v ∈ GOV K V Q), M_v ∈ OmegaV K V Q →
      projOf hM_GOV ∈ POmega K V Q := fun {M_v} hM_GOV hM_Om => by
    unfold POmega
    rw [projImage_eq_map _ (fun x hx => GLV_le_GammaL K V (OmegaV_le_GLV K V Q hx))]
    exact ⟨⟨M_v, GLV_le_GammaL K V (OmegaV_le_GLV K V Q hM_Om)⟩, hM_Om, rfl⟩
  have hmul_proj : ∀ {M₁ M₂ : Perm V} (h₁ : M₁ ∈ GOV K V Q) (h₂ : M₂ ∈ GOV K V Q)
      (h₁₂ : M₁ * M₂ ∈ GOV K V Q), projOf h₁₂ = projOf h₁ * projOf h₂ := fun _ _ _ => by
    dsimp only [projOf]; rw [← map_mul (projHom K V)]; rfl
  have hproj_eq_of : ∀ {M₁ M₂ : Perm V} (h₁ : M₁ ∈ GOV K V Q) (h₂ : M₂ ∈ GOV K V Q),
      M₁ = M₂ → projOf h₁ = projOf h₂ := fun _ _ h => by subst h; rfl
  change ∀ g ∈ PGO K V Q,
    if (aniso.length = 0 ∧ (m₀ % 2 = 0 ∨ q % 4 = 1)) ∨
        (aniso.length = 2 ∧ m₀ % 2 = 1 ∧ q % 4 = 3)
    then g ∈ POmega K V Q ∨
      (∃ h ∈ POmega K V Q, g = h * projHom K V ⟨(reflEquiv Q w₁ hw₁_nz).toEquiv, reflEquiv_mem_GammaL Q w₁ hw₁_nz⟩) ∨
      (∃ h ∈ POmega K V Q, g = h * projHom K V ⟨(reflEquiv Q w₂ hw₂_nz).toEquiv, reflEquiv_mem_GammaL Q w₂ hw₂_nz⟩) ∨
      (∃ h ∈ POmega K V Q, g = h * (projHom K V ⟨(reflEquiv Q w₁ hw₁_nz).toEquiv, reflEquiv_mem_GammaL Q w₁ hw₁_nz⟩ *
        projHom K V ⟨(reflEquiv Q w₂ hw₂_nz).toEquiv, reflEquiv_mem_GammaL Q w₂ hw₂_nz⟩))
    else g ∈ POmega K V Q ∨
      (∃ h ∈ POmega K V Q, g = h * projHom K V ⟨(reflEquiv Q w₁ hw₁_nz).toEquiv, reflEquiv_mem_GammaL Q w₁ hw₁_nz⟩)
  intro g hg
  unfold PGO at hg
  rw [projImage_eq_map _ (fun x hx => GLV_le_GammaL K V (by obtain ⟨L, rfl, -⟩ := hx; exact ⟨L, rfl⟩))] at hg
  obtain ⟨⟨L, hL_Gamma⟩, hL_GOV, rfl⟩ := hg
  change L ∈ GOV K V Q at hL_GOV
  have hSOV_sub_idx : ((SOV K V Q).subgroupOf (GOV K V Q)).index = 2 := hSOV_idx
  have hOm_sub_idx : ((OmegaV K V Q).subgroupOf (SOV K V Q)).index = 2 := hOmega_idx
  have hL_SOV_cases : L ∈ SOV K V Q ∨ (L * r₁V ∈ SOV K V Q ∧ L = (L * r₁V) * r₁V) := by
    by_cases hLS : L ∈ SOV K V Q
    · exact Or.inl hLS
    · right
      have hmul_mem : (⟨L, hL_GOV⟩ : GOV K V Q) * ⟨r₁V, hr₁_GOV⟩ ∈ (SOV K V Q).subgroupOf (GOV K V Q) := by
        rw [index_two_mul_mem_iff ((SOV K V Q).subgroupOf (GOV K V Q)) hSOV_sub_idx]
        exact iff_of_false hLS hr₁_nSOV
      exact ⟨hmul_mem, by rw [mul_assoc, hr₁_inv, mul_one]⟩
  have hr₁_eq : projHom K V ⟨(reflEquiv Q w₁ hw₁_nz).toEquiv, reflEquiv_mem_GammaL Q w₁ hw₁_nz⟩ =
      projOf hr₁_GOV := rfl
  have hr₂_eq : projHom K V ⟨(reflEquiv Q w₂ hw₂_nz).toEquiv, reflEquiv_mem_GammaL Q w₂ hw₂_nz⟩ =
      projOf hr₂_GOV := rfl
  split_ifs with hcond
  · rcases hL_SOV_cases with hLS | ⟨hLr1_SOV, hL_eq⟩
    · by_cases hLOm : L ∈ OmegaV K V Q
      · left; exact hmem_POmega hL_GOV hLOm
      · right; right; right
        have hmul_Om : L * (r₁V * r₂V)⁻¹ ∈ OmegaV K V Q :=
          (index_two_mul_mem_iff ((OmegaV K V Q).subgroupOf (SOV K V Q)) hOm_sub_idx
            ⟨L, hLS⟩ ⟨(r₁V * r₂V)⁻¹, hinv₁₂_SOV.1⟩).2 (iff_of_false hLOm hinv₁₂_SOV.2)
        have hGOV₁₂ : r₁V * r₂V ∈ GOV K V Q := (GOV K V Q).mul_mem hr₁_GOV hr₂_GOV
        have hGOV1 : L * (r₁V * r₂V)⁻¹ ∈ GOV K V Q :=
          (GOV K V Q).mul_mem hL_GOV ((GOV K V Q).inv_mem hGOV₁₂)
        refine ⟨projOf hGOV1, hmem_POmega hGOV1 hmul_Om, ?_⟩
        rw [show projHom K V ⟨L, hL_Gamma⟩ = projOf hL_GOV from rfl,
          hr₁_eq, hr₂_eq, ← hmul_proj hr₁_GOV hr₂_GOV hGOV₁₂,
          ← hmul_proj hGOV1 hGOV₁₂ ((GOV K V Q).mul_mem hGOV1 hGOV₁₂)]
        exact hproj_eq_of hL_GOV ((GOV K V Q).mul_mem hGOV1 hGOV₁₂) (by group)
    · by_cases hLr1_Om : L * r₁V ∈ OmegaV K V Q
      · right; left
        have hGOV1 : L * r₁V ∈ GOV K V Q := (GOV K V Q).mul_mem hL_GOV hr₁_GOV
        refine ⟨projOf hGOV1, hmem_POmega hGOV1 hLr1_Om, ?_⟩
        rw [show projHom K V ⟨L, hL_Gamma⟩ = projOf hL_GOV from rfl, hr₁_eq,
          ← hmul_proj hGOV1 hr₁_GOV ((GOV K V Q).mul_mem hGOV1 hr₁_GOV)]
        exact hproj_eq_of hL_GOV ((GOV K V Q).mul_mem hGOV1 hr₁_GOV) hL_eq
      · right; right; left
        have hmul_Om : (L * r₁V) * (r₁V * r₂V) ∈ OmegaV K V Q :=
          (index_two_mul_mem_iff ((OmegaV K V Q).subgroupOf (SOV K V Q)) hOm_sub_idx
            ⟨L * r₁V, hLr1_SOV⟩ ⟨r₁V * r₂V, hr₁₂_SOV.1⟩).2 (iff_of_false hLr1_Om hr₁₂_SOV.2)
        have hLr2_Om : L * r₂V ∈ OmegaV K V Q := by
          have heq : (L * r₁V) * (r₁V * r₂V) = L * r₂V := by
            calc (L * r₁V) * (r₁V * r₂V) = L * (r₁V * r₁V) * r₂V := by group
              _ = L * r₂V := by rw [hr₁_inv, mul_one]
          rwa [← heq]
        have hGOV1 : L * r₂V ∈ GOV K V Q := (GOV K V Q).mul_mem hL_GOV hr₂_GOV
        refine ⟨projOf hGOV1, hmem_POmega hGOV1 hLr2_Om, ?_⟩
        rw [show projHom K V ⟨L, hL_Gamma⟩ = projOf hL_GOV from rfl, hr₂_eq,
          ← hmul_proj hGOV1 hr₂_GOV ((GOV K V Q).mul_mem hGOV1 hr₂_GOV)]
        exact hproj_eq_of hL_GOV ((GOV K V Q).mul_mem hGOV1 hr₂_GOV) (mul_assoc _ _ _ |>.trans (by rw [hr₂_inv, mul_one])).symm
  · have hnegId_nOm : negId.toEquiv ∉ OmegaV K V Q := fun h => hcond (by convert hnegId_iff.1 h using 2)
    rcases hL_SOV_cases with hLS | ⟨hLr1_SOV, hL_eq⟩
    · by_cases hLOm : L ∈ OmegaV K V Q
      · left; exact hmem_POmega hL_GOV hLOm
      · left
        have hmul_Om : L * negId.toEquiv ∈ OmegaV K V Q :=
          (index_two_mul_mem_iff ((OmegaV K V Q).subgroupOf (SOV K V Q)) hOm_sub_idx
            ⟨L, hLS⟩ ⟨negId.toEquiv, hnegId_SOV⟩).2 (iff_of_false hLOm hnegId_nOm)
        have hGOV1 : L * negId.toEquiv ∈ GOV K V Q := (GOV K V Q).mul_mem hL_GOV hnegId_GOV
        have hproj_eq : projHom K V ⟨L, hL_Gamma⟩ = projOf hGOV1 := by
          rw [show projHom K V ⟨L, hL_Gamma⟩ = projOf hL_GOV from rfl]
          symm
          calc projOf hGOV1 = projOf hL_GOV * projOf hnegId_GOV := hmul_proj hL_GOV hnegId_GOV hGOV1
            _ = projOf hL_GOV * 1 := by
              rw [show projOf hnegId_GOV = projHom K V ⟨negId.toEquiv, GLV_le_GammaL K V ⟨negId, rfl⟩⟩ from rfl,
                hnegId_proj]
            _ = projOf hL_GOV := mul_one _
        rw [hproj_eq]
        exact hmem_POmega hGOV1 hmul_Om
    · by_cases hLr1_Om : L * r₁V ∈ OmegaV K V Q
      · right
        have hGOV1 : L * r₁V ∈ GOV K V Q := (GOV K V Q).mul_mem hL_GOV hr₁_GOV
        refine ⟨projOf hGOV1, hmem_POmega hGOV1 hLr1_Om, ?_⟩
        rw [show projHom K V ⟨L, hL_Gamma⟩ = projOf hL_GOV from rfl, hr₁_eq,
          ← hmul_proj hGOV1 hr₁_GOV ((GOV K V Q).mul_mem hGOV1 hr₁_GOV)]
        exact hproj_eq_of hL_GOV ((GOV K V Q).mul_mem hGOV1 hr₁_GOV) hL_eq
      · right
        have hmul_Om : (L * r₁V) * negId.toEquiv ∈ OmegaV K V Q :=
          (index_two_mul_mem_iff ((OmegaV K V Q).subgroupOf (SOV K V Q)) hOm_sub_idx
            ⟨L * r₁V, hLr1_SOV⟩ ⟨negId.toEquiv, hnegId_SOV⟩).2 (iff_of_false hLr1_Om hnegId_nOm)
        have hGOV1 : (L * r₁V) * negId.toEquiv ∈ GOV K V Q :=
          (GOV K V Q).mul_mem ((GOV K V Q).mul_mem hL_GOV hr₁_GOV) hnegId_GOV
        refine ⟨projOf hGOV1, hmem_POmega hGOV1 hmul_Om, ?_⟩
        have hcomm : r₁V * negId.toEquiv = negId.toEquiv * r₁V := by
          apply Equiv.ext; intro v
          change reflEquiv Q w₁ hw₁_nz (((-1 : Kˣ) : K) • v) =
            ((-1 : Kˣ) : K) • reflEquiv Q w₁ hw₁_nz v
          exact map_smul (reflEquiv Q w₁ hw₁_nz) ((-1 : Kˣ) : K) v
        have hL_neg : L * negId.toEquiv = ((L * r₁V) * negId.toEquiv) * r₁V := by
          calc L * negId.toEquiv = L * (r₁V * r₁V) * negId.toEquiv := by rw [hr₁_inv, mul_one]
            _ = (L * r₁V) * (r₁V * negId.toEquiv) := by group
            _ = (L * r₁V) * (negId.toEquiv * r₁V) := by rw [hcomm]
            _ = ((L * r₁V) * negId.toEquiv) * r₁V := by group
        have hGOV_Lneg : L * negId.toEquiv ∈ GOV K V Q := (GOV K V Q).mul_mem hL_GOV hnegId_GOV
        have hproj_eq : projHom K V ⟨L, hL_Gamma⟩ = projOf hGOV_Lneg := by
          rw [show projHom K V ⟨L, hL_Gamma⟩ = projOf hL_GOV from rfl]
          symm
          calc projOf hGOV_Lneg = projOf hL_GOV * projOf hnegId_GOV := hmul_proj hL_GOV hnegId_GOV hGOV_Lneg
            _ = projOf hL_GOV * 1 := by
              rw [show projOf hnegId_GOV = projHom K V ⟨negId.toEquiv, GLV_le_GammaL K V ⟨negId, rfl⟩⟩ from rfl,
                hnegId_proj]
            _ = projOf hL_GOV := mul_one _
        rw [hproj_eq, hr₁_eq, ← hmul_proj hGOV1 hr₁_GOV ((GOV K V Q).mul_mem hGOV1 hr₁_GOV)]
        exact hproj_eq_of hGOV_Lneg ((GOV K V Q).mul_mem hGOV1 hr₁_GOV) hL_neg

end NegIdOmegaCharacterization

end

end GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer
