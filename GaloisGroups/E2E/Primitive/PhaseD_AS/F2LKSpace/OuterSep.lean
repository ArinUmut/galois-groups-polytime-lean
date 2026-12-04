import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.OuterHelpers

/-!
# Family `F2.L`: Outer Quotient Normality, Coset Index Bound, and CRT Separation

Proves the three structural lemmas connecting `PSL_d(q) ⊴ PΓL_d(q)` to `OuterQRHFree`:
1. `psl_normal_in_pgammaL`: `PSL_d(q)` is normal in `PΓL_d(q)` inside `Perm (Fin M)`.
2. `pgammaL_psl_index_le`: `[PΓL_d(q) : PSL_d(q)] ≤ M * M`.
3. `f2L_yBase_separates_cosets`: `J_frob :: Q_list` separates every pair of distinct
   `PSL_d(q)`-cosets in `PΓL_d(q)` via Frobenius separation + CRT across `primePowDivs g`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
open scoped LinearAlgebra.Projectivization

noncomputable section OuterSepProofs

private lemma diagGenPerm_pow_eq_dgLin {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool}
    {S : ProjSpaceData M} (G : VerifiedProjGeom n Lb S) (hM : 0 < M) (r : ℕ) :
    have := G.hp
    have : Nonempty (Fin S.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
    let K := GaloisField S.p S.e
    let prim := findPrimElemFin S
    let primU : Kˣ := Units.mk0 (G.eK prim) (findPrimElemFin_spec G).1
    (diagGenPerm S hM prim) ^ r = permCongr G.ι.symm (projHom K (Fin S.d → K)
      ⟨linearToPerm _ _ (dgLin ⟨0, by have := G.hd9; omega⟩ (primU ^ r)),
        GLV_le_GammaL _ _ ⟨_, rfl⟩⟩) := by
  have := G.hp
  have : Nonempty (Fin S.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
  let K := GaloisField S.p S.e
  let prim := findPrimElemFin S
  let primU : Kˣ := Units.mk0 (G.eK prim) (findPrimElemFin_spec G).1
  dsimp only
  rw [diagGenPerm_spec G hM]
  change (permCongrHom G.ι.symm (projHom K (Fin S.d → K) _)) ^ r =
    permCongrHom G.ι.symm (projHom K (Fin S.d → K) _)
  rw [← map_pow, ← map_pow]
  congr 2; apply Subtype.ext
  change (linearToPerm K (Fin S.d → K) (dgLin ⟨0, by have := G.hd9; omega⟩ primU)) ^ r =
    linearToPerm K (Fin S.d → K) (dgLin ⟨0, by have := G.hd9; omega⟩ (primU ^ r))
  rw [← map_pow, dgLin_pow]

theorem psl_normal_in_pgammaL {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool}
    {S : ProjSpaceData M} (G : VerifiedProjGeom n Lb S) :
    have := G.hp
    let K := GaloisField S.p S.e
    ∀ a ∈ (PGammaL K (Fin S.d → K)).map (permCongrHom G.ι.symm).toMonoidHom,
      ∀ s ∈ (PSL K (Fin S.d → K)).map (permCongrHom G.ι.symm).toMonoidHom,
        a * s * a⁻¹ ∈ (PSL K (Fin S.d → K)).map (permCongrHom G.ι.symm).toMonoidHom := by
  have := G.hp
  have : Nonempty (Fin S.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
  let K := GaloisField S.p S.e
  dsimp only
  intro a ha s hs
  obtain ⟨πa, hπa, rfl⟩ := ha
  obtain ⟨πs, hπs, rfl⟩ := hs
  rw [PGammaL_eq_range] at hπa
  obtain ⟨γ, rfl⟩ := hπa
  rw [PSL_eq_map] at hπs
  obtain ⟨γs, ⟨L, hLdet, hLperm⟩, rfl⟩ := hπs
  obtain ⟨σ, hγ_add, hγ_smul⟩ := γ.2
  have hγinv_add : ∀ x y, γ.1⁻¹ (x + y) = γ.1⁻¹ x + γ.1⁻¹ y := fun x y =>
    γ.1.injective (by simp only [Perm.inv_def, Equiv.apply_symm_apply, hγ_add])
  have hγinv_smul : ∀ (c : K) x, γ.1⁻¹ (c • x) = σ.symm c • γ.1⁻¹ x := fun c x =>
    γ.1.injective (by simp only [Perm.inv_def, Equiv.apply_symm_apply, hγ_smul, σ.apply_symm_apply])
  let L' : (Fin S.d → K) ≃ₗ[K] (Fin S.d → K) :=
    { toEquiv := γ.1 * linearToPerm _ _ L * γ.1⁻¹
      map_add' := fun x y => by
        change γ.1 (L (γ.1⁻¹ (x + y))) = γ.1 (L (γ.1⁻¹ x)) + γ.1 (L (γ.1⁻¹ y))
        rw [hγinv_add, map_add, hγ_add]
      map_smul' := fun c x => by
        change γ.1 (L (γ.1⁻¹ (c • x))) = c • γ.1 (L (γ.1⁻¹ x))
        rw [hγinv_smul, map_smul, hγ_smul, σ.apply_symm_apply] }
  have hL'_det : LinearEquiv.det L' = 1 := by
    apply Units.ext
    rw [LinearEquiv.coe_det, Units.val_one]
    let L0 : (Fin S.d → K) ≃ₗ[K] (Fin S.d → K) :=
      { toEquiv := γ.1 * (coordAut S.d σ)⁻¹
        map_add' := fun x y => by
          change γ.1 ((coordAut S.d σ)⁻¹ (x + y)) = γ.1 ((coordAut S.d σ)⁻¹ x) + γ.1 ((coordAut S.d σ)⁻¹ y)
          have h1 : (coordAut S.d σ)⁻¹ (x + y) = (coordAut S.d σ)⁻¹ x + (coordAut S.d σ)⁻¹ y :=
            funext fun j => map_add σ.symm (x j) (y j)
          rw [h1, hγ_add]
        map_smul' := fun c x => by
          change γ.1 ((coordAut S.d σ)⁻¹ (c • x)) = c • γ.1 ((coordAut S.d σ)⁻¹ x)
          have h1 : (coordAut S.d σ)⁻¹ (c • x) = σ.symm c • (coordAut S.d σ)⁻¹ x :=
            funext fun j => map_mul σ.symm c (x j)
          rw [h1, hγ_smul, σ.apply_symm_apply] }
    let Lσ : (Fin S.d → K) ≃ₗ[K] (Fin S.d → K) :=
      { toEquiv := coordAut S.d σ * linearToPerm _ _ L * (coordAut S.d σ)⁻¹
        map_add' := fun x y => by
          change (coordAut S.d σ) (L ((coordAut S.d σ)⁻¹ (x + y))) =
            (coordAut S.d σ) (L ((coordAut S.d σ)⁻¹ x)) + (coordAut S.d σ) (L ((coordAut S.d σ)⁻¹ y))
          have h1 : (coordAut S.d σ)⁻¹ (x + y) = (coordAut S.d σ)⁻¹ x + (coordAut S.d σ)⁻¹ y :=
            funext fun j => map_add σ.symm (x j) (y j)
          rw [h1, map_add]; funext j; exact map_add σ _ _
        map_smul' := fun c x => by
          change (coordAut S.d σ) (L ((coordAut S.d σ)⁻¹ (c • x))) =
            c • (coordAut S.d σ) (L ((coordAut S.d σ)⁻¹ x))
          have h1 : (coordAut S.d σ)⁻¹ (c • x) = σ.symm c • (coordAut S.d σ)⁻¹ x :=
            funext fun j => map_mul σ.symm c (x j)
          rw [h1, map_smul]; funext j
          change σ (σ.symm c * L ((coordAut S.d σ)⁻¹ x) j) = c * σ (L ((coordAut S.d σ)⁻¹ x) j)
          rw [map_mul, σ.apply_symm_apply] }
    have hL'_eq : L' = L0 * Lσ * L0⁻¹ := by
      apply LinearEquiv.ext; intro x
      change (γ.1 * linearToPerm _ _ L * γ.1⁻¹) x =
        ((γ.1 * (coordAut S.d σ)⁻¹) * (coordAut S.d σ * linearToPerm _ _ L * (coordAut S.d σ)⁻¹) *
          (γ.1 * (coordAut S.d σ)⁻¹)⁻¹) x
      congr 1; group
    have hdetσ : LinearMap.det Lσ.toLinearMap = 1 := by
      let B := Pi.basisFun K (Fin S.d)
      rw [← LinearMap.det_toMatrix B]
      have hmat : LinearMap.toMatrix B B Lσ.toLinearMap =
          (LinearMap.toMatrix B B L.toLinearMap).map σ.toRingHom := by
        ext i j
        rw [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
        change σ (L ((coordAut S.d σ)⁻¹ (B j)) i) = σ (L (B j) i)
        have hBj : (coordAut S.d σ)⁻¹ (B j) = B j := by
          funext r; change σ.symm (B j r) = B j r
          rw [show B j = Pi.single j (1 : K) from Pi.basisFun_apply K (Fin S.d) j]
          by_cases hr : r = j
          · subst hr; simp
          · simp [Pi.single_eq_of_ne hr]
        rw [hBj]
      rw [hmat, ← RingHom.mapMatrix_apply, ← RingHom.map_det, LinearMap.det_toMatrix B,
        ← LinearEquiv.coe_det, hLdet, Units.val_one, map_one]
    rw [hL'_eq]
    have hm1 : (L0 * Lσ * L0⁻¹).toLinearMap = L0.toLinearMap.comp (Lσ.toLinearMap.comp L0⁻¹.toLinearMap) := rfl
    rw [hm1, LinearMap.det_comp, LinearMap.det_comp, hdetσ, one_mul, ← LinearMap.det_comp]
    have hm2 : L0.toLinearMap.comp L0⁻¹.toLinearMap = LinearMap.id := by
      apply LinearMap.ext; intro x; simp
    rw [hm2, LinearMap.det_id]
  refine ⟨projHom K (Fin S.d → K) ⟨linearToPerm _ _ L', GLV_le_GammaL _ _ ⟨L', rfl⟩⟩,
    by rw [PSL_eq_map]; exact ⟨⟨linearToPerm _ _ L', GLV_le_GammaL _ _ ⟨L', rfl⟩⟩, ⟨L', hL'_det, rfl⟩, rfl⟩, ?_⟩
  change permCongrHom G.ι.symm (projHom K _ ⟨linearToPerm _ _ L', _⟩) =
    permCongrHom G.ι.symm (projHom K _ γ) * permCongrHom G.ι.symm (projHom K _ γs) *
      (permCongrHom G.ι.symm (projHom K _ γ))⁻¹
  simp only [← map_inv, ← map_mul]
  apply congrArg (permCongrHom G.ι.symm)
  apply congrArg (projHom K (Fin S.d → K))
  apply Subtype.ext
  change γ.1 * linearToPerm _ _ L * γ.1⁻¹ = γ.1 * γs.1 * γ.1⁻¹
  rw [hLperm]; rfl

theorem pgammaL_psl_index_le {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool}
    {S : ProjSpaceData M} (G : VerifiedProjGeom n Lb S) (hM : 0 < M) (hqM : S.q ≤ M) :
    have := G.hp
    let K := GaloisField S.p S.e
    (((PSL K (Fin S.d → K)).map (permCongrHom G.ι.symm).toMonoidHom).subgroupOf
      ((PGammaL K (Fin S.d → K)).map (permCongrHom G.ι.symm).toMonoidHom)).index ≤ M * M := by
  classical
  have := G.hp
  have : Nonempty (Fin S.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
  let K := GaloisField S.p S.e
  let : Fintype K := Fintype.ofFinite K
  let : Fintype Kˣ := Fintype.ofFinite Kˣ
  dsimp only
  set prim := findPrimElemFin S
  have hprim := findPrimElemFin_spec G
  set primU : Kˣ := Units.mk0 (G.eK prim) hprim.1
  have hcardK : Nat.card K = S.q := by rw [GaloisField.card S.p S.e (by have := G.he; omega), G.hq]
  have hcardU : Nat.card Kˣ = S.q - 1 := by rw [Nat.card_units, hcardK]
  have hq2 : 2 ≤ S.q := by
    have hp2 : 2 ≤ S.p := G.hp.out.two_le
    rw [← G.hq]; exact hp2.trans (Nat.le_self_pow (by have := G.he; omega) S.p)
  have hprim_gen : Subgroup.zpowers primU = ⊤ :=
    Subgroup.eq_top_of_card_eq (Subgroup.zpowers primU) (by rw [Nat.card_zpowers, hprim.2, hcardU])
  set A := (PGammaL K (Fin S.d → K)).map (permCongrHom G.ι.symm).toMonoidHom
  set P := (PSL K (Fin S.d → K)).map (permCongrHom G.ι.symm).toMonoidHom
  let δ : Perm (Fin M) := diagGenPerm S hM prim
  let φ_g : GammaL K (Fin S.d → K) := ⟨coordAut S.d (frobAut K S.p), coordAut_mem S.d (frobAut K S.p)⟩
  let φ : Perm (Fin M) := permCongr G.ι.symm (projHom K (Fin S.d → K) φ_g)
  have hδA : δ ∈ A := by
    dsimp only [δ]
    rw [diagGenPerm_spec G hM]
    exact ⟨_, by rw [PGammaL_eq_range]; exact ⟨_, rfl⟩, rfl⟩
  have hφA : φ ∈ A := ⟨_, by rw [PGammaL_eq_range]; exact ⟨φ_g, rfl⟩, rfl⟩
  have hφ_ord : φ ^ S.e = 1 := by
    change (permCongrHom G.ι.symm (projHom K _ φ_g)) ^ S.e = 1
    rw [← map_pow, ← map_pow]
    have h1 : φ_g ^ S.e = 1 := by
      apply Subtype.ext
      change φ_g.1 ^ S.e = 1
      rw [← coordAut_pow]
      have hfe : (frobAut K S.p) ^ S.e = 1 := by
        apply RingEquiv.ext; intro x
        rw [frobAut_pow_apply]
        change x ^ (S.p ^ S.e) = x
        have hc : Fintype.card K = S.p ^ S.e := by
          rw [← Nat.card_eq_fintype_card]; exact GaloisField.card S.p S.e (by have := G.he; omega)
        rw [← hc]; exact FiniteField.pow_card x
      rw [hfe]; ext v l; rfl
    rw [h1, map_one, map_one]
  let fSurj : Fin (S.q - 1) × Fin S.e → A ⧸ P.subgroupOf A := fun rs =>
    QuotientGroup.mk ⟨δ ^ rs.1.1 * φ ^ rs.2.1, A.mul_mem (A.pow_mem hδA _) (A.pow_mem hφA _)⟩
  have hsurj : Function.Surjective fSurj := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨π, hπ, hgeq⟩ := g.2
      rw [PGammaL_eq_range] at hπ
      obtain ⟨γ, rfl⟩ := hπ
      obtain ⟨σ, hγ_add, hγ_smul⟩ := γ.2
      obtain ⟨j, hj⟩ := ringAut_pow_frob K S.p σ
      have hσF : σ = frobAut K S.p ^ j := RingEquiv.ext fun x => (hj x).trans (frobAut_pow_apply S.p j x).symm
      let L0 : (Fin S.d → K) ≃ₗ[K] (Fin S.d → K) :=
        { toEquiv := γ.1 * (φ_g.1 ^ j)⁻¹
          map_add' := fun v w => by
            have hpow : φ_g.1 ^ j = coordAut S.d σ := by rw [hσF]; exact (coordAut_pow (frobAut K S.p) j).symm
            change γ.1 ((φ_g.1 ^ j)⁻¹ (v + w)) = γ.1 ((φ_g.1 ^ j)⁻¹ v) + γ.1 ((φ_g.1 ^ j)⁻¹ w)
            rw [hpow]
            have h1 : (coordAut S.d σ)⁻¹ (v + w) = (coordAut S.d σ)⁻¹ v + (coordAut S.d σ)⁻¹ w :=
              funext fun l => map_add σ.symm (v l) (w l)
            rw [h1, hγ_add]
          map_smul' := fun c v => by
            have hpow : φ_g.1 ^ j = coordAut S.d σ := by rw [hσF]; exact (coordAut_pow (frobAut K S.p) j).symm
            change γ.1 ((φ_g.1 ^ j)⁻¹ (c • v)) = c • γ.1 ((φ_g.1 ^ j)⁻¹ v)
            rw [hpow]
            have h1 : (coordAut S.d σ)⁻¹ (c • v) = σ.symm c • (coordAut S.d σ)⁻¹ v :=
              funext fun l => map_mul σ.symm c (v l)
            rw [h1, hγ_smul, σ.apply_symm_apply] }
      obtain ⟨kZ, hkZ⟩ := Subgroup.mem_zpowers_iff.1 (hprim_gen ▸ Subgroup.mem_top (LinearEquiv.det L0))
      let rNat : ℕ := (kZ % ((S.q - 1 : ℕ) : ℤ)).toNat
      have hr_lt : rNat < S.q - 1 := by
        have h1 := Int.emod_lt_of_pos kZ (by omega : (0 : ℤ) < (S.q - 1 : ℕ))
        have h2 := Int.emod_nonneg kZ (by omega : ((S.q - 1 : ℕ) : ℤ) ≠ 0)
        omega
      let D : (Fin S.d → K) ≃ₗ[K] (Fin S.d → K) := dgLin ⟨0, by have := G.hd9; omega⟩ (primU ^ rNat)
      let M0 : (Fin S.d → K) ≃ₗ[K] (Fin S.d → K) := D⁻¹ * L0
      have hM0_det : LinearEquiv.det M0 = 1 := by
        rw [map_mul, map_inv, det_dgLin, ← hkZ]
        have h2 := Int.emod_nonneg kZ (by omega : ((S.q - 1 : ℕ) : ℤ) ≠ 0)
        have hr_eq : (rNat : ℤ) = kZ % ((S.q - 1 : ℕ) : ℤ) := Int.toNat_of_nonneg h2
        have hdiv : kZ = ((S.q - 1 : ℕ) : ℤ) * (kZ / ((S.q - 1 : ℕ) : ℤ)) + (rNat : ℤ) := by
          rw [hr_eq]; exact (Int.mul_ediv_add_emod kZ _).symm
        have hord1 : primU ^ (S.q - 1) = 1 := by
          rw [← hcardU, Nat.card_eq_fintype_card]; exact pow_card_eq_one
        rw [hdiv, zpow_add, zpow_mul, zpow_natCast, hord1, one_zpow, one_mul, zpow_natCast, inv_mul_cancel]
      have hδr : δ ^ rNat = permCongr G.ι.symm (projHom K (Fin S.d → K)
          ⟨linearToPerm _ _ D, GLV_le_GammaL _ _ ⟨D, rfl⟩⟩) := diagGenPerm_pow_eq_dgLin G hM rNat
      have hφ_mod : φ ^ j = φ ^ (j % S.e) := by
        have hdiv := Nat.div_add_mod j S.e
        conv_lhs => rw [← hdiv, pow_add, pow_mul, hφ_ord, one_pow, one_mul]
      have hg_fac : g.1 = δ ^ rNat *
          permCongr G.ι.symm (projHom K (Fin S.d → K) ⟨linearToPerm _ _ M0, GLV_le_GammaL _ _ ⟨M0, rfl⟩⟩) *
          φ ^ (j % S.e) := by
        rw [← hgeq, hδr, ← hφ_mod]
        change permCongrHom G.ι.symm (projHom K _ γ) =
          permCongrHom G.ι.symm (projHom K _ ⟨linearToPerm _ _ D, _⟩) *
          permCongrHom G.ι.symm (projHom K _ ⟨linearToPerm _ _ M0, _⟩) *
          (permCongrHom G.ι.symm (projHom K _ φ_g)) ^ j
        simp only [← map_pow, ← map_mul]
        congr 2; apply Subtype.ext
        change γ.1 = linearToPerm _ _ D * linearToPerm _ _ (D⁻¹ * L0) * φ_g.1 ^ j
        rw [← map_mul, mul_inv_cancel_left]
        change γ.1 = γ.1 * (φ_g.1 ^ j)⁻¹ * φ_g.1 ^ j
        group
      have hM0P : permCongr G.ι.symm (projHom K (Fin S.d → K) ⟨linearToPerm _ _ M0, GLV_le_GammaL _ _ ⟨M0, rfl⟩⟩) ∈ P :=
        ⟨_, by rw [PSL_eq_map]; exact ⟨_, ⟨M0, hM0_det, rfl⟩, rfl⟩, rfl⟩
      let s0 : Fin S.e := ⟨j % S.e, Nat.mod_lt j (by have := G.he; omega)⟩
      refine ⟨(⟨rNat, hr_lt⟩, s0), ?_⟩
      dsimp only [fSurj]
      rw [QuotientGroup.eq]
      change ((δ ^ rNat * φ ^ s0.1)⁻¹ * g.1) ∈ P
      have hconj : (δ ^ rNat * φ ^ s0.1)⁻¹ * g.1 =
          (φ ^ s0.1)⁻¹ * permCongr G.ι.symm (projHom K (Fin S.d → K) ⟨linearToPerm _ _ M0, GLV_le_GammaL _ _ ⟨M0, rfl⟩⟩) *
            ((φ ^ s0.1)⁻¹)⁻¹ := by
        dsimp only [s0]; rw [hg_fac]; group
      rw [hconj]
      exact psl_normal_in_pgammaL G _ (A.inv_mem (A.pow_mem hφA _)) _ hM0P
  have hcard_q : Nat.card (A ⧸ P.subgroupOf A) ≤ (S.q - 1) * S.e := by
    have h1 := Nat.card_le_card_of_surjective fSurj hsurj
    simpa [Nat.card_prod, Nat.card_eq_fintype_card] using h1
  have he_le_q : S.e ≤ S.q := by
    have hp2 : 2 ≤ S.p := G.hp.out.two_le
    calc S.e ≤ 2 ^ S.e := (Nat.lt_two_pow_self (n := S.e)).le
      _ ≤ S.p ^ S.e := Nat.pow_le_pow_left hp2 S.e
      _ = S.q := G.hq
  calc (P.subgroupOf A).index = Nat.card (A ⧸ P.subgroupOf A) := rfl
    _ ≤ (S.q - 1) * S.e := hcard_q
    _ ≤ M * M := Nat.mul_le_mul (by omega) (he_le_q.trans hqM)

theorem f2L_yBase_separates_cosets {h : ℤ[X]} {n : ℕ}
    {Lb : Fin h.natDegree → Fin h.natDegree → Fin h.natDegree → Bool}
    {S : ProjSpaceData h.natDegree} (G : VerifiedProjGeom n Lb S) (hM : 0 < h.natDegree)
    {ℓ : Labelling h}
    (J_frob : SLP h.natDegree) (Qs : List (SLP h.natDegree))
    (hJ_sep : have := G.hp
      have : Nonempty (Fin S.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
      let K := GaloisField S.p S.e
      ∀ γ₁ γ₂ : GammaL K (Fin S.d → K),
        gammaSigma K (Fin S.d → K) γ₁ ≠ gammaSigma K (Fin S.d → K) γ₂ →
        slpVal ℓ (J_frob.relabel (permCongr G.ι.symm (projHom K (Fin S.d → K) γ₁))) ≠
          slpVal ℓ (J_frob.relabel (permCongr G.ι.symm (projHom K (Fin S.d → K) γ₂))))
    (hQs_len : Qs.length = (primePowDivs (Nat.gcd S.d (S.q - 1))).length)
    (hQs_spec : have := G.hp
      let ms := primePowDivs (Nat.gcd S.d (S.q - 1))
      ∀ i : Fin ms.length,
        let m := ms.get i
        let Q := Qs.get ⟨i.1, hQs_len.symm ▸ i.2⟩
        (m = 2 → Q = deltaPGSLP h.natDegree) ∧
        (m ≠ 2 →
          (∀ s ∈ nmSubgroup G m, ∀ x : Fin h.natDegree → ℂ, (Q.relabel s).eval x = Q.eval x) ∧
          Function.Injective (fun j : Fin m =>
            slpVal ℓ (Q.relabel ⇑((diagGenPerm S hM (findPrimElemFin S)) ^ j.1)))))
    {c₁ c₂ : Perm (Fin h.natDegree)}
    (hc₁ : have := G.hp; c₁ ∈ (PGammaL (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)).map
      (permCongrHom G.ι.symm).toMonoidHom)
    (hc₂ : have := G.hp; c₂ ∈ (PGammaL (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)).map
      (permCongrHom G.ι.symm).toMonoidHom)
    (hdiff : have := G.hp; c₁⁻¹ * c₂ ∉ (PSL (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)).map
      (permCongrHom G.ι.symm).toMonoidHom) :
    ∃ k : Fin (J_frob :: Qs).length,
      slpVal ℓ (((J_frob :: Qs).get k).relabel c₁) ≠
        slpVal ℓ (((J_frob :: Qs).get k).relabel c₂) := by
  classical
  have := G.hp
  have : Nonempty (Fin S.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
  let K := GaloisField S.p S.e
  let : Fintype K := Fintype.ofFinite K
  let : Fintype Kˣ := Fintype.ofFinite Kˣ
  let : DecidableEq (ℙ K (Fin S.d → K)) := Classical.decEq _
  let : Fintype (ℙ K (Fin S.d → K)) := Fintype.ofFinite _
  set prim := findPrimElemFin S
  have hprim := findPrimElemFin_spec G
  set primU : Kˣ := Units.mk0 (G.eK prim) hprim.1
  have hcardK : Nat.card K = S.q := by rw [GaloisField.card S.p S.e (by have := G.he; omega), G.hq]
  have hcardU : Nat.card Kˣ = S.q - 1 := by rw [Nat.card_units, hcardK]
  have hq2 : 2 ≤ S.q := by
    have hp2 : 2 ≤ S.p := G.hp.out.two_le
    rw [← G.hq]; exact hp2.trans (Nat.le_self_pow (by have := G.he; omega) S.p)
  have hprim_gen : Subgroup.zpowers primU = ⊤ :=
    Subgroup.eq_top_of_card_eq (Subgroup.zpowers primU) (by rw [Nat.card_zpowers, hprim.2, hcardU])
  obtain ⟨π₁, hπ₁, rfl⟩ := hc₁
  obtain ⟨π₂, hπ₂, rfl⟩ := hc₂
  rw [PGammaL_eq_range] at hπ₁ hπ₂
  obtain ⟨γ₁, rfl⟩ := hπ₁
  obtain ⟨γ₂, rfl⟩ := hπ₂
  by_cases hsig : gammaSigma K (Fin S.d → K) γ₁ ≠ gammaSigma K (Fin S.d → K) γ₂
  · exact ⟨⟨0, by simp⟩, hJ_sep γ₁ γ₂ hsig⟩
  · push Not at hsig
    set σ := gammaSigma K (Fin S.d → K) γ₁
    have hmkL : ∀ γ : GammaL K (Fin S.d → K), gammaSigma K (Fin S.d → K) γ = σ →
        ∃ L : (Fin S.d → K) ≃ₗ[K] (Fin S.d → K), γ.1 = linearToPerm _ _ L * coordAut S.d σ := fun γ hγ => by
      obtain ⟨_, hadd, _⟩ := γ.2
      have hsmul := gammaSigma_spec γ
      rw [hγ] at hsmul
      refine ⟨{ toEquiv := γ.1 * (coordAut S.d σ)⁻¹
                map_add' := fun v w => by
                  change γ.1 ((coordAut S.d σ)⁻¹ (v + w)) = γ.1 ((coordAut S.d σ)⁻¹ v) + γ.1 ((coordAut S.d σ)⁻¹ w)
                  have h1 : (coordAut S.d σ)⁻¹ (v + w) = (coordAut S.d σ)⁻¹ v + (coordAut S.d σ)⁻¹ w :=
                    funext fun j => map_add σ.symm (v j) (w j)
                  rw [h1, hadd]
                map_smul' := fun c v => by
                  change γ.1 ((coordAut S.d σ)⁻¹ (c • v)) = c • γ.1 ((coordAut S.d σ)⁻¹ v)
                  have h1 : (coordAut S.d σ)⁻¹ (c • v) = σ.symm c • (coordAut S.d σ)⁻¹ v :=
                    funext fun j => map_mul σ.symm c (v j)
                  rw [h1, hsmul, σ.apply_symm_apply] }, ?_⟩
      change γ.1 = (γ.1 * (coordAut S.d σ)⁻¹) * coordAut S.d σ; group
    obtain ⟨L₁, hL₁⟩ := hmkL γ₁ rfl
    obtain ⟨L₂, hL₂⟩ := hmkL γ₂ hsig.symm
    obtain ⟨s0, hs0⟩ := ringAut_pow_frob K S.p σ
    have hσF : σ = frobAut K S.p ^ s0 := RingEquiv.ext fun x => (hs0 x).trans (frobAut_pow_apply S.p s0 x).symm
    let φ_g : GammaL K (Fin S.d → K) := ⟨coordAut S.d (frobAut K S.p), coordAut_mem S.d (frobAut K S.p)⟩
    let φ : Perm (Fin h.natDegree) := permCongr G.ι.symm (projHom K (Fin S.d → K) φ_g)
    have hφ_eq : coordAut S.d σ = φ_g.1 ^ s0 := by rw [hσF]; exact coordAut_pow (frobAut K S.p) s0
    have hc_fac : ∀ (γ : GammaL K (Fin S.d → K)) (L : (Fin S.d → K) ≃ₗ[K] (Fin S.d → K)),
        γ.1 = linearToPerm _ _ L * coordAut S.d σ →
        permCongr G.ι.symm (projHom K (Fin S.d → K) γ) =
          permCongr G.ι.symm (projHom K (Fin S.d → K) ⟨linearToPerm _ _ L, GLV_le_GammaL _ _ ⟨L, rfl⟩⟩) * φ ^ s0 := by
      intro γ L hL
      change permCongrHom G.ι.symm (projHom K _ γ) =
        permCongrHom G.ι.symm (projHom K _ ⟨linearToPerm _ _ L, _⟩) * (permCongrHom G.ι.symm (projHom K _ φ_g)) ^ s0
      simp only [← map_pow, ← map_mul]
      congr 2; apply Subtype.ext
      change γ.1 = linearToPerm _ _ L * φ_g.1 ^ s0
      rw [hL, hφ_eq]
    have hL12_not_psl : permCongr G.ι.symm (projHom K (Fin S.d → K)
        ⟨linearToPerm _ _ (L₁⁻¹ * L₂), GLV_le_GammaL _ _ ⟨_, rfl⟩⟩) ∉
        (PSL K (Fin S.d → K)).map (permCongrHom G.ι.symm).toMonoidHom := by
      intro hmem
      apply hdiff
      have hconj : (permCongr G.ι.symm (projHom K (Fin S.d → K) γ₁))⁻¹ *
          permCongr G.ι.symm (projHom K (Fin S.d → K) γ₂) =
          (φ ^ s0)⁻¹ * permCongr G.ι.symm (projHom K (Fin S.d → K)
            ⟨linearToPerm _ _ (L₁⁻¹ * L₂), GLV_le_GammaL _ _ ⟨_, rfl⟩⟩) * ((φ ^ s0)⁻¹)⁻¹ := by
        rw [hc_fac γ₁ L₁ hL₁, hc_fac γ₂ L₂ hL₂]
        have hmul : permCongr G.ι.symm (projHom K (Fin S.d → K) ⟨linearToPerm _ _ (L₁⁻¹ * L₂), GLV_le_GammaL _ _ ⟨_, rfl⟩⟩) =
            (permCongr G.ι.symm (projHom K (Fin S.d → K) ⟨linearToPerm _ _ L₁, GLV_le_GammaL _ _ ⟨L₁, rfl⟩⟩))⁻¹ *
            permCongr G.ι.symm (projHom K (Fin S.d → K) ⟨linearToPerm _ _ L₂, GLV_le_GammaL _ _ ⟨L₂, rfl⟩⟩) := by
          change permCongrHom G.ι.symm (projHom K _ ⟨linearToPerm _ _ (L₁⁻¹ * L₂), _⟩) =
            (permCongrHom G.ι.symm (projHom K _ ⟨linearToPerm _ _ L₁, _⟩))⁻¹ *
            permCongrHom G.ι.symm (projHom K _ ⟨linearToPerm _ _ L₂, _⟩)
          rw [← map_inv, ← map_mul, ← map_inv, ← map_mul]
          apply congrArg (permCongrHom G.ι.symm); apply congrArg (projHom K (Fin S.d → K))
          apply Subtype.ext; simp [map_mul, map_inv]
        rw [hmul]; group
      change (permCongr G.ι.symm (projHom K (Fin S.d → K) γ₁))⁻¹ *
          permCongr G.ι.symm (projHom K (Fin S.d → K) γ₂) ∈ _
      rw [hconj]
      have hφA : φ ∈ (PGammaL K (Fin S.d → K)).map (permCongrHom G.ι.symm).toMonoidHom :=
        ⟨_, by rw [PGammaL_eq_range]; exact ⟨φ_g, rfl⟩, rfl⟩
      exact psl_normal_in_pgammaL G _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ hφA _)) _ hmem
    obtain ⟨kZ, hkZ⟩ := Subgroup.mem_zpowers_iff.1 (hprim_gen ▸ Subgroup.mem_top (LinearEquiv.det (L₁⁻¹ * L₂)))
    let kNat : ℕ := (kZ % ((S.q - 1 : ℕ) : ℤ)).toNat
    have hk_eq : primU ^ kNat = LinearEquiv.det (L₁⁻¹ * L₂) := by
      have h2 := Int.emod_nonneg kZ (by omega : ((S.q - 1 : ℕ) : ℤ) ≠ 0)
      have hke : (kNat : ℤ) = kZ % ((S.q - 1 : ℕ) : ℤ) := Int.toNat_of_nonneg h2
      have hdiv : kZ = ((S.q - 1 : ℕ) : ℤ) * (kZ / ((S.q - 1 : ℕ) : ℤ)) + (kNat : ℤ) := by
        rw [hke]; exact (Int.mul_ediv_add_emod kZ _).symm
      have hord1 : primU ^ (S.q - 1) = 1 := by
        rw [← hcardU, Nat.card_eq_fintype_card]; exact pow_card_eq_one
      rw [← hkZ, hdiv, zpow_add, zpow_mul, zpow_natCast, hord1, one_zpow, one_mul, zpow_natCast]
    set g := Nat.gcd S.d (S.q - 1)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by have := G.hd9; omega)
    have hnot_gdvd : ¬ (g ∣ kNat) := by
      intro ⟨t, ht⟩
      have hbez := Nat.gcd_eq_gcd_ab S.d (S.q - 1)
      let a : Kˣ := primU ^ ((t : ℤ) * Nat.gcdA S.d (S.q - 1))
      have ha_pow : a ^ S.d = LinearEquiv.det (L₁⁻¹ * L₂) := by
        rw [← hk_eq, ht]
        have hord1 : primU ^ (S.q - 1) = 1 := by
          rw [← hcardU, Nat.card_eq_fintype_card]; exact pow_card_eq_one
        have hexp : ((g * t : ℕ) : ℤ) = ((t : ℤ) * Nat.gcdA S.d (S.q - 1)) * (S.d : ℤ) +
            ((S.q - 1 : ℕ) : ℤ) * ((t : ℤ) * Nat.gcdB S.d (S.q - 1)) := by
          have : (g : ℤ) = (S.d : ℤ) * Nat.gcdA S.d (S.q - 1) + ((S.q - 1 : ℕ) : ℤ) * Nat.gcdB S.d (S.q - 1) := by
            simpa [g] using hbez
          push_cast; linear_combination (t : ℤ) * this
        have h2 : primU ^ (((S.q - 1 : ℕ) : ℤ) * ((t : ℤ) * Nat.gcdB S.d (S.q - 1))) = 1 := by
          rw [zpow_mul, zpow_natCast, hord1, one_zpow]
        conv_rhs => rw [← zpow_natCast, hexp, zpow_add, h2, mul_one, zpow_mul, zpow_natCast]
      let M0 : (Fin S.d → K) ≃ₗ[K] (Fin S.d → K) := LinearEquiv.smulOfUnit a⁻¹ * (L₁⁻¹ * L₂)
      have hM0_det : LinearEquiv.det M0 = 1 := by
        rw [map_mul, ← ha_pow]
        have hdet_sc : LinearEquiv.det (LinearEquiv.smulOfUnit a⁻¹ : (Fin S.d → K) ≃ₗ[K] (Fin S.d → K)) = (a⁻¹) ^ S.d := by
          apply Units.ext
          rw [LinearEquiv.coe_det, Units.val_pow_eq_pow_val]
          have hsm : (LinearEquiv.smulOfUnit a⁻¹ : (Fin S.d → K) ≃ₗ[K] (Fin S.d → K)).toLinearMap =
              ((a⁻¹ : Kˣ) : K) • LinearMap.id := by apply LinearMap.ext; intro v; rfl
          rw [hsm, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun]
        rw [hdet_sc, inv_pow, inv_mul_cancel]
      apply hL12_not_psl
      have heq_proj : projHom K (Fin S.d → K) ⟨linearToPerm _ _ (L₁⁻¹ * L₂), GLV_le_GammaL _ _ ⟨_, rfl⟩⟩ =
          projHom K (Fin S.d → K) ⟨linearToPerm _ _ M0, GLV_le_GammaL _ _ ⟨_, rfl⟩⟩ := by
        have hmul : (⟨linearToPerm _ _ M0, GLV_le_GammaL _ _ ⟨_, rfl⟩⟩ : GammaL K (Fin S.d → K)) =
            scalarHom K (Fin S.d → K) a⁻¹ * ⟨linearToPerm _ _ (L₁⁻¹ * L₂), GLV_le_GammaL _ _ ⟨_, rfl⟩⟩ := by
          apply Subtype.ext
          exact map_mul (linearToPerm K (Fin S.d → K)) (LinearEquiv.smulOfUnit a⁻¹) (L₁⁻¹ * L₂)
        exact ((congrArg (projHom K (Fin S.d → K)) hmul).trans
          (by rw [map_mul, projHom_scalarHom, one_mul])).symm
      rw [heq_proj]
      exact ⟨_, by rw [PSL_eq_map]; exact ⟨_, ⟨M0, hM0_det, rfl⟩, rfl⟩, rfl⟩
    have hex_m : ∃ m ∈ primePowDivs g, ¬ (m ∣ kNat) := by
      by_contra hall
      push Not at hall
      apply hnot_gdvd
      have hk0 : kNat ≠ 0 := fun h0 => hnot_gdvd (h0 ▸ dvd_zero g)
      rw [← Nat.factorization_le_iff_dvd hg_pos.ne' hk0]
      intro pL
      by_cases hpL_mem : pL ∈ g.primeFactors
      · have hpL_prime : pL.Prime := (Nat.mem_primeFactors.1 hpL_mem).1
        have hpL_dvd : pL ∣ g := (Nat.mem_primeFactors.1 hpL_mem).2.1
        have hm_mem : pL ^ g.factorization pL ∈ primePowDivs g :=
          (mem_primePowDivs_iff hg_pos.ne' _).2 ⟨pL, hpL_prime, hpL_dvd, rfl⟩
        exact (hpL_prime.pow_dvd_iff_le_factorization hk0).1 (hall _ hm_mem)
      · rw [Finsupp.notMem_support_iff.1 (by simpa [Nat.support_factorization] using hpL_mem)]
        exact Nat.zero_le _
    obtain ⟨m, hm_mem, hm_ndvd⟩ := hex_m
    obtain ⟨idx, hidx_eq⟩ := List.mem_iff_get.1 hm_mem
    have hm_props := (primePowDivs_props hg_pos).2 m hm_mem
    have hmd : m ∣ S.d := dvd_trans hm_props.2.1 (Nat.gcd_dvd_left _ _)
    have hmq : m ∣ S.q - 1 := dvd_trans hm_props.2.1 (Nat.gcd_dvd_right _ _)
    have hQspec := hQs_spec idx
    dsimp only at hQspec
    rw [hidx_eq] at hQspec
    refine ⟨⟨idx.1 + 1, by simp [hQs_len]⟩, ?_⟩
    change slpVal ℓ ((Qs.get ⟨idx.1, hQs_len.symm ▸ idx.2⟩).relabel _) ≠
      slpVal ℓ ((Qs.get ⟨idx.1, hQs_len.symm ▸ idx.2⟩).relabel _)
    by_cases hm2 : m = 2
    · rw [hQspec.1 hm2]
      subst hm2
      have hde : Even S.d := even_iff_two_dvd.2 hmd
      have hq_odd : Odd S.q := by obtain ⟨t, ht⟩ := hmq; exact ⟨t, by omega⟩
      have hp_odd : Odd S.p := by
        rw [← G.hq] at hq_odd
        rcases Nat.even_or_odd S.p with ⟨t, ht⟩ | hodd
        · exfalso
          have hev : Even (S.p ^ S.e) := by
            rw [ht, ← two_mul, mul_pow, show S.e = (S.e - 1) + 1 by have := G.he; omega, pow_succ, mul_assoc]
            exact ⟨2 ^ (S.e - 1) * t ^ ((S.e - 1) + 1), by ring⟩
          exact (Nat.not_even_iff_odd.2 hq_odd) hev
        · exact hodd
      have hq3 : 3 ≤ S.q := by rcases hq_odd with ⟨t, ht⟩; omega
      have hsgn_δ : Perm.sign (diagGenPerm S hM prim) = -1 := by
        rw [diagGenPerm_spec G hM, Perm.sign_permCongr]
        exact perm_sign_diag_eq_neg_one (by have := G.hd9; omega) hde (hcardK.symm ▸ hq_odd)
          (hcardK.symm ▸ hq3) primU (by rw [hcardK]; exact hprim.2)
      have hsgn_L12 : Perm.sign (permCongr G.ι.symm (projHom K (Fin S.d → K)
          ⟨linearToPerm _ _ (L₁⁻¹ * L₂), GLV_le_GammaL _ _ ⟨_, rfl⟩⟩)) = -1 := by
        let Dk : (Fin S.d → K) ≃ₗ[K] (Fin S.d → K) := dgLin ⟨0, by have := G.hd9; omega⟩ (primU ^ kNat)
        let M0 : (Fin S.d → K) ≃ₗ[K] (Fin S.d → K) := Dk⁻¹ * (L₁⁻¹ * L₂)
        have hM0_det : LinearEquiv.det M0 = 1 := by rw [map_mul, map_inv, det_dgLin, hk_eq, inv_mul_cancel]
        have hfac : permCongr G.ι.symm (projHom K (Fin S.d → K) ⟨linearToPerm _ _ (L₁⁻¹ * L₂), GLV_le_GammaL _ _ ⟨_, rfl⟩⟩) =
            (diagGenPerm S hM prim) ^ kNat *
            permCongr G.ι.symm (projHom K (Fin S.d → K) ⟨linearToPerm _ _ M0, GLV_le_GammaL _ _ ⟨M0, rfl⟩⟩) := by
          have hδk : (diagGenPerm S hM prim) ^ kNat = permCongr G.ι.symm (projHom K (Fin S.d → K)
              ⟨linearToPerm _ _ Dk, GLV_le_GammaL _ _ ⟨Dk, rfl⟩⟩) := diagGenPerm_pow_eq_dgLin G hM kNat
          rw [hδk]
          change permCongrHom G.ι.symm (projHom K _ ⟨linearToPerm _ _ (L₁⁻¹ * L₂), _⟩) =
            permCongrHom G.ι.symm (projHom K _ ⟨linearToPerm _ _ Dk, _⟩) *
            permCongrHom G.ι.symm (projHom K _ ⟨linearToPerm _ _ (Dk⁻¹ * (L₁⁻¹ * L₂)), _⟩)
          rw [← map_mul, ← map_mul]; congr 2; apply Subtype.ext
          change linearToPerm _ _ (L₁⁻¹ * L₂) = linearToPerm _ _ Dk * linearToPerm _ _ (Dk⁻¹ * (L₁⁻¹ * L₂))
          rw [← map_mul, mul_inv_cancel_left]
        rw [hfac, map_mul, map_pow, hsgn_δ, Perm.sign_permCongr,
          perm_sign_psl_eq_one (by have := G.hd9; omega) hp_odd
            (by rw [PSL_eq_map]; exact ⟨_, ⟨M0, hM0_det, rfl⟩, rfl⟩), mul_one]
        have hk_odd : Odd kNat := Nat.not_even_iff_odd.1 (fun h => hm_ndvd (even_iff_two_dvd.1 h))
        obtain ⟨t, ht⟩ := hk_odd
        rw [ht, pow_add, pow_mul]; norm_num
      have hsgn_ne : Perm.sign (permCongr G.ι.symm (projHom K (Fin S.d → K) γ₁)) ≠
          Perm.sign (permCongr G.ι.symm (projHom K (Fin S.d → K) γ₂)) := by
        intro heq
        have h1 : Perm.sign ((permCongr G.ι.symm (projHom K (Fin S.d → K) γ₁))⁻¹ *
            permCongr G.ι.symm (projHom K (Fin S.d → K) γ₂)) = 1 := by
          rw [map_mul, map_inv, heq, inv_mul_cancel]
        have h2 : Perm.sign ((permCongr G.ι.symm (projHom K (Fin S.d → K) γ₁))⁻¹ *
            permCongr G.ι.symm (projHom K (Fin S.d → K) γ₂)) = -1 := by
          rw [hc_fac γ₁ L₁ hL₁, hc_fac γ₂ L₂ hL₂]
          have hmul : (permCongr G.ι.symm (projHom K (Fin S.d → K) ⟨linearToPerm _ _ L₁, GLV_le_GammaL _ _ ⟨L₁, rfl⟩⟩))⁻¹ *
              permCongr G.ι.symm (projHom K (Fin S.d → K) ⟨linearToPerm _ _ L₂, GLV_le_GammaL _ _ ⟨L₂, rfl⟩⟩) =
              permCongr G.ι.symm (projHom K (Fin S.d → K) ⟨linearToPerm _ _ (L₁⁻¹ * L₂), GLV_le_GammaL _ _ ⟨_, rfl⟩⟩) := by
            change (permCongrHom G.ι.symm (projHom K _ ⟨linearToPerm _ _ L₁, _⟩))⁻¹ *
              permCongrHom G.ι.symm (projHom K _ ⟨linearToPerm _ _ L₂, _⟩) =
              permCongrHom G.ι.symm (projHom K _ ⟨linearToPerm _ _ (L₁⁻¹ * L₂), _⟩)
            rw [← map_inv, ← map_mul, ← map_inv, ← map_mul]
            apply congrArg (permCongrHom G.ι.symm); apply congrArg (projHom K (Fin S.d → K))
            apply Subtype.ext; simp [map_mul, map_inv]
          have hrew : (permCongr G.ι.symm (projHom K (Fin S.d → K) ⟨linearToPerm _ _ L₁, GLV_le_GammaL _ _ ⟨L₁, rfl⟩⟩) * φ ^ s0)⁻¹ *
              (permCongr G.ι.symm (projHom K (Fin S.d → K) ⟨linearToPerm _ _ L₂, GLV_le_GammaL _ _ ⟨L₂, rfl⟩⟩) * φ ^ s0) =
              (φ ^ s0)⁻¹ * ((permCongr G.ι.symm (projHom K (Fin S.d → K) ⟨linearToPerm _ _ L₁, GLV_le_GammaL _ _ ⟨L₁, rfl⟩⟩))⁻¹ *
              permCongr G.ι.symm (projHom K (Fin S.d → K) ⟨linearToPerm _ _ L₂, GLV_le_GammaL _ _ ⟨L₂, rfl⟩⟩)) * (φ ^ s0) := by
            group
          rw [hrew, hmul, map_mul, map_mul, map_inv, mul_comm _ (Perm.sign (φ ^ s0)), ← mul_assoc,
            mul_inv_cancel, one_mul, hsgn_L12]
        exact absurd (congrArg Units.val (h1.symm.trans h2)) (by decide)
      let x : Fin h.natDegree → ℂ := fun i => (ℓ i : ℂ)
      have hΔ_ne : (deltaPGSLP h.natDegree).eval x ≠ 0 := by
        rw [eval_deltaPGSLP]
        refine Finset.prod_ne_zero_iff.2 fun p hp => sub_ne_zero.2 fun heq => ?_
        have hlt := (Finset.mem_filter.1 hp).2
        have hp_eq : p.1 = p.2 := ℓ.injective (Subtype.ext heq)
        omega
      intro heq
      change ((deltaPGSLP h.natDegree).relabel (permCongr G.ι.symm (projHom K (Fin S.d → K) γ₁))).eval x =
        ((deltaPGSLP h.natDegree).relabel (permCongr G.ι.symm (projHom K (Fin S.d → K) γ₂))).eval x at heq
      rw [eval_deltaPGSLP_relabel, eval_deltaPGSLP_relabel] at heq
      have hsgn_eq_C : ((Perm.sign (permCongr G.ι.symm (projHom K (Fin S.d → K) γ₁)) : ℤ) : ℂ) =
          ((Perm.sign (permCongr G.ι.symm (projHom K (Fin S.d → K) γ₂)) : ℤ) : ℂ) :=
        mul_right_cancel₀ hΔ_ne heq
      have hsgn_eq_Z : (Perm.sign (permCongr G.ι.symm (projHom K (Fin S.d → K) γ₁)) : ℤ) =
          (Perm.sign (permCongr G.ι.symm (projHom K (Fin S.d → K) γ₂)) : ℤ) :=
        Int.cast_injective hsgn_eq_C
      exact hsgn_ne (Units.ext hsgn_eq_Z)
    · obtain ⟨hQ_inv, hQ_inj⟩ := hQspec.2 hm2
      have hd_ge : m ≤ S.d := Nat.le_of_dvd (by have := G.hd9; omega) hmd
      obtain ⟨r₁, s₁, _, M₁, hM₁_det, hc₁_eq⟩ := pgammaL_coset_decomp_nm G hM m hm_props.1 hd_ge hmq 0 0 0 0
        ⟨_, by rw [PGammaL_eq_range]; exact ⟨γ₁, rfl⟩, rfl⟩
      obtain ⟨r₂, s₂, _, M₂, hM₂_det, hc₂_eq⟩ := pgammaL_coset_decomp_nm G hM m hm_props.1 hd_ge hmq 0 0 0 0
        ⟨_, by rw [PGammaL_eq_range]; exact ⟨γ₂, rfl⟩, rfl⟩
      let h₁ : Perm (Fin h.natDegree) :=
        permCongr G.ι.symm (projHom K (Fin S.d → K) ⟨linearToPerm _ _ M₁, GLV_le_GammaL _ _ ⟨M₁, rfl⟩⟩) * φ ^ s₁
      let h₂ : Perm (Fin h.natDegree) :=
        permCongr G.ι.symm (projHom K (Fin S.d → K) ⟨linearToPerm _ _ M₂, GLV_le_GammaL _ _ ⟨M₂, rfl⟩⟩) * φ ^ s₂
      have hh₁_nm : h₁ ∈ nmSubgroup G m := ⟨M₁, s₁, hM₁_det, rfl⟩
      have hh₂_nm : h₂ ∈ nmSubgroup G m := ⟨M₂, s₂, hM₂_det, rfl⟩
      have hr_ne : r₁ ≠ r₂ := by
        intro r_eq
        subst r_eq
        have hφ_nm : φ ∈ nmSubgroup G m := by
          refine ⟨LinearEquiv.refl _ _, 1, ⟨1, by simp⟩, ?_⟩
          simp only [pow_one]
          have h1 : permCongr G.ι.symm (projHom K (Fin S.d → K) ⟨linearToPerm _ _ (LinearEquiv.refl _ _),
              GLV_le_GammaL _ _ ⟨LinearEquiv.refl _ _, rfl⟩⟩) = 1 := by
            change permCongrHom G.ι.symm (projHom K _ 1) = 1; rw [map_one, map_one]
          rw [h1, one_mul]
        have hc12_nm : (permCongr G.ι.symm (projHom K (Fin S.d → K) γ₁))⁻¹ *
            permCongr G.ι.symm (projHom K (Fin S.d → K) γ₂) ∈ nmSubgroup G m := by
          have heq : (permCongr G.ι.symm (projHom K (Fin S.d → K) γ₁))⁻¹ *
              permCongr G.ι.symm (projHom K (Fin S.d → K) γ₂) = h₁⁻¹ * h₂ := by
            have e1 : permCongr G.ι.symm (projHom K (Fin S.d → K) γ₁) = diagGenPerm S hM prim ^ r₁.1 * h₁ := by
              simpa [h₁, mul_assoc] using hc₁_eq
            have e2 : permCongr G.ι.symm (projHom K (Fin S.d → K) γ₂) = diagGenPerm S hM prim ^ r₁.1 * h₂ := by
              simpa [h₂, mul_assoc] using hc₂_eq
            rw [e1, e2]; group
          rw [heq]; exact (nmSubgroup G m).mul_mem ((nmSubgroup G m).inv_mem hh₁_nm) hh₂_nm
        have hL12_nm : permCongr G.ι.symm (projHom K (Fin S.d → K)
            ⟨linearToPerm _ _ (L₁⁻¹ * L₂), GLV_le_GammaL _ _ ⟨_, rfl⟩⟩) ∈ nmSubgroup G m := by
          have heq : permCongr G.ι.symm (projHom K (Fin S.d → K)
              ⟨linearToPerm _ _ (L₁⁻¹ * L₂), GLV_le_GammaL _ _ ⟨_, rfl⟩⟩) =
              φ ^ s0 * ((permCongr G.ι.symm (projHom K (Fin S.d → K) γ₁))⁻¹ *
                permCongr G.ι.symm (projHom K (Fin S.d → K) γ₂)) * (φ ^ s0)⁻¹ := by
            rw [hc_fac γ₁ L₁ hL₁, hc_fac γ₂ L₂ hL₂]
            have hmul : (permCongr G.ι.symm (projHom K (Fin S.d → K) ⟨linearToPerm _ _ L₁, GLV_le_GammaL _ _ ⟨L₁, rfl⟩⟩))⁻¹ *
                permCongr G.ι.symm (projHom K (Fin S.d → K) ⟨linearToPerm _ _ L₂, GLV_le_GammaL _ _ ⟨L₂, rfl⟩⟩) =
                permCongr G.ι.symm (projHom K (Fin S.d → K) ⟨linearToPerm _ _ (L₁⁻¹ * L₂), GLV_le_GammaL _ _ ⟨_, rfl⟩⟩) := by
              change (permCongrHom G.ι.symm (projHom K _ ⟨linearToPerm _ _ L₁, _⟩))⁻¹ *
                permCongrHom G.ι.symm (projHom K _ ⟨linearToPerm _ _ L₂, _⟩) =
                permCongrHom G.ι.symm (projHom K _ ⟨linearToPerm _ _ (L₁⁻¹ * L₂), _⟩)
              rw [← map_inv, ← map_mul, ← map_inv, ← map_mul]
              apply congrArg (permCongrHom G.ι.symm); apply congrArg (projHom K (Fin S.d → K))
              apply Subtype.ext; simp [map_mul, map_inv]
            rw [← hmul]; group
          rw [heq]
          exact (nmSubgroup G m).mul_mem ((nmSubgroup G m).mul_mem ((nmSubgroup G m).pow_mem hφ_nm _) hc12_nm)
            ((nmSubgroup G m).inv_mem ((nmSubgroup G m).pow_mem hφ_nm _))
        let Dk : (Fin S.d → K) ≃ₗ[K] (Fin S.d → K) := dgLin ⟨0, by have := G.hd9; omega⟩ (primU ^ kNat)
        let M0 : (Fin S.d → K) ≃ₗ[K] (Fin S.d → K) := Dk⁻¹ * (L₁⁻¹ * L₂)
        have hM0_det : LinearEquiv.det M0 = 1 := by rw [map_mul, map_inv, det_dgLin, hk_eq, inv_mul_cancel]
        have hM0_nm : permCongr G.ι.symm (projHom K (Fin S.d → K) ⟨linearToPerm _ _ M0, GLV_le_GammaL _ _ ⟨M0, rfl⟩⟩) ∈
            nmSubgroup G m := psl_le_nmSubgroup G m ⟨_, by rw [PSL_eq_map]; exact ⟨_, ⟨M0, hM0_det, rfl⟩, rfl⟩, rfl⟩
        have hδk_nm : (diagGenPerm S hM prim) ^ kNat ∈ nmSubgroup G m := by
          have hδk : (diagGenPerm S hM prim) ^ kNat =
              permCongr G.ι.symm (projHom K (Fin S.d → K) ⟨linearToPerm _ _ (L₁⁻¹ * L₂), GLV_le_GammaL _ _ ⟨_, rfl⟩⟩) *
              (permCongr G.ι.symm (projHom K (Fin S.d → K) ⟨linearToPerm _ _ M0, GLV_le_GammaL _ _ ⟨M0, rfl⟩⟩))⁻¹ := by
            have h1 : (diagGenPerm S hM prim) ^ kNat = permCongr G.ι.symm (projHom K (Fin S.d → K)
                ⟨linearToPerm _ _ Dk, GLV_le_GammaL _ _ ⟨Dk, rfl⟩⟩) := diagGenPerm_pow_eq_dgLin G hM kNat
            rw [h1]
            change permCongrHom G.ι.symm (projHom K _ ⟨linearToPerm _ _ Dk, _⟩) =
              permCongrHom G.ι.symm (projHom K _ ⟨linearToPerm _ _ (L₁⁻¹ * L₂), _⟩) *
              (permCongrHom G.ι.symm (projHom K _ ⟨linearToPerm _ _ (Dk⁻¹ * (L₁⁻¹ * L₂)), _⟩))⁻¹
            rw [← map_inv, ← map_mul, ← map_inv, ← map_mul]
            congr 2; apply Subtype.ext
            change linearToPerm _ _ Dk = linearToPerm _ _ (L₁⁻¹ * L₂) * (linearToPerm _ _ (Dk⁻¹ * (L₁⁻¹ * L₂)))⁻¹
            rw [← map_inv, ← map_mul]; congr 1; group
          rw [hδk]; exact (nmSubgroup G m).mul_mem hL12_nm ((nmSubgroup G m).inv_mem hM0_nm)
        have hδm_nm : (diagGenPerm S hM prim) ^ m ∈ nmSubgroup G m := by
          let Dm : (Fin S.d → K) ≃ₗ[K] (Fin S.d → K) := dgLin ⟨0, by have := G.hd9; omega⟩ (primU ^ m)
          refine ⟨Dm, 0, ⟨primU, det_dgLin _ _⟩, ?_⟩
          rw [pow_zero, mul_one]
          exact diagGenPerm_pow_eq_dgLin G hM m
        have hδmod_nm : (diagGenPerm S hM prim) ^ (kNat % m) ∈ nmSubgroup G m := by
          have hdiv := Nat.div_add_mod kNat m
          have h1 : (diagGenPerm S hM prim) ^ (kNat % m) =
              (((diagGenPerm S hM prim) ^ m) ^ (kNat / m))⁻¹ * (diagGenPerm S hM prim) ^ kNat := by
            rw [← pow_mul]
            have hk : (diagGenPerm S hM prim) ^ kNat = (diagGenPerm S hM prim) ^ (m * (kNat / m)) *
                (diagGenPerm S hM prim) ^ (kNat % m) := by rw [← pow_add, hdiv]
            rw [hk, inv_mul_cancel_left]
          rw [h1]
          exact (nmSubgroup G m).mul_mem ((nmSubgroup G m).inv_mem ((nmSubgroup G m).pow_mem hδm_nm _)) hδk_nm
        obtain ⟨_, hcos_uniq⟩ := nmSubgroup_coset_spec G hM m hm_props.1 hmd hmq
        have hclen : ((List.range m).map (diagGenPerm S hM prim ^ ·)).length = m := by simp
        have hmod_lt : kNat % m < m := Nat.mod_lt kNat (by omega)
        have h0_eq := hcos_uniq ⟨kNat % m, by rw [hclen]; exact hmod_lt⟩ ⟨0, by rw [hclen]; omega⟩
          ((diagGenPerm S hM prim) ^ (kNat % m)) hδmod_nm (by simp [List.get_eq_getElem, pow_zero, one_mul, prim])
        have hmod0 : kNat % m = 0 := Fin.mk.inj h0_eq
        exact hm_ndvd (Nat.dvd_of_mod_eq_zero hmod0)
      set Q := Qs.get ⟨idx.1, hQs_len.symm ▸ idx.2⟩
      have hev_c : ∀ (c : Perm (Fin h.natDegree)) (r : Fin m) (h0 : Perm (Fin h.natDegree)),
          h0 ∈ nmSubgroup G m → c = diagGenPerm S hM prim ^ r.1 * h0 →
          slpVal ℓ (Q.relabel c) =
            slpVal ℓ (Q.relabel ⇑(diagGenPerm S hM prim ^ r.1)) := by
        intro c r h0 hh0 hc_eq
        change (Q.relabel c).eval (fun i => (ℓ i : ℂ)) =
          (Q.relabel ⇑(diagGenPerm S hM prim ^ r.1)).eval (fun i => (ℓ i : ℂ))
        rw [hc_eq]
        have h1 : (Q.relabel ⇑(diagGenPerm S hM prim ^ r.1 * h0)).eval (fun i => (ℓ i : ℂ)) =
            (Q.relabel h0).eval ((fun i => (ℓ i : ℂ)) ∘ ⇑(diagGenPerm S hM prim ^ r.1)) := by
          simp [SLP.eval_relabel, Function.comp_def]
        rw [h1, hQ_inv h0 hh0, ← SLP.eval_relabel]
      have e1 : permCongr G.ι.symm (projHom K (Fin S.d → K) γ₁) = diagGenPerm S hM prim ^ r₁.1 * h₁ := by
        simpa [h₁, mul_assoc] using hc₁_eq
      have e2 : permCongr G.ι.symm (projHom K (Fin S.d → K) γ₂) = diagGenPerm S hM prim ^ r₂.1 * h₂ := by
        simpa [h₂, mul_assoc] using hc₂_eq
      change slpVal ℓ (Q.relabel (permCongr G.ι.symm (projHom K (Fin S.d → K) γ₁))) ≠
        slpVal ℓ (Q.relabel (permCongr G.ι.symm (projHom K (Fin S.d → K) γ₂)))
      rw [hev_c _ r₁ h₁ hh₁_nm e1, hev_c _ r₂ h₂ hh₂_nm e2]
      exact fun heq => hr_ne (hQ_inj heq)

end OuterSepProofs

end GaloisGroups.E2E.Primitive
