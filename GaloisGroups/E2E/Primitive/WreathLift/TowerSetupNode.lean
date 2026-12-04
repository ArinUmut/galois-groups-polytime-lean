import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.TowerSetupBase

/-!
# Maximal subfield-chain tower setup: soundness, completeness, primitivity, and cost

This module proves the complete algebraic and complexity specification of `buildTowerP`
(`Full_B_Algorithm.md` §1.1), exporting the Wave 2 tower API:

1. `TowerNodeValid`: each level `i` (`0 ≤ i ≤ t`) produces a monic irreducible defining
   polynomial `g_i` of degree `r_i = [K_i : ℚ]`, labelled root approximations `a_i`, fresh
   direct-from-`α` coordinate SLPs `rootSLPs : Fin r_i → SLP f.natDegree` with zero height
   compounding, valid base-field presentations `nfBase : Fin r_i → NFData`, and surjective
   Galois restriction `GalLab f ℓ →* GalLab g_i ℓ_i`.
2. `TowerStepValid`: each step `i → i + 1` (`r = r_i`, `m = r_{i+1} / r_i ≥ 2`) gives a
   computable bijection `blockEquiv : Fin r × Fin m ≃ Fin (r * m)` compatible with `GalLab`,
   valid base presentations `F_c`, monic irreducible **primitive** relative minimal polynomials
   `h_c ∈ F_c[X]` of degree `m`, labelled root approximations `relApprox c`, and exact fiber
   Galois correspondence.
3. `TowerValid` & `buildTowerP_spec`: on any `GoodInput f a ℓ` (`1 ≤ f.natDegree`), under
   `Level0Spec O`, `buildTowerP f a` returns `some tower` satisfying `TowerValid f a ℓ tower`
   with `tower.steps.length ≤ Nat.log 2 f.natDegree`.
4. `buildTowerP_cost`: uniform polynomial cost and uniform per-step polynomial output size
   (independent of layer index `i`, zero height compounding) under `Level0Spec O` and
   `AnsSizeBound O`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial IntermediateField Equiv MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Transitivity and irreducibility helpers over `ℚ` and number fields `K` -/

section IrredAndGalois

/-- For monic irreducible `f : ℤ[X]` with labelling `ℓ`, `GalLab f ℓ` acts transitively on
`Fin f.natDegree`. -/
theorem galLab_transitive {f : ℤ[X]} (ℓ : Labelling f) (hm : f.Monic) (hirr : Irreducible f) :
    ∀ x y : Fin f.natDegree, ∃ π ∈ GalLab f ℓ, π x = y := by
  have hirrQ : Irreducible (fQ f) := irreducible_map_rat hm.isPrimitive hirr
  have : MulAction.IsPretransitive (fQ f).Gal ((fQ f).rootSet ℂ) :=
    Polynomial.Gal.galAction_isPretransitive (fQ f) ℂ hirrQ
  intro x y
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq (fQ f).Gal (ℓ x) (ℓ y)
  let π : Perm (Fin f.natDegree) := ℓ.trans ((MulAction.toPerm σ).trans ℓ.symm)
  refine ⟨π, ?_, ?_⟩
  · rw [GalLab, mem_galPermGroup_iff]
    refine ⟨σ, fun i => ?_⟩
    simp [π]
  · simp [π, hσ]

/-- Every `π ∈ GalLab f ℓ` comes from an automorphism `φ : rootField (fQ f) ℂ ≃ₐ[ℚ] rootField (fQ f) ℂ`
that acts on polynomials over `ℚ` evaluated at `ℓ x` by `φ (aeval (ℓ x) p) = aeval (ℓ (π x)) p`. -/
theorem galLab_aut_aeval_rat {f : ℤ[X]} {ℓ : Labelling f} {π : Perm (Fin f.natDegree)}
    (hπ : π ∈ GalLab f ℓ) :
    ∃ φ : rootField (fQ f) ℂ ≃ₐ[ℚ] rootField (fQ f) ℂ,
      (∀ i : Fin f.natDegree, (φ ⟨ℓ i, mem_rootField _ ℂ (ℓ i).2⟩ : ℂ) = ℓ (π i)) ∧
      (∀ (p : ℚ[X]) (i : Fin f.natDegree)
        (hmem : aeval (ℓ i : ℂ) p ∈ rootField (fQ f) ℂ),
        (φ ⟨aeval (ℓ i : ℂ) p, hmem⟩ : ℂ) = aeval (ℓ (π i) : ℂ) p) := by
  obtain ⟨φ, hφ⟩ := (mem_galPermGroup_iff_adjoin (fQ f) ℂ ℓ π).1 hπ
  refine ⟨φ, hφ, fun p i hmem => ?_⟩
  let L := rootField (fQ f) ℂ
  have h1 : (⟨aeval (ℓ i : ℂ) p, hmem⟩ : L) =
      aeval (⟨ℓ i, mem_rootField _ ℂ (ℓ i).2⟩ : L) p := by
    apply Subtype.ext
    change aeval (ℓ i : ℂ) p = L.val (aeval (⟨ℓ i, mem_rootField _ ℂ (ℓ i).2⟩ : L) p)
    rw [← Polynomial.aeval_algHom_apply]
    rfl
  rw [h1]
  change L.val (φ.toAlgHom (aeval (⟨ℓ i, mem_rootField _ ℂ (ℓ i).2⟩ : L) p)) = aeval (ℓ (π i) : ℂ) p
  rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply]
  congr 2
  exact hφ i

/-- Monic polynomial `H ∈ ℤ[X]` factoring over `ℂ` into `r ≥ 1` distinct roots in `L = rootField (fQ f) ℂ`
that form a single `Aut(L/ℚ)`-orbit is monic and irreducible over `ℤ`. -/
theorem irreducible_int_of_aut_orbit {f H : ℤ[X]} {r : ℕ} (hr : 1 ≤ r)
    (v : Fin r → ℂ) (hv : Function.Injective v)
    (hH : H.map (Int.castRingHom ℂ) = ∏ i : Fin r, (X - C (v i)))
    (hvL : ∀ i, v i ∈ rootField (fQ f) ℂ)
    (horb : ∀ j : Fin r, ∃ φ : rootField (fQ f) ℂ ≃ₐ[ℚ] rootField (fQ f) ℂ,
      (φ ⟨v ⟨0, hr⟩, hvL ⟨0, hr⟩⟩ : ℂ) = v j) :
    H.Monic ∧ Irreducible H := by
  have hHmon : H.Monic := monic_of_prod hH
  refine ⟨hHmon, ?_⟩
  rw [Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ)
    hHmon.isPrimitive]
  change Irreducible (fQ H)
  let x₀ : ℂ := v ⟨0, hr⟩
  have hx₀_root : aeval x₀ (fQ H) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, map_fQ_of_prod hH,
      Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hr⟩) (by simp [x₀])
  have hx₀_int : IsIntegral ℚ x₀ := ⟨fQ H, hHmon.map _, hx₀_root⟩
  set p := minpoly ℚ x₀
  have hp_mon : p.Monic := minpoly.monic hx₀_int
  have hp_irr : Irreducible p := minpoly.irreducible hx₀_int
  have hp_dvd : p ∣ fQ H := minpoly.dvd ℚ x₀ hx₀_root
  have hp_root : ∀ j : Fin r, (p.map (algebraMap ℚ ℂ)).IsRoot (v j) := by
    intro j
    obtain ⟨φ, hφ⟩ := horb j
    let L := rootField (fQ f) ℂ
    have hp0 : aeval (⟨x₀, hvL ⟨0, hr⟩⟩ : L) p = 0 := by
      apply Subtype.ext
      change (L.val (aeval (⟨x₀, hvL ⟨0, hr⟩⟩ : L) p) : ℂ) = 0
      rw [← Polynomial.aeval_algHom_apply]
      exact minpoly.aeval ℚ x₀
    have hφ0 := congrArg (fun z : L => (φ z : ℂ)) hp0
    rw [map_zero] at hφ0
    change (L.val (φ.toAlgHom (aeval (⟨x₀, hvL ⟨0, hr⟩⟩ : L) p)) : ℂ) = 0 at hφ0
    rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply] at hφ0
    have hvj : L.val (φ.toAlgHom ⟨x₀, hvL ⟨0, hr⟩⟩) = v j := hφ
    rw [hvj] at hφ0
    rwa [Polynomial.IsRoot, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
  have hprod_dvd : (∏ j : Fin r, (X - C (v j))) ∣ p.map (algebraMap ℚ ℂ) := by
    refine Finset.prod_dvd_of_coprime ?_ fun j _ => Polynomial.dvd_iff_isRoot.2 (hp_root j)
    intro i _ j _ hij
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.2 (sub_ne_zero.2 (hv.ne hij)))
  have hdeg_le : r ≤ p.natDegree := by
    have hpC_ne : p.map (algebraMap ℚ ℂ) ≠ 0 := Polynomial.map_ne_zero hp_mon.ne_zero
    have h1 := Polynomial.natDegree_le_of_dvd hprod_dvd hpC_ne
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective] at h1
    simpa using h1
  have hHdeg : (fQ H).natDegree = r := by
    rw [fQ, hHmon.natDegree_map]; exact natDegree_of_prod hH
  obtain ⟨q, hq⟩ := hp_dvd
  have hq_mon : q.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hq
    rw [(hHmon.map (Int.castRingHom ℚ)).leadingCoeff, Polynomial.leadingCoeff_mul,
      hp_mon.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hq_deg : q.natDegree = 0 := by
    have h1 := congrArg Polynomial.natDegree hq
    rw [hHdeg, Polynomial.natDegree_mul hp_mon.ne_zero hq_mon.ne_zero] at h1
    omega
  have hq_one : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_mon hq_deg
  rw [hq, hq_one, mul_one]
  exact hp_irr

/-- Monic polynomial `h ∈ K[X]` over a subfield `K ≤ L = rootField (fQ f) ℂ` factoring over `ℂ`
into `m ≥ 1` distinct roots in `L` forming a single `Aut(L/K)`-orbit is irreducible over `K`. -/
theorem irreducible_over_nf_of_aut_orbit {f : ℤ[X]} {K : IntermediateField ℚ ℂ}
    (hKL : K ≤ rootField (fQ f) ℂ) {h : K[X]} {m : ℕ} (hm : 1 ≤ m)
    (v : Fin m → ℂ) (hv : Function.Injective v)
    (hh_mon : h.Monic)
    (hh_prod : h.map (algebraMap K ℂ) = ∏ x : Fin m, (X - C (v x)))
    (hvL : ∀ x, v x ∈ rootField (fQ f) ℂ)
    (horb : ∀ x : Fin m, ∃ φ : rootField (fQ f) ℂ ≃ₐ[ℚ] rootField (fQ f) ℂ,
      (∀ a : K, (φ ⟨a.1, hKL a.2⟩ : ℂ) = a.1) ∧
      (φ ⟨v ⟨0, hm⟩, hvL ⟨0, hm⟩⟩ : ℂ) = v x) :
    Irreducible h := by
  let x₀ : ℂ := v ⟨0, hm⟩
  have hx₀_root : aeval x₀ h = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hh_prod, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm⟩) (by simp [x₀])
  have hx₀_int : IsIntegral K x₀ := ⟨h, hh_mon, hx₀_root⟩
  set p := minpoly K x₀
  have hp_mon : p.Monic := minpoly.monic hx₀_int
  have hp_irr : Irreducible p := minpoly.irreducible hx₀_int
  have hp_dvd : p ∣ h := minpoly.dvd K x₀ hx₀_root
  have hp_root : ∀ x : Fin m, (p.map (algebraMap K ℂ)).IsRoot (v x) := by
    intro x
    obtain ⟨φ, hfixK, hφx⟩ := horb x
    let L := rootField (fQ f) ℂ
    let ιK : K →+* L := (IntermediateField.inclusion hKL).toRingHom
    have hcomp : (L.val.toRingHom.comp φ.toRingHom).comp ιK = algebraMap K ℂ := by
      ext a; exact hfixK a
    have hcomp0 : L.val.toRingHom.comp ιK = algebraMap K ℂ := by
      ext a; rfl
    have hp0 : Polynomial.eval₂ ιK (⟨x₀, hvL ⟨0, hm⟩⟩ : L) p = 0 := by
      apply L.val.injective
      rw [map_zero]
      change L.val.toRingHom (Polynomial.eval₂ ιK _ p) = 0
      rw [Polynomial.hom_eval₂, hcomp0]
      exact minpoly.aeval K x₀
    have hφ0 : L.val.toRingHom (φ.toRingHom (Polynomial.eval₂ ιK (⟨x₀, hvL ⟨0, hm⟩⟩ : L) p)) = 0 := by
      rw [hp0, map_zero, map_zero]
    rw [Polynomial.hom_eval₂, Polynomial.hom_eval₂] at hφ0
    have hring : (L.val.toRingHom.comp φ.toRingHom).comp ιK = algebraMap K ℂ := hcomp
    have hφ0' : Polynomial.eval₂ ((L.val.toRingHom.comp φ.toRingHom).comp ιK)
        (L.val.toRingHom (φ.toRingHom ⟨x₀, hvL ⟨0, hm⟩⟩)) p = 0 := by
      simpa [RingHom.comp_assoc] using hφ0
    rw [hring] at hφ0'
    have hvx : L.val.toRingHom (φ.toRingHom ⟨x₀, hvL ⟨0, hm⟩⟩) = v x := hφx
    rw [hvx] at hφ0'
    rwa [Polynomial.IsRoot, ← Polynomial.eval₂_eq_eval_map]
  have hprod_dvd : (∏ x : Fin m, (X - C (v x))) ∣ p.map (algebraMap K ℂ) := by
    refine Finset.prod_dvd_of_coprime ?_ fun x _ => Polynomial.dvd_iff_isRoot.2 (hp_root x)
    intro i _ j _ hij
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.2 (sub_ne_zero.2 (hv.ne hij)))
  have hdeg_le : m ≤ p.natDegree := by
    have hpC_ne : p.map (algebraMap K ℂ) ≠ 0 := Polynomial.map_ne_zero hp_mon.ne_zero
    have h1 := Polynomial.natDegree_le_of_dvd hprod_dvd hpC_ne
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _,
      Polynomial.natDegree_map_eq_of_injective (algebraMap K ℂ).injective] at h1
    simpa using h1
  have hh_deg : h.natDegree = m := by
    have h1 := congrArg Polynomial.natDegree hh_prod
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K ℂ).injective,
      Polynomial.natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _] at h1
    simpa using h1
  obtain ⟨q, hq⟩ := hp_dvd
  have hq_mon : q.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hq
    rw [hh_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hp_mon.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hq_deg : q.natDegree = 0 := by
    have h1 := congrArg Polynomial.natDegree hq
    rw [hh_deg, Polynomial.natDegree_mul hp_mon.ne_zero hq_mon.ne_zero] at h1
    omega
  have hq_one : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_mon hq_deg
  rw [hq, hq_one, mul_one]
  exact hp_irr

/-- Lift an automorphism of an intermediate field `R ≤ L = rootField (fQ f) ℂ` to an automorphism
of `L` (using `Normal ℚ L`). -/
theorem lift_aut_to_rootField {f : ℤ[X]} {R : IntermediateField ℚ ℂ}
    (hRL : R ≤ rootField (fQ f) ℂ) (ψ : R ≃ₐ[ℚ] R) :
    ∃ φ : rootField (fQ f) ℂ ≃ₐ[ℚ] rootField (fQ f) ℂ,
      ∀ x : R, (φ ⟨x.1, hRL x.2⟩ : ℂ) = (ψ x : ℂ) := by
  let L := rootField (fQ f) ℂ
  let R' : IntermediateField ℚ L := R.comap L.val
  let eR : R' ≃ₐ[ℚ] R :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, hRL x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let ψ' : R' ≃ₐ[ℚ] R' := (eR.trans ψ).trans eR.symm
  refine ⟨ψ'.liftNormal L, fun x => ?_⟩
  have h := AlgEquiv.liftNormal_commutes ψ' L (eR.symm x)
  exact congrArg (fun z : L => (z : ℂ)) h

/-- Lift a `K`-automorphism of `R ≤ L` (`K ≤ R ≤ L`) to a `ℚ`-automorphism of `L` fixing `K`. -/
theorem lift_rel_aut_to_rootField {f : ℤ[X]} {K : IntermediateField ℚ ℂ}
    {R : IntermediateField K ℂ}
    (hKL : K ≤ rootField (fQ f) ℂ)
    (hRL : R.restrictScalars ℚ ≤ rootField (fQ f) ℂ)
    (ψ : R ≃ₐ[K] R) :
    ∃ φ : rootField (fQ f) ℂ ≃ₐ[ℚ] rootField (fQ f) ℂ,
      (∀ a : K, (φ ⟨a.1, hKL a.2⟩ : ℂ) = a.1) ∧
      (∀ x : R, (φ ⟨x.1, hRL x.2⟩ : ℂ) = (ψ x : ℂ)) := by
  let ψQ : R.restrictScalars ℚ ≃ₐ[ℚ] R.restrictScalars ℚ :=
    { toFun := fun x => ψ x
      invFun := fun x => ψ.symm x
      left_inv := fun x => ψ.symm_apply_apply x
      right_inv := fun x => ψ.apply_symm_apply x
      map_mul' := fun x y => ψ.map_mul x y
      map_add' := fun x y => ψ.map_add x y
      commutes' := fun q => by
        change ψ (algebraMap K R (algebraMap ℚ K q)) = algebraMap K R (algebraMap ℚ K q)
        exact ψ.commutes (algebraMap ℚ K q) }
  obtain ⟨φ, hφ⟩ := lift_aut_to_rootField (f := f) hRL ψQ
  refine ⟨φ, fun a => ?_, fun x => hφ x⟩
  have haR : (a : ℂ) ∈ R.restrictScalars ℚ := (algebraMap K R a).2
  have h1 := hφ ⟨a.1, haR⟩
  have h2 : (ψ ⟨a.1, haR⟩ : ℂ) = a.1 :=
    congrArg (fun x : R => (x : ℂ)) (ψ.commutes a)
  exact h1.trans h2

/-- Induced permutation on a `GalLab`-invariant partition `blocks` of `Fin n`. -/
noncomputable def permOnFinBlocks {n : ℕ} {blocks : List (List (Fin n))}
    (hne : ∀ B ∈ blocks, B ≠ [])
    (hpart : ∀ x : Fin n, ∃! b : Fin blocks.length, x ∈ blocks[b])
    (π : Perm (Fin n))
    (hpres : ∀ b : Fin blocks.length, ∃ b' : Fin blocks.length,
      ∀ x, x ∈ blocks[b'] ↔ ∃ x₀ ∈ blocks[b], x = π x₀)
    (hpresInv : ∀ b' : Fin blocks.length, ∃ b : Fin blocks.length,
      ∀ x, x ∈ blocks[b] ↔ ∃ x₁ ∈ blocks[b'], x = π⁻¹ x₁) :
    Perm (Fin blocks.length) :=
  let toF : Fin blocks.length → Fin blocks.length := fun b => (hpres b).choose
  let invF : Fin blocks.length → Fin blocks.length := fun b' => (hpresInv b').choose
  { toFun := toF
    invFun := invF
    left_inv := fun b => by
      obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil blocks[b] (hne _ (List.getElem_mem _))
      have h1 : π x₀ ∈ blocks[toF b] := ((hpres b).choose_spec (π x₀)).2 ⟨x₀, hx₀, rfl⟩
      have h2 : x₀ ∈ blocks[invF (toF b)] :=
        ((hpresInv (toF b)).choose_spec x₀).2 ⟨π x₀, h1, by simp⟩
      exact (hpart x₀).unique h2 hx₀
    right_inv := fun b' => by
      obtain ⟨x₁, hx₁⟩ := List.exists_mem_of_ne_nil blocks[b'] (hne _ (List.getElem_mem _))
      have h1 : π⁻¹ x₁ ∈ blocks[invF b'] := ((hpresInv b').choose_spec (π⁻¹ x₁)).2 ⟨x₁, hx₁, rfl⟩
      have h2 : x₁ ∈ blocks[toF (invF b')] :=
        ((hpres (invF b')).choose_spec x₁).2 ⟨π⁻¹ x₁, h1, by simp⟩
      exact (hpart x₁).unique h2 hx₁ }

theorem permOnFinBlocks_spec {n : ℕ} {blocks : List (List (Fin n))}
    (hne : ∀ B ∈ blocks, B ≠ [])
    (hpart : ∀ x : Fin n, ∃! b : Fin blocks.length, x ∈ blocks[b])
    (π : Perm (Fin n))
    (hpres : ∀ b : Fin blocks.length, ∃ b' : Fin blocks.length,
      ∀ x, x ∈ blocks[b'] ↔ ∃ x₀ ∈ blocks[b], x = π x₀)
    (hpresInv : ∀ b' : Fin blocks.length, ∃ b : Fin blocks.length,
      ∀ x, x ∈ blocks[b] ↔ ∃ x₁ ∈ blocks[b'], x = π⁻¹ x₁)
    (b : Fin blocks.length) (x : Fin n) :
    x ∈ blocks[permOnFinBlocks hne hpart π hpres hpresInv b] ↔
      ∃ x₀ ∈ blocks[b], x = π x₀ :=
  (hpres b).choose_spec x

end IrredAndGalois

/-! ## 2. `TowerNodeValid`, `TowerStepValid`, `TowerValid`, and `buildTowerP_spec` -/

section TowerSpecs

/-- Full validity specification for a single level `node` of the subfield tower corresponding to
field generator `γ_i : List ℚ`. -/
def TowerNodeValid (f : ℤ[X]) (_a : List (ℚ × ℚ)) (ℓ : Labelling f)
    (γ_i : List ℚ) (node : TowerNode f.natDegree) : Prop :=
  1 ≤ node.deg ∧ node.deg ≤ f.natDegree ∧
  (∀ B ∈ node.blocks, B ≠ [] ∧ B.Nodup) ∧
  (∀ x : Fin f.natDegree, ∃! b : Fin node.blocks.length, x ∈ node.blocks[b]) ∧
  (∀ (b₁ b₂ : Fin node.blocks.length) (x y : Fin f.natDegree),
    x ∈ node.blocks[b₁] → y ∈ node.blocks[b₂] →
    (b₁ = b₂ ↔ aeval (ℓ x : ℂ) (listToPoly γ_i) = aeval (ℓ y : ℂ) (listToPoly γ_i))) ∧
  ∃ (hdeg : node.poly.natDegree = node.deg) (ℓ_node : Labelling node.poly),
    GoodInput node.poly node.approx ℓ_node ∧
    (∀ b : Fin node.deg, (ℓ_node (finCongr hdeg.symm b) : ℂ) = slpVal ℓ (node.rootSLPs b)) ∧
    (∀ b : Fin node.deg,
      (node.nfBase b).Valid ∧
      (node.nfBase b).μ = node.poly ∧
      (node.nfBase b).gen = slpVal ℓ (node.rootSLPs b) ∧
      ∀ x ∈ node.blocks[finCongr node.hLen.symm b],
        (node.nfBase b).field = IntermediateField.adjoin ℚ {aeval (ℓ x : ℂ) (listToPoly γ_i)}) ∧
    (∀ π ∈ GalLab f ℓ, ∃ τ ∈ GalLab node.poly ℓ_node,
      (∀ b : Fin node.deg,
        slpVal ℓ ((node.rootSLPs b).relabel π) =
          slpVal ℓ (node.rootSLPs (finCongr hdeg (τ (finCongr hdeg.symm b))))) ∧
      (∀ (b : Fin node.deg) (x : Fin f.natDegree),
        x ∈ node.blocks[finCongr node.hLen.symm b] →
          π x ∈ node.blocks[finCongr node.hLen.symm (finCongr hdeg (τ (finCongr hdeg.symm b)))])) ∧
    (∀ τ ∈ GalLab node.poly ℓ_node, ∃ π ∈ GalLab f ℓ,
      ∀ b : Fin node.deg,
        slpVal ℓ ((node.rootSLPs b).relabel π) =
          slpVal ℓ (node.rootSLPs (finCongr hdeg (τ (finCongr hdeg.symm b)))))

/-- Full validity specification for a single primitive transition `step : TowerStep f.natDegree`
connecting base layer `i` to top layer `i + 1`. -/
def TowerStepValid (f : ℤ[X]) (_a : List (ℚ × ℚ)) (ℓ : Labelling f)
    (step : TowerStep f.natDegree) : Prop :=
  (∀ c x, step.parent (step.children c x) = (c, x)) ∧
  (∀ k, step.children (step.parent k).1 (step.parent k).2 = k) ∧
  ∃ (hBaseDeg : step.basePoly.natDegree = step.baseDeg)
    (hTopDeg : step.topPoly.natDegree = step.topDeg)
    (ℓ_base : Labelling step.basePoly) (ℓ_top : Labelling step.topPoly),
    GoodInput step.basePoly step.baseApprox ℓ_base ∧
    GoodInput step.topPoly step.topApprox ℓ_top ∧
    (∀ c : Fin step.baseDeg,
      (ℓ_base (finCongr hBaseDeg.symm c) : ℂ) = slpVal ℓ (step.baseSLPs c)) ∧
    (∀ k : Fin step.topDeg,
      (ℓ_top (finCongr hTopDeg.symm k) : ℂ) = slpVal ℓ (step.topSLPs k)) ∧
    -- Surjective Galois restriction from `GalLab f ℓ` onto `GalLab topPoly ℓ_top` and `GalLab basePoly ℓ_base`
    (∀ π ∈ GalLab f ℓ, ∃ τ_b ∈ GalLab step.basePoly ℓ_base, ∃ τ_t ∈ GalLab step.topPoly ℓ_top,
      (∀ c : Fin step.baseDeg,
        slpVal ℓ ((step.baseSLPs c).relabel π) =
          slpVal ℓ (step.baseSLPs (finCongr hBaseDeg (τ_b (finCongr hBaseDeg.symm c))))) ∧
      (∀ k : Fin step.topDeg,
        slpVal ℓ ((step.topSLPs k).relabel π) =
          slpVal ℓ (step.topSLPs (finCongr hTopDeg (τ_t (finCongr hTopDeg.symm k))))) ∧
      (∀ c x, (step.parent (finCongr hTopDeg (τ_t (finCongr hTopDeg.symm (step.children c x))))).1 =
        finCongr hBaseDeg (τ_b (finCongr hBaseDeg.symm c)))) ∧
    (∀ τ_t ∈ GalLab step.topPoly ℓ_top, ∃ π ∈ GalLab f ℓ,
      ∀ k : Fin step.topDeg,
        slpVal ℓ ((step.topSLPs k).relabel π) =
          slpVal ℓ (step.topSLPs (finCongr hTopDeg (τ_t (finCongr hTopDeg.symm k))))) ∧
    -- Per-fiber base fields `F_c`, monic irreducible primitive relative polynomials `h_c`, and labels
    ∀ c : Fin step.baseDeg,
      (step.baseNF c).Valid ∧
      (step.baseNF c).gen = slpVal ℓ (step.baseSLPs c) ∧
      ((step.relPoly c).toK (step.baseNF c)).Monic ∧
      Irreducible ((step.relPoly c).toK (step.baseNF c)) ∧
      ((step.relPoly c).toK (step.baseNF c)).natDegree = step.fiberDeg ∧
      (step.relPoly c).toC (step.baseNF c) =
        ∏ x : Fin step.fiberDeg, (X - C (slpVal ℓ (step.topSLPs (step.children c x)))) ∧
      MulAction.IsPreprimitive ((step.relPoly c).toK (step.baseNF c)).Gal
        (((step.relPoly c).toK (step.baseNF c)).rootSet ℂ) ∧
      ∃ e_c : Fin step.fiberDeg ≃ (((step.relPoly c).toK (step.baseNF c)).rootSet ℂ),
        (∀ x : Fin step.fiberDeg, (e_c x : ℂ) = slpVal ℓ (step.topSLPs (step.children c x))) ∧
        LabelledBy ((step.relPoly c).toK (step.baseNF c)) (step.relApprox c) e_c ∧
        (∀ σ ∈ galPermGroup ((step.relPoly c).toK (step.baseNF c)) ℂ e_c,
          ∃ π ∈ GalLab f ℓ,
            slpVal ℓ ((step.baseSLPs c).relabel π) = slpVal ℓ (step.baseSLPs c) ∧
            ∀ x : Fin step.fiberDeg,
              slpVal ℓ ((step.topSLPs (step.children c x)).relabel π) =
                slpVal ℓ (step.topSLPs (step.children c (σ x))))

/-- Computable coordinate bijection `Fin step.baseDeg × Fin step.fiberDeg ≃ Fin step.topDeg`
from `TowerStepValid`. -/
def TowerStep.blockEquiv {n : ℕ} (step : TowerStep n)
    (hL : ∀ c x, step.parent (step.children c x) = (c, x))
    (hR : ∀ k, step.children (step.parent k).1 (step.parent k).2 = k) :
    Fin step.baseDeg × Fin step.fiberDeg ≃ Fin step.topDeg where
  toFun p := step.children p.1 p.2
  invFun := step.parent
  left_inv p := hL p.1 p.2
  right_inv := hR

/-- Gluing predicate for consecutive steps of a `TowerData`. -/
def TowerGlues {n : ℕ} (tower : TowerData n) : Prop :=
  ∃ hlen : tower.nodes.length = tower.steps.length + 1,
    ∀ (i : ℕ) (hi : i < tower.steps.length),
      let st := tower.steps[i]
      let b := tower.nodes[i]'(by omega)
      let t := tower.nodes[i + 1]'(by omega)
      ∃ (hb : st.baseDeg = b.deg) (ht : st.topDeg = t.deg),
        st.basePoly = b.poly ∧ st.baseApprox = b.approx ∧
        st.topPoly = t.poly ∧ st.topApprox = t.approx ∧
        (∀ c : Fin st.baseDeg, st.baseSLPs c = b.rootSLPs (finCongr hb c)) ∧
        (∀ k : Fin st.topDeg, st.topSLPs k = t.rootSLPs (finCongr ht k))

/-- Full validity of a `TowerData` returned by `buildTowerP f a`. -/
def TowerValid (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f)
    (tower : TowerData f.natDegree) : Prop :=
  TowerGlues tower ∧
  tower.steps.length ≤ Nat.log 2 f.natDegree ∧
  (∀ s ∈ tower.steps, TowerStepValid f a ℓ s) ∧
  (∀ h0 : 0 < tower.nodes.length,
    (tower.nodes[0]).deg = 1 ∧ (tower.nodes[0]).poly = Polynomial.X) ∧
  (2 ≤ f.natDegree →
    ∃ hlast : 0 < tower.nodes.length,
      let top := tower.nodes[tower.nodes.length - 1]'(Nat.sub_lt hlast (by omega))
      ∃ hdeg : top.deg = f.natDegree, top.poly = f ∧ top.approx = a ∧
      ∀ k : Fin top.deg, slpVal ℓ (top.rootSLPs k) = (ℓ (finCongr hdeg k) : ℂ))

/-- Helper: an automorphism `φ` of `L` fixing `a : L` fixes every element of `ℚ⟮a⟯`. -/
private theorem adjoin_simple_fixed_iff {L : Type*} [Field L] [Algebra ℚ L]
    (φ : L ≃ₐ[ℚ] L) (a : L) :
    (∀ z ∈ IntermediateField.adjoin ℚ ({a} : Set L), φ z = z) ↔ φ a = a := by
  constructor
  · intro h; exact h a (IntermediateField.mem_adjoin_simple_self ℚ a)
  · intro ha z hz
    have hle : IntermediateField.adjoin ℚ ({a} : Set L) ≤
        IntermediateField.fixedField (Subgroup.closure {φ}) := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      rw [Set.mem_singleton_iff.1 hw]
      change a ∈ IntermediateField.fixedField (Subgroup.closure {φ})
      rw [IntermediateField.mem_fixedField_iff]
      intro σ hσ
      induction hσ using Subgroup.closure_induction with
      | mem g hg' =>
        rw [Set.mem_singleton_iff.1 hg']
        exact ha
      | one => rfl
      | mul x y _ _ hx hy => change x (y a) = a; rw [hy, hx]
      | inv x _ hx =>
        change x.symm a = a
        exact x.symm_apply_eq.2 hx.symm
    have hzF := hle hz
    rw [IntermediateField.mem_fixedField_iff] at hzF
    exact hzF φ (Subgroup.subset_closure rfl)

/-- Helper: if `E` is an injective `GalLab`-equivariant family of SLPs indexed by the blocks of
`γ_i`, then `ℚ(E_b(α)) = ℚ(γ_i(α_x))` for every `x ∈ blocks[b]`. -/
private theorem field_eq_adjoin_of_block_sep {f : ℤ[X]} {ℓ : Labelling f}
    (hm : f.Monic) (hirr : Irreducible f) {γ_i : List ℚ}
    {blocks : List (List (Fin f.natDegree))}
    (hBne : ∀ B ∈ blocks, B ≠ [])
    (hBpart : ∀ x : Fin f.natDegree, ∃! b : Fin blocks.length, x ∈ blocks[b])
    (hBeqv : ∀ (b₁ b₂ : Fin blocks.length) (x y : Fin f.natDegree),
      x ∈ blocks[b₁] → y ∈ blocks[b₂] →
      (b₁ = b₂ ↔ aeval (ℓ x : ℂ) (listToPoly γ_i) = aeval (ℓ y : ℂ) (listToPoly γ_i)))
    (hpres_all : ∀ π ∈ GalLab f ℓ, ∀ b : Fin blocks.length, ∃ b' : Fin blocks.length,
      ∀ x, x ∈ blocks[b'] ↔ ∃ x₀ ∈ blocks[b], x = π x₀)
    (E : Fin blocks.length → SLP f.natDegree)
    (hE_inj : Function.Injective fun b => slpVal ℓ (E b))
    (hE_eqv : ∀ π (hπ : π ∈ GalLab f ℓ) (b : Fin blocks.length),
      slpVal ℓ ((E b).relabel π) =
        slpVal ℓ (E (permOnFinBlocks hBne hBpart π (hpres_all π hπ)
          (hpres_all π⁻¹ ((GalLab f ℓ).inv_mem hπ)) b)))
    (b : Fin blocks.length) (x : Fin f.natDegree) (hx : x ∈ blocks[b]) :
    ℚ⟮slpVal ℓ (E b)⟯ = IntermediateField.adjoin ℚ {aeval (ℓ x : ℂ) (listToPoly γ_i)} := by
  let L := rootField (fQ f) ℂ
  have hsep_f : (fQ f).Separable := (irreducible_map_rat hm.isPrimitive hirr).separable
  have : IsGalois ℚ L := isGalois_adjoin_rootSet (fQ f) hsep_f (IsAlgClosed.splits _)
  have : FiniteDimensional ℚ L := finiteDimensional_adjoin_rootSet (fQ f) (IsAlgClosed.splits _)
  have hmemL_γ : aeval (ℓ x : ℂ) (listToPoly γ_i) ∈ L :=
    (IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 (mem_rootField _ ℂ (ℓ x).2)))
      (IntermediateField.algebra_adjoin_le_adjoin ℚ _
        (Polynomial.aeval_mem_adjoin_singleton ℚ (ℓ x : ℂ) (p := listToPoly γ_i)))
  have hmemL_E : slpVal ℓ (E b) ∈ L := by
    rw [slpVal_eq_exprVal]; exact exprVal_mem_rootField ℓ (E b).toMvPolynomial
  let A₁ : IntermediateField ℚ L := IntermediateField.adjoin ℚ {(⟨slpVal ℓ (E b), hmemL_E⟩ : L)}
  let A₂ : IntermediateField ℚ L :=
    IntermediateField.adjoin ℚ {(⟨aeval (ℓ x : ℂ) (listToPoly γ_i), hmemL_γ⟩ : L)}
  have hfix_eq : A₁.fixingSubgroup = A₂.fixingSubgroup := by
    ext φ
    rw [IntermediateField.mem_fixingSubgroup_iff, IntermediateField.mem_fixingSubgroup_iff,
      adjoin_simple_fixed_iff, adjoin_simple_fixed_iff, Subtype.ext_iff, Subtype.ext_iff]
    set π := permOfAut (fQ f) ℂ ℓ φ
    have hπ : π ∈ GalLab f ℓ := permOfAut_mem (fQ f) ℂ ℓ φ
    set τ := permOnFinBlocks hBne hBpart π (hpres_all π hπ)
      (hpres_all π⁻¹ ((GalLab f ℓ).inv_mem hπ))
    have hφE : (φ ⟨slpVal ℓ (E b), hmemL_E⟩ : ℂ) = slpVal ℓ (E (τ b)) := by
      have hv1 : (⟨slpVal ℓ (E b), hmemL_E⟩ : L) = MvPolynomial.aeval (labL ℓ) (E b).toMvPolynomial := by
        apply Subtype.ext; rw [coe_aeval_labL, ← slpVal_eq_exprVal]
      rw [hv1, algEquiv_aeval_labL, coe_aeval_labL, ← slpVal_relabel_eq_exprVal_rename]
      exact hE_eqv π hπ b
    have hφγ : (φ ⟨aeval (ℓ x : ℂ) (listToPoly γ_i), hmemL_γ⟩ : ℂ) =
        aeval (ℓ (π x) : ℂ) (listToPoly γ_i) := by
      have h1 : (⟨aeval (ℓ x : ℂ) (listToPoly γ_i), hmemL_γ⟩ : L) =
          aeval (labL ℓ x) (listToPoly γ_i) := by
        apply Subtype.ext
        change aeval (ℓ x : ℂ) (listToPoly γ_i) = L.val (aeval (labL ℓ x) (listToPoly γ_i))
        rw [← Polynomial.aeval_algHom_apply]; rfl
      rw [h1]
      change L.val (φ.toAlgHom (aeval (labL ℓ x) (listToPoly γ_i))) = _
      rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply]
      congr 2
      exact (coe_permOfAut (fQ f) ℂ ℓ φ x).symm
    rw [hφE, hφγ]
    have hπx_mem : π x ∈ blocks[τ b] :=
      (permOnFinBlocks_spec hBne hBpart π (hpres_all π hπ)
        (hpres_all π⁻¹ ((GalLab f ℓ).inv_mem hπ)) b (π x)).2 ⟨x, hx, rfl⟩
    constructor
    · intro hEb
      have hτb : τ b = b := hE_inj hEb
      exact (hBeqv (τ b) b (π x) x hπx_mem hx).1 hτb
    · intro hγeq
      have hτb : τ b = b := (hBeqv (τ b) b (π x) x hπx_mem hx).2 hγeq
      rw [hτb]
  have hA_eq : A₁ = A₂ :=
    IsGalois.intermediateFieldEquivSubgroup.injective (congrArg OrderDual.toDual hfix_eq)
  have hmap := congrArg (IntermediateField.map L.val) hA_eq
  simpa [A₁, A₂, IntermediateField.adjoin_map, Set.image_singleton] using hmap

private theorem rootField_aut_closed {f g : ℤ[X]} (ℓ_g : Labelling g)
    (ψ : rootField (fQ f) ℂ ≃ₐ[ℚ] rootField (fQ f) ℂ) (σ : Perm (Fin g.natDegree))
    (hRle : rootField (fQ g) ℂ ≤ rootField (fQ f) ℂ)
    (hψ_roots : ∀ i : Fin g.natDegree,
      (ψ ⟨(ℓ_g i : ℂ), hRle (mem_rootField _ ℂ (ℓ_g i).2)⟩ : ℂ) = (ℓ_g (σ i) : ℂ))
    {z : ℂ} (hz : z ∈ rootField (fQ g) ℂ) :
    (ψ ⟨z, hRle hz⟩ : ℂ) ∈ rootField (fQ g) ℂ := by
  let L := rootField (fQ f) ℂ
  let R := rootField (fQ g) ℂ
  have hRle_range : R ≤ L.val.fieldRange := fun w hw => ⟨⟨w, hRle hw⟩, rfl⟩
  let S : IntermediateField ℚ L := IntermediateField.comap ψ.toAlgHom (R.comap L.val)
  have hR_sub : R.comap L.val ≤ S := by
    have heq_adj : R.comap L.val =
        IntermediateField.adjoin ℚ {y : L | (y : ℂ) ∈ (fQ g).rootSet ℂ} := by
      apply IntermediateField.map_injective L.val
      rw [IntermediateField.map_comap_eq_self hRle_range, IntermediateField.adjoin_map]
      change IntermediateField.adjoin ℚ ((fQ g).rootSet ℂ) = _
      congr 1; ext y
      exact ⟨fun hy => ⟨⟨y, hRle (mem_rootField _ ℂ hy)⟩, hy, rfl⟩,
        fun ⟨a, ha, hay⟩ => hay ▸ ha⟩
    rw [heq_adj, IntermediateField.adjoin_le_iff]
    intro y hy
    obtain ⟨i, hi⟩ := ℓ_g.surjective ⟨y.1, hy⟩
    have hyi : y = ⟨(ℓ_g i : ℂ), hRle (mem_rootField _ ℂ (ℓ_g i).2)⟩ :=
      Subtype.ext (congrArg Subtype.val hi).symm
    change (ψ y : ℂ) ∈ R
    rw [hyi, hψ_roots i]
    exact mem_rootField _ ℂ (ℓ_g (σ i)).2
  exact hR_sub (show (⟨z, hRle hz⟩ : L) ∈ R.comap L.val from hz)

private noncomputable def restrictIntermediateFieldAut
    {R L : IntermediateField ℚ ℂ} (hRle : R ≤ L) (φ : L ≃ₐ[ℚ] L)
    (hφ_map : ∀ z (hz : z ∈ R), (φ ⟨z, hRle hz⟩ : ℂ) ∈ R)
    (hφinv_map : ∀ z (hz : z ∈ R), (φ.symm ⟨z, hRle hz⟩ : ℂ) ∈ R) :
    R ≃ₐ[ℚ] R where
  toFun x := ⟨(φ ⟨x.1, hRle x.2⟩ : ℂ), hφ_map x.1 x.2⟩
  invFun x := ⟨(φ.symm ⟨x.1, hRle x.2⟩ : ℂ), hφinv_map x.1 x.2⟩
  left_inv x := Subtype.ext <| by
    have h1 : (⟨(φ ⟨x.1, hRle x.2⟩ : ℂ), hRle (hφ_map x.1 x.2)⟩ : L) = φ ⟨x.1, hRle x.2⟩ :=
      Subtype.ext rfl
    change (φ.symm ⟨(φ ⟨x.1, hRle x.2⟩ : ℂ), hRle (hφ_map x.1 x.2)⟩ : ℂ) = x.1
    rw [h1, φ.symm_apply_apply]
  right_inv x := Subtype.ext <| by
    have h1 : (⟨(φ.symm ⟨x.1, hRle x.2⟩ : ℂ), hRle (hφinv_map x.1 x.2)⟩ : L) = φ.symm ⟨x.1, hRle x.2⟩ :=
      Subtype.ext rfl
    change (φ ⟨(φ.symm ⟨x.1, hRle x.2⟩ : ℂ), hRle (hφinv_map x.1 x.2)⟩ : ℂ) = x.1
    rw [h1, φ.apply_symm_apply]
  map_mul' x y := Subtype.ext <| by
    have h1 : (⟨(x * y : R).1, hRle (x * y).2⟩ : L) = ⟨x.1, hRle x.2⟩ * ⟨y.1, hRle y.2⟩ :=
      Subtype.ext rfl
    change (φ ⟨(x * y : R).1, hRle (x * y).2⟩ : ℂ) =
      (φ ⟨x.1, hRle x.2⟩ : ℂ) * (φ ⟨y.1, hRle y.2⟩ : ℂ)
    rw [h1, map_mul]; rfl
  map_add' x y := Subtype.ext <| by
    have h1 : (⟨(x + y : R).1, hRle (x + y).2⟩ : L) = ⟨x.1, hRle x.2⟩ + ⟨y.1, hRle y.2⟩ :=
      Subtype.ext rfl
    change (φ ⟨(x + y : R).1, hRle (x + y).2⟩ : ℂ) =
      (φ ⟨x.1, hRle x.2⟩ : ℂ) + (φ ⟨y.1, hRle y.2⟩ : ℂ)
    rw [h1, map_add]; rfl
  commutes' q := Subtype.ext <| by
    have h1 : (⟨(algebraMap ℚ R q : ℂ), hRle (algebraMap ℚ R q).2⟩ : L) = algebraMap ℚ L q :=
      Subtype.ext rfl
    change (φ ⟨(algebraMap ℚ R q : ℂ), hRle (algebraMap ℚ R q).2⟩ : ℂ) = (algebraMap ℚ ℂ) q
    rw [h1, φ.commutes]; rfl

private theorem restrictIntermediateFieldAut_apply
    {R L : IntermediateField ℚ ℂ} (hRle : R ≤ L) (φ : L ≃ₐ[ℚ] L)
    (hφ_map : ∀ z (hz : z ∈ R), (φ ⟨z, hRle hz⟩ : ℂ) ∈ R)
    (hφinv_map : ∀ z (hz : z ∈ R), (φ.symm ⟨z, hRle hz⟩ : ℂ) ∈ R)
    (x : R) :
    (restrictIntermediateFieldAut hRle φ hφ_map hφinv_map x : ℂ) = (φ ⟨x.1, hRle x.2⟩ : ℂ) := rfl

/-- Helper: if an automorphism `φ` of `rootField (fQ f) ℂ` permutes the roots of `g` (all lying
in `rootField (fQ f) ℂ`) by `τ`, then `τ ∈ GalLab g ℓ_g`. -/
theorem galLab_mem_of_aut_action {f g : ℤ[X]} (ℓ_g : Labelling g)
    (φ : rootField (fQ f) ℂ ≃ₐ[ℚ] rootField (fQ f) ℂ)
    (τ : Perm (Fin g.natDegree))
    (hRle : rootField (fQ g) ℂ ≤ rootField (fQ f) ℂ)
    (hφ_roots : ∀ i : Fin g.natDegree,
      (φ ⟨(ℓ_g i : ℂ), hRle (mem_rootField _ ℂ (ℓ_g i).2)⟩ : ℂ) = (ℓ_g (τ i) : ℂ)) :
    τ ∈ GalLab g ℓ_g := by
  have hφ_map : ∀ z (hz : z ∈ rootField (fQ g) ℂ), (φ ⟨z, hRle hz⟩ : ℂ) ∈ rootField (fQ g) ℂ :=
    fun _ hz => rootField_aut_closed ℓ_g φ τ hRle hφ_roots hz
  have hφinv_roots : ∀ i : Fin g.natDegree,
      (φ.symm ⟨(ℓ_g i : ℂ), hRle (mem_rootField _ ℂ (ℓ_g i).2)⟩ : ℂ) = (ℓ_g (τ⁻¹ i) : ℂ) := by
    intro i
    have h1 := hφ_roots (τ⁻¹ i)
    have hτi : τ (τ⁻¹ i) = i := Equiv.apply_symm_apply τ i
    rw [hτi] at h1
    have h2 : φ ⟨(ℓ_g (τ⁻¹ i) : ℂ), hRle (mem_rootField _ ℂ (ℓ_g (τ⁻¹ i)).2)⟩ =
        ⟨(ℓ_g i : ℂ), hRle (mem_rootField _ ℂ (ℓ_g i).2)⟩ := Subtype.ext h1
    exact congrArg Subtype.val (φ.symm_apply_eq.2 h2.symm)
  have hφinv_map : ∀ z (hz : z ∈ rootField (fQ g) ℂ), (φ.symm ⟨z, hRle hz⟩ : ℂ) ∈ rootField (fQ g) ℂ :=
    fun _ hz => rootField_aut_closed ℓ_g φ.symm τ⁻¹ hRle hφinv_roots hz
  rw [GalLab, mem_galPermGroup_iff_adjoin]
  refine ⟨restrictIntermediateFieldAut hRle φ hφ_map hφinv_map, fun i => ?_⟩
  rw [restrictIntermediateFieldAut_apply]
  exact hφ_roots i

/-- Intermediate-layer (`1 < r < n`) case of `buildTowerNodeP_spec`. -/
private theorem buildTowerNodeP_spec_inter {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {γ_i : List ℚ} {blocks : List (List (Fin f.natDegree))}
    (hBne_nd : ∀ B ∈ blocks, B ≠ [] ∧ B.Nodup)
    (hBpart : ∀ x : Fin f.natDegree, ∃! b : Fin blocks.length, x ∈ blocks[b])
    (hBeqv : ∀ (b₁ b₂ : Fin blocks.length) (x y : Fin f.natDegree),
      x ∈ blocks[b₁] → y ∈ blocks[b₂] →
      (b₁ = b₂ ↔ aeval (ℓ x : ℂ) (listToPoly γ_i) = aeval (ℓ y : ℂ) (listToPoly γ_i)))
    (hpres_all : ∀ π ∈ GalLab f ℓ, ∀ b : Fin blocks.length, ∃ b' : Fin blocks.length,
      ∀ x, x ∈ blocks[b'] ↔ ∃ x₀ ∈ blocks[b], x = π x₀)
    (hr_pos : 1 ≤ blocks.length) (hr_le : blocks.length ≤ f.natDegree)
    (hr_ne0 : blocks.length ≠ 0) (hr1 : blocks.length ≠ 1) (hrn : blocks.length ≠ f.natDegree) :
    ∃ node, (buildTowerNodeP f a blocks).run O = some node ∧
      TowerNodeValid f a ℓ γ_i node := by
  have hBne : ∀ B ∈ blocks, B ≠ [] := fun B hB => (hBne_nd B hB).1
  have hBnd : ∀ B ∈ blocks, B.Nodup := fun B hB => (hBne_nd B hB).2
  have hBdisj : ∀ i j : Fin blocks.length, i ≠ j → ∀ x, x ∈ blocks[i] → x ∈ blocks[j] → False :=
    fun i j hij x hi hj => hij ((hBpart x).unique hi hj)
  have hr2 : 2 ≤ blocks.length := by omega
  have hstab_c : ∀ (c : ℤ) (π : Perm (Fin f.natDegree)) (hπ : π ∈ GalLab f ℓ),
      (Finset.univ.val.map fun b : Fin blocks.length =>
        slpVal ℓ ((blockProdSLP f.natDegree c blocks[b]).relabel π)) =
      Finset.univ.val.map fun b : Fin blocks.length =>
        slpVal ℓ (blockProdSLP f.natDegree c blocks[b]) := by
    intro c π hπ
    let τ := permOnFinBlocks hBne hBpart π (hpres_all π hπ)
      (hpres_all π⁻¹ ((GalLab f ℓ).inv_mem hπ))
    have heq_b : ∀ b : Fin blocks.length,
        slpVal ℓ ((blockProdSLP f.natDegree c blocks[b]).relabel π) =
          slpVal ℓ (blockProdSLP f.natDegree c blocks[τ b]) := by
      intro b
      rw [slpVal_relabel_blockProdSLP]
      refine slpVal_blockProdSLP_perm_eq ℓ c ((hBnd _ (List.getElem_mem _)).map π.injective)
        (hBnd _ (List.getElem_mem _)) fun x => ?_
      rw [List.mem_map, permOnFinBlocks_spec hBne hBpart π (hpres_all π hπ)
        (hpres_all π⁻¹ ((GalLab f ℓ).inv_mem hπ)) b x]
      exact ⟨fun ⟨x₀, h1, h2⟩ => ⟨x₀, h1, h2.symm⟩, fun ⟨x₀, h1, h2⟩ => ⟨x₀, h1, h2.symm⟩⟩
    have hmap : (Finset.univ.val.map fun b : Fin blocks.length =>
        slpVal ℓ ((blockProdSLP f.natDegree c blocks[b]).relabel π)) =
        Finset.univ.val.map fun b : Fin blocks.length =>
          slpVal ℓ (blockProdSLP f.natDegree c blocks[τ b]) := by
      congr 1; funext b; exact heq_b b
    rw [hmap]
    have huniv : (Finset.univ : Finset (Fin blocks.length)).val =
        (Finset.univ : Finset (Fin blocks.length)).val.map τ := by
      have := congrArg Finset.val (Finset.map_univ_equiv τ)
      simp only [Finset.map_val] at this; exact this.symm
    conv_rhs => rw [huniv]
    rw [Multiset.map_map]; rfl
  obtain ⟨c₀, hc₀_mem, hc₀_inj⟩ := blockProd_sep_exists ℓ blocks hBne hBnd hBdisj
  have hfind_isSome : ((findBlockPolyP f a blocks).run O).isSome = true := by
    have hspec := Core.labRes_spec hO hg blocks.length
      (fun b : Fin blocks.length => blockProdSLP f.natDegree c₀ blocks[b]) (hstab_c c₀)
    cases hres : (Core.labResP f a blocks.length
        (fun b : Fin blocks.length => blockProdSLP f.natDegree c₀ blocks[b])).run O with
    | none => exact absurd hc₀_inj (hspec.1.1 hres)
    | some hb =>
      rcases hb with ⟨g₀, a₀⟩
      let fStep : ℤ → GProg (Option (ℤ × ℤ[X] × List (ℚ × ℚ))) := fun c => do
        stepsLinP (blocks.length * (f.natDegree + 1) + 1)
        let E : Fin blocks.length → SLP f.natDegree := fun b => blockProdSLP f.natDegree c blocks[b]
        let res ← Core.labResP f a blocks.length E
        pure (res.map fun p => (c, p.1, p.2))
      have hbody : (fStep c₀).run O = some (c₀, g₀, a₀) := by
        simp only [fStep, Prog.run_bind, Prog.run_pure', hres]; rfl
      unfold findBlockPolyP
      dsimp only
      obtain ⟨out, hout⟩ := firstSomeM_isSome hc₀_mem hbody
      rw [hout]; rfl
  cases hfind : (findBlockPolyP f a blocks).run O with
  | none => rw [hfind] at hfind_isSome; cases hfind_isSome
  | some cg =>
    rcases cg with ⟨c, g, a_g⟩
    have hfind_unfold := hfind
    unfold findBlockPolyP at hfind_unfold
    obtain ⟨c', -, hrun_c⟩ := firstSomeM_eq_some hfind_unfold
    simp only [Prog.run_bind, Prog.run_pure'] at hrun_c
    rcases Option.map_eq_some_iff.1 hrun_c with ⟨hb, hlab_run, heq_c⟩
    have hc_eq : c' = c := congrArg Prod.fst heq_c
    have hg_eq : hb.1 = g := congrArg (fun p => p.2.1) heq_c
    have ha_eq : hb.2 = a_g := congrArg (fun p => p.2.2) heq_c
    subst hc_eq; subst hg_eq; subst ha_eq
    set E : Fin blocks.length → SLP f.natDegree := fun b => blockProdSLP f.natDegree c' blocks[b]
    have hspec := Core.labRes_spec hO hg blocks.length E (hstab_c c')
    have hE_inj : Function.Injective fun b => slpVal ℓ (E b) := by
      by_contra hninj
      have := hspec.1.2 hninj
      rw [hlab_run] at this; cases this
    obtain ⟨hg_prod, hg_app⟩ := hspec.2 hb.1 hb.2 hlab_run
    have hE_eqv : ∀ π (hπ : π ∈ GalLab f ℓ) (b : Fin blocks.length),
        slpVal ℓ ((E b).relabel π) =
          slpVal ℓ (E (permOnFinBlocks hBne hBpart π (hpres_all π hπ)
            (hpres_all π⁻¹ ((GalLab f ℓ).inv_mem hπ)) b)) := by
      intro π hπ b
      simp only [E]
      rw [slpVal_relabel_blockProdSLP]
      refine slpVal_blockProdSLP_perm_eq ℓ c' ((hBnd _ (List.getElem_mem _)).map π.injective)
        (hBnd _ (List.getElem_mem _)) fun x => ?_
      rw [List.mem_map, permOnFinBlocks_spec hBne hBpart π (hpres_all π hπ)
        (hpres_all π⁻¹ ((GalLab f ℓ).inv_mem hπ)) b x]
      exact ⟨fun ⟨x₀, h1, h2⟩ => ⟨x₀, h1, h2.symm⟩, fun ⟨x₀, h1, h2⟩ => ⟨x₀, h1, h2.symm⟩⟩
    have hvL : ∀ b : Fin blocks.length, slpVal ℓ (E b) ∈ rootField (fQ f) ℂ := fun b => by
      rw [slpVal_eq_exprVal]; exact exprVal_mem_rootField ℓ (E b).toMvPolynomial
    have horb_g : ∀ j : Fin blocks.length,
        ∃ φ : rootField (fQ f) ℂ ≃ₐ[ℚ] rootField (fQ f) ℂ,
          (φ ⟨slpVal ℓ (E ⟨0, hr_pos⟩), hvL ⟨0, hr_pos⟩⟩ : ℂ) = slpVal ℓ (E j) := by
      intro j
      obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil blocks[0] (hBne _ (List.getElem_mem _))
      obtain ⟨xj, hxj⟩ := List.exists_mem_of_ne_nil blocks[j] (hBne _ (List.getElem_mem _))
      obtain ⟨π, hπ, hπx⟩ := galLab_transitive ℓ hg.1 hg.2.1 x₀ xj
      obtain ⟨φ, hφ⟩ := (mem_galPermGroup_iff_adjoin (fQ f) ℂ ℓ π).1 hπ
      refine ⟨φ, ?_⟩
      have hφ_perm : permOfAut (fQ f) ℂ ℓ φ = π :=
        Equiv.ext fun k => ℓ.injective (Subtype.ext (by rw [coe_permOfAut (fQ f) ℂ ℓ φ k]; exact hφ k))
      have hv1 : (⟨slpVal ℓ (E ⟨0, hr_pos⟩), hvL ⟨0, hr_pos⟩⟩ : rootField (fQ f) ℂ) =
          MvPolynomial.aeval (labL ℓ) (E ⟨0, hr_pos⟩).toMvPolynomial := by
        apply Subtype.ext; rw [coe_aeval_labL, ← slpVal_eq_exprVal]
      rw [hv1, algEquiv_aeval_labL, hφ_perm, coe_aeval_labL, ← slpVal_relabel_eq_exprVal_rename,
        hE_eqv π hπ ⟨0, hr_pos⟩]
      have hmem : xj ∈ blocks[permOnFinBlocks hBne hBpart π (hpres_all π hπ)
          (hpres_all π⁻¹ ((GalLab f ℓ).inv_mem hπ)) ⟨0, hr_pos⟩] :=
        (permOnFinBlocks_spec hBne hBpart π (hpres_all π hπ)
          (hpres_all π⁻¹ ((GalLab f ℓ).inv_mem hπ)) ⟨0, hr_pos⟩ xj).2 ⟨x₀, hx₀, hπx.symm⟩
      have heq_j := (hBpart xj).unique hmem hxj
      rw [heq_j]
    obtain ⟨hg_mon, hg_irr⟩ :=
      irreducible_int_of_aut_orbit hr_pos (fun b => slpVal ℓ (E b)) hE_inj hg_prod hvL horb_g
    have hg_deg : hb.1.natDegree = blocks.length := natDegree_of_prod hg_prod
    let ℓ_g : Labelling hb.1 := labelOfProd hE_inj hg_prod
    have hg_good : GoodInput hb.1 hb.2 ℓ_g :=
      ⟨hg_mon, hg_irr, labelledBy_of_approx hE_inj hg_prod hg_app⟩
    let nfs := (mkLayerNFsP hb.1 hb.2 blocks.length).run O
    have hmk := mkLayerNFsP_spec hO hg_good hg_deg hr_pos
    refine ⟨⟨blocks.length, blocks, rfl, c', E, hb.1, hb.2, nfs⟩, ?_, ?_⟩
    · unfold buildTowerNodeP
      dsimp only
      simp only [hr_ne0, hr1, hrn, ↓reduceIte, ↓reduceDIte, Prog.run_bind]
      change (match (findBlockPolyP f a blocks).run O with
        | none => pure none
        | some (c, g, a_g) => do
          let nfs ← mkLayerNFsP g a_g blocks.length
          let rootSLPs : Fin blocks.length → SLP f.natDegree := fun b => blockProdSLP f.natDegree c blocks[b]
          pure (some (⟨blocks.length, blocks, rfl, c, rootSLPs, g, a_g, nfs⟩ : TowerNode f.natDegree))).run O = _
      rw [hfind]
      simp only [Prog.run_bind, Prog.run_pure']; rfl
    · refine ⟨hr_pos, hr_le, hBne_nd, hBpart, hBeqv, hg_deg, ℓ_g, hg_good,
        fun b => by rw [labelOfProd_apply]; congr 1, fun b => ?_,
        fun π hπ => ?_, fun τ hτ => ?_⟩
      · obtain ⟨hv, hgt⟩ := hmk b
        obtain ⟨hμ, hgen⟩ := hgt hr2
        have hgenE : (nfs b).gen = slpVal ℓ (E b) := by
          rw [hgen, labelOfProd_apply]; congr 1
        refine ⟨hv, hμ, hgenE, fun x hx => ?_⟩
        rw [NFData.field, hgenE]
        exact field_eq_adjoin_of_block_sep hg.1 hg.2.1 hBne hBpart hBeqv hpres_all E hE_inj hE_eqv b x hx
      · set τ0 := permOnFinBlocks hBne hBpart π (hpres_all π hπ)
          (hpres_all π⁻¹ ((GalLab f ℓ).inv_mem hπ))
        set τ : Perm (Fin hb.1.natDegree) := (finCongr hg_deg).symm.permCongr τ0
        refine ⟨τ, ?_, ⟨fun b => ?_, fun b x hx => ?_⟩⟩
        · obtain ⟨φ, hφ⟩ := (mem_galPermGroup_iff_adjoin (fQ f) ℂ ℓ π).1 hπ
          have hφ_perm : permOfAut (fQ f) ℂ ℓ φ = π :=
            Equiv.ext fun k => ℓ.injective (Subtype.ext (by rw [coe_permOfAut (fQ f) ℂ ℓ φ k]; exact hφ k))
          have hφE : ∀ b : Fin blocks.length,
              (φ ⟨slpVal ℓ (E b), hvL b⟩ : ℂ) = slpVal ℓ (E (τ0 b)) := by
            intro b
            have hv1 : (⟨slpVal ℓ (E b), hvL b⟩ : rootField (fQ f) ℂ) =
                MvPolynomial.aeval (labL ℓ) (E b).toMvPolynomial := by
              apply Subtype.ext; rw [coe_aeval_labL, ← slpVal_eq_exprVal]
            rw [hv1, algEquiv_aeval_labL, hφ_perm, coe_aeval_labL,
              ← slpVal_relabel_eq_exprVal_rename, hE_eqv π hπ b]
          have hRle : rootField (fQ hb.1) ℂ ≤ rootField (fQ f) ℂ := by
            rw [rootField, IntermediateField.adjoin_le_iff]
            intro z hz
            obtain ⟨i, hi⟩ := ℓ_g.surjective ⟨z, hz⟩
            have hz' : z = slpVal ℓ (E (finCongr hg_deg i)) := by
              have hzi : z = (ℓ_g i : ℂ) := (congrArg Subtype.val hi).symm
              rw [hzi]; exact labelOfProd_apply hE_inj hg_prod i
            rw [hz']; exact hvL _
          refine galLab_mem_of_aut_action ℓ_g φ τ hRle fun i => ?_
          have h1 : (⟨(ℓ_g i : ℂ), hRle (mem_rootField _ ℂ (ℓ_g i).2)⟩ : rootField (fQ f) ℂ) =
              ⟨slpVal ℓ (E (finCongr hg_deg i)), hvL _⟩ := Subtype.ext (labelOfProd_apply hE_inj hg_prod i)
          rw [h1, hφE, labelOfProd_apply]
          simp [τ, Equiv.permCongr_apply]
        · rw [hE_eqv π hπ b]
          have hidx : τ0 b = finCongr hg_deg (τ (finCongr hg_deg.symm b)) := by
            simp [τ, Equiv.permCongr_apply]
          rw [hidx]
        · have hmem : π x ∈ blocks[τ0 b] :=
            (permOnFinBlocks_spec hBne hBpart π (hpres_all π hπ)
              (hpres_all π⁻¹ ((GalLab f ℓ).inv_mem hπ)) b (π x)).2 ⟨x, hx, rfl⟩
          have hidx : finCongr rfl.symm (finCongr hg_deg (τ (finCongr hg_deg.symm b))) = τ0 b := by
            ext; simp [τ, Equiv.permCongr_apply]
          have hbl : blocks[finCongr rfl.symm (finCongr hg_deg (τ (finCongr hg_deg.symm b)))] =
              blocks[τ0 b] := congrArg (fun idx : Fin blocks.length => blocks[idx]) hidx
          rw [hbl]; exact hmem
      · obtain ⟨ψ, hψ⟩ := (mem_galPermGroup_iff_adjoin (fQ hb.1) ℂ ℓ_g τ).1 hτ
        have hRle : rootField (fQ hb.1) ℂ ≤ rootField (fQ f) ℂ := by
          rw [rootField, IntermediateField.adjoin_le_iff]
          intro z hz
          obtain ⟨i, hi⟩ := ℓ_g.surjective ⟨z, hz⟩
          have hz' : z = slpVal ℓ (E (finCongr hg_deg i)) := by
            have hzi : z = (ℓ_g i : ℂ) := (congrArg Subtype.val hi).symm
            rw [hzi]; exact labelOfProd_apply hE_inj hg_prod i
          rw [hz']; exact hvL _
        obtain ⟨φ, hφ⟩ := lift_aut_to_rootField (f := f) hRle ψ
        set π := permOfAut (fQ f) ℂ ℓ φ
        refine ⟨π, permOfAut_mem (fQ f) ℂ ℓ φ, fun b => ?_⟩
        have hv1 : (⟨slpVal ℓ (E b), hvL b⟩ : rootField (fQ f) ℂ) =
            MvPolynomial.aeval (labL ℓ) (E b).toMvPolynomial := by
          apply Subtype.ext; rw [coe_aeval_labL, ← slpVal_eq_exprVal]
        have h1 : slpVal ℓ ((E b).relabel π) = (φ ⟨slpVal ℓ (E b), hvL b⟩ : ℂ) := by
          rw [hv1, algEquiv_aeval_labL, coe_aeval_labL, ← slpVal_relabel_eq_exprVal_rename]
        rw [h1]
        let i := finCongr hg_deg.symm b
        have hi_eq : (ℓ_g i : ℂ) = slpVal ℓ (E b) := by
          rw [labelOfProd_apply]; congr 1
        have h2 : (φ ⟨(ℓ_g i : ℂ), hRle (mem_rootField _ ℂ (ℓ_g i).2)⟩ : ℂ) = (ℓ_g (τ i) : ℂ) :=
          (hφ ⟨ℓ_g i, mem_rootField _ ℂ (ℓ_g i).2⟩).trans (hψ i)
        have h3 : (ℓ_g (τ i) : ℂ) = slpVal ℓ (E (finCongr hg_deg (τ i))) :=
          labelOfProd_apply hE_inj hg_prod (τ i)
        have hsub : (⟨slpVal ℓ (E b), hvL b⟩ : rootField (fQ f) ℂ) =
            ⟨(ℓ_g i : ℂ), hRle (mem_rootField _ ℂ (ℓ_g i).2)⟩ := Subtype.ext hi_eq.symm
        exact ((congrArg (fun z : rootField (fQ f) ℂ => (φ z : ℂ)) hsub).trans h2).trans h3

/-- `buildTowerNodeP` produces a valid `TowerNode` from the block partition of any chain element
`γ_i` with `F_i(α) = ℚ(γ_i(α)) ≤ ℚ(α)`. -/
theorem buildTowerNodeP_spec {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hpos : 0 < f.natDegree) (γ_i : List ℚ) :
    let blocks := (chainBlocksStepP f a γ_i).run O
    ∃ node, (buildTowerNodeP f a blocks).run O = some node ∧
      TowerNodeValid f a ℓ γ_i node ∧
      (blocks.length = 1 → node.poly = Polynomial.X ∧ node.deg = 1) ∧
      (2 ≤ f.natDegree → blocks.length = f.natDegree →
        ∃ hdeg : node.deg = f.natDegree, node.poly = f ∧ node.approx = a ∧
        ∀ k : Fin node.deg, slpVal ℓ (node.rootSLPs k) = (ℓ (finCongr hdeg k) : ℂ)) := by
  intro blocks
  have hcb := chainBlocksStepP_spec hO hg γ_i
  obtain ⟨hBne_nd, hBpart, -, hBeqv, hBsingle⟩ := hcb
  have hBne : ∀ B ∈ blocks, B ≠ [] := fun B hB => (hBne_nd B hB).1
  have hr_pos : 1 ≤ blocks.length := by
    obtain ⟨b, -, -⟩ := hBpart ⟨0, hpos⟩
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt
  have hr_le : blocks.length ≤ f.natDegree := by
    let rep : Fin blocks.length → Fin f.natDegree := fun b =>
      blocks[b].head (hBne _ (List.getElem_mem _))
    have hinj : Function.Injective rep := fun b₁ b₂ heq => by
      have h1 : rep b₁ ∈ blocks[b₁] := List.head_mem _
      have h2 : rep b₂ ∈ blocks[b₂] := List.head_mem _
      rw [heq] at h1
      exact (hBpart (rep b₂)).unique h1 h2
    simpa using Fintype.card_le_of_injective rep hinj
  have hpres_all : ∀ π ∈ GalLab f ℓ, ∀ b : Fin blocks.length, ∃ b' : Fin blocks.length,
      ∀ x, x ∈ blocks[b'] ↔ ∃ x₀ ∈ blocks[b], x = π x₀ := by
    intro π hπ b
    obtain ⟨φ, -, hφp⟩ := galLab_aut_aeval_rat hπ
    obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil blocks[b] (hBne _ (List.getElem_mem _))
    obtain ⟨b', hb', -⟩ := hBpart (π x₀)
    refine ⟨b', fun x => ?_⟩
    have hmemL : ∀ z : Fin f.natDegree, aeval (ℓ z : ℂ) (listToPoly γ_i) ∈ rootField (fQ f) ℂ := by
      intro z
      have h1 : (ℓ z : ℂ) ∈ rootField (fQ f) ℂ := mem_rootField _ ℂ (ℓ z).2
      have h2 := Polynomial.aeval_mem_adjoin_singleton ℚ (ℓ z : ℂ) (p := listToPoly γ_i)
      exact (IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 h1))
        (IntermediateField.algebra_adjoin_le_adjoin ℚ _ h2)
    constructor
    · intro hx
      refine ⟨π⁻¹ x, ?_, by simp⟩
      have hsame := (hBeqv b' b' x (π x₀) hx hb').1 rfl
      have hx_eq : aeval (ℓ (π (π⁻¹ x)) : ℂ) (listToPoly γ_i) =
          aeval (ℓ (π x₀) : ℂ) (listToPoly γ_i) := by simpa using hsame
      rw [← hφp (listToPoly γ_i) (π⁻¹ x) (hmemL _), ← hφp (listToPoly γ_i) x₀ (hmemL _)] at hx_eq
      have hinj : aeval (ℓ (π⁻¹ x) : ℂ) (listToPoly γ_i) = aeval (ℓ x₀ : ℂ) (listToPoly γ_i) :=
        congrArg Subtype.val (φ.injective (Subtype.ext hx_eq))
      obtain ⟨b₁, hb₁, -⟩ := hBpart (π⁻¹ x)
      have hb₁b : b₁ = b := (hBeqv b₁ b (π⁻¹ x) x₀ hb₁ hx₀).2 hinj
      exact hb₁b ▸ hb₁
    · rintro ⟨x₁, hx₁, rfl⟩
      have h1 := (hBeqv b b x₁ x₀ hx₁ hx₀).1 rfl
      have h2 : aeval (ℓ (π x₁) : ℂ) (listToPoly γ_i) = aeval (ℓ (π x₀) : ℂ) (listToPoly γ_i) := by
        rw [← hφp (listToPoly γ_i) x₁ (hmemL _), ← hφp (listToPoly γ_i) x₀ (hmemL _)]
        congr 2; exact Subtype.ext h1
      obtain ⟨b₁, hb₁, -⟩ := hBpart (π x₁)
      have hb₁b' : b₁ = b' := (hBeqv b₁ b' (π x₁) (π x₀) hb₁ hb').2 h2
      exact hb₁b' ▸ hb₁
  have hr_ne0 : blocks.length ≠ 0 := by omega
  by_cases hr1 : blocks.length = 1
  · refine ⟨⟨blocks.length, blocks, rfl, 0, fun _ => ⟨[.const 0]⟩, intPoly [0, 1], [(0, 0)],
        fun _ => towerRatNF⟩, ?_, ?_, fun _ => ⟨?_, hr1⟩, fun hn2 heq => by omega⟩
    · unfold buildTowerNodeP; dsimp only
      simp only [hr1, Nat.one_ne_zero, ↓reduceIte]; rfl
    · have hintX : intPoly [0, 1] = Polynomial.X := by
        ext k; rw [coeff_intPoly]; rcases k with _ | _ | k <;> simp [Polynomial.coeff_X]
      have hdegX : (intPoly [0, 1]).natDegree = blocks.length := by rw [hintX, hr1]; simp
      have hXprod : (intPoly [0, 1]).map (Int.castRingHom ℂ) =
          ∏ b : Fin blocks.length, (X - C (slpVal ℓ ((fun _ : Fin blocks.length => (⟨[.const 0]⟩ : SLP f.natDegree)) b))) := by
        rw [hintX, Polynomial.map_X]
        have hsub : Subsingleton (Fin blocks.length) := ⟨fun a b => Fin.ext (by omega)⟩
        have huniv : (Finset.univ : Finset (Fin blocks.length)) = {⟨0, hr_pos⟩} := by
          ext b; simp [Subsingleton.elim b ⟨0, hr_pos⟩]
        rw [huniv, Finset.prod_singleton]
        have h0 : slpVal ℓ (⟨[.const 0]⟩ : SLP f.natDegree) = 0 := by simp [slpVal, SLP.eval, SLP.values, slpScan, SLPGate.eval]
        rw [h0]; simp
      have hinj0 : Function.Injective (fun b : Fin blocks.length =>
          slpVal ℓ ((fun _ : Fin blocks.length => (⟨[.const 0]⟩ : SLP f.natDegree)) b)) :=
        fun a b _ => Fin.ext (by omega)
      have hgood0 : GoodInput (intPoly [0, 1]) [(0, 0)] (labelOfProd hinj0 hXprod) := by
        refine ⟨by rw [hintX]; exact Polynomial.monic_X, by rw [hintX]; exact Polynomial.irreducible_X, ?_⟩
        refine labelledBy_of_approx hinj0 hXprod ⟨by simp [hr1], fun i j hij => absurd (Fin.ext (by omega)) hij⟩
      refine ⟨hr_pos, hr_le, hBne_nd, hBpart, hBeqv, hdegX, labelOfProd hinj0 hXprod, hgood0,
        fun b => by rw [labelOfProd_apply], fun b => ?_, fun π _ => ?_, fun τ _ => ?_⟩
      · have hrat := towerRatNF_eq
        refine ⟨hrat ▸ nfData_rat_valid, by rw [hrat, hintX]; rfl, ?_, fun x hx => ?_⟩
        · rw [hrat, nfData_rat_gen]; simp [slpVal, SLP.eval, SLP.values, slpScan, SLPGate.eval]
        · have hf0 := field_eq_adjoin_of_block_sep hg.1 hg.2.1 hBne hBpart hBeqv hpres_all
            (fun _ => ⟨[.const 0]⟩) hinj0 (fun _ _ _ => rfl) b x hx
          rw [hrat, NFData.field, nfData_rat_gen]
          simpa [slpVal, SLP.eval, SLP.values, slpScan, SLPGate.eval] using hf0
      · refine ⟨1, Subgroup.one_mem _, ⟨fun b => ?_, fun b x _ => ?_⟩⟩
        · have hb : finCongr hdegX ((1 : Perm (Fin (intPoly [0, 1]).natDegree)) (finCongr hdegX.symm b)) = b :=
            Fin.ext (by omega)
          rw [hb]; simp [slpVal, SLP.eval, SLP.values, slpScan, SLPGate.eval, SLP.relabel, SLPGate.relabel]
        · obtain ⟨b', hb', -⟩ := hBpart (π x)
          have hb'1 : b'.1 < 1 := hr1 ▸ b'.isLt
          have htarget1 : (finCongr rfl.symm (finCongr hdegX
              ((1 : Perm (Fin (intPoly [0, 1]).natDegree)) (finCongr hdegX.symm b)))).1 < 1 :=
            hr1 ▸ (finCongr rfl.symm _).isLt
          have hbeq : b' = finCongr rfl.symm
              (finCongr hdegX ((1 : Perm (Fin (intPoly [0, 1]).natDegree)) (finCongr hdegX.symm b))) :=
            Fin.ext (by omega)
          exact hbeq ▸ hb'
      · refine ⟨1, Subgroup.one_mem _, fun b => ?_⟩
        have hb : finCongr hdegX (τ (finCongr hdegX.symm b)) = b := Fin.ext (by omega)
        rw [hb]; simp [slpVal, SLP.eval, SLP.values, slpScan, SLPGate.eval, SLP.relabel, SLPGate.relabel]
    · ext k; rw [coeff_intPoly]; rcases k with _ | _ | k <;> simp [Polynomial.coeff_X]
  · by_cases hrn : blocks.length = f.natDegree
    · have h2 : 2 ≤ f.natDegree := by omega
      have hfn0 : f.natDegree ≠ 0 := by omega
      have hfn1 : f.natDegree ≠ 1 := by omega
      have hsingle : ∀ (b : Fin blocks.length) (x : Fin f.natDegree),
          x ∈ blocks[b] ↔ x = finCongr hrn b := hBsingle hrn
      let nfs := (mkLayerNFsP f a blocks.length).run O
      let rootSLPs : Fin blocks.length → SLP f.natDegree := fun i => ⟨[.var (finCongr hrn i)]⟩
      refine ⟨⟨blocks.length, blocks, rfl, 0, rootSLPs, f, a, nfs⟩, ?_, ?_, fun h => by omega,
        fun _ _ => ⟨hrn, rfl, rfl, fun k => by
          simp [rootSLPs, slpVal, SLP.eval, SLP.values, slpScan, SLPGate.eval]⟩⟩
      · unfold buildTowerNodeP; dsimp only
        simp only [hrn, hfn0, hfn1, ↓reduceIte, ↓reduceDIte, Prog.run_bind, Prog.run_pure']
        rfl
      · have hvar : ∀ k : Fin blocks.length, slpVal ℓ (rootSLPs k) = (ℓ (finCongr hrn k) : ℂ) := by
          intro k; simp [rootSLPs, slpVal, SLP.eval, SLP.values, slpScan, SLPGate.eval]
        have hvar_rel : ∀ π (k : Fin blocks.length),
            slpVal ℓ ((rootSLPs k).relabel π) = (ℓ (π (finCongr hrn k)) : ℂ) := by
          intro π k; simp [rootSLPs, slpVal, SLP.eval, SLP.values, slpScan, SLPGate.eval, SLP.relabel, SLPGate.relabel]
        have hmk := mkLayerNFsP_spec hO hg hrn.symm hr_pos
        refine ⟨hr_pos, hr_le, hBne_nd, hBpart, hBeqv, hrn.symm, ℓ, hg,
          fun b => by rw [hvar b], fun b => ?_, fun π hπ => ?_, fun τ hτ => ?_⟩
        · obtain ⟨hv, hgt⟩ := hmk b
          obtain ⟨hμ, hgen⟩ := hgt (by omega)
          refine ⟨hv, hμ, by rw [hgen, hvar b], fun x hx => ?_⟩
          have hx_eq : x = finCongr hrn b := (hsingle b x).1 hx
          subst hx_eq
          have hE_inj : Function.Injective fun k : Fin blocks.length => slpVal ℓ (rootSLPs k) := by
            intro k₁ k₂ heq; dsimp only at heq; rw [hvar, hvar] at heq
            exact (finCongr hrn).injective (ℓ.injective (Subtype.ext heq))
          have hE_eqv : ∀ π (hπ : π ∈ GalLab f ℓ) (k : Fin blocks.length),
              slpVal ℓ ((rootSLPs k).relabel π) =
                slpVal ℓ (rootSLPs (permOnFinBlocks hBne hBpart π (hpres_all π hπ)
                  (hpres_all π⁻¹ ((GalLab f ℓ).inv_mem hπ)) k)) := by
            intro π hπ k
            rw [hvar_rel, hvar]
            have hmem : π (finCongr hrn k) ∈ blocks[permOnFinBlocks hBne hBpart π (hpres_all π hπ)
                (hpres_all π⁻¹ ((GalLab f ℓ).inv_mem hπ)) k] :=
              (permOnFinBlocks_spec hBne hBpart π (hpres_all π hπ)
                (hpres_all π⁻¹ ((GalLab f ℓ).inv_mem hπ)) k _).2 ⟨finCongr hrn k, (hsingle k _).2 rfl, rfl⟩
            have heq := (hsingle _ _).1 hmem
            rw [heq]
          have hf := field_eq_adjoin_of_block_sep hg.1 hg.2.1 hBne hBpart hBeqv hpres_all
            rootSLPs hE_inj hE_eqv b (finCongr hrn b) ((hsingle b _).2 rfl)
          rw [NFData.field, hgen, ← hf, hvar b]
        · refine ⟨π, hπ, ⟨fun b => ?_, fun b x hx => ?_⟩⟩
          · rw [hvar_rel, hvar]; congr 1
          · have hx_eq : x = finCongr hrn b := (hsingle b x).1 hx
            subst hx_eq
            exact (hsingle _ _).2 (by simp)
        · refine ⟨τ, hτ, fun b => ?_⟩
          rw [hvar_rel, hvar]; congr 1
    · obtain ⟨node, hrun, hval⟩ := buildTowerNodeP_spec_inter hO hg hBne_nd hBpart hBeqv hpres_all
        hr_pos hr_le hr_ne0 hr1 hrn
      exact ⟨node, hrun, hval, fun h => absurd h hr1, fun _ h => absurd h hrn⟩

end TowerSpecs

end GaloisGroups.E2E.Primitive
