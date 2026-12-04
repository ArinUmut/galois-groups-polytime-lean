import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Nondeg1Bounds

/-!
# Explicit Unipotent Eichler / Siegel Transformations for `Sp`, `SU`, and `Ω`
(`GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Eichler`)

Uniform, characteristic-independent unipotent generators in `Sp`, `SUV`, and `OmegaV`:
- `det_eq_one_of_unipotent_two_step`: determinant `1` for any 2-step unipotent map
  `f s = s`, `f e = e + α • s`, `f x = x + α' • s + β' • e`.
- `spEichler`, `spTransvection` (`∈ Sp K V B`).
- `suEichler` (`∈ SUV K V B`, all characteristics).
- `orthEichler` (`∈ OmegaV K V Q`, both odd and even characteristic via `classicalPolarTrans`).

Shared by `SubspaceBounds.lean` (`nondeg_bounds_of_large`) and `ActionComplete.lean`
(`nKBlockCands_complete`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E

noncomputable section G4Eichler

/-! ## 1. Determinant `1` for 1-Step and 2-Step Unipotent Linear Maps -/

/-- Any linear endomorphism `f` with `f s = s` and `∀ x, ∃ α, f x = x + α • s` has `det f = 1`. -/
theorem det_eq_one_of_transvection {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : V →ₗ[K] V) (s : V)
    (hfs : f s = s) (hfx : ∀ x : V, ∃ α : K, f x = x + α • s) :
    LinearMap.det f = 1 := by
  classical
  by_cases hs : s = 0
  · subst hs
    have hfid : f = LinearMap.id := LinearMap.ext fun x => by
      obtain ⟨α, hα⟩ := hfx x; simpa using hα
    rw [hfid, LinearMap.det_id]
  · obtain ⟨W, hW⟩ := Submodule.exists_isCompl (K ∙ s)
    let bW := Module.finBasis K W
    let m := Module.finrank K W
    let eSplit : (K × W) ≃ₗ[K] V :=
      ((LinearEquiv.toSpanNonzeroSingleton K V s hs).prodCongr (LinearEquiv.refl K W)).trans
        (Submodule.prodEquivOfIsCompl (K ∙ s) W hW)
    let b : Module.Basis (Fin (1 + m)) K V :=
      (((Module.Basis.singleton (Fin 1) K).prod bW).map eSplit).reindex finSumFinEquiv
    have hb0 : b ⟨0, by omega⟩ = s := by
      have h0 : finSumFinEquiv.symm (0 : Fin (1 + m)) = Sum.inl 0 :=
        finSumFinEquiv.symm_apply_eq.2 (Fin.ext (by simp))
      simp [b, h0, eSplit]
    let M : Matrix (Fin (1 + m)) (Fin (1 + m)) K := LinearMap.toMatrix b b f
    have hM_col : ∀ j : Fin (1 + m), ∀ i : Fin (1 + m),
        (i = j → M i j = 1) ∧ (j < i → M i j = 0) := by
      intro j
      by_cases hj0 : j.1 = 0
      · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hj]
        have hrepr : b.repr (f (b ⟨0, by omega⟩)) = Finsupp.single ⟨0, by omega⟩ 1 := by
          rw [hb0, hfs, ← hb0, b.repr_self]
        intro i
        have hMij : M i ⟨0, by omega⟩ = (b.repr (f (b ⟨0, by omega⟩))) i := LinearMap.toMatrix_apply b b f i _
        rw [hMij, hrepr, Finsupp.single_apply]
        exact ⟨fun h => by simp [h], fun hlt => if_neg (ne_of_lt hlt)⟩
      · obtain ⟨α, hα⟩ := hfx (b j)
        have hrepr : b.repr (f (b j)) = Finsupp.single j 1 + α • Finsupp.single ⟨0, by omega⟩ 1 := by
          rw [hα, map_add, map_smul, b.repr_self, ← hb0, b.repr_self]
        intro i
        have hMij : M i j = (b.repr (f (b j))) i := LinearMap.toMatrix_apply b b f i j
        rw [hMij, hrepr, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, Finsupp.single_apply]
        refine ⟨fun h => by
            subst h
            have hne : (⟨0, by omega⟩ : Fin (1 + m)) ≠ i := fun h0 => hj0 (congrArg Fin.val h0.symm)
            rw [if_pos rfl, if_neg hne, smul_zero, add_zero],
          fun hlt => by
            have hne1 : j ≠ i := ne_of_lt hlt
            have hne2 : (⟨0, by omega⟩ : Fin (1 + m)) ≠ i := fun h0 => by
              have : i.1 = 0 := congrArg Fin.val h0.symm; omega
            rw [if_neg hne1, if_neg hne2, smul_zero, add_zero]⟩
    have htri : M.BlockTriangular id := fun i j hlt => (hM_col j i).2 hlt
    rw [← LinearMap.det_toMatrix b, Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_eq_one fun i _ => (hM_col i i).1 rfl

/-- Any 2-step unipotent endomorphism `f` with `f s = s`, `f e = e + α • s`, and
`∀ x, ∃ α' β', f x = x + α' • s + β' • e` has `det f = 1`. -/
theorem det_eq_one_of_unipotent_two_step {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : V →ₗ[K] V) (s e : V)
    (hfs : f s = s) (hfe : ∃ α : K, f e = e + α • s)
    (hfx : ∀ x : V, ∃ α β : K, f x = x + α • s + β • e) :
    LinearMap.det f = 1 := by
  classical
  by_cases hs : s = 0
  · subst hs
    obtain ⟨α, hα⟩ := hfe
    exact det_eq_one_of_transvection f e (by simpa using hα) fun x => by
      obtain ⟨a, b, hab⟩ := hfx x; exact ⟨b, by simpa using hab⟩
  · by_cases hes : e ∈ K ∙ s
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hes
      exact det_eq_one_of_transvection f s hfs fun x => by
        obtain ⟨a, b, hab⟩ := hfx x
        exact ⟨a + b * c, by rw [hab, smul_smul, add_assoc, ← add_smul]⟩
    · have hli : LinearIndependent K ![s, e] := by
        rw [LinearIndependent.pair_iff]
        intro a b hab
        by_cases hb0 : b = 0
        · rw [hb0, zero_smul, add_zero] at hab
          exact ⟨(smul_eq_zero.1 hab).resolve_right hs, hb0⟩
        · exfalso; apply hes
          have he_eq : e = (-(b⁻¹ * a)) • s := by
            have h1 : b • e = (-a) • s := by
              rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hab
            calc e = b⁻¹ • (b • e) := by rw [inv_smul_smul₀ hb0]
              _ = b⁻¹ • ((-a) • s) := by rw [h1]
              _ = (-(b⁻¹ * a)) • s := by rw [smul_smul]; ring_nf
          exact Submodule.mem_span_singleton.2 ⟨-(b⁻¹ * a), he_eq.symm⟩
      let S₂ : Submodule K V := Submodule.span K (Set.range ![s, e])
      obtain ⟨W, hW⟩ := Submodule.exists_isCompl S₂
      let bS : Module.Basis (Fin 2) K S₂ := Module.Basis.span hli
      let bW := Module.finBasis K W
      let m := Module.finrank K W
      let eSplit : (S₂ × W) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl S₂ W hW
      let b : Module.Basis (Fin (2 + m)) K V := ((bS.prod bW).map eSplit).reindex finSumFinEquiv
      have hb0 : b ⟨0, by omega⟩ = s := by
        have h0 : finSumFinEquiv.symm (0 : Fin (2 + m)) = Sum.inl 0 :=
          finSumFinEquiv.symm_apply_eq.2 (Fin.ext (by simp))
        simp [b, bS, h0, eSplit]
        exact congrArg Subtype.val (Module.Basis.span_apply hli 0)
      have hb1 : b ⟨1, by omega⟩ = e := by
        have h1 : finSumFinEquiv.symm (⟨1, by omega⟩ : Fin (2 + m)) = Sum.inl (⟨1, by omega⟩ : Fin 2) :=
          finSumFinEquiv.symm_apply_eq.2 (Fin.ext (by simp))
        simp [b, bS, h1, eSplit]
        exact congrArg Subtype.val (Module.Basis.span_apply hli 1)
      let M : Matrix (Fin (2 + m)) (Fin (2 + m)) K := LinearMap.toMatrix b b f
      have hM_col : ∀ j : Fin (2 + m), ∀ i : Fin (2 + m),
          (i = j → M i j = 1) ∧ (j < i → M i j = 0) := by
        intro j
        by_cases hj0 : j.1 = 0
        · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [hj]
          have hrepr : b.repr (f (b ⟨0, by omega⟩)) = Finsupp.single ⟨0, by omega⟩ 1 := by
            rw [hb0, hfs, ← hb0, b.repr_self]
          intro i
          have hMij : M i ⟨0, by omega⟩ = (b.repr (f (b ⟨0, by omega⟩))) i := LinearMap.toMatrix_apply b b f i _
          rw [hMij, hrepr, Finsupp.single_apply]
          exact ⟨fun h => by simp [h], fun hlt => if_neg (ne_of_lt hlt)⟩
        · by_cases hj1 : j.1 = 1
          · have hj : j = ⟨1, by omega⟩ := Fin.ext hj1; rw [hj]
            obtain ⟨α, hα⟩ := hfe
            have hrepr : b.repr (f (b ⟨1, by omega⟩)) =
                Finsupp.single ⟨1, by omega⟩ 1 + α • Finsupp.single ⟨0, by omega⟩ 1 := by
              rw [hb1, hα, map_add, map_smul, ← hb1, ← hb0, b.repr_self, b.repr_self]
            intro i
            have hMij : M i ⟨1, by omega⟩ = (b.repr (f (b ⟨1, by omega⟩))) i := LinearMap.toMatrix_apply b b f i _
            rw [hMij, hrepr, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, Finsupp.single_apply]
            refine ⟨fun h => by subst h; simp,
              fun hlt => by
                have hne1 : (⟨1, by omega⟩ : Fin (2 + m)) ≠ i := ne_of_lt hlt
                have hne0 : (⟨0, by omega⟩ : Fin (2 + m)) ≠ i := fun h0 => by
                  have : i.1 = 0 := congrArg Fin.val h0.symm; omega
                rw [if_neg hne1, if_neg hne0, smul_zero, add_zero]⟩
          · obtain ⟨α, β, hαβ⟩ := hfx (b j)
            have hrepr : b.repr (f (b j)) =
                Finsupp.single j 1 + α • Finsupp.single ⟨0, by omega⟩ 1 + β • Finsupp.single ⟨1, by omega⟩ 1 := by
              rw [hαβ, map_add, map_add, map_smul, map_smul, b.repr_self, ← hb0, ← hb1, b.repr_self, b.repr_self]
            intro i
            have hMij : M i j = (b.repr (f (b j))) i := LinearMap.toMatrix_apply b b f i j
            rw [hMij, hrepr, Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
              Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
            refine ⟨fun h => by
                subst h
                have hne0 : (⟨0, by omega⟩ : Fin (2 + m)) ≠ i := fun h0 => hj0 (congrArg Fin.val h0.symm)
                have hne1 : (⟨1, by omega⟩ : Fin (2 + m)) ≠ i := fun h1 => hj1 (congrArg Fin.val h1.symm)
                rw [if_pos rfl, if_neg hne0, if_neg hne1, smul_zero, smul_zero, add_zero, add_zero],
              fun hlt => by
                have hnej : j ≠ i := ne_of_lt hlt
                have hne0 : (⟨0, by omega⟩ : Fin (2 + m)) ≠ i := fun h0 => by
                  have : i.1 = 0 := congrArg Fin.val h0.symm; omega
                have hne1 : (⟨1, by omega⟩ : Fin (2 + m)) ≠ i := fun h1 => by
                  have : i.1 = 1 := congrArg Fin.val h1.symm; omega
                rw [if_neg hnej, if_neg hne0, if_neg hne1, smul_zero, smul_zero, add_zero, add_zero]⟩
      have htri : M.BlockTriangular id := fun i j hlt => (hM_col j i).2 hlt
      rw [← LinearMap.det_toMatrix b, Matrix.det_of_isUpperTriangular htri]
      exact Finset.prod_eq_one fun i _ => (hM_col i i).1 rfl

/-! ## 2. Symplectic Eichler Transformations & Transvections (`Sp K V B`) -/

/-- Symplectic Eichler transformation `x ↦ x + B x e • s + B x s • e` for `B s e = 0`. -/
def spEichler {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (hAlt : B.IsAlt) (s e : V) (hse : B s e = 0) :
    V ≃ₗ[K] V where
  toFun x := x + B x e • s + B x s • e
  invFun x := x - B x e • s - B x s • e
  map_add' x y := by simp [map_add, add_smul]; abel
  map_smul' c x := by simp [map_smul, smul_add, smul_smul]
  left_inv x := by
    have hes : B e s = 0 := by rw [← hAlt.neg_eq, hse, neg_zero]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hAlt s, hAlt e, hse, hes, mul_zero, add_zero]
    abel
  right_inv x := by
    have hes : B e s = 0 := by rw [← hAlt.neg_eq, hse, neg_zero]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hAlt s, hAlt e, hse, hes, mul_zero, sub_zero]
    abel

theorem spEichler_mem_Sp {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (hAlt : B.IsAlt) (s e : V) (hse : B s e = 0) :
    (spEichler B hAlt s e hse).toEquiv ∈ Sp K V B := by
  refine ⟨spEichler B hAlt s e hse, fun x y => ?_, rfl⟩
  have hes : B e s = 0 := by rw [← hAlt.neg_eq, hse, neg_zero]
  change B (x + B x e • s + B x s • e) (y + B y e • s + B y s • e) = B x y
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hAlt s, hAlt e, hse, hes, mul_zero, add_zero]
  have hsy : B s y = -B y s := (hAlt.neg_eq y s).symm
  have hey : B e y = -B y e := (hAlt.neg_eq y e).symm
  rw [hsy, hey]; ring

theorem spEichler_apply_perp {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (hAlt : B.IsAlt) (s e : V) (hse : B s e = 0)
    {w : V} (hws : B w s = 0) :
    spEichler B hAlt s e hse w = w + B w e • s := by
  change w + B w e • s + B w s • e = w + B w e • s
  rw [hws, zero_smul, add_zero]

/-- Symplectic transvection `x ↦ x + (c * B x s) • s`. -/
def spTransvection {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (hAlt : B.IsAlt) (s : V) (c : K) :
    V ≃ₗ[K] V where
  toFun x := x + (c * B x s) • s
  invFun x := x - (c * B x s) • s
  map_add' x y := by simp [map_add, mul_add, add_smul]; abel
  map_smul' a x := by simp [map_smul, smul_add, smul_smul]; ring_nf
  left_inv x := by simp [map_add, map_smul, hAlt s]
  right_inv x := by simp [map_sub, map_smul, hAlt s]

theorem spTransvection_mem_Sp {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (hAlt : B.IsAlt) (s : V) (c : K) :
    (spTransvection B hAlt s c).toEquiv ∈ Sp K V B := by
  refine ⟨spTransvection B hAlt s c, fun x y => ?_, rfl⟩
  change B (x + (c * B x s) • s) (y + (c * B y s) • s) = B x y
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hAlt s, mul_zero, add_zero]
  rw [show B s y = -B y s from (hAlt.neg_eq y s).symm]; ring

/-! ## 3. Unitary Eichler Transformations (`SUV K V B`, All Characteristics) -/

/-- Unitary Eichler transformation `x ↦ x + (B e x + c * B s x) • s - B s x • e`,
where `B s s = 0`, `B s e = 0`, and `c + σ c = -B e e`. -/
def suEichler {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {σ : K ≃+* K} (hσ : σ.symm = σ) {B : V → V → K} (hB : IsHermitianForm σ B)
    (s e : V) (c : K) (hss : B s s = 0) (hse : B s e = 0) (hc : c + σ c = -B e e) :
    V ≃ₗ[K] V where
  toFun x := x + (B e x + c * B s x) • s - B s x • e
  invFun x := x + (-B e x + σ c * B s x) • s + B s x • e
  map_add' x y := by simp only [hB.1, mul_add, add_smul]; abel
  map_smul' a x := by simp only [hB.2.1, smul_sub, smul_add, smul_smul, RingHom.id_apply]; ring_nf
  left_inv x := by
    dsimp only
    have hes : B e s = 0 := by rw [hB.2.2.1, hse, map_zero]
    have hBs : B s (x + (B e x + c * B s x) • s - B s x • e) = B s x := by
      rw [hermitian_sub_right hB, hB.1, hB.2.1, hB.2.1, hss, hse]; ring
    have hBe : B e (x + (B e x + c * B s x) • s - B s x • e) = B e x - B s x * B e e := by
      rw [hermitian_sub_right hB, hB.1, hB.2.1, hB.2.1, hes]; ring
    rw [hBs, hBe]
    have hsc : -(B e x - B s x * B e e) + σ c * B s x + (B e x + c * B s x) = 0 := by
      linear_combination B s x * hc
    calc (x + (B e x + c * B s x) • s - B s x • e) +
          (-(B e x - B s x * B e e) + σ c * B s x) • s + B s x • e
        = x + (-(B e x - B s x * B e e) + σ c * B s x + (B e x + c * B s x)) • s := by
            module
      _ = x := by rw [hsc, zero_smul, add_zero]
  right_inv x := by
    dsimp only
    have hes : B e s = 0 := by rw [hB.2.2.1, hse, map_zero]
    have hBs : B s (x + (-B e x + σ c * B s x) • s + B s x • e) = B s x := by
      rw [hB.1, hB.1, hB.2.1, hB.2.1, hss, hse]; ring
    have hBe : B e (x + (-B e x + σ c * B s x) • s + B s x • e) = B e x + B s x * B e e := by
      rw [hB.1, hB.1, hB.2.1, hB.2.1, hes]; ring
    rw [hBs, hBe]
    have hsc : (B e x + B s x * B e e + c * B s x) + (-B e x + σ c * B s x) = 0 := by
      linear_combination B s x * hc
    calc (x + (-B e x + σ c * B s x) • s + B s x • e) +
          (B e x + B s x * B e e + c * B s x) • s - B s x • e
        = x + ((B e x + B s x * B e e + c * B s x) + (-B e x + σ c * B s x)) • s := by
            module
      _ = x := by rw [hsc, zero_smul, add_zero]

theorem suEichler_mem_SUV {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {σ : K ≃+* K} (hσ : σ.symm = σ) {B : V → V → K} (hB : IsHermitianForm σ B)
    (s e : V) (c : K) (hss : B s s = 0) (hse : B s e = 0) (hc : c + σ c = -B e e) :
    (suEichler hσ hB s e c hss hse hc).toEquiv ∈ SUV K V B := by
  have hes : B e s = 0 := by rw [hB.2.2.1, hse, map_zero]
  let U := suEichler hσ hB s e c hss hse hc
  have hBpres : ∀ x y, B (U x) (U y) = B x y := fun x y => by
    change B (x + (B e x + c * B s x) • s - B s x • e) (y + (B e y + c * B s y) • s - B s y • e) = B x y
    have hxs : σ (B s x) = B x s := (hB.2.2.1 x s).symm
    have hxe : σ (B e x) = B x e := (hB.2.2.1 x e).symm
    simp only [hermitian_sub_left hB, hermitian_add_left hB, hermitian_sub_right hB, hB.1,
      hermitian_smul_left hB, hB.2.1, hss, hse, hes, map_add, map_mul, hxs, hxe, mul_zero,
      sub_zero, add_zero]
    linear_combination B x s * B s y * hc
  have hdet : LinearMap.det (U : V →ₗ[K] V) = 1 :=
    det_eq_one_of_unipotent_two_step (U : V →ₗ[K] V) s e
      (by change s + (B e s + c * B s s) • s - B s s • e = s; simp [hss, hes])
      ⟨B e e, by change e + (B e e + c * B s e) • s - B s e • e = e + B e e • s; simp [hse]⟩
      (fun x => ⟨B e x + c * B s x, -B s x, by
        change x + (B e x + c * B s x) • s - B s x • e = _
        rw [neg_smul, sub_eq_add_neg]⟩)
  exact ⟨⟨U, rfl, hBpres⟩, ⟨U, Units.ext (by rw [LinearEquiv.coe_det]; exact hdet), rfl⟩⟩

theorem suEichler_apply_perp {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {σ : K ≃+* K} (hσ : σ.symm = σ) {B : V → V → K} (hB : IsHermitianForm σ B)
    (s e : V) (c : K) (hss : B s s = 0) (hse : B s e = 0) (hc : c + σ c = -B e e)
    {w : V} (hsw : B s w = 0) :
    suEichler hσ hB s e c hss hse hc w = w + B e w • s := by
  change w + (B e w + c * B s w) • s - B s w • e = w + B e w • s
  rw [hsw, mul_zero, add_zero, zero_smul, sub_zero]

/-! ## 4. Orthogonal Eichler Transformations (`OmegaV K V Q`, Both Char 2 and Odd Char) -/

/-- Orthogonal Eichler transformation `x ↦ x + (B x e - Q e * B x s) • s - B x s • e`
for `Q s = 0` and `polarBilin Q s e = 0`. Valid in ALL characteristics (`p = 2` and odd `p`). -/
def orthEichler {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (s e : V) (hQs : Q s = 0)
    (hse : QuadraticMap.polarBilin Q s e = 0) : V ≃ₗ[K] V where
  toFun x := x + (QuadraticMap.polarBilin Q x e - Q e * QuadraticMap.polarBilin Q x s) • s -
    QuadraticMap.polarBilin Q x s • e
  invFun x := x + (-QuadraticMap.polarBilin Q x e - Q e * QuadraticMap.polarBilin Q x s) • s +
    QuadraticMap.polarBilin Q x s • e
  map_add' x y := by
    simp only [map_add, LinearMap.add_apply, mul_add, add_smul, sub_eq_add_neg, neg_add]; abel
  map_smul' c x := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_sub, smul_add, smul_smul, RingHom.id_apply]; ring_nf
  left_inv x := by
    dsimp only
    have hss : QuadraticMap.polarBilin Q s s = 0 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hQs, smul_zero]
    have hes : QuadraticMap.polarBilin Q e s = 0 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hse
    have hBee : QuadraticMap.polarBilin Q e e = 2 * Q e := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat]
    have hBs : QuadraticMap.polarBilin Q
        (x + (QuadraticMap.polarBilin Q x e - Q e * QuadraticMap.polarBilin Q x s) • s -
          QuadraticMap.polarBilin Q x s • e) s = QuadraticMap.polarBilin Q x s := by
      simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul, hss, hes, mul_zero, add_zero, sub_zero]
    have hBe : QuadraticMap.polarBilin Q
        (x + (QuadraticMap.polarBilin Q x e - Q e * QuadraticMap.polarBilin Q x s) • s -
          QuadraticMap.polarBilin Q x s • e) e =
        QuadraticMap.polarBilin Q x e - 2 * Q e * QuadraticMap.polarBilin Q x s := by
      simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul, hse, hBee, mul_zero, add_zero]
      ring
    rw [hBs, hBe]
    have hsc : (QuadraticMap.polarBilin Q x e - Q e * QuadraticMap.polarBilin Q x s) +
        (-(QuadraticMap.polarBilin Q x e - 2 * Q e * QuadraticMap.polarBilin Q x s) -
          Q e * QuadraticMap.polarBilin Q x s) = 0 := by ring
    calc (x + (QuadraticMap.polarBilin Q x e - Q e * QuadraticMap.polarBilin Q x s) • s -
            QuadraticMap.polarBilin Q x s • e) +
          (-(QuadraticMap.polarBilin Q x e - 2 * Q e * QuadraticMap.polarBilin Q x s) -
            Q e * QuadraticMap.polarBilin Q x s) • s + QuadraticMap.polarBilin Q x s • e
        = x + ((QuadraticMap.polarBilin Q x e - Q e * QuadraticMap.polarBilin Q x s) +
            (-(QuadraticMap.polarBilin Q x e - 2 * Q e * QuadraticMap.polarBilin Q x s) -
              Q e * QuadraticMap.polarBilin Q x s)) • s := by rw [add_smul]; abel
      _ = x := by rw [hsc, zero_smul, add_zero]
  right_inv x := by
    dsimp only
    have hss : QuadraticMap.polarBilin Q s s = 0 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hQs, smul_zero]
    have hes : QuadraticMap.polarBilin Q e s = 0 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hse
    have hBee : QuadraticMap.polarBilin Q e e = 2 * Q e := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat]
    have hBs : QuadraticMap.polarBilin Q
        (x + (-QuadraticMap.polarBilin Q x e - Q e * QuadraticMap.polarBilin Q x s) • s +
          QuadraticMap.polarBilin Q x s • e) s = QuadraticMap.polarBilin Q x s := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hss, hes, mul_zero, add_zero]
    have hBe : QuadraticMap.polarBilin Q
        (x + (-QuadraticMap.polarBilin Q x e - Q e * QuadraticMap.polarBilin Q x s) • s +
          QuadraticMap.polarBilin Q x s • e) e =
        QuadraticMap.polarBilin Q x e + 2 * Q e * QuadraticMap.polarBilin Q x s := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hse, hBee, mul_zero, add_zero]
      ring
    rw [hBs, hBe]
    have hsc : (-QuadraticMap.polarBilin Q x e - Q e * QuadraticMap.polarBilin Q x s) +
        (QuadraticMap.polarBilin Q x e + 2 * Q e * QuadraticMap.polarBilin Q x s -
          Q e * QuadraticMap.polarBilin Q x s) = 0 := by ring
    calc (x + (-QuadraticMap.polarBilin Q x e - Q e * QuadraticMap.polarBilin Q x s) • s +
            QuadraticMap.polarBilin Q x s • e) +
          (QuadraticMap.polarBilin Q x e + 2 * Q e * QuadraticMap.polarBilin Q x s -
            Q e * QuadraticMap.polarBilin Q x s) • s - QuadraticMap.polarBilin Q x s • e
        = x + ((-QuadraticMap.polarBilin Q x e - Q e * QuadraticMap.polarBilin Q x s) +
            (QuadraticMap.polarBilin Q x e + 2 * Q e * QuadraticMap.polarBilin Q x s -
              Q e * QuadraticMap.polarBilin Q x s)) • s := by rw [add_smul]; abel
      _ = x := by rw [hsc, zero_smul, add_zero]

theorem orthEichler_preserves_Q {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (s e : V) (hQs : Q s = 0)
    (hse : QuadraticMap.polarBilin Q s e = 0) (x : V) :
    Q (orthEichler Q s e hQs hse x) = Q x := by
  change Q (x + (QuadraticMap.polarBilin Q x e - Q e * QuadraticMap.polarBilin Q x s) • s -
    QuadraticMap.polarBilin Q x s • e) = Q x
  set α := QuadraticMap.polarBilin Q x e - Q e * QuadraticMap.polarBilin Q x s
  set β := -QuadraticMap.polarBilin Q x s
  have hrew : x + α • s - QuadraticMap.polarBilin Q x s • e = x + (α • s + β • e) := by
    simp only [β, neg_smul, sub_eq_add_neg, add_assoc]
  rw [hrew, QuadraticMap.map_add Q, QuadraticMap.map_add Q, QuadraticMap.map_smul Q, QuadraticMap.map_smul Q,
    hQs, smul_zero, zero_add, ← QuadraticMap.polarBilin_apply_apply, ← QuadraticMap.polarBilin_apply_apply]
  simp only [map_add, map_smul, LinearMap.smul_apply, smul_eq_mul, hse, mul_zero, add_zero]
  simp only [α, β]; ring

theorem orthEichler_comp {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (s e₁ e₂ : V) (hQs : Q s = 0)
    (hse₁ : QuadraticMap.polarBilin Q s e₁ = 0) (hse₂ : QuadraticMap.polarBilin Q s e₂ = 0) :
    (orthEichler Q s e₁ hQs hse₁).toEquiv * (orthEichler Q s e₂ hQs hse₂).toEquiv =
      (orthEichler Q s (e₁ + e₂) hQs (by rw [map_add, hse₁, hse₂, add_zero])).toEquiv := by
  have hss : QuadraticMap.polarBilin Q s s = 0 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hQs, smul_zero]
  have he₂s : QuadraticMap.polarBilin Q e₂ s = 0 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hse₂
  apply Equiv.ext; intro x
  simp only [Perm.mul_apply, LinearEquiv.coe_toEquiv]
  change orthEichler Q s e₁ hQs hse₁ (x + (QuadraticMap.polarBilin Q x e₂ - Q e₂ * QuadraticMap.polarBilin Q x s) • s -
    QuadraticMap.polarBilin Q x s • e₂) =
    x + (QuadraticMap.polarBilin Q x (e₁ + e₂) - Q (e₁ + e₂) * QuadraticMap.polarBilin Q x s) • s -
      QuadraticMap.polarBilin Q x s • (e₁ + e₂)
  set y := x + (QuadraticMap.polarBilin Q x e₂ - Q e₂ * QuadraticMap.polarBilin Q x s) • s -
    QuadraticMap.polarBilin Q x s • e₂
  have hBys : QuadraticMap.polarBilin Q y s = QuadraticMap.polarBilin Q x s := by
    simp only [y, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, hss, he₂s, mul_zero, add_zero, sub_zero]
  have hBye₁ : QuadraticMap.polarBilin Q y e₁ =
      QuadraticMap.polarBilin Q x e₁ - QuadraticMap.polarBilin Q x s * QuadraticMap.polarBilin Q e₂ e₁ := by
    simp only [y, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, hse₁, mul_zero, add_zero]
  change y + (QuadraticMap.polarBilin Q y e₁ - Q e₁ * QuadraticMap.polarBilin Q y s) • s -
    QuadraticMap.polarBilin Q y s • e₁ = _
  rw [hBys, hBye₁, map_add, QuadraticMap.map_add Q, ← QuadraticMap.polarBilin_apply_apply,
    show QuadraticMap.polarBilin Q e₁ e₂ = QuadraticMap.polarBilin Q e₂ e₁ from by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]]
  have hsc : (QuadraticMap.polarBilin Q x e₂ - Q e₂ * QuadraticMap.polarBilin Q x s) +
      (QuadraticMap.polarBilin Q x e₁ - QuadraticMap.polarBilin Q x s * QuadraticMap.polarBilin Q e₂ e₁ -
        Q e₁ * QuadraticMap.polarBilin Q x s) =
      QuadraticMap.polarBilin Q x e₁ + QuadraticMap.polarBilin Q x e₂ -
        (Q e₁ + Q e₂ + QuadraticMap.polarBilin Q e₂ e₁) * QuadraticMap.polarBilin Q x s := by ring
  calc y + (QuadraticMap.polarBilin Q x e₁ - QuadraticMap.polarBilin Q x s * QuadraticMap.polarBilin Q e₂ e₁ -
          Q e₁ * QuadraticMap.polarBilin Q x s) • s - QuadraticMap.polarBilin Q x s • e₁
      = x + ((QuadraticMap.polarBilin Q x e₂ - Q e₂ * QuadraticMap.polarBilin Q x s) +
          (QuadraticMap.polarBilin Q x e₁ - QuadraticMap.polarBilin Q x s * QuadraticMap.polarBilin Q e₂ e₁ -
            Q e₁ * QuadraticMap.polarBilin Q x s)) • s -
          QuadraticMap.polarBilin Q x s • (e₁ + e₂) := by
          simp only [y, add_smul, smul_add]; abel
    _ = _ := by rw [hsc]

theorem orthEichler_mem_SOV {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (Q : QuadraticForm K V) (s e : V) (hQs : Q s = 0)
    (hse : QuadraticMap.polarBilin Q s e = 0) :
    (orthEichler Q s e hQs hse).toEquiv ∈ SOV K V Q := by
  let E := orthEichler Q s e hQs hse
  have hss : QuadraticMap.polarBilin Q s s = 0 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hQs, smul_zero]
  have hes : QuadraticMap.polarBilin Q e s = 0 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hse
  have hdet : LinearMap.det (E : V →ₗ[K] V) = 1 :=
    det_eq_one_of_unipotent_two_step (E : V →ₗ[K] V) s e
      (by change s + (QuadraticMap.polarBilin Q s e - Q e * QuadraticMap.polarBilin Q s s) • s -
            QuadraticMap.polarBilin Q s s • e = s; simp [hss, hse])
      ⟨QuadraticMap.polarBilin Q e e, by
        change e + (QuadraticMap.polarBilin Q e e - Q e * QuadraticMap.polarBilin Q e s) • s -
          QuadraticMap.polarBilin Q e s • e = e + QuadraticMap.polarBilin Q e e • s; simp [hes]⟩
      (fun x => ⟨QuadraticMap.polarBilin Q x e - Q e * QuadraticMap.polarBilin Q x s,
        -QuadraticMap.polarBilin Q x s, by
        change x + (QuadraticMap.polarBilin Q x e - Q e * QuadraticMap.polarBilin Q x s) • s -
          QuadraticMap.polarBilin Q x s • e = _
        rw [neg_smul, sub_eq_add_neg]⟩)
  exact ⟨⟨E, rfl, orthEichler_preserves_Q Q s e hQs hse⟩,
    ⟨E, Units.ext (by rw [LinearEquiv.coe_det]; exact hdet), rfl⟩⟩

/-- Every orthogonal Eichler transformation lies in `OmegaV K V Q` (both char 2 and odd char). -/
theorem orthEichler_mem_OmegaV (hPrimLit : PrimitiveLiterature) {p e d : ℕ} [Fact p.Prime]
    (he : 1 ≤ e) (hd5 : 5 ≤ d)
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (s v : Fin d → GaloisField p e) (hQs : Q s = 0)
    (hsv : QuadraticMap.polarBilin Q s v = 0) :
    (orthEichler Q s v hQs hsv).toEquiv ∈ OmegaV (GaloisField p e) (Fin d → GaloisField p e) Q := by
  classical
  let K := GaloisField p e
  let V := Fin d → K
  have htrans := hPrimLit.classicalPolarTrans.2 p e d Q he hd5 hQ
  by_cases hp2 : p = 2
  · have : CharP K 2 := hp2 ▸ (inferInstance : CharP (GaloisField p e) p)
    have h20 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    have hneg : ∀ a : K, -a = a := fun a => by
      have h1 : a + a = 0 := by rw [← two_mul, h20, zero_mul]
      exact neg_eq_of_add_eq_zero_left h1
    have hidx2 : ((OmegaV K V Q).subgroupOf (GOV K V Q)).index = 2 := (htrans.2.2.2.2.1 hp2).1
    have hmem_of_Qne : ∀ (w : V) (hsw : QuadraticMap.polarBilin Q s w = 0), Q w ≠ 0 →
        (orthEichler Q s w hQs hsw).toEquiv ∈ OmegaV K V Q := fun w hsw hQw => by
      let w₂ : V := w + Q w • s
      have hQw2 : Q w₂ = Q w := by
        simp only [w₂, QuadraticMap.map_add Q, QuadraticMap.map_smul Q, hQs, add_zero,
          ← QuadraticMap.polarBilin_apply_apply, map_smul, smul_eq_mul,
          show QuadraticMap.polarBilin Q w s = 0 from by
            rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hsw,
          mul_zero]
      obtain ⟨t₁, ht1GOV, ht1Om, ht1_eq⟩ := (htrans.2.2.2.2.1 hp2).2 w hQw
      obtain ⟨t₂, ht2GOV, ht2Om, ht2_eq⟩ := (htrans.2.2.2.2.1 hp2).2 w₂ (by rw [hQw2]; exact hQw)
      have hprod : t₂ * t₁ = (orthEichler Q s w hQs hsw).toEquiv := by
        have hBww : QuadraticMap.polarBilin Q w w = 0 := by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat, h20, zero_mul]
        have hBws : QuadraticMap.polarBilin Q w s = 0 := by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hsw
        apply Equiv.ext; intro x
        rw [Perm.mul_apply, ht2_eq, ht1_eq, hQw2]
        have hB_t1 : QuadraticMap.polarBilin Q (x + (QuadraticMap.polarBilin Q x w / Q w) • w) w₂ =
            QuadraticMap.polarBilin Q x w + Q w * QuadraticMap.polarBilin Q x s := by
          simp only [w₂, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            hBww, hBws, mul_zero, add_zero]
        rw [hB_t1]
        change x + (QuadraticMap.polarBilin Q x w / Q w) • w +
          ((QuadraticMap.polarBilin Q x w + Q w * QuadraticMap.polarBilin Q x s) / Q w) • (w + Q w • s) =
          x + (QuadraticMap.polarBilin Q x w - Q w * QuadraticMap.polarBilin Q x s) • s -
            QuadraticMap.polarBilin Q x s • w
        have hsc1 : QuadraticMap.polarBilin Q x w / Q w +
            (QuadraticMap.polarBilin Q x w + Q w * QuadraticMap.polarBilin Q x s) / Q w =
            -QuadraticMap.polarBilin Q x s := by
          rw [hneg (QuadraticMap.polarBilin Q x s)]
          field_simp [hQw]
          have h2x : QuadraticMap.polarBilin Q x w + QuadraticMap.polarBilin Q x w = 0 := by
            rw [← two_mul, h20, zero_mul]
          linear_combination h2x
        have hsc2 : (QuadraticMap.polarBilin Q x w + Q w * QuadraticMap.polarBilin Q x s) / Q w * Q w =
            QuadraticMap.polarBilin Q x w - Q w * QuadraticMap.polarBilin Q x s := by
          rw [div_mul_cancel₀ _ hQw, sub_eq_add_neg, hneg (Q w * QuadraticMap.polarBilin Q x s)]
        rw [smul_add, smul_smul, hsc2]
        have hcomb : x + (QuadraticMap.polarBilin Q x w / Q w) • w +
            (((QuadraticMap.polarBilin Q x w + Q w * QuadraticMap.polarBilin Q x s) / Q w) • w +
              (QuadraticMap.polarBilin Q x w - Q w * QuadraticMap.polarBilin Q x s) • s) =
            x + (QuadraticMap.polarBilin Q x w - Q w * QuadraticMap.polarBilin Q x s) • s +
              (QuadraticMap.polarBilin Q x w / Q w +
                (QuadraticMap.polarBilin Q x w + Q w * QuadraticMap.polarBilin Q x s) / Q w) • w := by
          rw [add_smul]; abel
        rw [hcomb, hsc1, neg_smul, ← sub_eq_add_neg]
      rw [← hprod]
      let N := (OmegaV K V Q).subgroupOf (GOV K V Q)
      have : N.Normal := Subgroup.normal_of_index_eq_two hidx2
      have hcardQ : Nat.card (GOV K V Q ⧸ N) = 2 := by
        rw [← Subgroup.index_eq_card, hidx2]
      let _ : Fintype (GOV K V Q ⧸ N) := Fintype.ofFinite _
      have hfc : Fintype.card (GOV K V Q ⧸ N) = 2 := by rw [← Nat.card_eq_fintype_card, hcardQ]
      have ha1 : QuotientGroup.mk (s := N) ⟨t₂, ht2GOV⟩ ≠ 1 := fun h =>
        ht2Om ((QuotientGroup.eq_one_iff (⟨t₂, ht2GOV⟩ : GOV K V Q)).1 h)
      have hb1 : QuotientGroup.mk (s := N) ⟨t₁, ht1GOV⟩ ≠ 1 := fun h =>
        ht1Om ((QuotientGroup.eq_one_iff (⟨t₁, ht1GOV⟩ : GOV K V Q)).1 h)
      have h2p : (QuotientGroup.mk (s := N) ⟨t₁, ht1GOV⟩) ^ 2 = 1 := by
        rw [← hfc]; exact pow_card_eq_one
      have heq : QuotientGroup.mk (s := N) ⟨t₂, ht2GOV⟩ = QuotientGroup.mk (s := N) ⟨t₁, ht1GOV⟩ := by
        by_contra hne
        have h3 : ({1, QuotientGroup.mk (s := N) ⟨t₂, ht2GOV⟩,
            QuotientGroup.mk (s := N) ⟨t₁, ht1GOV⟩} : Finset (GOV K V Q ⧸ N)).card ≤ 2 := by
          rw [← hfc]; exact Finset.card_le_univ _
        rw [Finset.card_insert_of_notMem (by simp [ha1.symm, hb1.symm]),
          Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton] at h3
        omega
      have h1 : QuotientGroup.mk (s := N) (⟨t₂, ht2GOV⟩ * ⟨t₁, ht1GOV⟩) = 1 := by
        change QuotientGroup.mk' N (⟨t₂, ht2GOV⟩ * ⟨t₁, ht1GOV⟩) = 1
        rw [(QuotientGroup.mk' N).map_mul]
        change QuotientGroup.mk (s := N) ⟨t₂, ht2GOV⟩ * QuotientGroup.mk (s := N) ⟨t₁, ht1GOV⟩ = 1
        rw [heq, ← sq]; exact h2p
      exact (QuotientGroup.eq_one_iff (⟨t₂, ht2GOV⟩ * ⟨t₁, ht1GOV⟩ : GOV K V Q)).1 h1
    by_cases hQv : Q v ≠ 0
    · exact hmem_of_Qne v hsv hQv
    · push Not at hQv
      -- Find `u ∈ s^⊥ ∩ v^⊥` with `Q u ≠ 0`; then `Q (v + u) = Q u ≠ 0` and `v = (v + u) + u`!
      let W : Submodule K V :=
        LinearMap.ker (QuadraticMap.polarBilin Q s) ⊓ LinearMap.ker (QuadraticMap.polarBilin Q v)
      have hWdim : d - 2 ≤ Module.finrank K W := by
        let φ : V →ₗ[K] (K × K) :=
          { toFun := fun x => (QuadraticMap.polarBilin Q s x, QuadraticMap.polarBilin Q v x)
            map_add' := fun _ _ => by simp
            map_smul' := fun _ _ => by simp }
        have hker : LinearMap.ker φ = W := by ext x; simp [φ, W, LinearMap.mem_ker]
        have hrk := LinearMap.finrank_range_add_finrank_ker φ
        have hrg : Module.finrank K (LinearMap.range φ) ≤ 2 :=
          (Submodule.finrank_le _).trans (by simp [Module.finrank_prod, Module.finrank_self])
        rw [hker, Module.finrank_fin_fun] at hrk; omega
      have hex_u : ∃ u ∈ W, Q u ≠ 0 := by
        by_contra hall; push Not at hall
        have hB0 : ∀ x ∈ W, ∀ y ∈ W, QuadraticMap.polarBilin Q x y = 0 := fun x hx y hy => by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hall x hx, hall y hy,
            hall (x + y) (W.add_mem hx hy)]; ring
        -- `W ⊆ W^⊥`, so `2 * dim W ≤ d`, contradicting `dim W ≥ d - 2` and `d ≥ 5`!
        let _ : Fintype K := Fintype.ofFinite K
        let ev : V →ₗ[K] (Fin (Module.finrank K W) → K) :=
          { toFun := fun x i => QuadraticMap.polarBilin Q ((Module.finBasis K W) i).1 x
            map_add' := fun _ _ => funext fun _ => map_add _ _ _
            map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
        have hWle : W ≤ LinearMap.ker ev := fun x hx => funext fun i =>
          hB0 ((Module.finBasis K W) i).1 ((Module.finBasis K W) i).2 x hx
        have hker_le : Module.finrank K (LinearMap.ker ev) ≤ d - Module.finrank K W := by
          let ψ : V →ₗ[K] (V →ₗ[K] K) := QuadraticMap.polarBilin Q
          have hψ_inj : Function.Injective ψ := fun x y hxy => sub_eq_zero.1 (hQ.1 (x - y) fun z => by
            have := LinearMap.congr_fun hxy z; simp only [ψ, map_sub, LinearMap.sub_apply] at this ⊢; exact sub_eq_zero.2 this)
          have hψ_surj : Function.Surjective ψ := by
            have hrk := LinearMap.finrank_range_add_finrank_ker ψ
            rw [LinearMap.ker_eq_bot.2 hψ_inj, finrank_bot, add_zero] at hrk
            exact LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (by rw [hrk, Subspace.dual_finrank_eq]))
          have hev_surj : Function.Surjective ev := fun f => by
            let g : W →ₗ[K] K := (Module.finBasis K W).constr K f
            obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
            let gExt : V →ₗ[K] K := (g.comp (LinearMap.fst K W W')).comp (Submodule.prodEquivOfIsCompl W W' hW').symm.toLinearMap
            obtain ⟨x, hx⟩ := hψ_surj gExt
            refine ⟨x, funext fun i => ?_⟩
            have h1 := LinearMap.congr_fun hx ((Module.finBasis K W) i).1
            have h2 : gExt ((Module.finBasis K W) i).1 = f i := by
              change g ((Submodule.prodEquivOfIsCompl W W' hW').symm ((Module.finBasis K W) i).1).1 = f i
              have hpair : (Submodule.prodEquivOfIsCompl W W' hW') ((Module.finBasis K W) i, 0) = ((Module.finBasis K W) i).1 := by
                simp
              rw [← hpair, LinearEquiv.symm_apply_apply]; simp [g]
            have hcomm : QuadraticMap.polarBilin Q ((Module.finBasis K W) i).1 x =
                QuadraticMap.polarBilin Q x ((Module.finBasis K W) i).1 := by
              rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
            change QuadraticMap.polarBilin Q ((Module.finBasis K W) i).1 x = f i
            rw [hcomm]; exact h1.trans h2
          have hrk := LinearMap.finrank_range_add_finrank_ker ev
          rw [LinearMap.range_eq_top.2 hev_surj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrk
          omega
        have hle2 := (Submodule.finrank_mono hWle).trans hker_le
        omega
      obtain ⟨u, huW, hQu⟩ := hex_u
      have hsu : QuadraticMap.polarBilin Q s u = 0 := huW.1
      have hvu : QuadraticMap.polarBilin Q v u = 0 := huW.2
      have hQvu : Q (v + u) ≠ 0 := by
        rw [QuadraticMap.map_add Q, hQv, zero_add, ← QuadraticMap.polarBilin_apply_apply, hvu, add_zero]
        exact hQu
      have hv_eq : (v + u) + u = v := by
        funext i; change (v i + u i) + u i = v i
        have hu0 : u i + u i = 0 := by rw [← two_mul, h20, zero_mul]
        linear_combination hu0
      have hcomp := orthEichler_comp Q s (v + u) u hQs (by rw [map_add, hsv, hsu, add_zero]) hsu
      have hmem1 := hmem_of_Qne (v + u) (by rw [map_add, hsv, hsu, add_zero]) hQvu
      have hmem2 := hmem_of_Qne u hsu hQu
      have hprod_mem : (orthEichler Q s ((v + u) + u) hQs
          (by rw [map_add, map_add, hsv, hsu, add_zero, add_zero])).toEquiv ∈ OmegaV K V Q := by
        rw [← hcomp]; exact (OmegaV K V Q).mul_mem hmem1 hmem2
      have heq_e : (orthEichler Q s v hQs hsv).toEquiv =
          (orthEichler Q s ((v + u) + u) hQs (by rw [map_add, map_add, hsv, hsu, add_zero, add_zero])).toEquiv := by
        apply Equiv.ext; intro x
        change x + (QuadraticMap.polarBilin Q x v - Q v * QuadraticMap.polarBilin Q x s) • s -
          QuadraticMap.polarBilin Q x s • v =
          x + (QuadraticMap.polarBilin Q x ((v + u) + u) - Q ((v + u) + u) * QuadraticMap.polarBilin Q x s) • s -
          QuadraticMap.polarBilin Q x s • ((v + u) + u)
        simp only [hv_eq]
      rw [heq_e]; exact hprod_mem
  · -- Odd char: `E_{s, v} = (E_{s, (2⁻¹) • v})^2` with `[SOV : OmegaV] = 2`!
    have h2ne : (2 : K) ≠ 0 := by
      intro h20; have hdvd := (CharP.cast_eq_zero_iff K p 2).1 (by simpa using h20)
      rcases (Nat.dvd_prime Nat.prime_two).1 hdvd with h1 | h2'
      · exact (Fact.out : p.Prime).ne_one h1
      · exact hp2 h2'
    let w : V := (2 : K)⁻¹ • v
    have hsw : QuadraticMap.polarBilin Q s w = 0 := by simp [w, hsv]
    have hww : w + w = v := by rw [← two_smul K w, smul_smul, mul_inv_cancel₀ h2ne, one_smul]
    have hsq : (orthEichler Q s w hQs hsw).toEquiv * (orthEichler Q s w hQs hsw).toEquiv =
        (orthEichler Q s v hQs hsv).toEquiv := by
      rw [orthEichler_comp Q s w w hQs hsw hsw]
      apply Equiv.ext; intro x
      change x + (QuadraticMap.polarBilin Q x (w + w) - Q (w + w) * QuadraticMap.polarBilin Q x s) • s -
        QuadraticMap.polarBilin Q x s • (w + w) =
        x + (QuadraticMap.polarBilin Q x v - Q v * QuadraticMap.polarBilin Q x s) • s -
        QuadraticMap.polarBilin Q x s • v
      simp only [hww]
    have hwSOV : (orthEichler Q s w hQs hsw).toEquiv ∈ SOV K V Q := orthEichler_mem_SOV Q s w hQs hsw
    have hidx2 : ((OmegaV K V Q).subgroupOf (SOV K V Q)).index = 2 := (htrans.2.2.2.2.2 hp2).2.1
    rw [← hsq]
    let N := (OmegaV K V Q).subgroupOf (SOV K V Q)
    have : N.Normal := Subgroup.normal_of_index_eq_two hidx2
    have hcardQ : Nat.card (SOV K V Q ⧸ N) = 2 := by rw [← Subgroup.index_eq_card, hidx2]
    let _ : Fintype (SOV K V Q ⧸ N) := Fintype.ofFinite _
    have hfc : Fintype.card (SOV K V Q ⧸ N) = 2 := by rw [← Nat.card_eq_fintype_card, hcardQ]
    have h2pow : QuotientGroup.mk (s := N) (⟨(orthEichler Q s w hQs hsw).toEquiv, hwSOV⟩ *
        ⟨(orthEichler Q s w hQs hsw).toEquiv, hwSOV⟩) = 1 := by
      change QuotientGroup.mk' N (⟨(orthEichler Q s w hQs hsw).toEquiv, hwSOV⟩ *
        ⟨(orthEichler Q s w hQs hsw).toEquiv, hwSOV⟩) = 1
      rw [(QuotientGroup.mk' N).map_mul, ← sq, ← hfc]; exact pow_card_eq_one
    exact (QuotientGroup.eq_one_iff (⟨(orthEichler Q s w hQs hsw).toEquiv, hwSOV⟩ *
        ⟨(orthEichler Q s w hQs hsw).toEquiv, hwSOV⟩ : SOV K V Q)).1 h2pow

theorem orthEichler_apply_perp {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (s e : V) (hQs : Q s = 0)
    (hse : QuadraticMap.polarBilin Q s e = 0) {w : V} (hws : QuadraticMap.polarBilin Q w s = 0) :
    orthEichler Q s e hQs hse w = w + QuadraticMap.polarBilin Q w e • s := by
  change w + (QuadraticMap.polarBilin Q w e - Q e * QuadraticMap.polarBilin Q w s) • s -
    QuadraticMap.polarBilin Q w s • e = w + QuadraticMap.polarBilin Q w e • s
  rw [hws, mul_zero, sub_zero, zero_smul, sub_zero]

end G4Eichler

end GaloisGroups.E2E.Primitive
