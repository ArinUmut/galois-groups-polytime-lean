import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Unitary norm semi-invariants

`GaloisGroups.E2E.Primitive.PaperCore.AffineKernels.UnitaryNormSemiInv`

This module formalizes the corrected unitary determinant separator of
`research/paper_m8/app_affine.tex` (`af:mellin`, the corrected `Lem F.17`) together with the
items `V5 C-03` and `V5 C-07` of `research/paper_m8/ADVERSARIAL_REVIEW_V5_EXTERNAL.md`.

The unitary space is modelled axiomatically: a structure `HermitianSpace F A` carries a
conjugation `σ : F ≃+* F` of order two and a sesquilinear, conjugate-symmetric form
`h : A → A → F`.  The Hermitian norm of a vector is `h v v`, and it is fixed by `σ`.

The separator runs on the *normalized sphere* `S_norm = {v : h v v = 1}` rather than on
isotropic points.  A vector of norm `1` can only be scaled by `c` with `c * σ c = 1`, i.e. by
`c ∈ C = μ_{q₀+1}` when `σ` is the `q₀`-Frobenius; isotropic vectors, by contrast, allow every
scalar.  This is the isotropic-vector correction of `V5 C-03`: the transport scalar `c_v` of a
normalized representative is guaranteed to lie in `C`.

## Main results

* `HermitianSpace.norm_smul`: `h (c • v) (c • v) = c * σ c * h v v`.
* `smul_eq_one_of_smul_eq_self`: a nonzero vector is scaled only by `1`.
* `HermitianSpace.normOne`: the scalars `C = {c : Fˣ | c * σ c = 1}` form a subgroup.
* `HermitianSpace.normOne_smul_mem`: `C` preserves the normalized sphere `S_norm`.
* `HermitianSpace.normOne_of_norm_smul_eq`: **`V5 C-03`**.  If `h (c • v) (c • v) = h v v` and
  `h v v ≠ 0`, then `c * σ c = 1`; in particular every transport scalar between normalized
  vectors lies in `C`.
* `HermitianSpace.isotropic_no_constraint`: for an isotropic vector the norm equation holds for
  every scalar, so it constrains nothing.
* `HermitianSpace.UnitaryGroup`: the isometry group, and `UnitaryGroup_mapsTo_S_norm`: it
  permutes `S_norm`.
* `HermitianSpace.SimilitudeGroup`: the similitude group with a multiplier `μ`, and
  `similitude_image_levelSet`: `g` maps the level set `Y_d = {v : h v v = d}` onto
  `Y_{μ d}`; hence `stabilizer_levelSet_one`: `g` stabilizes `Y₁` exactly when `μ = 1`
  (given `Y₁` nonempty), so `Stab_{CGU}(Y₁) = GU`.
* `prodInv`, `prodInv_smul`, `prodInv_mulVec_diagonal`, `prodInv_mulVec_smul_of_det_one`: the
  semi-invariance law `F_θ (g · v) = θ (det g) * F_θ v` of `F_θ = ∏_i f_i`, first for diagonal
  `g = diag d` (exact), then for `g = c • u` with `det u = 1` and `u` preserving `F_θ`.

## References

* `research/paper_m8/app_affine.tex`, `af:mellin`, `af:inv-polar`.
* `research/paper_m8/ADVERSARIAL_REVIEW_V5_EXTERNAL.md`, items `C-03`, `C-07`.
-/

noncomputable section

namespace GaloisGroups.E2E.Primitive.PaperCore.AffineKernels

open Finset
open scoped BigOperators

/-- A nonzero vector is scaled only by `1`. -/
theorem smul_eq_one_of_smul_eq_self {F A : Type*} [Field F] [AddCommGroup A] [Module F A]
    {c : F} {v : A} (hv : v ≠ 0) (h : c • v = v) : c = 1 := by
  by_contra hc
  have hne : c - 1 ≠ 0 := sub_ne_zero.mpr hc
  have hzero : (c - 1) • v = 0 := by rw [sub_smul, one_smul, h, sub_self]
  have hcast : v = ((c - 1)⁻¹ * (c - 1)) • v := by rw [inv_mul_cancel₀ hne, one_smul]
  rw [mul_smul, hzero, smul_zero] at hcast
  exact hv hcast

/-! ## 1. Hermitian spaces -/

/-- A Hermitian space: a module `A` over a field `F` with a conjugation `σ` of order two and a
sesquilinear, conjugate-symmetric form `h`.  The Hermitian norm is `h v v`. -/
structure HermitianSpace (F A : Type*) [Field F] [AddCommGroup A] [Module F A] where
  /-- The conjugation of the coefficient field. -/
  σ : F ≃+* F
  /-- The conjugation has order two. -/
  σ_invol : ∀ x, σ (σ x) = x
  /-- The Hermitian form. -/
  h : A → A → F
  /-- Additivity in the first argument. -/
  h_add_left : ∀ v w u, h (v + w) u = h v u + h w u
  /-- Semi-linearity in the first argument. -/
  h_smul_left : ∀ (c : F) v w, h (c • v) w = c * h v w
  /-- Conjugate symmetry. -/
  h_conj_symm : ∀ v w, h v w = σ (h w v)

namespace HermitianSpace

variable {F A : Type*} [Field F] [AddCommGroup A] [Module F A] (H : HermitianSpace F A)

theorem h_smul_right (c : F) (v w : A) : H.h v (c • w) = H.σ c * H.h v w := by
  calc H.h v (c • w) = H.σ (H.h (c • w) v) := H.h_conj_symm v (c • w)
    _ = H.σ (c * H.h w v) := by rw [H.h_smul_left]
    _ = H.σ c * H.σ (H.h w v) := map_mul H.σ c (H.h w v)
    _ = H.σ c * H.h v w := by rw [← H.h_conj_symm]

theorem h_zero_left (v : A) : H.h 0 v = 0 := by
  simpa using H.h_smul_left (0 : F) (0 : A) v

theorem h_zero_right (v : A) : H.h v 0 = 0 := by
  rw [H.h_conj_symm, H.h_zero_left, map_zero]

/-- The Hermitian norm is fixed by the conjugation. -/
theorem norm_fixed (v : A) : H.σ (H.h v v) = H.h v v :=
  (H.h_conj_symm v v).symm

/-- The norm of a scaled vector: `h (c • v) (c • v) = c * σ c * h v v`. -/
theorem norm_smul (c : F) (v : A) : H.h (c • v) (c • v) = c * H.σ c * H.h v v := by
  rw [H.h_smul_left, H.h_smul_right, mul_assoc]

/-! ## 2. The normalized sphere, the norm-one scalars and free scalar action -/

/-- The scalars of norm one, `C = {c : Fˣ | c * σ c = 1}` (for the `q₀`-Frobenius this is
`μ_{q₀+1}`). -/
def normOne : Subgroup Fˣ where
  carrier := {c | (c : F) * H.σ (c : F) = 1}
  one_mem' := by
    show ((1 : Fˣ) : F) * H.σ ((1 : Fˣ) : F) = 1
    simp
  mul_mem' := by
    intro a b ha hb
    change (a : F) * (b : F) * H.σ ((a : F) * (b : F)) = 1
    rw [map_mul]
    calc (a : F) * (b : F) * (H.σ (a : F) * H.σ (b : F))
        = ((a : F) * H.σ (a : F)) * ((b : F) * H.σ (b : F)) := by ring
      _ = 1 := by rw [ha, hb, one_mul]
  inv_mem' := by
    intro a ha
    have ha0 : (a : F) ≠ 0 := Units.ne_zero a
    have hσ : H.σ (a : F) = ((a : F))⁻¹ := by
      calc H.σ (a : F) = 1 * H.σ (a : F) := (one_mul _).symm
        _ = ((a : F)⁻¹ * (a : F)) * H.σ (a : F) := by rw [inv_mul_cancel₀ ha0]
        _ = (a : F)⁻¹ * ((a : F) * H.σ (a : F)) := by ring
        _ = (a : F)⁻¹ * 1 := by rw [ha]
        _ = (a : F)⁻¹ := mul_one _
    change ((a⁻¹ : Fˣ) : F) * H.σ (((a⁻¹ : Fˣ) : F)) = 1
    rw [Units.val_inv_eq_inv_val, map_inv₀, hσ, inv_inv]
    exact inv_mul_cancel₀ ha0

theorem mem_normOne_iff {c : Fˣ} : c ∈ H.normOne ↔ (c : F) * H.σ (c : F) = 1 :=
  Iff.rfl

/-- The normalized sphere `S_norm = {v : h v v = 1}`. -/
def S_norm : Set A := {v | H.h v v = 1}

@[simp]
theorem mem_S_norm {v : A} : v ∈ H.S_norm ↔ H.h v v = 1 :=
  Iff.rfl

/-- The norm-one scalars preserve the normalized sphere. -/
theorem normOne_smul_mem {c : Fˣ} (hc : c ∈ H.normOne) {v : A} (hv : v ∈ H.S_norm) :
    (c : F) • v ∈ H.S_norm := by
  rw [mem_S_norm] at hv ⊢
  rw [H.norm_smul, hv, mul_one]
  exact hc

/-! ## 3. The isotropic-vector correction (`V5 C-03`) -/

/-- **`V5 C-03`**: a scalar transporting a vector of nonzero norm to another vector of the same
norm has norm one.  For `h v v = 1` and `h (c • v) (c • v) = 1` this gives `c ∈ C`. -/
theorem normOne_of_norm_smul_eq {c : F} {v : A} (h : H.h (c • v) (c • v) = H.h v v)
    (hv : H.h v v ≠ 0) : c * H.σ c = 1 := by
  rw [H.norm_smul] at h
  exact mul_right_cancel₀ hv (by rw [h, one_mul])

/-- Between two normalized vectors the transport scalar always lies in `C`. -/
theorem normOne_of_norm_smul_eq_one {c : F} {v v' : A} (hv' : H.h v' v' = 1)
    (h : H.h (c • v') (c • v') = 1) : c * H.σ c = 1 :=
  H.normOne_of_norm_smul_eq (by rw [h, hv']) (by rw [hv']; exact one_ne_zero)

/-- For an isotropic vector the norm equation carries no information: every scalar satisfies it. -/
theorem isotropic_no_constraint {v : A} (hv : H.h v v = 0) (c : F) :
    H.h (c • v) (c • v) = H.h v v := by
  rw [H.norm_smul, hv, mul_zero]

/-- If the field contains a scalar of norm different from one, then on an isotropic vector the
norm equation is satisfied by a scalar outside `C`, unlike on a normalized vector. -/
theorem exists_norm_smul_eq_of_isotropic {v : A} (hv : H.h v v = 0)
    (hne : ∃ c : F, c * H.σ c ≠ 1) :
    ∃ c : F, c * H.σ c ≠ 1 ∧ H.h (c • v) (c • v) = H.h v v := by
  obtain ⟨c, hc⟩ := hne
  exact ⟨c, hc, H.isotropic_no_constraint hv c⟩

/-- The norm-one scalars act freely on the nonzero vectors, hence on the normalized sphere. -/
theorem normOne_smul_free {c : Fˣ} {v : A} (hv : v ≠ 0) (h : (c : F) • v = v) : c = 1 := by
  have hc : (c : F) = 1 := smul_eq_one_of_smul_eq_self hv h
  exact Units.ext hc

/-! ## 4. Unitary group, similitude group and level sets -/

/-- The unitary group: the linear isometries of `(A, h)`. -/
def UnitaryGroup : Subgroup (A ≃ₗ[F] A) where
  carrier := {g | ∀ v w, H.h (g v) (g w) = H.h v w}
  one_mem' := by
    intro v w
    simp
  mul_mem' := by
    intro g g' hg hg' v w
    change H.h (g (g' v)) (g (g' w)) = H.h v w
    rw [hg, hg']
  inv_mem' := by
    intro g hg v w
    have h := hg (g.symm v) (g.symm w)
    rw [g.apply_symm_apply, g.apply_symm_apply] at h
    exact h.symm

/-- The unitary group preserves the normalized sphere. -/
theorem UnitaryGroup_mapsTo_S_norm {g : A ≃ₗ[F] A} (hg : g ∈ H.UnitaryGroup) :
    Set.MapsTo g H.S_norm H.S_norm := by
  intro v hv
  rw [mem_S_norm] at hv ⊢
  rw [hg]
  exact hv

/-- The unitary group acts bijectively on the normalized sphere. -/
theorem UnitaryGroup_image_S_norm {g : A ≃ₗ[F] A} (hg : g ∈ H.UnitaryGroup) :
    g '' H.S_norm = H.S_norm := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    exact H.UnitaryGroup_mapsTo_S_norm hg hu
  · intro v hv
    have hg' : g.symm ∈ H.UnitaryGroup := H.UnitaryGroup.inv_mem hg
    exact ⟨g.symm v, H.UnitaryGroup_mapsTo_S_norm hg' hv, g.apply_symm_apply v⟩

/-- The similitude group: linear maps scaling `h` by a nonzero multiplier `μ`. -/
def SimilitudeGroup : Subgroup (A ≃ₗ[F] A) where
  carrier := {g | ∃ μ : F, μ ≠ 0 ∧ ∀ v w, H.h (g v) (g w) = μ * H.h v w}
  one_mem' := by
    refine ⟨1, one_ne_zero, ?_⟩
    intro v w
    simp
  mul_mem' := by
    intro g g' hg hg'
    obtain ⟨μ, hμ0, hμ⟩ := hg
    obtain ⟨μ', hμ'0, hμ'⟩ := hg'
    refine ⟨μ * μ', mul_ne_zero hμ0 hμ'0, ?_⟩
    intro v w
    change H.h (g (g' v)) (g (g' w)) = μ * μ' * H.h v w
    rw [hμ, hμ', mul_assoc]
  inv_mem' := by
    intro g hg
    obtain ⟨μ, hμ0, hμ⟩ := hg
    refine ⟨μ⁻¹, inv_ne_zero hμ0, ?_⟩
    intro v w
    have h := hμ (g.symm v) (g.symm w)
    rw [g.apply_symm_apply, g.apply_symm_apply] at h
    change H.h (g.symm v) (g.symm w) = μ⁻¹ * H.h v w
    rw [h, ← mul_assoc, inv_mul_cancel₀ hμ0, one_mul]

/-- Every isometry is a similitude with multiplier one. -/
theorem UnitaryGroup_le_SimilitudeGroup : H.UnitaryGroup ≤ H.SimilitudeGroup := by
  intro g hg
  refine ⟨1, one_ne_zero, fun v w => ?_⟩
  rw [one_mul]
  exact hg v w

/-- A similitude maps the level set `Y_d = {v : h v v = d}` onto `Y_{μ d}`. -/
theorem similitude_image_levelSet {g : A ≃ₗ[F] A} {μ : F} (hμ0 : μ ≠ 0)
    (hμ : ∀ v w, H.h (g v) (g w) = μ * H.h v w) (d : F) :
    g '' {v : A | H.h v v = d} = {v : A | H.h v v = μ * d} := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    change H.h (g u) (g u) = μ * d
    rw [hμ, hu]
  · intro hv
    refine ⟨g.symm v, ?_, g.apply_symm_apply v⟩
    change H.h (g.symm v) (g.symm v) = d
    have h := hμ (g.symm v) (g.symm v)
    rw [g.apply_symm_apply] at h
    change H.h v v = μ * d at hv
    rw [h] at hv
    exact mul_left_cancel₀ hμ0 hv

/-- Two level sets of the norm agree exactly when their values agree, provided one of them is
nonempty. -/
theorem levelSet_eq_iff (d a : F) (hd : ∃ v : A, H.h v v = d) :
    {v : A | H.h v v = a} = {v : A | H.h v v = d} ↔ a = d := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := hd
    have hva : H.h v v = a := by
      have hm : v ∈ ({v : A | H.h v v = a} : Set A) := by rw [h]; exact hv
      exact hm
    rw [← hva, hv]
  · rintro rfl
    rfl

/-- **`V5 C-07` (unitary part)**: a similitude stabilizes `Y₁ = {v : h v v = 1}` exactly when its
multiplier is one, i.e. when it is an isometry. -/
theorem stabilizer_levelSet_one {g : A ≃ₗ[F] A} {μ : F} (hμ0 : μ ≠ 0)
    (hμ : ∀ v w, H.h (g v) (g w) = μ * H.h v w) (hd : ∃ v : A, H.h v v = 1) :
    g '' {v : A | H.h v v = 1} = {v : A | H.h v v = 1} ↔ μ = 1 := by
  rw [H.similitude_image_levelSet hμ0 hμ, H.levelSet_eq_iff 1 (μ * 1) hd, mul_one]

/-- A central scalar `c • 1` is a similitude with multiplier `c * σ c`. -/
theorem scalar_isSimilitude (c : F) (hc : c ≠ 0) :
    ∀ v w, H.h (c • v) (c • w) = c * H.σ c * H.h v w := by
  intro v w
  rw [H.h_smul_left, H.h_smul_right, mul_assoc]

/-- The level set `Y_d = {v : h v v = d}` is transported by a scalar to
`Y_{c * σ c * d}`. -/
theorem scalar_image_levelSet (c d : F) (hc : c ≠ 0) :
    (fun v : A => c • v) '' {v : A | H.h v v = d} =
      {v : A | H.h v v = c * H.σ c * d} := by
  have hσc : H.σ c ≠ 0 := (map_ne_zero H.σ).mpr hc
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    change H.h (c • v) (c • v) = c * H.σ c * d
    rw [H.norm_smul, hv]
  · intro hw
    refine ⟨c⁻¹ • w, ?_, ?_⟩
    · change H.h (c⁻¹ • w) (c⁻¹ • w) = d
      rw [H.norm_smul, hw]
      simp only [one_div, map_inv₀]
      field_simp
    · show c • (c⁻¹ • w) = w
      rw [smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- **`V5 C-07` (scalar part)**: the central scalar `c • 1` stabilizes `Y₁` exactly when
`c * σ c = 1`, i.e. `c^(q₀+1) = 1` for the `q₀`-Frobenius. -/
theorem scalar_stabilizer_levelSet_one {c : F} (hc : c ≠ 0) (hd : ∃ v : A, H.h v v = 1) :
    (fun v : A => c • v) '' {v : A | H.h v v = 1} = {v : A | H.h v v = 1} ↔ c * H.σ c = 1 := by
  rw [H.scalar_image_levelSet c 1 hc, H.levelSet_eq_iff 1 (c * H.σ c * 1) hd, mul_one]

/-! ## 5. Semi-invariant transformation law -/

section SemiInvariant

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Type*} [CommMonoid M]

/-- A product invariant `F_θ = ∏_i f_i` on `ι → F`. -/
def prodInv (θ : F →* M) (f : ι → F → M) (v : ι → F) : M :=
  ∏ i, f i (v i)

/-- The factors are `θ`-equivariant, hence `F_θ` is `θ`-equivariant for scalar multiplication. -/
theorem prodInv_smul (θ : F →* M) {f : ι → F → M}
    (hf : ∀ i c x, f i (c * x) = θ c * f i x) (c : F) (v : ι → F) :
    prodInv θ f (c • v) = θ c ^ Fintype.card ι * prodInv θ f v := by
  simp only [prodInv, Pi.smul_apply, smul_eq_mul, hf]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

/-- **The diagonal case, exactly**: for `g = diag d` the semi-invariance weight is
`θ (det g) = θ (∏_i d i)`. -/
theorem prodInv_mulVec_diagonal (θ : F →* M) {f : ι → F → M}
    (hf : ∀ i c x, f i (c * x) = θ c * f i x) (d v : ι → F) :
    prodInv θ f ((Matrix.diagonal d).mulVec v) =
      θ (Matrix.det (Matrix.diagonal d)) * prodInv θ f v := by
  have hdv : (Matrix.diagonal d).mulVec v = d * v := by
    funext i
    rw [Matrix.mulVec_diagonal, Pi.mul_apply]
  rw [hdv, Matrix.det_diagonal, map_prod]
  simp only [prodInv, Pi.mul_apply, hf, Finset.prod_mul_distrib]

/-- **The general case**: if `g = c • u` with `det u = 1` and `u` preserving `F_θ`, then
`F_θ (g · v) = θ (det g) * F_θ v`.  This is the semi-invariance law for a similitude
decomposed into a scalar and a determinant-one isometry (the role of `SU` in the paper). -/
theorem prodInv_mulVec_smul_of_det_one (θ : F →* M) {f : ι → F → M}
    (hf : ∀ i c x, f i (c * x) = θ c * f i x)
    {u : Matrix ι ι F} (hu_det : u.det = 1)
    (hu : ∀ v : ι → F, prodInv θ f (u.mulVec v) = prodInv θ f v) (c : F) (v : ι → F) :
    prodInv θ f ((c • u).mulVec v) = θ ((c • u).det) * prodInv θ f v := by
  rw [Matrix.smul_mulVec, prodInv_smul θ hf, hu, Matrix.det_smul, hu_det, mul_one, map_pow]

end SemiInvariant

end HermitianSpace

end GaloisGroups.E2E.Primitive.PaperCore.AffineKernels
