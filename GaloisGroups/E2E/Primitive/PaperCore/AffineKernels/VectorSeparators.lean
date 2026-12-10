import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Vandermonde
import GaloisGroups.E2E.Primitive.PaperCore.AffineKernels.UnitaryNormSemiInv
import Mathlib.Tactic

/-!
# Vector-level separators for classical linear groups

`GaloisGroups.E2E.Primitive.PaperCore.AffineKernels.VectorSeparators`

This module formalizes the vector-level (not projective) separators of
`research/paper_m8/app_affine.tex` and `app_paaffine.tex` together with the items `V5 C-06`,
`V5 C-07` and `V5 M-07` of `research/paper_m8/ADVERSARIAL_REVIEW_V5_EXTERNAL.md`.

The common point is that a separator acting on projective points loses the kernel of the
quotient map.  Working on vectors keeps it: the determinant separates `GL_a(Q)` from
`SL_a(Q)` including every central scalar, the symplectic level sets `O_d = {(v,w) : B(v,w) = d}`
carry the similitude multiplier `μ(g)`, the Hermitian sphere `Y₁ = {v : h(v,v) = 1}` carries
the full scalar kernel `μ_{q₀+1}`, and the alternating Vandermonde product separates the
symmetric group from the alternating group exactly.

## Main results

* `sl_range_eq_ker_det`: `SL_a(Q)` is exactly the kernel of `det` on `GL_a(Q)`.
* `scalar_mem_range_toGL_iff`: a central scalar `λ • 1` lies in `SL_a(Q)` iff `λ ^ a = 1`.
* `two_scalar_not_mem_SL₃₅`: in `GL₃(F₅)` the central scalar `2 • 1` is not in `SL₃(F₅)`
  (`2³ = 8 ≠ 1` in `F₅`).
* `pairLevelSet`, `pairLevelSet_image`: the level set `O_d` of a bilinear form is transported by
  a similitude `g` to `O_{μ d}`; `pairLevelSet_image_eq_iff`: for `d ≠ 0` the stabilizer of
  `O_d` is exactly the kernel `μ = 1` of the multiplier.
* `sympForm2_smul`: the standard alternating form on `F²` has multiplier `c²` under `c • 1`.
* `two_smul_not_mem_pairLevelSet_stabilizer`: `z = 2 • 1` maps `O₁` to `O₄ ≠ O₁` in `F₅`
  (`μ(z) = 4 = 2²` and `4 ≠ 1`), so `z` is separated from `Sp₂(F₅)`.
* `scalar_stabilizer_S_norm`: the central scalars stabilizing `Y₁` are exactly
  `C = μ_{q₀+1}`.
* `stabilizer_similitude_S_norm`: inside the similitude group, the stabilizer of `Y₁` is the
  unitary group `GU_a(q₀)` of isometries.
* `altProduct`, `altProduct_comp`, `altProduct_permAct`: the Alternating Vandermonde product
  `Δ(z) = ∏_{i<j} (z_j - z_i)` transforms by `sgn τ`.
* `mem_stabilizer_altProduct_iff`: for pairwise distinct coordinates,
  `Stab_{S_c}(Δ) = A_c`.

## References

* `research/paper_m8/app_affine.tex`, `af:mellin`, `af:inv-polar`.
* `research/paper_m8/app_paaffine.tex`.
* `research/paper_m8/ADVERSARIAL_REVIEW_V5_EXTERNAL.md`, items `C-06`, `C-07`, `M-07`.
-/

noncomputable section

namespace GaloisGroups.E2E.Primitive.PaperCore.AffineKernels

open Finset
open scoped BigOperators

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ## 1. Vector-level `SL`: the determinant kernel and central scalars -/

section SpecialLinear

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- `SL_a(Q)` is exactly the kernel of the determinant on `GL_a(Q)` (vector level, no
projective quotient). -/
theorem sl_range_eq_ker_det :
    (Matrix.SpecialLinearGroup.toGL :
        Matrix.SpecialLinearGroup n R →* Matrix.GeneralLinearGroup n R).range =
      (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup n R →* Rˣ).ker :=
  Matrix.SpecialLinearGroup.range_toGL_eq_ker_det

/-- A central scalar `λ • 1` lies in `SL_a(Q)` exactly when `λ ^ a = 1`, the determinant of
the scalar matrix being `λ ^ a`. -/
theorem scalar_mem_range_toGL_iff (u : Rˣ) :
    Matrix.GeneralLinearGroup.scalar n u ∈
        (Matrix.SpecialLinearGroup.toGL :
          Matrix.SpecialLinearGroup n R →* Matrix.GeneralLinearGroup n R).range ↔
      u ^ Fintype.card n = 1 := by
  rw [sl_range_eq_ker_det, MonoidHom.mem_ker, Matrix.GeneralLinearGroup.det_scalar]

end SpecialLinear

/-! ## 2. An explicit separation instance in `SL₃(F₅)`

The scalar `2 • 1` has determinant `2³ = 8 ≠ 1` in `F₅`, so it lies outside `SL₃(F₅)` while
lying inside `GL₃(F₅)`: the vector-level determinant separator sees it, the projective one
does not. -/

section SLThreeFive

/-- The unit `2` of `F₅`. -/
def twoUnit : (ZMod 5)ˣ := Units.mk0 (2 : ZMod 5) (by decide)

theorem twoUnit_pow_three_ne_one : twoUnit ^ 3 ≠ 1 := by
  intro h
  have h' : (2 : ZMod 5) ^ 3 = 1 := by
    have := congrArg (fun x : (ZMod 5)ˣ => (x : ZMod 5)) h
    simpa [twoUnit] using this
  exact absurd h' (by decide)

/-- `2 • 1 ∉ SL₃(F₅)` inside `GL₃(F₅)`. -/
theorem two_scalar_not_mem_SL₃₅ :
    Matrix.GeneralLinearGroup.scalar (Fin 3) twoUnit ∉
      (Matrix.SpecialLinearGroup.toGL :
        Matrix.SpecialLinearGroup (Fin 3) (ZMod 5) →*
          Matrix.GeneralLinearGroup (Fin 3) (ZMod 5)).range := by
  rw [scalar_mem_range_toGL_iff]
  simpa using twoUnit_pow_three_ne_one

end SLThreeFive

/-! ## 3. Vector-level symplectic level sets `O_d = {(v,w) : B(v,w) = d}` -/

section Symplectic

variable {Q A : Type*} [Field Q] [AddCommGroup A] [Module Q A]

/-- The vector-level level set `O_d = {(v,w) : B v w = d}` of a bilinear form. -/
def pairLevelSet (B : A → A → Q) (d : Q) : Set (A × A) :=
  {p | B p.1 p.2 = d}

/-- A similitude `g` with multiplier `μ` transports `O_d` onto `O_{μ d}`. -/
theorem pairLevelSet_image {B : A → A → Q} {g : A ≃ₗ[Q] A} {μ : Q} (hμ0 : μ ≠ 0)
    (hμ : ∀ v w, B (g v) (g w) = μ * B v w) (d : Q) :
    (fun p : A × A => (g p.1, g p.2)) '' pairLevelSet B d = pairLevelSet B (μ * d) := by
  ext p
  constructor
  · rintro ⟨u, hu, rfl⟩
    change B (g u.1) (g u.2) = μ * d
    rw [hμ, hu]
  · intro hp
    change B p.1 p.2 = μ * d at hp
    refine ⟨(g.symm p.1, g.symm p.2), ?_, ?_⟩
    · change B (g.symm p.1) (g.symm p.2) = d
      have h := hμ (g.symm p.1) (g.symm p.2)
      rw [g.apply_symm_apply, g.apply_symm_apply] at h
      rw [h] at hp
      exact mul_left_cancel₀ hμ0 hp
    · simp

/-- Two level sets of a bilinear form agree exactly when their values agree, provided one of
them is nonempty. -/
theorem pairLevelSet_eq_iff {B : A → A → Q} (d a : Q)
    (hd : ∃ p : A × A, B p.1 p.2 = d) : pairLevelSet B a = pairLevelSet B d ↔ a = d := by
  constructor
  · rintro h
    obtain ⟨p, hp⟩ := hd
    have hpa : B p.1 p.2 = a := by
      have hm : p ∈ pairLevelSet B a := by rw [h]; exact hp
      exact hm
    rw [← hpa, hp]
  · rintro rfl
    rfl

/-- **`V5 C-07` (symplectic part)**: for `d ≠ 0` a similitude stabilizes `O_d` exactly when its
multiplier is `1`. -/
theorem pairLevelSet_image_eq_iff {B : A → A → Q} {g : A ≃ₗ[Q] A} {μ : Q} (hμ0 : μ ≠ 0)
    (hμ : ∀ v w, B (g v) (g w) = μ * B v w) {d : Q} (hd0 : d ≠ 0)
    (hd : ∃ p : A × A, B p.1 p.2 = d) :
    (fun p : A × A => (g p.1, g p.2)) '' pairLevelSet B d = pairLevelSet B d ↔ μ = 1 := by
  rw [pairLevelSet_image hμ0 hμ, pairLevelSet_eq_iff d (μ * d) hd]
  constructor
  · intro h
    exact mul_right_cancel₀ hd0 (by rwa [one_mul])
  · rintro rfl
    rw [one_mul]

end Symplectic

section SymplecticFormTwo

variable {R : Type*} [CommRing R]

/-- The standard alternating form on `R²`, `B v w = v₀ w₁ - v₁ w₀`. -/
def sympForm2 (v w : Fin 2 → R) : R :=
  v 0 * w 1 - v 1 * w 0

/-- The multiplier of `c • 1` for the standard alternating form is `c²`. -/
theorem sympForm2_smul (c : R) (v w : Fin 2 → R) :
    sympForm2 (c • v) (c • w) = c * c * sympForm2 v w := by
  simp only [sympForm2, Pi.smul_apply, smul_eq_mul]
  ring

end SymplecticFormTwo

section SpTwoFive

/-- The first basis vector of `F₅²`. -/
def e1 : Fin 2 → ZMod 5 := ![1, 0]

/-- The second basis vector of `F₅²`. -/
def e2 : Fin 2 → ZMod 5 := ![0, 1]

theorem sympForm2_e1_e2 : sympForm2 e1 e2 = 1 := by
  simp [sympForm2, e1, e2]

theorem sympForm2_two_smul_e1_e2 : sympForm2 ((2 : ZMod 5) • e1) ((2 : ZMod 5) • e2) = 4 := by
  rw [sympForm2_smul, sympForm2_e1_e2, mul_one]
  decide

theorem pairLevelSet_four_ne_one :
    pairLevelSet (sympForm2 (R := ZMod 5)) 4 ≠ pairLevelSet (sympForm2 (R := ZMod 5)) 1 := by
  intro h
  have hm : (e1, e2) ∈ pairLevelSet (sympForm2 (R := ZMod 5)) 1 := sympForm2_e1_e2
  rw [← h] at hm
  change sympForm2 (R := ZMod 5) e1 e2 = 4 at hm
  rw [sympForm2_e1_e2] at hm
  exact absurd hm (by decide)

/-- **`V5 C-07`**: `z = 2 • 1` does not stabilize `O₁` in `F₅²`, since it maps it to `O₄` and
`4 ≠ 1`. -/
theorem two_smul_not_mem_pairLevelSet_stabilizer :
    ¬ (fun p : (Fin 2 → ZMod 5) × (Fin 2 → ZMod 5) =>
          ((2 : ZMod 5) • p.1, (2 : ZMod 5) • p.2)) ''
        pairLevelSet (sympForm2 (R := ZMod 5)) 1 = pairLevelSet (sympForm2 (R := ZMod 5)) 1 := by
  intro h
  have hmem : (e1, e2) ∈ pairLevelSet (sympForm2 (R := ZMod 5)) 1 := sympForm2_e1_e2
  have himg : ((2 : ZMod 5) • e1, (2 : ZMod 5) • e2) ∈
      (fun p : (Fin 2 → ZMod 5) × (Fin 2 → ZMod 5) =>
          ((2 : ZMod 5) • p.1, (2 : ZMod 5) • p.2)) ''
        pairLevelSet (sympForm2 (R := ZMod 5)) 1 :=
    Set.mem_image_of_mem _ hmem
  rw [h] at himg
  change sympForm2 ((2 : ZMod 5) • e1) ((2 : ZMod 5) • e2) = 1 at himg
  rw [sympForm2_two_smul_e1_e2] at himg
  exact absurd himg (by decide)

end SpTwoFive

/-! ## 4. Vector-level `SU`: the Hermitian level set `Y₁ = {v : h(v,v) = 1}` -/

section Unitary

variable {F A : Type*} [Field F] [AddCommGroup A] [Module F A] (H : HermitianSpace F A)

/-- **`V5 C-07` (unitary scalar part)**: the subgroup of central scalars stabilizing `Y₁` is
exactly `C = μ_{q₀+1}`. -/
theorem scalar_stabilizer_S_norm (hd : ∃ v : A, H.h v v = 1) :
    {c : Fˣ | (fun v : A => (c : F) • v) '' H.S_norm = H.S_norm} = H.normOne := by
  ext c
  change ((fun v : A => (c : F) • v) '' {v : A | H.h v v = 1} = {v : A | H.h v v = 1}) ↔
    c ∈ H.normOne
  rw [H.scalar_stabilizer_levelSet_one (Units.ne_zero c) hd, H.mem_normOne_iff]

/-- **`V5 C-07` (unitary part)**: inside the similitude group `CGU_a(q₀)` the stabilizer of
`Y₁` is the unitary group `GU_a(q₀)` of isometries. -/
theorem stabilizer_similitude_S_norm (hd : ∃ v : A, H.h v v = 1) :
    {g : A ≃ₗ[F] A | g ∈ H.SimilitudeGroup ∧ g '' H.S_norm = H.S_norm} =
      H.UnitaryGroup := by
  ext g
  constructor
  · rintro ⟨⟨μ, hμ0, hμ⟩, hstab⟩
    have hμ1 : μ = 1 := (H.stabilizer_levelSet_one hμ0 hμ hd).mp hstab
    intro v w
    rw [hμ v w, hμ1, one_mul]
  · intro hg
    exact ⟨H.UnitaryGroup_le_SimilitudeGroup hg, H.UnitaryGroup_image_S_norm hg⟩

end Unitary

/-! ## 5. The alternating Vandermonde product `Δ(z) = ∏_{i<j} (z_j - z_i)` -/

section Vandermonde

variable {c : ℕ} {R : Type*} [CommRing R]

/-- The Alternating Vandermonde product `Δ(z) = ∏_{i<j} (z_j - z_i)` on `Fin c → R`. -/
def altProduct (z : Fin c → R) : R :=
  ∏ i : Fin c, ∏ j ∈ Finset.Ioi i, (z j - z i)

theorem altProduct_eq_det (z : Fin c → R) : altProduct z = (Matrix.vandermonde z).det := by
  rw [Matrix.det_vandermonde]
  rfl

/-- **`V5 C-06`**: `Δ(z ∘ τ) = sgn τ · Δ(z)`, with the sign read in the ring. -/
theorem altProduct_comp (z : Fin c → R) (τ : Equiv.Perm (Fin c)) :
    altProduct (z ∘ τ) = ((Equiv.Perm.sign τ : ℤ) : R) * altProduct z := by
  rw [altProduct_eq_det, altProduct_eq_det]
  have h : Matrix.vandermonde (z ∘ τ) = (Matrix.vandermonde z).submatrix τ id := rfl
  rw [h, Matrix.det_permute]

/-- The permutation action on tuples: `(τ • z) i = z (τ⁻¹ i)`. -/
def permAct (τ : Equiv.Perm (Fin c)) (z : Fin c → R) : Fin c → R :=
  z ∘ τ.symm

theorem altProduct_permAct (z : Fin c → R) (τ : Equiv.Perm (Fin c)) :
    altProduct (permAct τ z) = ((Equiv.Perm.sign τ : ℤ) : R) * altProduct z := by
  rw [permAct, altProduct_comp, Equiv.Perm.sign_symm]

theorem altProduct_ne_zero_of_injective [IsDomain R] {z : Fin c → R}
    (hz : Function.Injective z) : altProduct z ≠ 0 := by
  rw [altProduct_eq_det]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr hz

/-- **`V5 C-06`**: for pairwise distinct coordinates the stabilizer of `Δ` is the alternating
group `A_c`. -/
theorem mem_stabilizer_altProduct_iff {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {c : ℕ} {z : Fin c → R} (hz : Function.Injective z) (τ : Equiv.Perm (Fin c)) :
    (∀ w : Fin c → R, altProduct (permAct τ w) = altProduct w) ↔
      τ ∈ alternatingGroup (Fin c) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  constructor
  · intro h
    have hz0 : altProduct z ≠ 0 := altProduct_ne_zero_of_injective hz
    have hz' := h z
    rw [altProduct_permAct] at hz'
    have hsign : ((Equiv.Perm.sign τ : ℤ) : R) = 1 := by
      have h1 : ((Equiv.Perm.sign τ : ℤ) : R) * altProduct z = (1 : R) * altProduct z := by
        rw [hz', one_mul]
      exact mul_right_cancel₀ hz0 h1
    have hsign' : (Equiv.Perm.sign τ : ℤ) = 1 := by
      exact Int.cast_injective (α := R) (by simpa using hsign)
    exact Units.ext hsign'
  · intro h w
    rw [altProduct_permAct, h]
    simp

end Vandermonde

end GaloisGroups.E2E.Primitive.PaperCore.AffineKernels
