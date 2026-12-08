import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic
import GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.LeviIndex
import GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.DieudonneComm

/-!
# Mellin semi-invariants on the Levi complement

`GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.MellinSemiInv`

This module formalizes `sec_levi.tex` `def:mellin`, `def:p1m` and `lem:levi`
(`research/paper_m8/sec_levi.tex`) over the support of the line-product polynomial.

The paper's variables `X_P` are indexed by the points of `PG(d-1,q)` (linear) or by the
isotropic points `I` (unitary).  `F_θ` is a product of the linear forms
`L_{θ,v} = ∑_{λ ∈ C} θ(λ)⁻¹ X_{[e₀+λv]}` over the representatives `v ∈ R` of the lines in
`H_0`, and by `r1:lem-param` these lines have pairwise disjoint supports.  Only the points
`[e₀+λv]` on those lines occur in `F_θ`, so the support is canonically `R × C`; the variables
outside the support (`P_0` and the points of `H_0`) never enter `F_θ`, `P_1^{(m)}` or the
Levi/Frobenius transformation laws.  This module works on that support.

## Main results

* `linePoly` and `mellinPoly` are `L_{θ,v}` and `F_θ = ∏_v L_{θ,v}` of `def:mellin`.
* `mellinPoly_ne_zero`: `F_θ ≠ 0`, so `F_θ` can be cancelled; the paper proves this from
  `r1:lem-param`, here it is the evaluation `X_{(v,λ)} ↦ θ(λ)`, which gives
  `F_θ ↦ |C|^{|R|} ≠ 0`.
* `twistVar` is the permutation `(v,λ) ↦ (ρ v, f λ · c v)` of the support variables, with
  `f = id` for the Levi action (`leviVar`) and `f = φ^r` for the Frobenius twist (`frobVar`).
* `rename_twistVar_mellinPoly`: the master transformation law
  `F_θ ↦ (∏_v (θ ∘ f⁻¹)(c v)) · F_{θ ∘ f⁻¹}`; it contains `lem:levi`(a) (for `f = id`)
  and `lem:levi`(b) (for `f = φ^r`, with `θ^{p^{-r}} = θ ∘ φ^{-r}`).
* `mellinChar_mul_of_rename` / `exists_mellinCharHom`: the scalar `χ(u)` of a
  semi-invariance law is automatically a homomorphism `U →* ℂˣ`.
* `natMod_eq_of_modEq`, `linNF_natMod`, `uniNF_natMod`: the scalar count
  `N_F ≡ d - 1 (mod m)` from `lm01` in the form needed for the character identification.
* `character_eq_of_det_pow'`: if `m ∣ d`, `N_F ≡ d - 1 (mod m)`, `ψ ^ m = θ ^ m = 1` and
  `ψ ^ (d - 1) = θ ^ N_F`, then `ψ = θ`; and `eq_theta_comp_det`: consequently a character
  `χ : U →* ℂˣ` of the Levi complement that factors through `det : U →* C` as `ψ ∘ det` and
  satisfies the scalar identity equals `θ ∘ det`, i.e. `u · F_θ = θ(det u) · F_θ`.
* `frobTwist` and `frobTwist_mem_rootsOfUnity`: the explicit unitary Frobenius twist
  `C_r(θ) = θ^{p^{-r}}(c_{tw,r})` lies in `μ_m(ℂ)`.
* `p1m`: `P_1^{(m)} = ∏_{κ ∈ (ZMod m)ˣ} (T - F_{θ^κ})` (`def:p1m`), and
  `map_rename_p1m`: `P_1^{(m)}` is invariant under every `u ∈ V_m`.

## References

* `research/paper_m8/sec_levi.tex`, `def:mellin`, `def:p1m`, `lem:levi`.
* `research/m8_closure/M8_Primitive_FP_Closure.md`, Lemma 1.1.
-/

noncomputable section

namespace GaloisGroups.E2E.Primitive.PaperCore.LeviMellin

open Finset
open scoped BigOperators

set_option linter.unusedSectionVars false

/-! ## 1. The line-product Mellin polynomial (`def:mellin`) -/

section MellinPoly

variable {C R : Type*} [CommGroup C] [Fintype C] [Fintype R]

/-- The linear form `L_{θ,v} = ∑_{λ ∈ C} θ(λ)⁻¹ X_{[e₀+λv]}` of `def:mellin`.  The point
`[e₀+λv]` on the line through the representative `v` is represented by the pair `(v, λ)`. -/
def linePoly (θ : C →* ℂˣ) (v : R) : MvPolynomial (R × C) ℂ :=
  ∑ a : C, MvPolynomial.C ((θ a : ℂˣ) : ℂ)⁻¹ * MvPolynomial.X (v, a)

/-- The line-product Mellin polynomial `F_θ = ∏_v L_{θ,v}` of `def:mellin`. -/
def mellinPoly (θ : C →* ℂˣ) : MvPolynomial (R × C) ℂ :=
  ∏ v : R, linePoly θ v

theorem mellinPoly_eq_prod (θ : C →* ℂˣ) :
    mellinPoly (R := R) θ = ∏ v : R, linePoly θ v := rfl

/-- Evaluation of one line product: `L_{θ,v}(x) = ∑_λ θ(λ)⁻¹ x_{v,λ}`. -/
theorem eval_linePoly (x : R × C → ℂ) (θ : C →* ℂˣ) (v : R) :
    MvPolynomial.eval x (linePoly θ v)
      = ∑ a : C, (((θ a : ℂˣ) : ℂ))⁻¹ * x (v, a) := by
  simp [linePoly]

/-- Evaluation of the Mellin product. -/
theorem eval_mellinPoly (x : R × C → ℂ) (θ : C →* ℂˣ) :
    MvPolynomial.eval x (mellinPoly θ)
      = ∏ v : R, ∑ a : C, (((θ a : ℂˣ) : ℂ))⁻¹ * x (v, a) := by
  rw [mellinPoly, map_prod]
  exact prod_congr rfl fun v _ => eval_linePoly x θ v

/-- At the assignment `x_{(v,λ)} = θ(λ)` every line form evaluates to `|C|`. -/
theorem eval_mellinPoly_self (θ : C →* ℂˣ) :
    MvPolynomial.eval (fun q : R × C => ((θ q.2 : ℂˣ) : ℂ)) (mellinPoly θ)
      = ((Fintype.card C : ℕ) : ℂ) ^ Fintype.card R := by
  rw [eval_mellinPoly]
  simp

/-- `F_θ ≠ 0`.  The paper derives this from the disjointness of the supports
(`r1:lem-param`); here it is the evaluation at `x_{(v,λ)} = θ(λ)`. -/
theorem mellinPoly_ne_zero (θ : C →* ℂˣ) : mellinPoly (R := R) θ ≠ 0 := by
  intro h
  have h0 := eval_mellinPoly_self (R := R) θ
  rw [h, map_zero] at h0
  have hpos : 0 < Fintype.card C := Fintype.card_pos_iff.mpr ⟨1⟩
  have hcard : ((Fintype.card C : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  exact pow_ne_zero _ hcard h0.symm

/-- Each line form is nonzero. -/
theorem linePoly_ne_zero (θ : C →* ℂˣ) (v : R) : linePoly θ v ≠ 0 := by
  intro h
  have hprod : mellinPoly (R := R) θ = 0 := by
    rw [mellinPoly]
    exact prod_eq_zero (mem_univ v) h
  exact mellinPoly_ne_zero θ hprod

end MellinPoly

/-! ## 2. Twisting the support variables -/

section Twist

variable {C R : Type*} [CommGroup C] [Fintype C] [Fintype R]

/-- The permutation `(v, λ) ↦ (ρ v, f λ · c v)` of the support variables.  For `f = id` this is
the action of a Levi element `u` with `v' = ρ v` and `B v = c_v v'`; for `f = φ^r` it is the
Frobenius twist `(v, λ) ↦ (v^{(r)}, λ^{p^r} c_{v,r})` of `lem:levi`(b). -/
def twistVar (ρ : Equiv.Perm R) (f : C ≃* C) (c : R → C) : Equiv.Perm (R × C) where
  toFun q := (ρ q.1, f q.2 * c q.1)
  invFun q := (ρ.symm q.1, f.symm (q.2 * (c (ρ.symm q.1))⁻¹))
  left_inv q := by
    obtain ⟨v, a⟩ := q
    show (ρ.symm (ρ v), f.symm ((f a * c v) * (c (ρ.symm (ρ v)))⁻¹)) = (v, a)
    rw [ρ.symm_apply_apply, mul_assoc, mul_inv_cancel, mul_one, MulEquiv.symm_apply_apply]
  right_inv q := by
    obtain ⟨v, a⟩ := q
    show (ρ (ρ.symm v), f (f.symm (a * (c (ρ.symm v))⁻¹)) * c (ρ.symm v)) = (v, a)
    rw [ρ.apply_symm_apply, MulEquiv.apply_symm_apply, mul_assoc, inv_mul_cancel, mul_one]

@[simp]
theorem twistVar_apply (ρ : Equiv.Perm R) (f : C ≃* C) (c : R → C) (v : R) (a : C) :
    twistVar ρ f c (v, a) = (ρ v, f a * c v) := rfl

/-- The character by which the twisted variables transform `F_θ`: `θ` precomposed with the
inverse of the coefficient automorphism `f` (for `f = φ^r` this is the paper's `θ^{p^{-r}}`). -/
def twistCoeff (θ : C →* ℂˣ) (f : C ≃* C) : C →* ℂˣ :=
  θ.comp f.symm.toMonoidHom

@[simp]
theorem twistCoeff_apply (θ : C →* ℂˣ) (f : C ≃* C) (z : C) :
    twistCoeff θ f z = θ (f.symm z) := rfl

theorem twistCoeff_refl (θ : C →* ℂˣ) : twistCoeff θ (MulEquiv.refl C) = θ := by
  ext z
  simp [twistCoeff]

/-- `twistCoeff θ f` keeps `m`-power order: if `θ ^ m = 1` then `(θ ∘ f⁻¹) ^ m = 1`. -/
theorem twistCoeff_pow_eq_one (θ : C →* ℂˣ) (f : C ≃* C) {m : ℕ}
    (hθ : ∀ z, θ z ^ m = 1) : ∀ z, twistCoeff θ f z ^ m = 1 := by
  intro z
  rw [twistCoeff_apply]
  exact hθ _

set_option maxHeartbeats 1000000 in
/-- One line under the twist: `L_{θ,v} ↦ θ'(c_v) · L_{θ', ρ v}` with `θ' = θ ∘ f⁻¹`. -/
theorem rename_twistVar_linePoly (θ : C →* ℂˣ) (ρ : Equiv.Perm R) (f : C ≃* C)
    (c : R → C) (v : R) :
    (linePoly θ v).rename (twistVar ρ f c)
      = MvPolynomial.C ((twistCoeff θ f (c v) : ℂˣ) : ℂ) * linePoly (twistCoeff θ f) (ρ v) := by
  have hval : ∀ a : C, (((θ a : ℂˣ) : ℂ))⁻¹
      = ((twistCoeff θ f (c v) : ℂˣ) : ℂ) * (((twistCoeff θ f (f a * c v) : ℂˣ) : ℂ))⁻¹ := by
    intro a
    have hmul : twistCoeff θ f (f a * c v) = θ a * twistCoeff θ f (c v) := by
      rw [twistCoeff_apply, map_mul, f.symm_apply_apply, map_mul, twistCoeff_apply]
    have h2 : (θ a)⁻¹ = twistCoeff θ f (c v) * (twistCoeff θ f (f a * c v))⁻¹ := by
      rw [hmul, mul_inv, ← mul_assoc, mul_comm (twistCoeff θ f (c v)) (θ a)⁻¹, mul_assoc,
        mul_inv_cancel, mul_one]
    rw [← Units.val_inv_eq_inv_val, h2, Units.val_mul, Units.val_inv_eq_inv_val]
  calc (linePoly θ v).rename (twistVar ρ f c)
      = ∑ a : C, MvPolynomial.C (((θ a : ℂˣ) : ℂ))⁻¹ *
          MvPolynomial.X (ρ v, f a * c v) := by
        rw [linePoly, map_sum]
        exact sum_congr rfl fun a _ => by
          rw [map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X, twistVar_apply]
    _ = ∑ a : C, MvPolynomial.C ((twistCoeff θ f (c v) : ℂˣ) : ℂ) *
          (MvPolynomial.C (((twistCoeff θ f (f a * c v) : ℂˣ) : ℂ))⁻¹ *
            MvPolynomial.X (ρ v, f a * c v)) := by
        refine sum_congr rfl fun a _ => ?_
        rw [hval a, map_mul]
        ring
    _ = MvPolynomial.C ((twistCoeff θ f (c v) : ℂˣ) : ℂ) *
          ∑ a : C, MvPolynomial.C (((twistCoeff θ f (f a * c v) : ℂˣ) : ℂ))⁻¹ *
            MvPolynomial.X (ρ v, f a * c v) := by
        rw [mul_sum]
    _ = MvPolynomial.C ((twistCoeff θ f (c v) : ℂˣ) : ℂ) *
          ∑ a : C, MvPolynomial.C (((twistCoeff θ f a : ℂˣ) : ℂ))⁻¹ *
            MvPolynomial.X (ρ v, a) := by
        exact congrArg
          (fun z => MvPolynomial.C ((twistCoeff θ f (c v) : ℂˣ) : ℂ) * z)
          (Equiv.sum_comp (((f : C ≃ C).trans (Equiv.mulRight (c v))))
            (fun a : C => MvPolynomial.C (((twistCoeff θ f a : ℂˣ) : ℂ))⁻¹ *
              MvPolynomial.X (ρ v, a)))
    _ = MvPolynomial.C ((twistCoeff θ f (c v) : ℂˣ) : ℂ) * linePoly (twistCoeff θ f) (ρ v) := by
        rw [linePoly]

/-- The master transformation law: under `(v,λ) ↦ (ρ v, f λ · c v)`,
`F_θ ↦ (∏_v θ'(c_v)) · F_{θ'}` with `θ' = θ ∘ f⁻¹`.  For `f = id` this is `lem:levi`(a), for
`f = φ^r` it is `lem:levi`(b) with `C_r(θ) = ∏_v θ^{p^{-r}}(c_{v,r})`. -/
theorem rename_twistVar_mellinPoly (θ : C →* ℂˣ) (ρ : Equiv.Perm R) (f : C ≃* C)
    (c : R → C) :
    (mellinPoly θ).rename (twistVar ρ f c)
      = MvPolynomial.C (((∏ v : R, twistCoeff θ f (c v)) : ℂˣ) : ℂ) *
        mellinPoly (twistCoeff θ f) := by
  rw [mellinPoly, map_prod]
  calc ∏ v : R, (linePoly θ v).rename (twistVar ρ f c)
      = ∏ v : R, MvPolynomial.C ((twistCoeff θ f (c v) : ℂˣ) : ℂ) *
          linePoly (twistCoeff θ f) (ρ v) :=
        prod_congr rfl fun v _ => rename_twistVar_linePoly θ ρ f c v
    _ = (∏ v : R, MvPolynomial.C ((twistCoeff θ f (c v) : ℂˣ) : ℂ)) *
          ∏ v : R, linePoly (twistCoeff θ f) (ρ v) := prod_mul_distrib
    _ = MvPolynomial.C (((∏ v : R, twistCoeff θ f (c v)) : ℂˣ) : ℂ) *
          mellinPoly (twistCoeff θ f) := by
        rw [mellinPoly]
        have hcoe : (((∏ v : R, twistCoeff θ f (c v)) : ℂˣ) : ℂ)
            = ∏ v : R, ((twistCoeff θ f (c v) : ℂˣ) : ℂ) :=
          map_prod (Units.coeHom ℂ) _ _
        simp only [hcoe, map_prod, Equiv.prod_comp ρ (fun v => linePoly (twistCoeff θ f) v)]

/-- The Levi twist `(v, λ) ↦ (ρ v, λ · c v)` (`f = id`). -/
def leviVar (ρ : Equiv.Perm R) (c : R → C) : Equiv.Perm (R × C) :=
  twistVar ρ (MulEquiv.refl C) c

@[simp]
theorem leviVar_apply (ρ : Equiv.Perm R) (c : R → C) (v : R) (a : C) :
    leviVar ρ c (v, a) = (ρ v, a * c v) := rfl

/-- The Frobenius twist `(v, λ) ↦ (ρ v, φ λ · c v)` (`f = φ`). -/
def frobVar (ρ : Equiv.Perm R) (φ : C ≃* C) (c : R → C) : Equiv.Perm (R × C) :=
  twistVar ρ φ c

@[simp]
theorem frobVar_apply (ρ : Equiv.Perm R) (φ : C ≃* C) (c : R → C) (v : R) (a : C) :
    frobVar ρ φ c (v, a) = (ρ v, φ a * c v) := rfl

/-- `lem:levi`(a) on one line. -/
theorem rename_leviVar_linePoly (θ : C →* ℂˣ) (ρ : Equiv.Perm R) (c : R → C) (v : R) :
    (linePoly θ v).rename (leviVar ρ c)
      = MvPolynomial.C ((θ (c v) : ℂˣ) : ℂ) * linePoly θ (ρ v) := by
  rw [leviVar]
  simpa only [twistCoeff_refl] using
    rename_twistVar_linePoly (R := R) θ ρ (MulEquiv.refl C) c v

/-- The scalar `χ(u) = ∏_v θ(c_v)` of `lem:levi`(a). -/
def mellinChar (θ : C →* ℂˣ) (c : R → C) : ℂˣ :=
  ∏ v : R, θ (c v)

theorem mellinChar_apply (θ : C →* ℂˣ) (c : R → C) :
    ((mellinChar θ c : ℂˣ) : ℂ) = ∏ v : R, ((θ (c v) : ℂˣ) : ℂ) :=
  map_prod (Units.coeHom ℂ) _ _

/-- `lem:levi`(a): `u · F_θ = χ(u) · F_θ` with `χ(u) = ∏_v θ(c_v)`. -/
theorem rename_leviVar_mellinPoly (θ : C →* ℂˣ) (ρ : Equiv.Perm R) (c : R → C) :
    (mellinPoly θ).rename (leviVar ρ c)
      = MvPolynomial.C ((mellinChar θ c : ℂˣ) : ℂ) * mellinPoly θ := by
  rw [leviVar, mellinChar]
  simpa only [twistCoeff_refl] using
    rename_twistVar_mellinPoly (R := R) θ ρ (MulEquiv.refl C) c

/-- A different choice of representatives `v' = c_v v` multiplies `F_θ` by
`∏_v θ(c_v) ∈ μ_m(ℂ)`: the paper's "a different choice of `R` multiplies `F_θ` by an element of
`μ_m(ℂ)`", as the `ρ = id` case of the Levi twist. -/
theorem rename_reprChange_mellinPoly (θ : C →* ℂˣ) (c : R → C) :
    (mellinPoly θ).rename (leviVar (Equiv.refl R) c)
      = MvPolynomial.C ((mellinChar θ c : ℂˣ) : ℂ) * mellinPoly θ :=
  rename_leviVar_mellinPoly θ (Equiv.refl R) c

/-- `lem:levi`(b) on one line: `φ · L_{θ,v} = θ^{p^{-1}}(c_v) · L_{θ^{p^{-1}}, v'}`. -/
theorem rename_frobVar_linePoly (θ : C →* ℂˣ) (ρ : Equiv.Perm R) (φ : C ≃* C)
    (c : R → C) (v : R) :
    (linePoly θ v).rename (frobVar ρ φ c)
      = MvPolynomial.C ((twistCoeff θ φ (c v) : ℂˣ) : ℂ) *
        linePoly (twistCoeff θ φ) (ρ v) :=
  rename_twistVar_linePoly θ ρ φ c v

end Twist

/-! ## 3. The Mellin character is a homomorphism -/

section MellinChar

variable {C R : Type*} [CommGroup C] [Fintype C] [Fintype R]
variable {U : Type*} [Group U]

/-- If `F_θ` is a semi-invariant with scalar `χ(u)` under an action `σ : U →* Perm`, then `χ` is
a homomorphism: `χ(u₁u₂) F = rename (σ u₁) (rename (σ u₂) F) = χ(u₁) χ(u₂) F`, and `F ≠ 0`. -/
theorem mellinChar_mul_of_rename (σ : U →* Equiv.Perm (R × C)) (θ : C →* ℂˣ) (χ : U → ℂˣ)
    (h : ∀ u : U,
      (mellinPoly θ).rename (σ u) = MvPolynomial.C (χ u : ℂ) * mellinPoly θ) :
    ∀ u₁ u₂ : U, χ (u₁ * u₂) = χ u₁ * χ u₂ := by
  intro u₁ u₂
  have hF := mellinPoly_ne_zero (R := R) θ
  have h12 := h (u₁ * u₂)
  have h1 := h u₁
  have h2 := h u₂
  rw [map_mul] at h12
  have hcomp : (mellinPoly θ).rename (σ u₁ * σ u₂)
      = (MvPolynomial.C (χ u₂ : ℂ) * MvPolynomial.C (χ u₁ : ℂ)) * mellinPoly θ := by
    rw [show ((σ u₁ * σ u₂ : Equiv.Perm (R × C)) : (R × C) → (R × C)) = σ u₁ ∘ σ u₂ by
      funext x
      rw [Equiv.Perm.mul_def, Equiv.trans_apply]
      rfl]
    rw [← MvPolynomial.rename_rename, h2, map_mul, MvPolynomial.rename_C, h1, ← mul_assoc]
  rw [hcomp] at h12
  have hcancel := mul_right_cancel₀ hF h12
  rw [← map_mul] at hcancel
  have hcomplex := (MvPolynomial.C_injective (R × C) ℂ) hcancel
  refine Units.ext ?_
  rw [Units.val_mul, mul_comm, hcomplex]

/-- Every pointwise semi-invariance law upgrades to a homomorphism `U →* ℂˣ`. -/
theorem exists_mellinCharHom (σ : U →* Equiv.Perm (R × C)) (θ : C →* ℂˣ) (χ : U → ℂˣ)
    (h : ∀ u : U,
      (mellinPoly θ).rename (σ u) = MvPolynomial.C (χ u : ℂ) * mellinPoly θ) :
    ∃ χ' : U →* ℂˣ, ⇑χ' = χ :=
  ⟨MonoidHom.mk' χ (mellinChar_mul_of_rename σ θ χ h), rfl⟩

/-- The `m`-th power of the Mellin character of `lem:levi`(a). -/
theorem mellinChar_pow_eq_one (θ : C →* ℂˣ) (c : R → C) {m : ℕ}
    (hθ : ∀ z, θ z ^ m = 1) : (mellinChar θ c) ^ m = 1 := by
  rw [mellinChar, ← prod_pow]
  exact prod_eq_one fun v _ => hθ (c v)

/-- The Mellin character lies in `μ_m(ℂ)` when `θ ^ m = 1`. -/
theorem mellinChar_mem_rootsOfUnity (θ : C →* ℂˣ) (c : R → C) {m : ℕ}
    (hθ : ∀ z, θ z ^ m = 1) : mellinChar θ c ∈ rootsOfUnity m ℂ :=
  (mem_rootsOfUnity m _).mpr (mellinChar_pow_eq_one θ c hθ)

/-- The Mellin character attached to a Levi action `σ u = (v,λ) ↦ (ρ u v, λ · c u v)` is
multiplicative. -/
theorem mellinChar_mul {U : Type*} [Group U] (ρ : U →* Equiv.Perm R) (c : U → R → C)
    (σ : U →* Equiv.Perm (R × C)) (hσ : ∀ u, σ u = leviVar (ρ u) (c u)) (θ : C →* ℂˣ) :
    ∀ u₁ u₂ : U, mellinChar θ (c (u₁ * u₂)) = mellinChar θ (c u₁) * mellinChar θ (c u₂) :=
  mellinChar_mul_of_rename σ θ (fun u => mellinChar θ (c u)) fun u => by
    rw [hσ u, rename_leviVar_mellinPoly]

end MellinChar

/-! ## 4. Scalar counts and character identification -/

section Character

/-- Convert a congruence of an integer with a natural number modulo `m` into an equality of
remainders. -/
theorem natMod_eq_of_modEq {a : ℤ} {b m : ℕ} (h : a ≡ (b : ℤ) [ZMOD m]) : a.natMod m = b % m := by
  have h' : a % (m : ℤ) = (b : ℤ) % (m : ℤ) := h
  rw [Int.natMod, h', ← Int.natCast_mod, Int.toNat_natCast]

/-- The linear scalar count `N_F = [d-1]_q ≡ d - 1 (mod m)` for `m ∣ q - 1`. -/
theorem linNF_natMod (q : ℤ) (n m : ℕ) (hm : (m : ℤ) ∣ q - 1) :
    (linNF q n).natMod m = n % m :=
  natMod_eq_of_modEq (linNF_modEq_of_dvd q n m hm)

/-- The unitary scalar count `N_F = |N_1(d-1)| ≡ d - 1 (mod m)` for `m ∣ q + 1`. -/
theorem uniNF_natMod (q : ℤ) (n m : ℕ) (hn : 1 ≤ n) (hm : (m : ℤ) ∣ q + 1) :
    (uniNF q n).natMod m = n % m :=
  natMod_eq_of_modEq (uniNF_modEq_of_dvd q n m hn hm)

/-- Character identification behind `lem:levi`(a): `m`-power order characters of a group `C`,
`m ∣ d`, `N_F ≡ d - 1 (mod m)` and `ψ ^ (d-1) = θ ^ N_F` force `ψ = θ`. -/
theorem character_eq_of_det_pow' {C₀ : Type*} [CommGroup C₀] {ψ θ : C₀ →* ℂˣ} {d m N_F : ℕ}
    (hψ : ∀ z, ψ z ^ m = 1) (hθ : ∀ z, θ z ^ m = 1) (hm : m ∣ d) (hd : 1 ≤ d)
    (hN : N_F % m = (d - 1) % m) (h : ∀ z, ψ z ^ (d - 1) = θ z ^ N_F) : ψ = θ :=
  MonoidHom.ext fun z =>
    GaloisGroups.E2E.Primitive.PaperCore.character_eq_of_det_pow
      (hψ z) (hθ z) hm hd hN (h z)

/-- The determinant form of `lem:levi`(a): a character `χ` of `U` that factors through a
surjective `det : U →* C` with perfect kernel and satisfies the scalar identity
`χ ^ (d-1) = (θ ∘ det) ^ N_F` equals `θ ∘ det`. -/
theorem eq_theta_comp_det {C₀ : Type*} [CommGroup C₀] {U : Type*} [Group U]
    (det : U →* C₀) (hdet : Function.Surjective det) (hker : Group.IsPerfect det.ker)
    (χ : U →* ℂˣ) (θ : C₀ →* ℂˣ) {d m N_F : ℕ}
    (hχ : ∀ u, χ u ^ m = 1) (hθ : ∀ z, θ z ^ m = 1)
    (hpow : ∀ u, χ u ^ (d - 1) = θ (det u) ^ N_F)
    (hm : m ∣ d) (hd : 1 ≤ d) (hN : N_F % m = (d - 1) % m) :
    ∀ u, χ u = θ (det u) := by
  obtain ⟨ψ, hψ⟩ :=
    GaloisGroups.E2E.Primitive.PaperCore.exists_factor_of_isPerfect_ker det hdet hker χ
  have hψapply : ∀ u : U, ψ (det u) = χ u := fun u => DFunLike.congr_fun hψ u
  have hψm : ∀ z : C₀, ψ z ^ m = 1 := by
    intro z
    obtain ⟨u, hu⟩ := hdet z
    rw [← hu, hψapply u]
    exact hχ u
  have hψpow : ∀ z : C₀, ψ z ^ (d - 1) = θ z ^ N_F := by
    intro z
    obtain ⟨u, hu⟩ := hdet z
    rw [← hu, hψapply u]
    exact hpow u
  have hψθ : ψ = θ := character_eq_of_det_pow' hψm hθ hm hd hN hψpow
  intro u
  rw [← hψθ]
  exact (hψapply u).symm

/-- `lem:levi`(a) assembled: a semi-invariant law with character `χ`, once `χ = θ ∘ det`, is the
law `u · F_θ = θ(det u) · F_θ`. -/
theorem levi_seminvariant {C R : Type*} [CommGroup C] [Fintype C] [Fintype R]
    {U : Type*} [Group U] (σ : U →* Equiv.Perm (R × C)) (χ : U →* ℂˣ)
    (θ : C →* ℂˣ) (det : U →* C)
    (h : ∀ u,
      (mellinPoly θ).rename (σ u) = MvPolynomial.C (χ u : ℂ) * mellinPoly θ)
    (hχdet : ∀ u, χ u = θ (det u)) :
    ∀ u, (mellinPoly θ).rename (σ u) = MvPolynomial.C (θ (det u) : ℂ) * mellinPoly θ := by
  intro u
  rw [h u, hχdet u]

end Character

/-! ## 5. The Frobenius twist `C_r(θ) ∈ μ_m` -/

section Frobenius

variable {C R : Type*} [CommGroup C] [Fintype C] [Fintype R]

/-- The Frobenius twist `C_r(θ) = ∏_v θ^{p^{-r}}(c_{v,r}) = θ^{p^{-r}}(c_{tw,r})` of
`lem:levi`(b), where `φ^r(v) = c_{v,r} v^{(r)}`. -/
def frobTwist (θ : C →* ℂˣ) (φ : C ≃* C) (c : R → C) : ℂˣ :=
  ∏ v : R, twistCoeff θ φ (c v)

/-- `C_r(θ)` is the value of `θ^{p^{-r}}` at the total twist `c_{tw,r} = ∏_v c_{v,r}`. -/
theorem frobTwist_eq_apply_prod (θ : C →* ℂˣ) (φ : C ≃* C) (c : R → C) :
    frobTwist θ φ c = twistCoeff θ φ (∏ v : R, c v) := by
  rw [frobTwist, ← map_prod]

/-- `C_r(θ)^m = 1`: the Frobenius twist has `m`-th power one. -/
theorem frobTwist_pow_eq_one (θ : C →* ℂˣ) (φ : C ≃* C) (c : R → C) {m : ℕ}
    (hθ : ∀ z, θ z ^ m = 1) : frobTwist θ φ c ^ m = 1 := by
  rw [frobTwist, ← prod_pow]
  exact prod_eq_one fun v _ => twistCoeff_pow_eq_one θ φ hθ (c v)

/-- `C_r(θ) ∈ μ_m(ℂ)`. -/
theorem frobTwist_mem_rootsOfUnity (θ : C →* ℂˣ) (φ : C ≃* C) (c : R → C) {m : ℕ}
    (hθ : ∀ z, θ z ^ m = 1) : frobTwist θ φ c ∈ rootsOfUnity m ℂ :=
  (mem_rootsOfUnity m _).mpr (frobTwist_pow_eq_one θ φ c hθ)

/-- For the identity coefficient automorphism the Frobenius twist is the Levi character. -/
theorem frobTwist_refl (θ : C →* ℂˣ) (c : R → C) :
    frobTwist θ (MulEquiv.refl C) c = mellinChar θ c := by
  rw [frobTwist, mellinChar]
  exact prod_congr rfl fun v _ => by rw [twistCoeff_refl]

/-- `lem:levi`(b) for the full product: `φ · F_θ = C_r(θ) · F_{θ^{p^{-r}}}`. -/
theorem rename_frobVar_mellinPoly (θ : C →* ℂˣ) (ρ : Equiv.Perm R) (φ : C ≃* C)
    (c : R → C) :
    (mellinPoly θ).rename (frobVar ρ φ c)
      = MvPolynomial.C ((frobTwist θ φ c : ℂˣ) : ℂ) * mellinPoly (twistCoeff θ φ) := by
  rw [frobVar, frobTwist]
  exact rename_twistVar_mellinPoly θ ρ φ c

end Frobenius

/-! ## 6. `P_1^{(m)}` and its `V_m`-invariance (`def:p1m`) -/

section POne

variable {C R : Type*} [CommGroup C] [Fintype C] [Fintype R]
variable {m : ℕ} [NeZero m]

/-- `P_1^{(m)}(T;X) = ∏_{κ ∈ (ℤ/mℤ)ˣ} (T - F_{θ^κ})` of `def:p1m`. -/
def p1m (θ : C →* ℂˣ) (m : ℕ) [NeZero m] : Polynomial (MvPolynomial (R × C) ℂ) :=
  ∏ κ : (ZMod m)ˣ, (Polynomial.X - Polynomial.C (mellinPoly (θ ^ (κ : ZMod m).val)))

/-- Invariance of `P_1^{(m)}` under `u ∈ V_m`: if every `F_{θ^κ}` is a semi-invariant with
scalar `(θ^κ)(det u) = 1`, then `P_1^{(m)}` is fixed. -/
theorem map_rename_p1m (σ : Equiv.Perm (R × C)) (θ : C →* ℂˣ) (d : C) (hd : θ d = 1)
    (h : ∀ κ : (ZMod m)ˣ,
      (mellinPoly (θ ^ (κ : ZMod m).val)).rename σ
        = MvPolynomial.C (((θ ^ (κ : ZMod m).val) d : ℂˣ) : ℂ) *
          mellinPoly (θ ^ (κ : ZMod m).val)) :
    (p1m (R := R) θ m).map (MvPolynomial.rename (R := ℂ) σ) = p1m (R := R) θ m := by
  rw [p1m, Polynomial.map_prod]
  refine prod_congr rfl fun κ _ => ?_
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  change Polynomial.X - Polynomial.C ((MvPolynomial.rename (R := ℂ) σ)
      (mellinPoly (θ ^ (κ : ZMod m).val))) = Polynomial.X - Polynomial.C (mellinPoly (θ ^ (κ : ZMod m).val))
  rw [h κ]
  have hdκ : (θ ^ (κ : ZMod m).val) d = 1 := by
    rw [MonoidHom.pow_apply, hd, one_pow]
  rw [hdκ]
  simp

/-- The value of `P_1^{(m)}` at `(T, x)`: the product of `T - F_{θ^κ}(x)`. -/
theorem eval_p1m (x : R × C → ℂ) (T : ℂ) (θ : C →* ℂˣ) :
    (Polynomial.map (MvPolynomial.eval x) (p1m θ m)).eval T
      = ∏ κ : (ZMod m)ˣ, (T - MvPolynomial.eval x (mellinPoly (θ ^ (κ : ZMod m).val))) := by
  rw [p1m, Polynomial.map_prod, Polynomial.eval_prod]
  exact prod_congr rfl fun κ _ => by simp

end POne

end GaloisGroups.E2E.Primitive.PaperCore.LeviMellin
