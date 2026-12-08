import GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.MellinSemiInv
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Route II witnesses: orbit sums, `{0,1}`-evaluation and the PIT bypass

`GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.RouteIIWitness`

This module formalizes the algebraic core of `M8_Primitive_FP_Closure.md` §3.1-§3.3
(`research/m8_closure/M8_Primitive_FP_Closure.md`): the depth-3 `ΣΠΣ` semi-invariants
`H_{PSL,θ}` and `H_{PSU,θ}`, their `{0,1}`-witness evaluation, and the deterministic PIT
bypass that produces a certified parameter instead of random sampling.

The two semi-invariants are orbit sums `H = ∑_t χ(a_t)⁻¹ (a_t · F_θ)` of the Levi Mellin
polynomial `F_θ` of `MellinSemiInv`, over all antiflags (`PSL`) or all non-isotropic points
(`PSU`).  The covariance `g · H = χ(g) H` is proved for an abstract group action, and the
`{0,1}`-witness `1_W` (one point on each of the lines through the base point `P_0`) is
evaluated exactly: `F_θ(1_W) = ∏_v θ(W v)⁻¹ ∈ μ_m`, and a twisted copy of `F_θ` does not
vanish when the twisted witness still meets every line in exactly one point.

## Main results

* `orbitSum`, `rename_orbitSum`: the orbit sum of a semi-invariant is a semi-invariant with
  `g · H = χ(g) · H`.
* `orbitSum_eq_of_rep`: `H` does not depend on the chosen coset representatives.
* `HPSL`, `HPSU`, `HPSL_seminvariant`, `HPSL_invariant`: the two Route II orbit sums and
  their semi-invariance and invariance under `ker det ⊇ S`.
* `witness`, `eval_mellinPoly_witness`, `eval_mellinPoly_witness_pow_eq_one`: the
  `{0,1}`-witness evaluates `F_θ` to an `m`-th root of unity.
* `eval_rename_witness_ne_zero`: a twisted Mellin polynomial does not vanish at a witness
  whose preimage meets every line exactly once.
* `eval_orbitSum_witness`: if every non-base summand vanishes at the witness and the base
  representative lies in `U`, then `H(1_W) = F_θ(1_W)`.
* `sum_char_inv_eq_zero`, `eval_mellinPoly_eq_zero_of_line_full`: a bottom factor over a
  whole line sums to zero for nontrivial `θ`.
* `exists_nat_le_eval_ne_zero`, `exists_param_all_ne_zero`, `exists_param_of_poly_family`:
  the deterministic PIT bypass.
* `two_mul_g_mul_f_lt_three_log`, `three_mul_log2_le_two_mul_sq`: the resolvent-degree
  bounds `2 g f < 3 log₂ n` and `3 log₂ n ≤ 2 (log₂ n)²`.

## References

* `research/m8_closure/M8_Primitive_FP_Closure.md`, Theorems 3.1, 3.2 and 3.3.
* `research/paper_m8/sec_levi.tex`, `def:mellin`, `def:p1m`, `lem:levi`.
-/

noncomputable section

namespace GaloisGroups.E2E.Primitive.PaperCore.LeviMellin

open Finset
open scoped BigOperators

set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

/-! ## 1. Orbit sums and semi-invariance -/

section OrbitSum

variable {G : Type*} [Group G] {T : Type*} [Fintype T] [MulAction G T] {U : Subgroup G}
variable {R C : Type*} [Fintype R] [CommGroup C] [Fintype C]

/-- Scalar cancellation in a commutative group: `(p * q)⁻¹ * q = p⁻¹`. -/
theorem mul_inv_mul_cancel {M : Type*} [CommGroup M] (p q : M) : (p * q)⁻¹ * q = p⁻¹ := by
  rw [mul_inv]
  group

/-- Scalar cancellation in a commutative group: from `p * s = t * r` follows
`s⁻¹ * r = p * t⁻¹`. -/
theorem inv_mul_eq_mul_inv {M : Type*} [CommGroup M] {p s t r : M} (h : p * s = t * r) :
    s⁻¹ * r = p * t⁻¹ := by
  have hr : r = t⁻¹ * (p * s) := by rw [h]; simp
  rw [hr]
  calc s⁻¹ * (t⁻¹ * (p * s)) = p * t⁻¹ * (s⁻¹ * s) := by ac_rfl
    _ = p * t⁻¹ := by rw [inv_mul_cancel, mul_one]

/-- The orbit sum `H = ∑_t χ(a_t)⁻¹ · (a_t · F)` of Theorem 3.1, where `T` is the set of
antiflags (respectively non-isotropic points) and `a t` is a representative of `t`. -/
def orbitSum (σ : G →* Equiv.Perm (R × C)) (χ : G →* ℂˣ) (a : T → G)
    (F : MvPolynomial (R × C) ℂ) : MvPolynomial (R × C) ℂ :=
  ∑ t : T, MvPolynomial.C (((χ (a t))⁻¹ : ℂˣ) : ℂ) * F.rename (σ (a t))

/-- The orbit sum does not depend on the chosen representatives `a t`. -/
theorem orbitSum_eq_of_rep (σ : G →* Equiv.Perm (R × C)) (χ : G →* ℂˣ) (F : MvPolynomial (R × C) ℂ)
    {a a' : T → G} (hrep : ∀ t, ∃ u : U, a' t = a t * u)
    (hF : ∀ u : U, F.rename (σ u) = MvPolynomial.C (((χ (u : G)) : ℂˣ) : ℂ) * F) :
    orbitSum σ χ a' F = orbitSum σ χ a F := by
  refine Finset.sum_congr rfl fun t _ => ?_
  obtain ⟨u, hu⟩ := hrep t
  rw [hu]
  have hcomp : (σ (a t * (u : G)) : Equiv.Perm (R × C)) = (σ (a t)) ∘ (σ u) := by
    funext x
    rw [map_mul, Function.comp_apply, Equiv.Perm.mul_apply]
  have hχ : (((χ (a t * (u : G)))⁻¹ : ℂˣ) : ℂ) * (((χ (u : G)) : ℂˣ) : ℂ)
      = (((χ (a t))⁻¹ : ℂˣ) : ℂ) := by
    have hU : ((χ (a t * (u : G)))⁻¹ : ℂˣ) * χ (u : G) = (χ (a t))⁻¹ := by
      rw [map_mul]
      exact mul_inv_mul_cancel _ _
    rw [← Units.val_mul, hU]
  calc MvPolynomial.C (((χ (a t * (u : G)))⁻¹ : ℂˣ) : ℂ) *
        F.rename (σ (a t * (u : G)))
      = MvPolynomial.C (((χ (a t * (u : G)))⁻¹ : ℂˣ) : ℂ) *
          (F.rename (σ u)).rename (σ (a t)) := by
        rw [hcomp, ← MvPolynomial.rename_rename]
    _ = MvPolynomial.C (((χ (a t * (u : G)))⁻¹ : ℂˣ) : ℂ) *
          (MvPolynomial.C (((χ (u : G)) : ℂˣ) : ℂ) * F.rename (σ (a t))) := by
        rw [hF u]
        simp only [map_mul, MvPolynomial.rename_C]
    _ = (MvPolynomial.C (((χ (a t * (u : G)))⁻¹ : ℂˣ) : ℂ) *
          MvPolynomial.C (((χ (u : G)) : ℂˣ) : ℂ)) * F.rename (σ (a t)) := by
        rw [mul_assoc]
    _ = MvPolynomial.C (((χ (a t))⁻¹ : ℂˣ) : ℂ) * F.rename (σ (a t)) := by
        rw [← map_mul, hχ]

set_option maxHeartbeats 1000000 in
/-- The covariance law of the orbit sum: under `g ∈ G` the orbit sum is multiplied by
`χ g`. -/
theorem rename_orbitSum (σ : G →* Equiv.Perm (R × C)) (χ : G →* ℂˣ) (a : T → G)
    (ha : ∀ (g : G) (t : T), ∃ u : U, g * a t = a (g • t) * u)
    (F : MvPolynomial (R × C) ℂ)
    (hF : ∀ u : U, F.rename (σ u) = MvPolynomial.C (((χ (u : G)) : ℂˣ) : ℂ) * F)
    (g : G) :
    (orbitSum σ χ a F).rename (σ g)
      = MvPolynomial.C (((χ g) : ℂˣ) : ℂ) * orbitSum σ χ a F := by
  have hterm : ∀ t : T,
      (MvPolynomial.C (((χ (a t))⁻¹ : ℂˣ) : ℂ) * F.rename (σ (a t))).rename (σ g)
        = MvPolynomial.C (((χ g) : ℂˣ) : ℂ) *
          (MvPolynomial.C (((χ (a (g • t)))⁻¹ : ℂˣ) : ℂ) * F.rename (σ (a (g • t)))) := by
    intro t
    obtain ⟨u, hu⟩ := ha g t
    have hcomp1 : (σ (g * a t) : Equiv.Perm (R × C)) = (σ g) ∘ (σ (a t)) := by
      funext x
      rw [map_mul, Function.comp_apply, Equiv.Perm.mul_apply]
    have hcomp2 : (σ (a (g • t) * (u : G)) : Equiv.Perm (R × C))
        = (σ (a (g • t))) ∘ (σ u) := by
      funext x
      rw [map_mul, Function.comp_apply, Equiv.Perm.mul_apply]
    have h1 : χ g * χ (a t) = χ (a (g • t)) * χ (u : G) := by
      rw [← map_mul, ← map_mul, hu]
    have hχ : ((χ (a t))⁻¹ : ℂˣ) * χ (u : G) = χ g * ((χ (a (g • t)))⁻¹ : ℂˣ) :=
      inv_mul_eq_mul_inv h1
    have hχc : (((χ (a t))⁻¹ : ℂˣ) : ℂ) * (((χ (u : G)) : ℂˣ) : ℂ)
        = (((χ g) : ℂˣ) : ℂ) * (((χ (a (g • t)))⁻¹ : ℂˣ) : ℂ) := by
      rw [← Units.val_mul, ← Units.val_mul, hχ]
    calc (MvPolynomial.C (((χ (a t))⁻¹ : ℂˣ) : ℂ) * F.rename (σ (a t))).rename (σ g)
        = MvPolynomial.C (((χ (a t))⁻¹ : ℂˣ) : ℂ) *
            (F.rename (σ (a t))).rename (σ g) := by
          rw [map_mul, MvPolynomial.rename_C]
      _ = MvPolynomial.C (((χ (a t))⁻¹ : ℂˣ) : ℂ) * F.rename (σ (g * a t)) := by
          rw [hcomp1, ← MvPolynomial.rename_rename]
      _ = MvPolynomial.C (((χ (a t))⁻¹ : ℂˣ) : ℂ) *
            (F.rename (σ u)).rename (σ (a (g • t))) := by
          rw [hu, hcomp2, ← MvPolynomial.rename_rename]
      _ = MvPolynomial.C (((χ (a t))⁻¹ : ℂˣ) : ℂ) *
            (MvPolynomial.C (((χ (u : G)) : ℂˣ) : ℂ) * F.rename (σ (a (g • t)))) := by
          rw [hF u]
          simp only [map_mul, MvPolynomial.rename_C]
      _ = (MvPolynomial.C (((χ (a t))⁻¹ : ℂˣ) : ℂ) *
            MvPolynomial.C (((χ (u : G)) : ℂˣ) : ℂ)) * F.rename (σ (a (g • t))) := by
          rw [mul_assoc]
      _ = (MvPolynomial.C ((χ g : ℂˣ) : ℂ) *
            MvPolynomial.C (((χ (a (g • t)))⁻¹ : ℂˣ) : ℂ)) * F.rename (σ (a (g • t))) := by
          have hC1 : MvPolynomial.C (((χ (a t))⁻¹ : ℂˣ) : ℂ) *
              MvPolynomial.C (((χ (u : G)) : ℂˣ) : ℂ)
              = MvPolynomial.C ((((χ (a t))⁻¹ : ℂˣ) : ℂ) * (((χ (u : G)) : ℂˣ) : ℂ)) :=
            (map_mul (MvPolynomial.C : ℂ →+* MvPolynomial (R × C) ℂ) _ _).symm
          have hC2 : MvPolynomial.C ((χ g : ℂˣ) : ℂ) *
              MvPolynomial.C (((χ (a (g • t)))⁻¹ : ℂˣ) : ℂ)
              = MvPolynomial.C (((χ g : ℂˣ) : ℂ) *
                (((χ (a (g • t)))⁻¹ : ℂˣ) : ℂ)) :=
            (map_mul (MvPolynomial.C : ℂ →+* MvPolynomial (R × C) ℂ) _ _).symm
          rw [hC1, hC2, hχc]
      _ = MvPolynomial.C ((χ g : ℂˣ) : ℂ) *
            (MvPolynomial.C (((χ (a (g • t)))⁻¹ : ℂˣ) : ℂ) * F.rename (σ (a (g • t)))) := by
          rw [mul_assoc]
  calc (orbitSum σ χ a F).rename (σ g)
      = ∑ t : T,
          (MvPolynomial.C (((χ (a t))⁻¹ : ℂˣ) : ℂ) * F.rename (σ (a t))).rename (σ g) := by
        rw [orbitSum, map_sum]
    _ = ∑ t : T, MvPolynomial.C (((χ g) : ℂˣ) : ℂ) *
          (MvPolynomial.C (((χ (a (g • t)))⁻¹ : ℂˣ) : ℂ) * F.rename (σ (a (g • t)))) :=
        Finset.sum_congr rfl fun t _ => hterm t
    _ = MvPolynomial.C (((χ g) : ℂˣ) : ℂ) *
          ∑ t : T, (MvPolynomial.C (((χ (a (g • t)))⁻¹ : ℂˣ) : ℂ) *
            F.rename (σ (a (g • t)))) := by
        rw [Finset.mul_sum]
    _ = MvPolynomial.C (((χ g) : ℂˣ) : ℂ) * orbitSum σ χ a F := by
        rw [orbitSum]
        congr 1
        rw [← Equiv.sum_comp (MulAction.toPerm g)
          (fun t : T => MvPolynomial.C (((χ (a t))⁻¹ : ℂˣ) : ℂ) * F.rename (σ (a t)))]
        exact Finset.sum_congr rfl fun t _ => by rw [MulAction.toPerm_apply]

/-- If `χ g = 1`, the orbit sum is fixed by `g`. -/
theorem orbitSum_invariant (σ : G →* Equiv.Perm (R × C)) (χ : G →* ℂˣ) (a : T → G)
    (ha : ∀ (g : G) (t : T), ∃ u : U, g * a t = a (g • t) * u)
    (F : MvPolynomial (R × C) ℂ)
    (hF : ∀ u : U, F.rename (σ u) = MvPolynomial.C (((χ (u : G)) : ℂˣ) : ℂ) * F)
    {g : G} (hg : χ g = 1) :
    (orbitSum σ χ a F).rename (σ g) = orbitSum σ χ a F := by
  rw [rename_orbitSum σ χ a ha F hF g, hg]
  simp

/-- `H_{PSL,θ}` of Theorem 3.1: the orbit sum of the Levi Mellin polynomial over all
antiflags `(P, H)`, weighted by `θ(det a_{P,H})⁻¹`. -/
def HPSL (θ : C →* ℂˣ) (det : G →* C) (σ : G →* Equiv.Perm (R × C)) (a : T → G) :
    MvPolynomial (R × C) ℂ :=
  orbitSum σ (θ.comp det) a (mellinPoly θ)

/-- `H_{PSU,θ}` of Theorem 3.1: the orbit sum of the Levi Mellin polynomial over all
non-isotropic points `P ∈ N_1`, weighted by `θ(det a_P)⁻¹`. -/
def HPSU (θ : C →* ℂˣ) (det : G →* C) (σ : G →* Equiv.Perm (R × C)) (a : T → G) :
    MvPolynomial (R × C) ℂ :=
  orbitSum σ (θ.comp det) a (mellinPoly θ)

/-- Semi-invariance of `H_{PSL,θ}`: `g · H = θ(det g) · H`. -/
theorem HPSL_seminvariant (θ : C →* ℂˣ) (det : G →* C) (σ : G →* Equiv.Perm (R × C))
    (a : T → G) (ha : ∀ (g : G) (t : T), ∃ u : U, g * a t = a (g • t) * u)
    (hF : ∀ u : U,
      (mellinPoly θ).rename (σ u) = MvPolynomial.C (((θ (det u)) : ℂˣ) : ℂ) * mellinPoly θ)
    (g : G) :
    (HPSL θ det σ a).rename (σ g)
      = MvPolynomial.C (((θ (det g)) : ℂˣ) : ℂ) * HPSL θ det σ a := by
  have h := rename_orbitSum σ (θ.comp det) a ha (mellinPoly θ) (fun u => hF u) g
  simpa [HPSL] using h

/-- Semi-invariance of `H_{PSU,θ}`. -/
theorem HPSU_seminvariant (θ : C →* ℂˣ) (det : G →* C) (σ : G →* Equiv.Perm (R × C))
    (a : T → G) (ha : ∀ (g : G) (t : T), ∃ u : U, g * a t = a (g • t) * u)
    (hF : ∀ u : U,
      (mellinPoly θ).rename (σ u) = MvPolynomial.C (((θ (det u)) : ℂˣ) : ℂ) * mellinPoly θ)
    (g : G) :
    (HPSU θ det σ a).rename (σ g)
      = MvPolynomial.C (((θ (det g)) : ℂˣ) : ℂ) * HPSU θ det σ a :=
  HPSL_seminvariant θ det σ a ha hF g

/-- `H_{PSL,θ}` is invariant under every `g` with `det g = 1` (in particular under
`S = PSL_d(q)`). -/
theorem HPSL_invariant (θ : C →* ℂˣ) (det : G →* C) (σ : G →* Equiv.Perm (R × C))
    (a : T → G) (ha : ∀ (g : G) (t : T), ∃ u : U, g * a t = a (g • t) * u)
    (hF : ∀ u : U,
      (mellinPoly θ).rename (σ u) = MvPolynomial.C (((θ (det u)) : ℂˣ) : ℂ) * mellinPoly θ)
    {g : G} (hg : det g = 1) :
    (HPSL θ det σ a).rename (σ g) = HPSL θ det σ a := by
  rw [HPSL_seminvariant θ det σ a ha hF g, hg, map_one]
  simp

/-- `H_{PSU,θ}` is invariant under every `g` with `det g = 1`. -/
theorem HPSU_invariant (θ : C →* ℂˣ) (det : G →* C) (σ : G →* Equiv.Perm (R × C))
    (a : T → G) (ha : ∀ (g : G) (t : T), ∃ u : U, g * a t = a (g • t) * u)
    (hF : ∀ u : U,
      (mellinPoly θ).rename (σ u) = MvPolynomial.C (((θ (det u)) : ℂˣ) : ℂ) * mellinPoly θ)
    {g : G} (hg : det g = 1) :
    (HPSU θ det σ a).rename (σ g) = HPSU θ det σ a :=
  HPSL_invariant θ det σ a ha hF hg

end OrbitSum

/-! ## 2. The `{0,1}`-witness and the bottom linear forms -/

section Witness

variable {R C : Type*} [Fintype R] [CommGroup C] [Fintype C] [DecidableEq C]

/-- The `{0,1}`-witness of a section `W : R → C` of the line fibration `R × C → R`:
`1_W (v, λ) = 1` iff `λ = W v`. -/
def witness (W : R → C) (q : R × C) : ℂ := if q.2 = W q.1 then 1 else 0

@[simp]
theorem witness_apply (W : R → C) (v : R) (a : C) :
    witness W (v, a) = if a = W v then 1 else 0 := rfl

/-- The range of a witness is the graph of `W`. -/
theorem mem_range_witness_iff (W : R → C) (q : R × C) :
    q ∈ Set.range (fun v => (v, W v)) ↔ q.2 = W q.1 := by
  constructor
  · rintro ⟨v, rfl⟩
    rfl
  · intro h
    exact ⟨q.1, by ext <;> simp [h]⟩

/-- The bottom linear form `Σ_{λ ∈ C} θ(λ)⁻¹ x_{v,λ}` at `v`. -/
def lineEval (θ : C →* ℂˣ) (x : R × C → ℂ) (v : R) : ℂ :=
  ∑ a : C, (((θ a)⁻¹ : ℂˣ) : ℂ) * x (v, a)

/-- The Mellin product is the product of the bottom linear forms. -/
theorem eval_mellinPoly_eq_prod_lineEval (θ : C →* ℂˣ) (x : R × C → ℂ) :
    MvPolynomial.eval x (mellinPoly θ) = ∏ v : R, lineEval θ x v := by
  rw [eval_mellinPoly]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [lineEval]
  exact Finset.sum_congr rfl fun a _ => by rw [Units.val_inv_eq_inv_val]

/-- At the witness the bottom form at `v` is `θ(W v)⁻¹`. -/
theorem lineEval_witness (θ : C →* ℂˣ) (W : R → C) (v : R) :
    lineEval θ (witness W) v = (((θ (W v))⁻¹ : ℂˣ) : ℂ) := by
  rw [lineEval, Finset.sum_eq_single (W v)]
  · simp
  · intro b _ hb
    simp [witness_apply, hb]
  · intro h
    exact absurd (Finset.mem_univ (W v)) h

/-- `F_θ` at the witness: `∏_v θ(W v)⁻¹`. -/
theorem eval_mellinPoly_witness (θ : C →* ℂˣ) (W : R → C) :
    MvPolynomial.eval (witness W) (mellinPoly θ) = ∏ v : R, (((θ (W v))⁻¹ : ℂˣ) : ℂ) := by
  rw [eval_mellinPoly_eq_prod_lineEval]
  exact Finset.prod_congr rfl fun v _ => lineEval_witness θ W v

/-- `F_θ` does not vanish at the witness. -/
theorem eval_mellinPoly_witness_ne_zero (θ : C →* ℂˣ) (W : R → C) :
    MvPolynomial.eval (witness W) (mellinPoly θ) ≠ 0 := by
  rw [eval_mellinPoly_witness]
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
  exact Units.ne_zero ((θ (W v))⁻¹ : ℂˣ)

/-- `F_θ` at the witness is an `m`-th root of unity when `θ ^ m = 1`. -/
theorem eval_mellinPoly_witness_pow_eq_one (θ : C →* ℂˣ) (W : R → C) {m : ℕ}
    (hθ : ∀ z, θ z ^ m = 1) :
    (MvPolynomial.eval (witness W) (mellinPoly θ)) ^ m = 1 := by
  have hfac : ∀ v : R, (((θ (W v))⁻¹ : ℂˣ) : ℂ) ^ m = 1 := by
    intro v
    have hv : (θ (W v)) ^ m = 1 := hθ _
    have hinv : ((θ (W v))⁻¹) ^ m = 1 := by
      rw [inv_pow, hv, inv_one]
    rw [← Units.val_pow_eq_pow_val, hinv, Units.val_one]
  rw [eval_mellinPoly_witness, ← Finset.prod_pow]
  exact Finset.prod_eq_one fun v _ => hfac v

/-- A nontrivial character sums to zero over a finite group. -/
theorem sum_char_inv_eq_zero (θ : C →* ℂˣ) (hθ : θ ≠ 1) :
    ∑ a : C, (((θ a)⁻¹ : ℂˣ) : ℂ) = 0 := by
  have hex : ∃ c : C, θ c ≠ 1 := by
    by_contra h
    push Not at h
    exact hθ (MonoidHom.ext fun c => h c)
  obtain ⟨c, hc⟩ := hex
  have hS : (∑ a : C, (((θ a)⁻¹ : ℂˣ) : ℂ))
      = ∑ a : C, (((θ (c * a))⁻¹ : ℂˣ) : ℂ) :=
    (Equiv.sum_comp (Equiv.mulLeft c) fun a => (((θ a)⁻¹ : ℂˣ) : ℂ)).symm
  have hmul : ∀ a : C, (((θ (c * a))⁻¹ : ℂˣ) : ℂ)
      = (((θ c)⁻¹ : ℂˣ) : ℂ) * (((θ a)⁻¹ : ℂˣ) : ℂ) := by
    intro a
    rw [map_mul, mul_inv_rev, Units.val_mul, mul_comm]
  rw [Finset.sum_congr rfl fun a _ => hmul a, ← Finset.mul_sum] at hS
  have hc1 : (((θ c)⁻¹ : ℂˣ) : ℂ) ≠ 1 := by
    intro h
    apply hc
    have h' : ((θ c)⁻¹ : ℂˣ) = 1 := Units.ext h
    have := congrArg (fun u : ℂˣ => u⁻¹) h'
    simpa using this
  have hzero : (1 - (((θ c)⁻¹ : ℂˣ) : ℂ)) * (∑ a : C, (((θ a)⁻¹ : ℂˣ) : ℂ)) = 0 := by
    rw [sub_mul, one_mul, ← hS, sub_self]
  rcases mul_eq_zero.mp hzero with h | h
  · have hx1 : (((θ c)⁻¹ : ℂˣ) : ℂ) = 1 := by rw [sub_eq_zero.mp h]
    exact absurd hx1 hc1
  · exact h

/-- The bottom form over a whole line vanishes for nontrivial `θ`. -/
theorem lineEval_eq_zero_of_const_one (θ : C →* ℂˣ) (hθ : θ ≠ 1) (x : R × C → ℂ) (v : R)
    (hfull : ∀ a : C, x (v, a) = 1) : lineEval θ x v = 0 := by
  rw [lineEval]
  simp only [hfull, mul_one]
  exact sum_char_inv_eq_zero θ hθ

/-- `F_θ` vanishes when some line carries the constant value `1`. -/
theorem eval_mellinPoly_eq_zero_of_line_full (θ : C →* ℂˣ) (hθ : θ ≠ 1)
    (x : R × C → ℂ) (v : R) (hfull : ∀ a : C, x (v, a) = 1) :
    MvPolynomial.eval x (mellinPoly θ) = 0 := by
  rw [eval_mellinPoly_eq_prod_lineEval]
  exact Finset.prod_eq_zero (Finset.mem_univ v) (lineEval_eq_zero_of_const_one θ hθ x v hfull)

/-- The bottom form of a twisted witness whose preimage meets the line exactly once is
nonzero. -/
theorem lineEval_witness_comp_ne_zero (θ : C →* ℂˣ) (W : R → C) (τ : Equiv.Perm (R × C))
    (v : R) (hun : ∃! a : C, τ (v, a) ∈ Set.range (fun v => (v, W v))) :
    lineEval θ (witness W ∘ τ) v ≠ 0 := by
  obtain ⟨a₀, ha₀, huniq⟩ := hun
  have hzero : ∀ b : C, b ≠ a₀ →
      (((θ b)⁻¹ : ℂˣ) : ℂ) * witness W (τ (v, b)) = 0 := by
    intro b hb
    have hmem : τ (v, b) ∉ Set.range (fun v => (v, W v)) := fun h => hb (huniq b h)
    have hw : witness W (τ (v, b)) = 0 := by
      rw [witness_apply, if_neg]
      intro h
      exact hmem ((mem_range_witness_iff W (τ (v, b))).mpr h)
    rw [hw, mul_zero]
  have hval : (((θ a₀)⁻¹ : ℂˣ) : ℂ) * witness W (τ (v, a₀)) = (((θ a₀)⁻¹ : ℂˣ) : ℂ) := by
    have hw : witness W (τ (v, a₀)) = 1 := by
      rw [witness_apply, if_pos]
      exact (mem_range_witness_iff W (τ (v, a₀))).mp ha₀
    rw [hw, mul_one]
  have hsum : (∑ a : C, (((θ a)⁻¹ : ℂˣ) : ℂ) * witness W (τ (v, a)))
      = (((θ a₀)⁻¹ : ℂˣ) : ℂ) := by
    rw [Finset.sum_eq_single a₀ (fun b _ hb => hzero b hb)
      (fun h => absurd (Finset.mem_univ a₀) h), hval]
  rw [lineEval]
  simp only [Function.comp_apply]
  rw [hsum]
  exact Units.ne_zero ((θ a₀)⁻¹ : ℂˣ)

/-- A twisted Mellin polynomial does not vanish at a witness whose preimage meets every
line exactly once. -/
theorem eval_rename_witness_ne_zero (θ : C →* ℂˣ) (W : R → C) (τ : Equiv.Perm (R × C))
    (hτ : ∀ v : R, ∃! a : C, τ (v, a) ∈ Set.range (fun v => (v, W v))) :
    MvPolynomial.eval (witness W) ((mellinPoly θ).rename τ) ≠ 0 := by
  rw [MvPolynomial.eval_rename]
  rw [eval_mellinPoly_eq_prod_lineEval]
  exact Finset.prod_ne_zero_iff.mpr fun v _ => lineEval_witness_comp_ne_zero θ W τ v (hτ v)

end Witness

/-! ## 3. Orbit sums at the witness -/

section OrbitWitness

variable {G : Type*} [Group G] {T : Type*} [Fintype T] [MulAction G T] {U : Subgroup G}
variable {R C : Type*} [Fintype R] [CommGroup C] [Fintype C] [DecidableEq C]

set_option maxHeartbeats 1000000 in
/-- At the witness, an orbit sum whose non-base summands vanish and whose base
representative lies in `U` takes the value of `F` at the witness. -/
theorem eval_orbitSum_witness (σ : G →* Equiv.Perm (R × C)) (χ : G →* ℂˣ) (a : T → G)
    (F : MvPolynomial (R × C) ℂ)
    (hF : ∀ u : U, F.rename (σ u) = MvPolynomial.C (((χ (u : G)) : ℂˣ) : ℂ) * F)
    (W : R → C) (t₀ : T) (ht₀ : a t₀ ∈ U)
    (hx : ∀ t : T, t ≠ t₀ → MvPolynomial.eval (witness W) (F.rename (σ (a t))) = 0) :
    MvPolynomial.eval (witness W) (orbitSum σ χ a F) = MvPolynomial.eval (witness W) F := by
  have hbase : MvPolynomial.eval (witness W) (F.rename (σ (a t₀)))
      = (((χ (a t₀)) : ℂˣ) : ℂ) * MvPolynomial.eval (witness W) F := by
    rw [hF ⟨a t₀, ht₀⟩, map_mul, MvPolynomial.eval_C]
  rw [orbitSum, map_sum, Finset.sum_eq_single t₀]
  · rw [map_mul, MvPolynomial.eval_C, hbase]
    have hne : (((χ (a t₀)) : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    simp only [Units.val_inv_eq_inv_val]
    first
    | rw [inv_mul_cancel₀ hne, one_mul]
    | rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  · intro t _ ht
    rw [map_mul, MvPolynomial.eval_C, hx t ht, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ t₀) h

/-- Nonvanishing version of `eval_orbitSum_witness`. -/
theorem eval_orbitSum_witness_ne_zero (σ : G →* Equiv.Perm (R × C)) (χ : G →* ℂˣ) (a : T → G)
    (F : MvPolynomial (R × C) ℂ)
    (hF : ∀ u : U, F.rename (σ u) = MvPolynomial.C (((χ (u : G)) : ℂˣ) : ℂ) * F)
    (W : R → C) (t₀ : T) (ht₀ : a t₀ ∈ U)
    (hx : ∀ t : T, t ≠ t₀ → MvPolynomial.eval (witness W) (F.rename (σ (a t))) = 0)
    (hW : MvPolynomial.eval (witness W) F ≠ 0) :
    MvPolynomial.eval (witness W) (orbitSum σ χ a F) ≠ 0 := by
  rw [eval_orbitSum_witness σ χ a F hF W t₀ ht₀ hx]
  exact hW

/-- At the witness, `H` is an `m`-th root of unity when `θ ^ m = 1`. -/
theorem eval_orbitSum_witness_pow_eq_one (σ : G →* Equiv.Perm (R × C)) (χ : G →* ℂˣ)
    (a : T → G) (θ : C →* ℂˣ) {m : ℕ} (hθ : ∀ z, θ z ^ m = 1)
    (hF : ∀ u : U, (mellinPoly θ).rename (σ u)
      = MvPolynomial.C (((χ (u : G)) : ℂˣ) : ℂ) * mellinPoly θ)
    (W : R → C) (t₀ : T) (ht₀ : a t₀ ∈ U)
    (hx : ∀ t : T, t ≠ t₀ → MvPolynomial.eval (witness W) ((mellinPoly θ).rename (σ (a t))) = 0) :
    (MvPolynomial.eval (witness W) (orbitSum σ χ a (mellinPoly θ))) ^ m = 1 := by
  rw [eval_orbitSum_witness σ χ a (mellinPoly θ) hF W t₀ ht₀ hx]
  exact eval_mellinPoly_witness_pow_eq_one θ W hθ

end OrbitWitness

/-! ## 4. The deterministic PIT bypass -/

section PIT

/-- A nonzero univariate polynomial of degree `≤ E` has a nonvanishing integer point in
`{0, …, E}`: the deterministic selection step of Theorem 3.3(2). -/
theorem exists_nat_le_eval_ne_zero {E : ℕ} {Q : Polynomial ℂ} (hQ : Q ≠ 0)
    (hdeg : Q.natDegree ≤ E) :
    ∃ t : ℕ, t ≤ E ∧ Q.eval (t : ℂ) ≠ 0 := by
  by_contra h
  push Not at h
  have heval : ∀ x ∈ ((Finset.range (E + 1)).image (Nat.cast : ℕ → ℂ)), Q.eval x = 0 := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    exact h t (Nat.le_of_lt_succ (Finset.mem_range.mp ht))
  have hcard : Q.natDegree
      < ((Finset.range (E + 1)).image (Nat.cast : ℕ → ℂ)).card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le hdeg
  exact hQ (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q _ heval hcard)

/-- If `Q(t) = ∏_ν H ν t` and `Q(i) ≠ 0` with `deg Q ≤ E`, some integer `t ≤ E` makes all
the `H ν t` nonzero. -/
theorem exists_param_all_ne_zero {E R : ℕ} {H : Fin R → ℂ → ℂ} {Q : Polynomial ℂ}
    (hQ : ∀ t : ℂ, Q.eval t = ∏ ν : Fin R, H ν t) (hi : Q.eval Complex.I ≠ 0)
    (hdeg : Q.natDegree ≤ E) :
    ∃ t : ℕ, t ≤ E ∧ ∀ ν : Fin R, H ν (t : ℂ) ≠ 0 := by
  obtain ⟨t, ht, hne⟩ :=
    exists_nat_le_eval_ne_zero (Q := Q) (fun h => hi (by rw [h]; simp)) hdeg
  refine ⟨t, ht, fun ν => ?_⟩
  have hprod : (∏ ν : Fin R, H ν (t : ℂ)) ≠ 0 := by
    rw [← hQ]
    exact hne
  exact (Finset.prod_ne_zero_iff.mp hprod) ν (Finset.mem_univ ν)

/-- The same selection for a polynomial family along the line `t ↦ a + t b`. -/
theorem exists_param_of_poly_family {R D : ℕ} (H : Fin R → Polynomial ℂ)
    (hD : ∀ ν, (H ν).natDegree ≤ D) (a b : ℂ)
    (hi : (∏ ν : Fin R, (H ν).eval (a + Complex.I * b)) ≠ 0) :
    ∃ t : ℕ, t ≤ R * D ∧ ∀ ν : Fin R, (H ν).eval (a + (t : ℂ) * b) ≠ 0 := by
  let Q : Polynomial ℂ := ∏ ν : Fin R, (H ν).comp (Polynomial.C a + Polynomial.C b * Polynomial.X)
  refine exists_param_all_ne_zero (H := fun ν t => (H ν).eval (a + t * b)) (Q := Q) ?_ ?_ ?_
  · intro t
    rw [Polynomial.eval_prod]
    exact Finset.prod_congr rfl fun ν _ => by
      rw [Polynomial.eval_comp]
      have ht : (Polynomial.C a + Polynomial.C b * Polynomial.X).eval t = a + t * b := by
        simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
          Polynomial.eval_X]
        rw [mul_comm]
      rw [ht]
  · rw [Polynomial.eval_prod]
    have hi' : ∀ ν : Fin R, (H ν).eval (a + Complex.I * b) ≠ 0 := by
      have := Finset.prod_ne_zero_iff.mp hi
      exact fun ν => this ν (Finset.mem_univ ν)
    exact Finset.prod_ne_zero_iff.mpr fun ν _ => by
      rw [Polynomial.eval_comp]
      have hI : (Polynomial.C a + Polynomial.C b * Polynomial.X).eval Complex.I
          = a + Complex.I * b := by
        simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
          Polynomial.eval_X, Complex.I_mul_I]
        ring
      rw [hI]
      exact hi' ν
  · have h1 : ∀ ν : Fin R,
        ((H ν).comp (Polynomial.C a + Polynomial.C b * Polynomial.X)).natDegree ≤ D := by
      intro ν
      refine le_trans Polynomial.natDegree_comp_le ?_
      have hinner : (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · rw [Polynomial.natDegree_C]
          exact zero_le_one
        · refine le_trans Polynomial.natDegree_mul_le ?_
          rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
      calc (H ν).natDegree * (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree
          ≤ D * 1 := mul_le_mul (hD ν) hinner (Nat.zero_le _) (Nat.zero_le _)
        _ = D := mul_one D
    have h2 : (∏ ν : Fin R,
          (H ν).comp (Polynomial.C a + Polynomial.C b * Polynomial.X)).natDegree
        ≤ ∑ ν : Fin R,
          ((H ν).comp (Polynomial.C a + Polynomial.C b * Polynomial.X)).natDegree := by
      simpa using Polynomial.natDegree_prod_le (s := Finset.univ)
        (f := fun ν : Fin R =>
          (H ν).comp (Polynomial.C a + Polynomial.C b * Polynomial.X))
    refine le_trans h2 ?_
    calc ∑ ν : Fin R,
          ((H ν).comp (Polynomial.C a + Polynomial.C b * Polynomial.X)).natDegree
        ≤ ∑ _ν : Fin R, D := Finset.sum_le_sum fun ν _ => h1 ν
      _ = R * D := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end PIT

/-! ## 5. The Route II resolvent-degree bounds `2 g f < 3 log₂ n` -/

section DegreeBounds

/-- A lower bound for `[d]_q`: the last term `q^{d-1}`. -/
theorem pow_le_linNF (q d : ℕ) (hd : 1 ≤ d) : (q : ℤ) ^ (d - 1) ≤ linNF (q : ℤ) d := by
  unfold linNF
  have hmem : d - 1 ∈ Finset.range d := Finset.mem_range.mpr (by omega)
  exact Finset.single_le_sum (f := fun i => (q : ℤ) ^ i)
    (fun i _ => pow_nonneg (Int.natCast_nonneg q) i) hmem

/-- `[d]_q > 0` for `q, d ≥ 1`. -/
theorem linNF_pos (q d : ℕ) (hq : 1 ≤ q) (hd : 1 ≤ d) : 0 < linNF (q : ℤ) d := by
  have h1 : (1 : ℤ) ≤ (q : ℤ) ^ (d - 1) := one_le_pow₀ (by exact_mod_cast hq)
  have h2 := pow_le_linNF q d hd
  linarith

/-- `(d - 1) log q ≤ log [d]_q`. -/
theorem log_pow_le_log_linNF (q d : ℕ) (hq : 2 ≤ q) (hd : 3 ≤ d) :
    ((d : ℝ) - 1) * Real.log q ≤ Real.log (linNF (q : ℤ) d : ℝ) := by
  have hpow : (q : ℝ) ^ (d - 1) ≤ (linNF (q : ℤ) d : ℝ) := by
    have h1 : (q : ℤ) ^ (d - 1) ≤ linNF (q : ℤ) d := pow_le_linNF q d (by omega)
    have h2 : (((q : ℤ) ^ (d - 1) : ℤ) : ℝ) ≤ (linNF (q : ℤ) d : ℝ) := by exact_mod_cast h1
    rwa [Int.cast_pow, Int.cast_natCast] at h2
  have hp : (0 : ℝ) < (q : ℝ) ^ (d - 1) := pow_pos (Nat.cast_pos.mpr (by omega)) _
  have hlog := Real.log_le_log hp hpow
  rw [Real.log_pow] at hlog
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d)]
    norm_num
  rwa [hcast] at hlog

/-- `2 d log q < 3 log [d]_q` for `q ≥ 2`, `d ≥ 3`. -/
theorem two_mul_d_mul_log_lt (q d : ℕ) (hq : 2 ≤ q) (hd : 3 ≤ d) :
    2 * (d : ℝ) * Real.log q < 3 * Real.log (linNF (q : ℤ) d : ℝ) := by
  have hqpos : (0 : ℝ) < Real.log q := Real.log_pos (by exact_mod_cast hq)
  rcases eq_or_lt_of_le hd with h | h
  · rw [← h]
    have hlin : linNF (q : ℤ) 3 = (q : ℤ) ^ 2 + q + 1 := by
      unfold linNF
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      simp
      ring
    have hq2 : ((q : ℤ) ^ 2 : ℝ) < (linNF (q : ℤ) 3 : ℝ) := by
      have h' : (q : ℤ) ^ 2 < linNF (q : ℤ) 3 := by
        rw [hlin]
        omega
      exact_mod_cast h'
    have hcast : ((q : ℤ) ^ 2 : ℝ) = (q : ℝ) ^ 2 := by push_cast; ring
    rw [hcast] at hq2
    have hlog : 2 * Real.log q < Real.log (linNF (q : ℤ) 3 : ℝ) := by
      have h1 : Real.log ((q : ℝ) ^ 2) < Real.log (linNF (q : ℤ) 3 : ℝ) :=
        Real.log_lt_log (by positivity) hq2
      rwa [Real.log_pow] at h1
    norm_num
    linarith
  · have h1 := log_pow_le_log_linNF q d hq (by omega)
    have h2 : 2 * (d : ℝ) * Real.log q < 3 * (((d : ℝ) - 1) * Real.log q) := by
      have hd3 : (0 : ℝ) < (d : ℝ) - 3 := by
        have : (3 : ℝ) < d := by exact_mod_cast h
        linarith
      nlinarith [mul_pos hd3 hqpos]
    linarith

/-- `2 g f log 2 < 3 log [d]_q` for `g ≤ d`, `2^f ≤ q`, `q ≥ 2`, `d ≥ 3`. -/
theorem two_mul_g_mul_f_lt_three_log (q d g f : ℕ) (hq : 2 ≤ q) (hd : 3 ≤ d) (hg : g ≤ d)
    (hf : 2 ^ f ≤ q) :
    2 * (g : ℝ) * (f : ℝ) < 3 * (Real.log (linNF (q : ℤ) d : ℝ) / Real.log 2) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hflog : (f : ℝ) * Real.log 2 ≤ Real.log q := by
    have h2 : (2 : ℝ) ^ f ≤ q := by exact_mod_cast hf
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ f) h2
    rwa [Real.log_pow] at h
  have h1 := two_mul_d_mul_log_lt q d hq hd
  have hgle : (g : ℝ) ≤ (d : ℝ) := by exact_mod_cast hg
  have hkey : 2 * (g : ℝ) * (f : ℝ) * Real.log 2 < 3 * Real.log (linNF (q : ℤ) d : ℝ) := by
    have h0 : (0 : ℝ) ≤ (f : ℝ) * Real.log 2 :=
      mul_nonneg (Nat.cast_nonneg f) hlog2.le
    have hstep : 2 * (g : ℝ) * (f : ℝ) * Real.log 2
        ≤ 2 * (d : ℝ) * ((f : ℝ) * Real.log 2) := by
      nlinarith [mul_le_mul_of_nonneg_right hgle h0]
    have hstep2 : 2 * (d : ℝ) * ((f : ℝ) * Real.log 2) ≤ 2 * (d : ℝ) * Real.log q :=
      mul_le_mul_of_nonneg_left hflog (by positivity)
    linarith
  rw [show 3 * (Real.log (linNF (q : ℤ) d : ℝ) / Real.log 2)
      = 3 * Real.log (linNF (q : ℤ) d : ℝ) / Real.log 2 from by ring]
  exact (lt_div_iff₀ hlog2).mpr (by linarith)

/-- `3 log₂ x ≤ 2 (log₂ x)²` for `x ≥ 3`. -/
theorem three_mul_log2_le_two_mul_sq (x : ℝ) (hx : 3 ≤ x) :
    3 * (Real.log x / Real.log 2) ≤ 2 * (Real.log x / Real.log 2) ^ 2 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : Real.log 3 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have h32 : (3 : ℝ) / 2 < Real.log 3 / Real.log 2 := by
    rw [lt_div_iff₀ hlog2]
    nlinarith [Real.log_two_lt_d9, Real.log_three_gt_d9]
  have hL : (3 : ℝ) / 2 < Real.log x / Real.log 2 :=
    lt_of_lt_of_le h32 (div_le_div_of_nonneg_right hlog3 hlog2.le)
  have hL0 : (0 : ℝ) ≤ Real.log x / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
  nlinarith

/-- The combined Route II degree bound `[A : S] ≤ 2 g f < 2 (log₂ n)²`. -/
theorem routeII_degree_lt_two_sq (q d g f : ℕ) (hq : 2 ≤ q) (hd : 3 ≤ d) (hg : g ≤ d)
    (hf : 2 ^ f ≤ q) :
    2 * (g : ℝ) * (f : ℝ) < 2 * (Real.log (linNF (q : ℤ) d : ℝ) / Real.log 2) ^ 2 := by
  have h1 := two_mul_g_mul_f_lt_three_log q d g f hq hd hg hf
  have hn : (3 : ℝ) ≤ (linNF (q : ℤ) d : ℝ) := by
    have h := pow_le_linNF q d (by omega)
    have h2 : (3 : ℤ) ≤ (q : ℤ) ^ (d - 1) := by
      have hq2 : (2 : ℤ) ≤ q := by exact_mod_cast hq
      calc (3 : ℤ) ≤ 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (d - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ (q : ℤ) ^ (d - 1) := pow_le_pow_left₀ (by norm_num) hq2 _
    have h3 : (3 : ℤ) ≤ linNF (q : ℤ) d := le_trans h2 h
    exact_mod_cast h3
  have h2 := three_mul_log2_le_two_mul_sq (linNF (q : ℤ) d : ℝ) hn
  linarith

end DegreeBounds

/-! ## 6. The boundary `(d, q₀) = (3, 2)` -/

section Boundary

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
variable {c : ℂ} {a diag : Ω → ℂ} {off : Ω → Ω → ℂ}

/-- `G` is 2-transitive on `Ω`: transitive on ordered pairs of distinct points. -/
def TwoTransitive (G : Subgroup (Equiv.Perm Ω)) : Prop :=
  ∀ a b c d : Ω, a ≠ b → c ≠ d → ∃ g ∈ G, g a = c ∧ g b = d

/-- A 2-transitive group is transitive. -/
theorem exists_mem_map_eq_of_twoTransitive [Nontrivial Ω] {G : Subgroup (Equiv.Perm Ω)}
    (hG : TwoTransitive G) (i j : Ω) : ∃ g ∈ G, g i = j := by
  rcases eq_or_ne i j with rfl | hij
  · exact ⟨1, G.one_mem, rfl⟩
  · obtain ⟨k, hk⟩ := exists_ne i
    obtain ⟨k', hk'⟩ := exists_ne j
    obtain ⟨g, hg, h1, -⟩ := hG i k j k' (Ne.symm hk) (Ne.symm hk')
    exact ⟨g, hg, h1⟩

/-- The indicator of a point. -/
def delta (k : Ω) : Ω → ℂ := fun y => if y = k then 1 else 0

/-- Twice the indicator of a point. -/
def twoDelta (k : Ω) : Ω → ℂ := fun y => 2 * delta k y

theorem delta_comp (k : Ω) (g : Equiv.Perm Ω) : delta k ∘ g = delta (g.symm k) := by
  funext y
  simp only [Function.comp_apply, delta]
  by_cases h : y = g.symm k
  · have hg : g y = k := by rw [h]; exact g.apply_symm_apply k
    simp [h, hg]
  · have hg : g y ≠ k := by
      intro hh
      exact h (by rw [← hh]; exact (g.symm_apply_apply y).symm)
    simp [h, hg]

theorem twoDelta_comp (k : Ω) (g : Equiv.Perm Ω) : twoDelta k ∘ g = twoDelta (g.symm k) := by
  funext y
  simp only [Function.comp_apply, twoDelta]
  rw [show delta k (g y) = delta (g.symm k) y from congrFun (delta_comp k g) y]

/-- A quadratic polynomial in explicit form; the off-diagonal part is supported on pairs of
distinct coordinates. -/
def Quad (c : ℂ) (a diag : Ω → ℂ) (off : Ω → Ω → ℂ) : MvPolynomial Ω ℂ :=
  MvPolynomial.C c + (∑ i, MvPolynomial.C (a i) * MvPolynomial.X i)
    + (∑ i, MvPolynomial.C (diag i) * MvPolynomial.X i ^ 2)
    + (∑ p : Ω × Ω, if p.1 = p.2 then 0 else
        MvPolynomial.C (off p.1 p.2) * MvPolynomial.X p.1 * MvPolynomial.X p.2)

/-- A single-term sum of an `if`-expression. -/
theorem sum_ite_single {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    (k : α) (f : α → M) :
    (∑ i, if i = k then f i else 0) = f k := by
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ k) h

theorem eval_Quad_delta (k : Ω) :
    MvPolynomial.eval (delta k) (Quad c a diag off) = c + a k + diag k := by
  have h1 : ∀ i : Ω, a i * delta k i = if i = k then a i else 0 := by
    intro i
    by_cases h : i = k <;> simp [delta, h]
  have h2 : ∀ i : Ω, diag i * (delta k i) ^ 2 = if i = k then diag i else 0 := by
    intro i
    by_cases h : i = k <;> simp [delta, h]
  have h3 : ∀ p : Ω × Ω, MvPolynomial.eval (delta k) (if p.1 = p.2 then 0 else
      MvPolynomial.C (off p.1 p.2) * MvPolynomial.X p.1 * MvPolynomial.X p.2) = 0 := by
    intro p
    by_cases hp : p.1 = p.2
    · simp [hp]
    · by_cases h1' : p.1 = k
      · have h2' : p.2 ≠ k := by rintro rfl; exact hp h1'
        simp [hp, h1', h2', Ne.symm h2', delta]
      · simp [hp, h1', delta]
  rw [Quad]
  simp only [map_add, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
  simp only [h1, h2, h3]
  rw [sum_ite_single, sum_ite_single]
  simp

theorem eval_Quad_two_delta (k : Ω) :
    MvPolynomial.eval (twoDelta k) (Quad c a diag off) = c + 2 * a k + 4 * diag k := by
  have h1 : ∀ i : Ω, a i * twoDelta k i = if i = k then 2 * a i else 0 := by
    intro i
    by_cases h : i = k <;> simp [twoDelta, delta, h] <;> ring
  have h2 : ∀ i : Ω, diag i * (twoDelta k i) ^ 2 = if i = k then 4 * diag i else 0 := by
    intro i
    by_cases h : i = k <;> simp [twoDelta, delta, h] <;> ring
  have h3 : ∀ p : Ω × Ω, MvPolynomial.eval (twoDelta k) (if p.1 = p.2 then 0 else
      MvPolynomial.C (off p.1 p.2) * MvPolynomial.X p.1 * MvPolynomial.X p.2) = 0 := by
    intro p
    by_cases hp : p.1 = p.2
    · simp [hp]
    · by_cases h1' : p.1 = k
      · have h2' : p.2 ≠ k := by rintro rfl; exact hp h1'
        simp [hp, h1', h2', Ne.symm h2', twoDelta, delta]
      · simp [hp, h1', twoDelta, delta]
  rw [Quad]
  simp only [map_add, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
  simp only [h1, h2, h3]
  rw [sum_ite_single, sum_ite_single]
  simp only [Finset.sum_const_zero, add_zero]

theorem eval_Quad_delta_add {i j : Ω} (hij : i ≠ j) :
    MvPolynomial.eval (fun y => delta i y + delta j y) (Quad c a diag off)
      = c + a i + a j + diag i + diag j + off i j + off j i := by
  have hx : ∀ k : Ω, delta i k + delta j k = if k = i ∨ k = j then 1 else 0 := by
    intro k
    by_cases h : k = i
    · simp [delta, h, hij]
    · by_cases h2 : k = j
      · simp [delta, h, h2, hij, Ne.symm hij]
      · simp [delta, h, h2]
  have hsq : ∀ k : Ω, (delta i k + delta j k) ^ 2 = delta i k + delta j k := by
    intro k
    rw [hx k]
    split_ifs <;> norm_num
  have hsum : ∀ f : Ω → ℂ, (∑ k, f k * (delta i k + delta j k)) = f i + f j := by
    intro f
    have hstep : ∀ k : Ω, f k * (delta i k + delta j k)
        = (if k = i then f k else 0) + (if k = j then f k else 0) := by
      intro k
      rw [hx k]
      by_cases h : k = i
      · simp [h, hij]
      · by_cases h2 : k = j <;> simp [h, h2, Ne.symm hij]
    simp only [hstep, Finset.sum_add_distrib]
    rw [sum_ite_single, sum_ite_single]
  have hzero : ∀ k : Ω, k ≠ i → k ≠ j → delta i k + delta j k = 0 := by
    intro k h1 h2
    simp [delta, h1, h2]
  have hoff : (∑ p : Ω × Ω, if p.1 = p.2 then 0 else
      off p.1 p.2 * (delta i p.1 + delta j p.1) * (delta i p.2 + delta j p.2))
      = off i j + off j i := by
    have hsub : ({(i, j), (j, i)} : Finset (Ω × Ω)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert (by simp [hij]), Finset.sum_singleton]
      simp [hij, hij.symm, delta]
    · intro p _ hp
      have hp1 : p ≠ (i, j) := fun h => hp (by rw [h]; simp)
      have hp2 : p ≠ (j, i) := fun h => hp (by rw [h]; simp)
      by_cases hpp : p.1 = p.2
      · simp [hpp]
      · by_cases hpi : p.1 = i
        · have hpj : p.2 ≠ j := by
            intro hh
            exact hp1 (Prod.ext hpi hh)
          have hpj' : p.2 ≠ i := by
            intro hh
            exact hpp (by rw [hpi, hh])
          rw [hzero p.2 hpj' hpj]
          simp
        · by_cases hpj : p.1 = j
          · have hpi' : p.2 ≠ i := by
              intro hh
              exact hp2 (Prod.ext hpj hh)
            have hpi'' : p.2 ≠ j := by
              intro hh
              exact hpp (by rw [hpj, hh])
            rw [hzero p.2 hpi' hpi'']
            simp
          · rw [hzero p.1 hpi hpj]
            simp
  rw [Quad]
  simp only [map_add, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
  simp only [hsq]
  have hpush : ∀ p : Ω × Ω, MvPolynomial.eval (fun y => delta i y + delta j y)
      (if p.1 = p.2 then 0 else
        MvPolynomial.C (off p.1 p.2) * MvPolynomial.X p.1 * MvPolynomial.X p.2)
      = if p.1 = p.2 then 0 else
        off p.1 p.2 * (delta i p.1 + delta j p.1) * (delta i p.2 + delta j p.2) := by
    intro p
    by_cases hp : p.1 = p.2 <;> simp [hp]
  simp only [hpush]
  rw [hsum a, hsum diag, hoff]
  ring

/-- The `2`-transitive invariant theory of a quadratic form: a `G`-invariant quadratic with
symmetric off-diagonal coefficients has constant coefficients. -/
theorem quad_data_const [Nontrivial Ω] {G : Subgroup (Equiv.Perm Ω)} (hG : TwoTransitive G)
    (hoff : ∀ i j, off i j = off j i)
    (hinv : ∀ g ∈ G, (Quad c a diag off).rename g = Quad c a diag off) :
    ∃ a0 α β : ℂ, Quad c a diag off
      = Quad c (fun _ => a0) (fun _ => α) (fun _ _ => β) := by
  classical
  have heval : ∀ (g : Equiv.Perm Ω), g ∈ G → ∀ x : Ω → ℂ,
      MvPolynomial.eval x (Quad c a diag off)
        = MvPolynomial.eval (x ∘ g) (Quad c a diag off) := by
    intro g hg x
    rw [← MvPolynomial.eval_rename, hinv g hg]
  have htrans : ∀ i j : Ω, ∃ g ∈ G, g i = j := fun i j =>
    exists_mem_map_eq_of_twoTransitive hG i j
  have hE1 : ∀ k l : Ω, a k + diag k = a l + diag l := by
    intro k l
    obtain ⟨g, hg, hgl⟩ := htrans l k
    have h := heval g hg (delta k)
    rw [delta_comp, show g.symm k = l by rw [← hgl, Equiv.symm_apply_apply],
      eval_Quad_delta, eval_Quad_delta] at h
    linear_combination h
  have hE2 : ∀ k l : Ω, diag k = diag l := by
    intro k l
    obtain ⟨g, hg, hgl⟩ := htrans l k
    have h1 := heval g hg (delta k)
    have h2 := heval g hg (twoDelta k)
    rw [delta_comp, show g.symm k = l by rw [← hgl, Equiv.symm_apply_apply],
      eval_Quad_delta, eval_Quad_delta] at h1
    rw [twoDelta_comp, show g.symm k = l by rw [← hgl, Equiv.symm_apply_apply],
      eval_Quad_two_delta, eval_Quad_two_delta] at h2
    linear_combination h2 / 2 - h1
  have hA : ∀ k l : Ω, a k = a l := by
    intro k l
    linear_combination hE1 k l - hE2 k l
  have hOff : ∀ i j i' j' : Ω, i ≠ j → i' ≠ j' → off i j = off i' j' := by
    intro i j i' j' hij hi'j'
    obtain ⟨g, hg, hgi, hgj⟩ := hG i j i' j' hij hi'j'
    have h := heval g hg (fun y => delta i' y + delta j' y)
    have hcomp : (fun y => delta i' y + delta j' y) ∘ g = fun y => delta i y + delta j y := by
      funext y
      simp only [Function.comp_apply]
      rw [show delta i' (g y) = delta (g.symm i') y from congrFun (delta_comp i' g) y,
        show delta j' (g y) = delta (g.symm j') y from congrFun (delta_comp j' g) y,
        show g.symm i' = i by rw [← hgi, Equiv.symm_apply_apply],
        show g.symm j' = j by rw [← hgj, Equiv.symm_apply_apply]]
    rw [hcomp, eval_Quad_delta_add (i := i') (j := j') hi'j',
      eval_Quad_delta_add (i := i) (j := j) hij] at h
    have h1 := hE1 i' i
    have h2 := hE1 j' j
    have hsum : off i' j' + off j' i' = off i j + off j i := by
      have h' := h
      rw [hA i' i, hA j' j, hE2 i' i, hE2 j' j] at h'
      linear_combination h'
    rw [hoff j' i', hoff j i] at hsum
    have hsum2 : (2 : ℂ) * off i' j' = 2 * off i j := by
      rw [two_mul, two_mul]
      exact hsum
    exact (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hsum2).symm
  obtain ⟨i₀, j₀, hij₀⟩ := exists_pair_ne Ω
  refine ⟨a i₀, diag i₀, off i₀ j₀, ?_⟩
  have hdiag : ∀ k : Ω, diag k = diag i₀ := fun k => hE2 k i₀
  have hoffc : ∀ i j : Ω, i ≠ j → off i j = off i₀ j₀ := fun i j hij => hOff i j i₀ j₀ hij hij₀
  unfold Quad
  rw [show (∑ i, MvPolynomial.C (a i) * MvPolynomial.X i)
      = ∑ i, MvPolynomial.C (a i₀) * MvPolynomial.X i from
        Finset.sum_congr rfl fun k _ => by rw [hA k i₀]]
  rw [show (∑ i, MvPolynomial.C (diag i) * MvPolynomial.X i ^ 2)
      = ∑ i, MvPolynomial.C (diag i₀) * MvPolynomial.X i ^ 2 from
        Finset.sum_congr rfl fun k _ => by rw [hdiag k]]
  rw [show (∑ p : Ω × Ω, if p.1 = p.2 then 0 else
        MvPolynomial.C (off p.1 p.2) * MvPolynomial.X p.1 * MvPolynomial.X p.2)
      = ∑ p : Ω × Ω, if p.1 = p.2 then 0 else
        MvPolynomial.C (off i₀ j₀) * MvPolynomial.X p.1 * MvPolynomial.X p.2 from by
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hpp : p.1 = p.2
    · simp [hpp]
    · rw [if_neg hpp, if_neg hpp, hoffc p.1 p.2 hpp]]

set_option maxHeartbeats 1000000 in
/-- Rewriting a quadratic with constant coefficients under a permutation. -/
theorem quad_const_rename (g : Equiv.Perm Ω) (c a0 α β : ℂ) :
    (Quad c (fun _ => a0) (fun _ => α) (fun _ _ => β)).rename g
      = Quad c (fun _ => a0) (fun _ => α) (fun _ _ => β) := by
  unfold Quad
  simp only [map_add, map_sum, map_mul, map_pow, MvPolynomial.rename_C, MvPolynomial.rename_X]
  have h1 : (∑ i, MvPolynomial.C a0 * MvPolynomial.X (g i))
      = ∑ i, MvPolynomial.C a0 * MvPolynomial.X i :=
    Equiv.sum_comp g (fun i => MvPolynomial.C a0 * MvPolynomial.X i)
  have h2 : (∑ i, MvPolynomial.C α * MvPolynomial.X (g i) ^ 2)
      = ∑ i, MvPolynomial.C α * MvPolynomial.X i ^ 2 :=
    Equiv.sum_comp g (fun i => MvPolynomial.C α * MvPolynomial.X i ^ 2)
  have h3 : (∑ p : Ω × Ω, (MvPolynomial.rename g)
        (if p.1 = p.2 then 0 else
          MvPolynomial.C β * MvPolynomial.X p.1 * MvPolynomial.X p.2))
      = ∑ p : Ω × Ω, (if p.1 = p.2 then 0 else
        MvPolynomial.C β * MvPolynomial.X p.1 * MvPolynomial.X p.2) := by
    have hterm : ∀ p : Ω × Ω, (MvPolynomial.rename g)
        (if p.1 = p.2 then 0 else
          MvPolynomial.C β * MvPolynomial.X p.1 * MvPolynomial.X p.2)
        = if p.1 = p.2 then 0 else
          MvPolynomial.C β * MvPolynomial.X (g p.1) * MvPolynomial.X (g p.2) := by
      intro p
      by_cases hp : p.1 = p.2
      · simp [hp]
      · have hp' : g p.1 ≠ g p.2 := fun h => hp (g.apply_eq_iff_eq.mp h)
        simp [hp, hp']
    simp only [hterm]
    rw [← Equiv.sum_comp (g.prodCongr g) (fun p : Ω × Ω =>
      if p.1 = p.2 then 0 else MvPolynomial.C β * MvPolynomial.X p.1 * MvPolynomial.X p.2)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Equiv.prodCongr_apply]
    by_cases hp : p.1 = p.2
    · simp [hp]
    · have hp' : g p.1 ≠ g p.2 := fun h => hp (g.apply_eq_iff_eq.mp h)
      simp [hp, hp']
  rw [h1, h2, h3]

/-- An invariant that is a semi-invariant with a nontrivial character vanishes. -/
theorem eq_zero_of_invariant_of_seminvariant {P : MvPolynomial Ω ℂ} {g : Equiv.Perm Ω} {χ : ℂ}
    (hχ : χ ≠ 1) (hinv : P.rename g = P) (hsemi : P.rename g = MvPolynomial.C χ * P) :
    P = 0 := by
  have h : MvPolynomial.C χ * P = P := by rw [← hsemi, hinv]
  have h2 : (MvPolynomial.C χ - 1) * P = 0 := by
    rw [sub_mul, one_mul, h, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exfalso
    have h4 : (MvPolynomial.C χ : MvPolynomial Ω ℂ) = 1 := sub_eq_zero.mp h3
    rw [← MvPolynomial.C_1] at h4
    exact hχ (MvPolynomial.C_injective Ω ℂ h4)
  · exact h3

/-- The boundary `(d, q₀) = (3, 2)`: a quadratic invariant under a 2-transitive group that is
also a semi-invariant with nontrivial character vanishes. -/
theorem quad_eq_zero_of_twoTransitive_of_seminvariant [Nontrivial Ω] {G : Subgroup (Equiv.Perm Ω)}
    (hG : TwoTransitive G) (hoff : ∀ i j, off i j = off j i)
    (hinv : ∀ g ∈ G, (Quad c a diag off).rename g = Quad c a diag off)
    {g : Equiv.Perm Ω} {χ : ℂ} (hχ : χ ≠ 1)
    (hsemi : (Quad c a diag off).rename g = MvPolynomial.C χ * Quad c a diag off) :
    Quad c a diag off = 0 := by
  obtain ⟨a0, α, β, hQ⟩ := quad_data_const hG hoff hinv
  have hfix : (Quad c a diag off).rename g = Quad c a diag off := by
    rw [hQ, quad_const_rename, ← hQ]
  exact eq_zero_of_invariant_of_seminvariant hχ hfix hsemi

/-- The boundary with a character `θ ∘ det`: if `θ(det g) ≠ 1`, the quadratic
`θ ∘ det`-semi-invariant vanishes. -/
theorem quad_eq_zero_of_twoTransitive_of_char [Nontrivial Ω] {G : Subgroup (Equiv.Perm Ω)}
    (hG : TwoTransitive G) (hoff : ∀ i j, off i j = off j i)
    (hinv : ∀ g ∈ G, (Quad c a diag off).rename g = Quad c a diag off)
    {C₀ : Type*} [CommGroup C₀] (θ : C₀ →* ℂˣ) (det : Equiv.Perm Ω →* C₀)
    {g : Equiv.Perm Ω} (hg : θ (det g) ≠ 1)
    (hsemi : (Quad c a diag off).rename g
      = MvPolynomial.C (((θ (det g)) : ℂˣ) : ℂ) * Quad c a diag off) :
    Quad c a diag off = 0 :=
  quad_eq_zero_of_twoTransitive_of_seminvariant (χ := (((θ (det g)) : ℂˣ) : ℂ)) hG hoff hinv
    (fun h => hg (Units.ext h)) hsemi

end Boundary

