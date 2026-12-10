import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-!
# Orientation of the combined point/hyperplane action

`GaloisGroups.E2E.Primitive.PaperCore.Dispatch.GraphOrientation`

This module formalizes `sec_route2.tex` Step 3(3) (`Graph orientation Θ_ori`) together with
the graph-orientation part of the route-2 correctness argument
(`research/paper_m8/sec_route2.tex`), and the corresponding item `V5 B-01` of the adversarial
review.

The point set `P` and the hyperplane set `H` of the combined object `Π^± = P ⊔ H` are swapped by
the graph involution `γ`, and `G⁺ = G ∩ Stab(P)` is the orientation-preserving subgroup.  The
paper uses the signed indicator `(1, …, 1, -1, …, -1)` on `{y_P} ⊔ {y^*_H}` to produce a separator
`Θ_ori` that is fixed by `G⁺` and negated by the graph element `γ`; its square is then fixed by all
of `G`.  The same mechanism makes the `P`-part `R_{PG}(Y) = ∏_P (Y - y_P)` of the point product
invariant under `G⁺`, hence defined over the fixed field `K⁺`.

## Main results

* `sum_eq_zero_of_odd_involution`: a `K`-valued function that is odd under an involution sums to
  `0` when `2 ≠ 0` in `K`.
* `sum_compl_eq_neg_sum`: if `t` is odd under an involution, the sum over the complement is the
  negative of the sum over `P`.
* `sum_compl_eq_sum_comp_involution`: `∑_{Pᶜ} t = ∑_{P} t ∘ γ` when `γ '' P = Pᶜ`.
* `smulFinset`: the action of `g : G` on finite point sets, with `mem_smulFinset`,
  `smul_mem_smulFinset`, `smulFinset_one`, `smulFinset_mul` and `sum_smulFinset`.
* `OrientationPlus`: `G⁺ = {g : G | g • P = P}`, the stabilizer of `P` inside `G`.
* `orientationSum` (`Θ = ∑_{x ∈ P} t x`) and `orientationSumTwist`
  (`g · Θ = ∑_{x ∈ P} t (g⁻¹ • x)`).
* `orientationSumTwist_eq_of_mem`: `g · Θ = Θ` for `g ∈ G⁺`.
* `orientationSumTwist_eq_neg_of_not_mem`: `g · Θ = -Θ` for `g ∉ G⁺`, provided `G` permutes the
  two parts `{P, Pᶜ}`.
* `orientationSumTwist_sq`: `(g · Θ)^2 = Θ^2` for every `g : G`, so `Θ^2` is a `G`-invariant.
* `OrientationPlus.index_le_two`: `[G : G⁺] ≤ 2`.
* `orbitProduct` (`R^± = ∏_{x : X} (Y - y x)`) and `partProduct` (`R_P = ∏_{x ∈ P} (Y - y x)`),
  with `partProduct_mul_partProduct_compl` (`R^± = R_P · R_{Pᶜ}`).
* `map_orbitProduct`: `R^±` is fixed by every `g : G` (coefficientwise action), for an
  equivariant `y : X → L` and `G ≤ Gal(L/K)`.
* `map_partProduct`: `R_P` is fixed by every `g ∈ G⁺`.
* `coeff_orbitProduct_mem_fixedField`, `coeff_partProduct_mem_fixedField`: the coefficients of
  `R^±` lie in `L^G` and those of `R_P` in `L^{G⁺} = K⁺` (via
  `IntermediateField.mem_fixedField_iff`).  This is the resolution of the `γ ∈ G` rationality
  blocker.
* `exists_power_sum_ne`: for a partition `X = P ⊔ H` with `P` nonempty and an injective `z : X → K`
  with nonzero values, some exponent `1 ≤ e ≤ |X|` separates the two parts,
  `∑_{P} z^e ≠ ∑_{H} z^e`; `exists_orientationSum_pow_ne` states it for the orientation sums.
  This is the existence of the separating exponent `e_pow` used by Step 4.

The separating exponent `e_pow` is formalized as well: `exists_power_sum_ne` exhibits an exponent
`1 ≤ e ≤ |X|` at which the two parts of `Π^±` differ, from the invertibility of the Vandermonde
matrix `(z x ^ e)` on the distinct nonzero values; `exists_orientationSum_pow_ne` restates it for
the orientation sums `Θ`.

## References

* `research/paper_m8/sec_route2.tex`, Step 3(3) (`Θ_ori`), Step 4 (resolvent over `K⁺`).
* `research/paper_m8/ADVERSARIAL_REVIEW_V5_EXTERNAL.md`, item `B-01`.
-/

noncomputable section

namespace GaloisGroups.E2E.Primitive.PaperCore.Dispatch

open Finset

set_option linter.unusedSectionVars false

/-! ## 1. The `γ`-pairing and the vanishing of the total trace -/

section Pairing

variable {X K : Type*} [Fintype X] [Field K]

/-- A `K`-valued function that is odd under an involution of the finite index set has total sum
`0`, provided `2 ≠ 0` in `K`.  This is the `γ`-pairing of `Π^± = P ⊔ H`: the involution has no
fixed contribution because `t x = -t x` forces `t x = 0`. -/
theorem sum_eq_zero_of_odd_involution (γ : X ≃ X) (t : X → K) (h2 : (2 : K) ≠ 0)
    (hγ : ∀ x, t (γ x) = -t x) : ∑ x, t x = 0 := by
  have hsum : ∑ x, t (γ x) = ∑ x, t x :=
    Fintype.sum_equiv γ (fun x => t (γ x)) t (fun _ => rfl)
  have hneg : ∑ x, t (γ x) = -∑ x, t x := by
    have h1 : ∑ x, t (γ x) = ∑ x, -t x := Finset.sum_congr rfl fun x _ => hγ x
    rw [h1, Finset.sum_neg_distrib]
  have heq : ∑ x, t x = -∑ x, t x := hsum.symm.trans hneg
  have hmul : (2 : K) * ∑ x, t x = 0 := by
    rw [two_mul]
    nth_rewrite 2 [heq]
    exact add_neg_cancel _
  exact (mul_eq_zero.mp hmul).resolve_left h2

/-- Under the same hypotheses, the sum over the complement `Pᶜ = H` is the negative of the sum
over `P`: the two parts add up to the vanishing total. -/
theorem sum_compl_eq_neg_sum [DecidableEq X] (γ : X ≃ X) (P : Finset X)
    (t : X → K) (h2 : (2 : K) ≠ 0) (hγ : ∀ x, t (γ x) = -t x) :
    ∑ x ∈ Pᶜ, t x = -∑ x ∈ P, t x := by
  have htotal : ∑ x, t x = 0 := sum_eq_zero_of_odd_involution γ t h2 hγ
  have hsplit : (∑ x ∈ P, t x) + (∑ x ∈ Pᶜ, t x) = 0 := by
    rw [Finset.sum_add_sum_compl, htotal]
  exact eq_neg_of_add_eq_zero_right hsplit

/-- The complementary sum rewritten through the `γ`-action: `∑_{H} t = ∑_{P} t ∘ γ`. -/
theorem sum_compl_eq_sum_comp_involution [DecidableEq X] (γ : X ≃ X) (P : Finset X)
    (hγP : Finset.image (fun x => γ x) P = Pᶜ) (t : X → K) :
    ∑ x ∈ Pᶜ, t x = ∑ x ∈ P, t (γ x) := by
  rw [← hγP]
  exact Finset.sum_image (s := P) (f := t) (g := fun x => γ x)
    (fun x _ y _ h => γ.injective h)

end Pairing

/-! ## 2. The action of `G` on finite point sets -/

section SmulFinset

variable {G X : Type*} [Group G] [MulAction G X] [DecidableEq X]

/-- The image of a finite point set under `g : G`.  This is the pointwise action of `G` on
`Finset X` written out explicitly (it is `P.map (MulAction.toPerm g).toEmbedding`). -/
def smulFinset (g : G) (P : Finset X) : Finset X := P.image fun x => g • x

/-- Membership in the transported point set: `x ∈ g • P ↔ g⁻¹ • x ∈ P`. -/
theorem mem_smulFinset {g : G} {P : Finset X} {x : X} :
    x ∈ smulFinset g P ↔ g⁻¹ • x ∈ P := by
  rw [smulFinset, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rwa [inv_smul_smul]
  · intro h
    exact ⟨g⁻¹ • x, h, smul_inv_smul g x⟩

/-- The transported set is also `x ∈ P` iff `g • x ∈ g • P`. -/
theorem smul_mem_smulFinset {g : G} {P : Finset X} {x : X} :
    g • x ∈ smulFinset g P ↔ x ∈ P := by
  rw [mem_smulFinset, inv_smul_smul]

/-- If `g` preserves the point set `P`, membership in `P` is equivalent to membership of the
`g`-image. -/
theorem mem_iff_smul_mem_of_smulFinset_eq {g : G} {P : Finset X} (hP : smulFinset g P = P)
    {x : X} : x ∈ P ↔ g • x ∈ P := by
  constructor
  · intro h
    rw [← hP]
    exact smul_mem_smulFinset.mpr h
  · intro h
    rw [← hP] at h
    exact smul_mem_smulFinset.mp h

/-- Transport by the identity. -/
@[simp]
theorem smulFinset_one (P : Finset X) : smulFinset (1 : G) P = P := by
  ext x
  rw [mem_smulFinset]
  simp

/-- Transport is a group action. -/
theorem smulFinset_mul (g h : G) (P : Finset X) :
    smulFinset (g * h) P = smulFinset g (smulFinset h P) := by
  ext x
  rw [mem_smulFinset, mem_smulFinset, mem_smulFinset, mul_inv_rev, mul_smul]

/-- Summing over a transported point set is the same as summing the transported values. -/
theorem sum_smulFinset {M : Type*} [AddCommMonoid M] (t : X → M) (g : G) (P : Finset X) :
    ∑ x ∈ smulFinset g P, t x = ∑ x ∈ P, t (g • x) := by
  rw [smulFinset]
  exact Finset.sum_image (s := P) (f := t) (g := fun x => g • x)
    (fun x _ y _ h => MulAction.injective g h)

end SmulFinset

/-! ## 3. The orientation separator `Θ_ori`

`Θ = ∑_{x ∈ P} t x` with `t` odd under `γ`, and the coefficientwise twist
`g · Θ = ∑_{x ∈ P} t (g⁻¹ • x)`.  `G⁺` is the stabilizer of `P`. -/

section Orientation

variable {G X K : Type*} [Group G] [MulAction G X] [Fintype X] [DecidableEq X] [Field K]

/-- `G⁺ = G ∩ Stab(P)`: the orientation-preserving part of `G`.  Its elements fix `P` setwise. -/
def OrientationPlus (P : Finset X) : Subgroup G where
  carrier := {g | smulFinset g P = P}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    show smulFinset (a * b) P = P
    rw [smulFinset_mul, hb, ha]
  inv_mem' := by
    intro a ha
    show smulFinset a⁻¹ P = P
    have h : smulFinset a⁻¹ (smulFinset a P) = P := by
      rw [← smulFinset_mul, inv_mul_cancel, smulFinset_one]
    rwa [ha] at h

@[simp]
theorem mem_OrientationPlus {P : Finset X} {g : G} : g ∈ OrientationPlus P ↔ smulFinset g P = P :=
  Iff.rfl

/-- The orientation separator `Θ_ori = ∑_{P} t` (the hyperplane part is the `γ`-image of the
point part, so it is already encoded in the pairing of `t`). -/
def orientationSum (P : Finset X) (t : X → K) : K := ∑ x ∈ P, t x

/-- The twisted separator `g · Θ = ∑_{x ∈ P} t (g⁻¹ • x)`, i.e. the coefficientwise action of `g`
on the values `t`. -/
def orientationSumTwist (P : Finset X) (t : X → K) (g : G) : K := ∑ x ∈ P, t (g⁻¹ • x)

/-- The twist by a permutation of the index set: `∑_{x ∈ P} t (g⁻¹ • x) = ∑_{y ∈ g⁻¹ • P} t y`. -/
theorem orientationSumTwist_eq_sum_smul (P : Finset X) (t : X → K) (g : G) :
    orientationSumTwist P t g = ∑ y ∈ smulFinset g⁻¹ P, t y := by
  unfold orientationSumTwist
  exact Finset.sum_bijective (fun x => g⁻¹ • x)
    ⟨MulAction.injective _, MulAction.surjective _⟩
    (fun _ => Iff.symm smul_mem_smulFinset) (fun i _ => rfl)

/-- `G⁺` fixes `Θ`: the sum is over the same set `P`. -/
theorem orientationSumTwist_eq_of_mem {P : Finset X} {t : X → K} {g : G}
    (hg : g ∈ OrientationPlus P) : orientationSumTwist P t g = orientationSum P t := by
  have hP : smulFinset g⁻¹ P = P := mem_OrientationPlus.mp (inv_mem hg)
  rw [orientationSumTwist_eq_sum_smul, hP, orientationSum]

/-- `G \ G⁺` negates `Θ`: if `g • P = Pᶜ`, the twisted sum runs over `H = Pᶜ`, whose value is
`-Θ` by the `γ`-pairing. -/
theorem orientationSumTwist_eq_neg_of_not_mem {P : Finset X} {t : X → K} (γ : X ≃ X)
    (h2 : (2 : K) ≠ 0) (hγ : ∀ x, t (γ x) = -t x)
    (hP : ∀ g : G, smulFinset g P = P ∨ smulFinset g P = Pᶜ) {g : G}
    (hg : g ∉ OrientationPlus P) : orientationSumTwist P t g = -orientationSum P t := by
  have hgP : smulFinset g P = Pᶜ :=
    (hP g).resolve_left fun h => hg (mem_OrientationPlus.mpr h)
  have hginvP : smulFinset g⁻¹ P = Pᶜ := by
    refine (hP g⁻¹).resolve_left ?_
    intro h
    refine hg (mem_OrientationPlus.mpr ?_)
    calc smulFinset g P = smulFinset g (smulFinset g⁻¹ P) := by rw [h]
      _ = smulFinset (g * g⁻¹) P := by rw [smulFinset_mul]
      _ = P := by rw [mul_inv_cancel, smulFinset_one]
  rw [orientationSumTwist_eq_sum_smul, hginvP, orientationSum]
  exact sum_compl_eq_neg_sum γ P t h2 hγ

/-- The square of the separator is invariant under all of `G`: `Θ` is fixed or negated by each
`g`, so `(g · Θ)^2 = Θ^2`.  In the paper this is the statement that `Θ_ori^2` is a rational
integer fixed by `G`. -/
theorem orientationSumTwist_sq {P : Finset X} {t : X → K} (γ : X ≃ X)
    (h2 : (2 : K) ≠ 0) (hγ : ∀ x, t (γ x) = -t x)
    (hP : ∀ g : G, smulFinset g P = P ∨ smulFinset g P = Pᶜ) (g : G) :
    orientationSumTwist P t g ^ 2 = orientationSum P t ^ 2 := by
  by_cases hg : g ∈ OrientationPlus P
  · rw [orientationSumTwist_eq_of_mem hg]
  · rw [orientationSumTwist_eq_neg_of_not_mem γ h2 hγ hP hg, neg_sq]

/-- The inverse of an element outside `G⁺` also swaps the two parts `{P, Pᶜ}`. -/
theorem smulFinset_inv_eq_compl {P : Finset X} {g : G}
    (hP : ∀ g : G, smulFinset g P = P ∨ smulFinset g P = Pᶜ) (hg : g ∉ OrientationPlus P) :
    smulFinset g⁻¹ P = Pᶜ := by
  refine (hP g⁻¹).resolve_left ?_
  intro h
  refine hg (mem_OrientationPlus.mpr ?_)
  calc smulFinset g P = smulFinset g (smulFinset g⁻¹ P) := by rw [h]
    _ = smulFinset (g * g⁻¹) P := by rw [smulFinset_mul]
    _ = P := by rw [mul_inv_cancel, smulFinset_one]

/-- An element outside `G⁺` carries the complement back to the point part. -/
theorem smulFinset_compl_eq {P : Finset X} {g : G}
    (hP : ∀ g : G, smulFinset g P = P ∨ smulFinset g P = Pᶜ) (hg : g ∉ OrientationPlus P) :
    smulFinset g Pᶜ = P := by
  rw [← smulFinset_inv_eq_compl hP hg, ← smulFinset_mul, mul_inv_cancel, smulFinset_one]

/-- `[G : G⁺] ≤ 2`: `G` acts on the two parts `{P, Pᶜ}`, so `G⁺` is the stabilizer of one of them
and has at most two cosets. -/
theorem OrientationPlus.index_le_two {P : Finset X}
    (hP : ∀ g : G, smulFinset g P = P ∨ smulFinset g P = Pᶜ) :
    (OrientationPlus (G := G) P).index ≤ 2 := by
  by_cases hall : ∀ g : G, smulFinset g P = P
  · have htop : OrientationPlus (G := G) P = ⊤ := by
      rw [eq_top_iff]
      intro g _
      exact mem_OrientationPlus.mpr (hall g)
    rw [htop, Subgroup.index_top]
    norm_num
  · push Not at hall
    obtain ⟨g₀, hg₀⟩ := hall
    have hg₀' : g₀ ∉ OrientationPlus P := fun h => hg₀ (mem_OrientationPlus.mp h)
    have hidx : (OrientationPlus (G := G) P).index = 2 := by
      rw [Subgroup.index_eq_two_iff]
      refine ⟨g₀, fun b => ?_⟩
      rw [xor_iff_iff_not]
      constructor
      · intro hbg hb
        exact hg₀' (by
          have h : b⁻¹ * (b * g₀) ∈ OrientationPlus P := mul_mem (inv_mem hb) hbg
          rwa [inv_mul_cancel_left] at h)
      · intro hb
        have hg₀P : smulFinset g₀ P = Pᶜ :=
          (hP g₀).resolve_left fun h => hg₀' (mem_OrientationPlus.mpr h)
        refine mem_OrientationPlus.mpr ?_
        rw [smulFinset_mul, hg₀P, smulFinset_compl_eq hP hb]
    rw [hidx]

end Orientation

/-! ## 4. The point product `R^±` and its `P`-part `R_P` -/

section Polynomial

variable {G X K L : Type*} [Group G] [MulAction G X] [Fintype X] [DecidableEq X]
  [Field K] [Field L] [Algebra K L]

/-- `y : X → L` is equivariant for the action of `G` on `X` and the action of `ρ G` on `L`. -/
def IsEquivariant (ρ : G →* (L ≃ₐ[K] L)) (y : X → L) : Prop :=
  ∀ (g : G) (x : X), y (g • x) = (ρ g : L →+* L) (y x)

/-- The combined point/hyperplane product `R^±(Y) = ∏_{x : X} (Y - y x)`, where the hyperplane
values are the conjugate values `y_H^*` at the points of `H = Pᶜ`. -/
def orbitProduct (y : X → L) : Polynomial L :=
  ∏ x : X, (Polynomial.X - Polynomial.C (y x))

/-- The point part `R_P(Y) = ∏_{x ∈ P} (Y - y x)`. -/
def partProduct (P : Finset X) (y : X → L) : Polynomial L :=
  ∏ x ∈ P, (Polynomial.X - Polynomial.C (y x))

/-- Splitting `R^± = R_P · R_{Pᶜ}` of the combined product into the point and hyperplane parts. -/
theorem partProduct_mul_partProduct_compl (P : Finset X) (y : X → L) :
    partProduct P y * partProduct Pᶜ y = orbitProduct y := by
  unfold partProduct orbitProduct
  exact Finset.prod_mul_prod_compl P _

/-- `R^±` is fixed by every element of `G` under the coefficientwise action, because `y` is
equivariant and `X` is homogeneous. -/
theorem map_orbitProduct {ρ : G →* (L ≃ₐ[K] L)} {y : X → L} (hy : IsEquivariant ρ y)
    (g : G) : (orbitProduct y).map (ρ g : L →+* L) = orbitProduct y := by
  have h : ∏ x : X, (Polynomial.X - Polynomial.C ((ρ g : L →+* L) (y x)))
      = ∏ x : X, (Polynomial.X - Polynomial.C (y x)) := by
    refine Fintype.prod_equiv (MulAction.toPerm g) _ _ fun x => ?_
    rw [MulAction.toPerm_apply, hy g x]
  rw [orbitProduct, Polynomial.map_prod]
  simpa only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using h

/-- `R_P` is fixed by `G⁺`: the product runs over `P` and `g ∈ G⁺` preserves `P`. -/
theorem map_partProduct {ρ : G →* (L ≃ₐ[K] L)} {P : Finset X} {y : X → L}
    (hy : IsEquivariant ρ y) {g : G} (hg : g ∈ OrientationPlus P) :
    (partProduct P y).map (ρ g : L →+* L) = partProduct P y := by
  have hP : smulFinset g P = P := mem_OrientationPlus.mp hg
  have h : ∏ x ∈ P, (Polynomial.X - Polynomial.C ((ρ g : L →+* L) (y x)))
      = ∏ x ∈ P, (Polynomial.X - Polynomial.C (y x)) := by
    refine Finset.prod_bijective (fun x => g • x)
      ⟨MulAction.injective g, MulAction.surjective g⟩ (fun x => ?_) (fun x => ?_)
    · exact mem_iff_smul_mem_of_smulFinset_eq hP
    · intro _
      rw [hy g x]
  rw [partProduct, Polynomial.map_prod]
  simpa only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using h

/-- The coefficients of `R^±` lie in the fixed field `L^G`. -/
theorem coeff_orbitProduct_mem_fixedField {ρ : G →* (L ≃ₐ[K] L)} {y : X → L}
    (hy : IsEquivariant ρ y) (n : ℕ) :
    (orbitProduct y).coeff n ∈ IntermediateField.fixedField ρ.range := by
  rw [IntermediateField.mem_fixedField_iff]
  rintro f hf
  obtain ⟨g, -, rfl⟩ := hf
  have h : (ρ g : L →+* L) ((orbitProduct y).coeff n) = (orbitProduct y).coeff n := by
    rw [← Polynomial.coeff_map, map_orbitProduct hy]
  exact h

/-- The coefficients of `R_P` lie in `K⁺ = L^{G⁺}`: the resolution of the `γ ∈ G` rationality
blocker. -/
theorem coeff_partProduct_mem_fixedField {ρ : G →* (L ≃ₐ[K] L)} {P : Finset X} {y : X → L}
    (hy : IsEquivariant ρ y) (n : ℕ) :
    (partProduct P y).coeff n ∈ IntermediateField.fixedField ((OrientationPlus P).map ρ) := by
  rw [IntermediateField.mem_fixedField_iff]
  rintro f hf
  obtain ⟨g, hg, rfl⟩ := hf
  have h : (ρ g : L →+* L) ((partProduct P y).coeff n) = (partProduct P y).coeff n := by
    rw [← Polynomial.coeff_map, map_partProduct hy hg]
  exact h

end Polynomial

/-! ## 5. The separating exponent

The paper picks `e_pow` as the least `e ∈ [1, 2M]` with `∑_P y_P^e ≠ ∑_H y_H^{*e}`.  It exists
because the `2M × 2M` Vandermonde matrix `(z_i^e)` on the distinct nonzero `z_i ∈ {y_P} ⊔ {y_H^*}`
is invertible, so the signed indicator vector `(1, …, 1, -1, …, -1)` is not in its kernel. -/

section SeparatingExponent

variable {X K : Type*} [Fintype X] [DecidableEq X] [Field K]

/-- **Separating exponent.**  Let `P ⊔ H` be a partition of a finite set `X` with `P` nonempty,
and let `z : X → K` be injective with nonzero values.  Then some exponent `e` with
`1 ≤ e ≤ |X|` separates the two parts:
`∑_{x ∈ P} z x ^ e ≠ ∑_{x ∈ H} z x ^ e`.

The signed indicator `δ = 1` on `P` and `-1` on `H` is nonzero, while a vanishing of all the
differences would put it in the kernel of the Vandermonde matrix `(z x ^ e)_{x, 1 ≤ e ≤ |X|}`,
whose columns are linearly independent. -/
theorem exists_power_sum_ne (P H : Finset X) (hdisj : Disjoint P H)
    (hunion : P ∪ H = Finset.univ) (hP : P.Nonempty)
    (z : X → K) (hinj : Function.Injective z) (hne : ∀ x, z x ≠ 0) :
    ∃ e : ℕ, 1 ≤ e ∧ e ≤ Fintype.card X ∧
      ∑ x ∈ P, z x ^ e ≠ ∑ x ∈ H, z x ^ e := by
  classical
  by_contra h
  simp only [not_exists, not_and, ne_eq, not_not] at h
  -- The signed indicator `δ` and the identity `∑ δ · z^e = ∑_P z^e - ∑_H z^e`.
  let δ : X → K := fun x => if x ∈ P then 1 else -1
  have hdelta : ∀ e : ℕ, ∑ x, δ x * z x ^ e = (∑ x ∈ P, z x ^ e) - ∑ x ∈ H, z x ^ e := by
    intro e
    have hsplit : ∑ x, δ x * z x ^ e
        = (∑ x ∈ P, δ x * z x ^ e) + ∑ x ∈ H, δ x * z x ^ e := by
      rw [← hunion, Finset.sum_union hdisj]
    rw [hsplit]
    have hP' : ∑ x ∈ P, δ x * z x ^ e = ∑ x ∈ P, z x ^ e :=
      Finset.sum_congr rfl fun x hx => by simp [δ, hx]
    have hH' : ∑ x ∈ H, δ x * z x ^ e = -∑ x ∈ H, z x ^ e := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x hx => by
        have hxP : x ∉ P := Finset.disjoint_right.mp hdisj hx
        simp [δ, hxP]
    rw [hP', hH', sub_eq_add_neg]
  -- Reindex `X` along `e₀ : X ≃ Fin |X|`: the exponents `1, …, |X|` give a Vandermonde kernel vector.
  let e₀ : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  have hrow : ∀ i : Fin (Fintype.card X),
      ∑ j : Fin (Fintype.card X), (δ (e₀.symm j) * z (e₀.symm j)) * z (e₀.symm j) ^ (i : ℕ)
        = 0 := by
    intro i
    have hsum : (∑ x ∈ P, z x ^ ((i : ℕ) + 1)) = ∑ x ∈ H, z x ^ ((i : ℕ) + 1) :=
      h ((i : ℕ) + 1) (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_of_lt i.isLt)
    have hreindex :
        ∑ j : Fin (Fintype.card X), (δ (e₀.symm j) * z (e₀.symm j)) * z (e₀.symm j) ^ (i : ℕ)
          = ∑ x, δ x * z x ^ ((i : ℕ) + 1) :=
      Fintype.sum_equiv e₀.symm _ _ fun j => by
        show δ (e₀.symm j) * z (e₀.symm j) * z (e₀.symm j) ^ (i : ℕ)
            = δ (e₀.symm j) * z (e₀.symm j) ^ ((i : ℕ) + 1)
        rw [pow_succ]
        ring
    rw [hreindex, hdelta ((i : ℕ) + 1), hsum, sub_self]
  -- Vandermonde invertibility forces the reindexed indicator to vanish.
  have hv : (fun j : Fin (Fintype.card X) => δ (e₀.symm j) * z (e₀.symm j)) = 0 :=
    Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (f := fun j : Fin (Fintype.card X) => z (e₀.symm j))
      (v := fun j : Fin (Fintype.card X) => δ (e₀.symm j) * z (e₀.symm j))
      (fun _ _ hab => e₀.symm.injective (hinj hab)) hrow
  obtain ⟨x₀, hx₀⟩ := hP
  have hzero : δ x₀ * z x₀ = 0 := by
    have h1 := congrFun hv (e₀ x₀)
    simpa using h1
  have hδ : δ x₀ = 1 := by simp [δ, hx₀]
  rw [hδ, one_mul] at hzero
  exact hne x₀ hzero

/-- The separating exponent in the orientation notation: some `e ∈ [1, |X|]` makes the
orientation sums of the power values `z ^ e` differ on the two parts. -/
theorem exists_orientationSum_pow_ne (P H : Finset X) (hdisj : Disjoint P H)
    (hunion : P ∪ H = Finset.univ) (hP : P.Nonempty)
    (z : X → K) (hinj : Function.Injective z) (hne : ∀ x, z x ≠ 0) :
    ∃ e : ℕ, 1 ≤ e ∧ e ≤ Fintype.card X ∧
      orientationSum P (fun x => z x ^ e) ≠ orientationSum H (fun x => z x ^ e) := by
  simpa [orientationSum] using exists_power_sum_ne P H hdisj hunion hP z hinj hne

end SeparatingExponent

end GaloisGroups.E2E.Primitive.PaperCore.Dispatch
