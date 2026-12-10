import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic

/-!
# Affine `F₂`-combinatorics, orbit degrees and tensor finrank

`GaloisGroups.E2E.Primitive.PaperCore.AffineKernels.AffineChar2AndTensor`

This module formalizes three independent cores of the paper's affine and tensor layers.

## 1. The invariant set `E₄` of zero-sum quadruples (`V3 C-01`, `V5 C-04`)

In `V = F₂^n` let `E₄` be the set of 4-element finsets with zero sum. `E4_map` shows
that any injective additive self-map sends `E₄` into itself, hence so do translations
(`E4_translate`) and symplectic (indeed all linear) equivalences (`E4_linearEquiv`).
`E4_eq_of_subset` is the uniqueness statement: a 3-subset `T` is contained in at most
one member of `E₄`, and the unique candidate is `insert (-∑ T) T`
(`E4_eq_insert_neg_sum`).

The converse direction (a translation-invariant family of 4-sets with the 3-subset
uniqueness lies in `E₄`) is not formalized here: the argument pairs a point `x` with its
image under an involution and needs invariance under the linear part of the affine
action, not only under translations.

## 2. Orbit degree of an orbit polynomial (`Prop D.11`, `Lem G.15`)

For a finite group `H` acting on a finite set `Δ`, the orbit of `δ` has cardinal
`[H : H₁] = (stabilizer H δ).index` (`card_orbit_eq_index`), and the orbit polynomial
`∏_{δ' ∈ orbit} (Y - y δ')` has degree `|orbit| = H₁.index` (`natDegree_orbitPolynomial`).
This is the formal content of `deg u_{1,0} = |H̄₁|`: the degree of the irreducible factor
attached to an orbit is the index of the point stabilizer.

## 3. Root-fibre tensor finrank (`Lem F.27`)

For a root space `R` of dimension `b` and a `W`-space of dimension `c`, the root fibre
`R ⊗ W` has dimension `b * c` (`finrank_tensorProduct_eq`), so it is a line for `b = 1`
(`finrank_tensorProduct_line`), a plane for `b = 2` (`finrank_tensorProduct_plane`) and
has dimension at least `3 * c` for `b ≥ 3` (`finrank_tensorProduct_three_le`). The
concrete matrix model `(Fin b → F) ⊗ (Fin c → F) ≃ₗ (Fin b × Fin c → F)`
(`tensorMatrixEquiv`) has finrank `b * c` (`finrank_tensorMatrix`).

## References

* `research/paper_m8/ADVERSARIAL_REVIEW_V5_EXTERNAL.md`, items `C-04`, `C-05`;
  `ADVERSARIAL_REVIEW_V3_EXTERNAL.md`, item `C-01`.
* `research/paper_m8`, `Lem F.27`, `Prop D.11`, `Lem G.15`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace GaloisGroups.E2E.Primitive.PaperCore.AffineKernels

open Finset

/-! ## 1. The invariant set `E₄` of zero-sum quadruples in `F₂^n` -/

section CharTwo

/-- The elementary abelian 2-group `F₂^n`. -/
abbrev V2 (n : ℕ) : Type := Fin n → ZMod 2

/-- Every element of `F₂^n` has order two. -/
theorem V2_add_self (n : ℕ) (x : V2 n) : x + x = 0 := by
  funext i
  have h2 : (2 : ZMod 2) = 0 := by decide
  show x i + x i = 0
  rw [← two_mul, h2, zero_mul]

/-- `E₄`: the 4-element finsets of `F₂^n` whose sum is zero. -/
def E4 (n : ℕ) : Set (Finset (V2 n)) :=
  {B | B.card = 4 ∧ ∑ x ∈ B, x = 0}

/-- `E₄` is invariant under injective additive self-maps of `F₂^n`. -/
theorem E4_image_of_additive (n : ℕ) {f : V2 n → V2 n} (hinj : Function.Injective f)
    (h0 : f 0 = 0) (hadd : ∀ x y, f (x + y) = f x + f y) {B : Finset (V2 n)}
    (hB : B ∈ E4 n) : B.image f ∈ E4 n := by
  have hmap : ∀ s : Finset (V2 n), ∑ x ∈ s, f x = f (∑ x ∈ s, x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [h0]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]
    exact hB.1
  · rw [Finset.sum_image (fun x _ y _ h => hinj h), hmap, hB.2, h0]

/-- In `F₂^n` four times a vector is zero. -/
theorem four_nsmul (n : ℕ) (t : V2 n) : (4 : ℕ) • t = 0 := by
  ext i
  show (4 : ℕ) • t i = 0
  rw [nsmul_eq_mul]
  have h4 : ((4 : ℕ) : ZMod 2) = 0 := by decide
  rw [h4, zero_mul]

/-- `E₄` is invariant under translations. -/
theorem E4_translate (n : ℕ) (t : V2 n) {B : Finset (V2 n)} (hB : B ∈ E4 n) :
    B.image (· + t) ∈ E4 n := by
  have hinj : Function.Injective fun x : V2 n => x + t := fun x y h => add_right_cancel h
  have hmap : ∀ s : Finset (V2 n), ∑ x ∈ s, (x + t) = ∑ x ∈ s, x + s.card • t := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Finset.card_insert_of_notMem ha,
        succ_nsmul]
      abel
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]
    exact hB.1
  · rw [Finset.sum_image (fun x _ y _ h => hinj h), hmap, hB.2, hB.1, four_nsmul, zero_add]

/-- `E₄` is invariant under linear equivalences (in particular symplectic ones). -/
theorem E4_linearEquiv (n : ℕ) (e : V2 n ≃ₗ[ZMod 2] V2 n) {B : Finset (V2 n)}
    (hB : B ∈ E4 n) : B.image e ∈ E4 n :=
  E4_image_of_additive n e.injective (by simp) (by intro x y; simp) hB

/-- The explicit form of the unique `E₄`-member containing a 3-subset `T`: it is
`insert (-∑ T) T`. -/
theorem E4_eq_insert_neg_sum (n : ℕ) {B : Finset (V2 n)} (hB : B ∈ E4 n)
    {T : Finset (V2 n)} (hT : T.card = 3) (hTB : T ⊆ B) :
    B = insert (-∑ y ∈ T, y) T := by
  obtain ⟨w, hw⟩ : ∃ w, B \ T = {w} := by
    have h1 : (B \ T).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTB, hB.1, hT]
    exact Finset.card_eq_one.mp h1
  have hwT : w ∉ T := by
    have : w ∈ B \ T := hw ▸ Finset.mem_singleton_self w
    exact (Finset.mem_sdiff.mp this).2
  have hsum : ∑ y ∈ B, y = w + ∑ y ∈ T, y := by
    rw [← Finset.sdiff_union_of_subset hTB, hw, Finset.singleton_union,
      Finset.sum_insert hwT]
  have hwval : w = -∑ y ∈ T, y := by
    have h := hB.2
    rw [hsum] at h
    rw [add_comm] at h
    exact eq_neg_of_add_eq_zero_right h
  rw [← Finset.sdiff_union_of_subset hTB, hw, Finset.singleton_union, hwval]

/-- A 3-subset is contained in at most one member of `E₄`. -/
theorem E4_eq_of_subset (n : ℕ) {B B' : Finset (V2 n)} (hB : B ∈ E4 n) (hB' : B' ∈ E4 n)
    {T : Finset (V2 n)} (hT : T.card = 3) (hTB : T ⊆ B) (hTB' : T ⊆ B') : B = B' := by
  rw [E4_eq_insert_neg_sum n hB hT hTB, E4_eq_insert_neg_sum n hB' hT hTB']

end CharTwo

/-! ## 2. Orbit cardinality and the degree of an orbit polynomial -/

section Orbit

variable {H Δ : Type*} [Group H] [MulAction H Δ] [Fintype H] [Fintype Δ]

instance orbitFintype (δ : Δ) : Fintype (MulAction.orbit H δ) := Fintype.ofFinite _

/-- The orbit of a point has cardinality the index of its stabilizer. -/
theorem card_orbit_eq_index (δ : Δ) :
    Fintype.card (MulAction.orbit H δ) = (MulAction.stabilizer H δ).index := by
  rw [Subgroup.index_eq_card]
  have h := Nat.card_congr (MulAction.orbitEquivQuotientStabilizer H δ)
  rwa [Nat.card_eq_fintype_card] at h

variable {K : Type*} [Field K]

/-- A product of monic polynomials over a finite index type is monic. -/
theorem monic_prod_univ {ι : Type*} [Fintype ι] (f : ι → Polynomial K)
    (hf : ∀ i, (f i).Monic) : (∏ i, f i).Monic :=
  Polynomial.monic_prod_of_monic Finset.univ f fun i _ => hf i

/-- The orbit polynomial `∏_{δ' ∈ orbit δ} (Y - y δ')`. -/
def orbitPolynomial (H : Type*) [Group H] [MulAction H Δ] [Fintype H]
    (y : Δ → K) (δ : Δ) : Polynomial K :=
  ∏ d : MulAction.orbit H δ, (Polynomial.X - Polynomial.C (y d))

/-- The orbit polynomial is monic. -/
theorem monic_orbitPolynomial (y : Δ → K) (δ : Δ) : (orbitPolynomial H y δ).Monic :=
  monic_prod_univ _ fun _ => Polynomial.monic_X_sub_C _

/-- The degree of the orbit polynomial is the index of the point stabilizer, i.e. the
cardinality of the orbit: `deg u_{1,0} = |H̄₁|`. -/
theorem natDegree_orbitPolynomial (y : Δ → K) (δ : Δ) :
    (orbitPolynomial H y δ).natDegree = (MulAction.stabilizer H δ).index := by
  have h := Polynomial.natDegree_prod_of_monic (s := Finset.univ)
    (f := fun d : MulAction.orbit H δ => (Polynomial.X - Polynomial.C (y d)))
    (fun d _ => Polynomial.monic_X_sub_C _)
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one] at h
  rw [orbitPolynomial, h, card_orbit_eq_index]

end Orbit

/-! ## 3. Root-fibre tensor finrank (`Lem F.27`) -/

section Tensor

variable {F : Type*} [Field F]

/-- The root fibre `R ⊗ W` has dimension `finrank R * finrank W`. -/
theorem finrank_tensorProduct_eq (R W : Type*) [AddCommGroup R] [Module F R]
    [AddCommGroup W] [Module F W] [Module.Finite F R] [Module.Finite F W] :
    Module.finrank F (TensorProduct F R W) = Module.finrank F R * Module.finrank F W :=
  Module.finrank_tensorProduct

/-- With `finrank R = b`: `finrank (R ⊗ W) = b * finrank W`. -/
theorem finrank_tensorProduct_of_finrank (R W : Type*) [AddCommGroup R] [Module F R]
    [AddCommGroup W] [Module F W] [Module.Finite F R] [Module.Finite F W]
    (b : ℕ) (hb : Module.finrank F R = b) :
    Module.finrank F (TensorProduct F R W) = b * Module.finrank F W := by
  rw [Module.finrank_tensorProduct, hb]

/-- The case `b = 1`: the root fibre is a line over `W`, of dimension `finrank W`. -/
theorem finrank_tensorProduct_line (R W : Type*) [AddCommGroup R] [Module F R]
    [AddCommGroup W] [Module F W] [Module.Finite F R] [Module.Finite F W]
    (hR : Module.finrank F R = 1) :
    Module.finrank F (TensorProduct F R W) = Module.finrank F W := by
  rw [Module.finrank_tensorProduct, hR, one_mul]

/-- The case `b = 2`: the root fibre is a plane over `W`, of dimension `2 * finrank W`. -/
theorem finrank_tensorProduct_plane (R W : Type*) [AddCommGroup R] [Module F R]
    [AddCommGroup W] [Module F W] [Module.Finite F R] [Module.Finite F W]
    (hR : Module.finrank F R = 2) :
    Module.finrank F (TensorProduct F R W) = 2 * Module.finrank F W := by
  rw [Module.finrank_tensorProduct, hR]

/-- The case `b ≥ 3`: the root fibre has dimension at least `3 * finrank W`. -/
theorem finrank_tensorProduct_three_le (R W : Type*) [AddCommGroup R] [Module F R]
    [AddCommGroup W] [Module F W] [Module.Finite F R] [Module.Finite F W]
    (hR : 3 ≤ Module.finrank F R) :
    3 * Module.finrank F W ≤ Module.finrank F (TensorProduct F R W) := by
  rw [Module.finrank_tensorProduct]
  exact Nat.mul_le_mul_right _ hR

/-- Currying as a linear equivalence, `(Fin b → Fin c → F) ≃ₗ (Fin b × Fin c → F)`. -/
def curryLinearEquiv (b c : ℕ) : (Fin b → Fin c → F) ≃ₗ[F] (Fin b × Fin c → F) where
  toFun f p := f p.1 p.2
  invFun f i j := f (i, j)
  left_inv f := by
    ext i j
    rfl
  right_inv f := by
    funext p
    obtain ⟨i, j⟩ := p
    rfl
  map_add' f g := by
    ext p
    rfl
  map_smul' a f := by
    ext p
    rfl

/-- The matrix model `(Fin b → F) ⊗ (Fin c → F)` has dimension `b * c`, matching the
dimension of `Fin b × Fin c → F`. -/
theorem finrank_tensorMatrix (b c : ℕ) :
    Module.finrank F (TensorProduct F (Fin b → F) (Fin c → F)) = b * c := by
  rw [Module.finrank_tensorProduct, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card]
  simp [Fintype.card_fin]

end Tensor

end GaloisGroups.E2E.Primitive.PaperCore.AffineKernels
