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

The converse is `E4_of_affine_invariant`: a family of 4-subsets that is invariant under
translations and linear equivalences, and has at most one member through every 3-subset,
consists of zero-sum quadruples. Its proof translates a member to contain `0`, writes it
as `{0, a, b, c}`, and uses a linear equivalence fixing `0`, `a`, `b` while moving `c`
along `a`; the 3-subset uniqueness forces this moved point back into the member.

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

/-- Converse of `E4_eq_of_subset`: an affine-invariant family of 4-subsets of `F₂^n` with at
most one member through every 3-subset is contained in `E₄`. -/
theorem E4_of_affine_invariant (n : ℕ) {O : Set (Finset (V2 n))}
    (hcard : ∀ S ∈ O, S.card = 4)
    (htrans : ∀ (t : V2 n) {S}, S ∈ O → S.image (fun x => x + t) ∈ O)
    (hlin : ∀ (e : V2 n ≃ₗ[ZMod 2] V2 n) {S}, S ∈ O → S.image e ∈ O)
    (huniq : ∀ (T : Finset (V2 n)), T.card = 3 → ∀ S1 ∈ O, T ⊆ S1 → ∀ S2 ∈ O, T ⊆ S2 →
      S1 = S2)
    {S : Finset (V2 n)} (hS : S ∈ O) : S ∈ E4 n := by
  have hcardS : S.card = 4 := hcard S hS
  refine ⟨hcardS, ?_⟩
  by_contra hsum
  -- Translate `S` so that the result `T` contains `0`.
  obtain ⟨x, hxS⟩ := Finset.card_pos.mp (by rw [hcardS]; norm_num)
  let T : Finset (V2 n) := S.image (fun y => y + x)
  have hTO : T ∈ O := htrans x hS
  have hinj : Function.Injective fun y : V2 n => y + x := fun y z h => add_right_cancel h
  have hcardT : T.card = 4 := by
    change (S.image (fun y => y + x)).card = 4
    rw [Finset.card_image_of_injective _ hinj, hcardS]
  have h0T : 0 ∈ T := by
    change 0 ∈ S.image (fun y => y + x)
    exact Finset.mem_image.mpr ⟨x, hxS, V2_add_self n x⟩
  have hsumT : ∑ y ∈ T, y ≠ 0 := by
    have h1 : ∑ y ∈ T, y = ∑ y ∈ S, (y + x) := by
      change ∑ y ∈ S.image (fun y => y + x), y = ∑ y ∈ S, (y + x)
      rw [Finset.sum_image]
      intro y _ z _ h
      exact hinj h
    have h2 : ∑ y ∈ S, (y + x) = ∑ y ∈ S, y := by
      rw [Finset.sum_add_distrib, Finset.sum_const, hcardS, four_nsmul, add_zero]
    rw [h1, h2]
    exact hsum
  -- Write `T = {0, a, b, c}` with `a`, `b`, `c` distinct and nonzero.
  let U : Finset (V2 n) := T.erase 0
  have h0U : 0 ∉ U := Finset.notMem_erase 0 T
  have hcardU : U.card = 3 := by
    change (T.erase 0).card = 3
    rw [Finset.card_erase_of_mem h0T, hcardT]
  have hsumU : ∑ y ∈ U, y ≠ 0 := by
    have h : ∑ y ∈ T, y = ∑ y ∈ U, y := by
      rw [← Finset.insert_erase h0T, Finset.sum_insert h0U, zero_add]
    rwa [h] at hsumT
  obtain ⟨a, b, c, hab, hac, hbc, hU⟩ := Finset.card_eq_three.mp hcardU
  have haU : a ∈ U := by rw [hU]; simp
  have hbU : b ∈ U := by rw [hU]; simp
  have hcU : c ∈ U := by rw [hU]; simp
  have haT : a ∈ T := (Finset.mem_erase.mp haU).2
  have hbT : b ∈ T := (Finset.mem_erase.mp hbU).2
  have hcT : c ∈ T := (Finset.mem_erase.mp hcU).2
  have ha0 : a ≠ 0 := fun h => h0U (h ▸ haU)
  have hb0 : b ≠ 0 := fun h => h0U (h ▸ hbU)
  have hc0 : c ≠ 0 := fun h => h0U (h ▸ hcU)
  have hT_eq : T = {0, a, b, c} := by
    rw [← Finset.insert_erase h0T, show T.erase 0 = U from rfl, hU]
  have hsum_abc : ∑ y ∈ U, y = a + b + c := by
    rw [hU, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton, add_assoc]
  have hsum_abc_ne : a + b + c ≠ 0 := by
    rw [← hsum_abc]
    exact hsumU
  -- `c` is not in the span of `a` and `b`.
  have hc_not_span : c ∉ Submodule.span (ZMod 2) ({a, b} : Set (V2 n)) := by
    intro hmem
    rw [Submodule.mem_span_pair] at hmem
    obtain ⟨r, s, hrs⟩ := hmem
    have h2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases h2 r with rfl | rfl <;> rcases h2 s with rfl | rfl <;>
      simp only [zero_smul, one_smul, zero_add, add_zero] at hrs
    · exact hc0 hrs.symm
    · exact hbc hrs
    · exact hac hrs
    · exact hsum_abc_ne (by rw [← hrs]; exact V2_add_self n (a + b))
  -- A linear functional vanishing on `a`, `b` and taking the value `1` on `c`.
  obtain ⟨φ, hφa, hφb, hφc⟩ :
      ∃ φ : V2 n →ₗ[ZMod 2] ZMod 2, φ a = 0 ∧ φ b = 0 ∧ φ c = 1 := by
    obtain ⟨g, hg, hgc⟩ := LinearMap.exists_extend_of_notMem (K := ZMod 2) (V := V2 n)
      (V' := ZMod 2) (p := Submodule.span (ZMod 2) ({a, b} : Set (V2 n))) (v := c) (f := 0)
      hc_not_span (1 : ZMod 2)
    refine ⟨g, ?_, ?_, hgc⟩
    · have ha : a ∈ Submodule.span (ZMod 2) ({a, b} : Set (V2 n)) :=
        Submodule.subset_span (by simp)
      have h := congr($hg ⟨a, ha⟩)
      simpa using h
    · have hb : b ∈ Submodule.span (ZMod 2) ({a, b} : Set (V2 n)) :=
        Submodule.subset_span (by simp)
      have h := congr($hg ⟨b, hb⟩)
      simpa using h
  -- The linear map `L v = v + φ v • a`.
  let L : V2 n →ₗ[ZMod 2] V2 n := LinearMap.id + φ.smulRight a
  have hL_apply : ∀ v, L v = v + φ v • a := by
    intro v
    simp [L, LinearMap.smulRight_apply]
  have hφL : ∀ v, φ (L v) = φ v := by
    intro v
    rw [hL_apply, map_add, map_smul, hφa, smul_zero, add_zero]
  have hLL : ∀ v, L (L v) = v := by
    intro v
    rw [hL_apply, hφL, hL_apply, add_assoc, V2_add_self, add_zero]
  have hcomp : L.comp L = LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact hLL v
  let L' : V2 n ≃ₗ[ZMod 2] V2 n := LinearEquiv.ofLinearMap L L hcomp hcomp
  have hL'0 : L' 0 = 0 := by
    change L 0 = 0
    rw [hL_apply]
    simp
  have hL'a : L' a = a := by
    change L a = a
    rw [hL_apply, hφa, zero_smul, add_zero]
  have hL'b : L' b = b := by
    change L b = b
    rw [hL_apply, hφb, zero_smul, add_zero]
  have hL'c : L' c = c + a := by
    change L c = c + a
    rw [hL_apply, hφc, one_smul]
  -- `{0, a, b}` is a 3-subset of both `T` and `L' '' T`, so these coincide.
  have hcard3 : ({0, a, b} : Finset (V2 n)).card = 3 :=
    Finset.card_eq_three.mpr
      ⟨0, a, b, fun h => ha0 h.symm, fun h => hb0 h.symm, hab, rfl⟩
  have hsub1 : ({0, a, b} : Finset (V2 n)) ⊆ T := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact h0T
    · exact haT
    · exact hbT
  have hLTO : T.image L' ∈ O := hlin L' hTO
  have hsub2 : ({0, a, b} : Finset (V2 n)) ⊆ T.image L' := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨Finset.mem_image.mpr ⟨0, h0T, hL'0⟩,
      Finset.mem_image.mpr ⟨a, haT, hL'a⟩,
      Finset.mem_image.mpr ⟨b, hbT, hL'b⟩⟩
  have hEq : T = T.image L' :=
    huniq {0, a, b} hcard3 T hTO hsub1 (T.image L') hLTO hsub2
  have hLcT : L' c ∈ T := by
    have h : L' c ∈ T.image L' := Finset.mem_image.mpr ⟨c, hcT, rfl⟩
    rwa [← hEq] at h
  -- But `L c = c + a` is a new element of `T = {0, a, b, c}`.
  have hca0 : c + a ≠ 0 := fun h => hac (add_right_cancel (by rw [h, V2_add_self n a]))
  have hcaa : c + a ≠ a := fun h => hc0 (add_right_cancel (by rw [h, zero_add]))
  have hcab : c + a ≠ b := by
    intro h
    have h1 : c = a + b := by
      have := congrArg (· + a) h
      rwa [add_assoc, V2_add_self, add_zero, add_comm b a] at this
    exact hsum_abc_ne (by rw [h1]; exact V2_add_self n (a + b))
  have hcac : c + a ≠ c := fun h => ha0 (add_left_cancel (by rw [h, add_zero]))
  have hLc_not : L' c ∉ T := by
    intro hmem
    rw [hT_eq] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rw [hL'c] at hmem
    rcases hmem with h | h | h | h
    · exact hca0 h
    · exact hcaa h
    · exact hcab h
    · exact hcac h
  exact hLc_not hLcT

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
