import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic
import GaloisGroups.E2E.Primitive.PaperCore.AffineKernels.VectorSeparators

/-!
# Exact layer alignment (`lem:tr-lift`) and Case 3 cycle-discriminant factorization (`alg:tr-case3`)

`GaloisGroups.E2E.Primitive.PaperCore.DeepProofs.LiftAlignmentAndCycleDisc`

This module formalizes the algebraic cores of the two newly strengthened transfer theorems
in `app_transfer.tex`:

1. **Elementary abelian Kummer `𝔽_p` linear-shift alignment** (`lem:tr-lift`, chief-series
   elementary abelian step):
   * Conjugation shift `q'_c = u_c h_c u_c⁻¹` and relabeling composition: setting
     `h_{0,c} = u_c⁻¹ q^{(0)}_c u_c` and `h_c^{new} = h_{0,c}⁻¹ h_c` shifts `q'_c` to
     `(q^{(0)}_c)⁻¹ q'_c` (`kummer_relabel_conjShift`).
   * Lagrange resolvent shift law (`lagrangeResolvent_shift`) and monomial shift law
     (`kummer_monomial_shift`): under `y''_i = ζ_p^{δ_i} y_i` (`ζ_p^p = 1`),
     `∏_i (y''_i)^{w_i} = ζ_p^{⟨w, δ⟩} ∏_i y_i^{w_i}`.
   * Orthogonal-complement alignment (`kummer_linear_shift_alignment`,
     `kummer_quotient_absorb`): any solution `δ̂` to the `𝔽_p`-linear system
     `⟨u_k, δ̂⟩ = ⟨u_k, δ⟩` on a spanning set `{u_k}` of `R_kum` satisfies
     `δ - δ̂ ∈ R_kum^⊥`; pulling back along the Kummer isomorphism `ε` matching
     `R_gal` with `R_kum^⊥` yields `h_new ∈ R_gal`, and absorbing a lift `r̃` into `ι`
     forces every residual fibre shift into `N_j`.

2. **Giant `S_m ≀ P` block-constant `𝔽_2` parity alignment** (`lem:tr-lift`, giant layer):
   * Additive sign map `permSignZMod2 : Perm α → ZMod 2` (`0` on `A_α`, `1` on odd
     permutations) with `permSignZMod2_mul`, `permSignZMod2_eq_zero_iff`, and
     `neg_one_pow_permSignZMod2`.
   * Vandermonde sign ratio (`giant_vandermonde_sign_ratio`): under
     `y''_c = (-1)^{e_c} y_c`, `∏_c (y''_c)^{u_c} = (-1)^{⟨u, e⟩} ∏_c y_c^{u_c}`.
   * Block-constant `𝔽_2` alignment (`giant_block_parity_alignment`): solving
     `⟨u_k, ê⟩ = ⟨u_k, e⟩` with block-constant `ê` and flipping each marked linking block
     by an odd normalizer element produces `σ^{new} ∈ N_{S_m^ρ}(M)` whose sign vector
     `e - ê` is block-constant and lies in `R_sign = R_sq^⊥`, invariant under `A_m^ρ`
     (`giant_parity_invariant_under_alt`).

3. **Case 3 Step 7: Frobenius-orbit cycle-discriminant / resultant Vandermonde
   factorization and Frobenius sign identity** (`alg:tr-case3` Step 7, `thm:tr-case3`):
   * Alternating Vandermonde product `vandermondeDiff x = ∏_{i < j} (x_i - x_j)` with
     exact permutation sign law `vandermondeDiff_comp : Δ(x ∘ τ) = sgn(τ) Δ(x)`.
   * Exact cycle-discriminant / resultant factorization
     (`vandermondeDiff_cycle_resultant_factorization`): for any grouping of `m` roots into
     `r` factors of degrees `k_1, …, k_r` (`∑ k_u = m`) sorted by `π_ord ∈ S_m`,
     `Δ(x) = sgn(π_ord) · (∏_u Δ_u) · (∏_{u < v} Res(g_u, g_v))`, where
     `Res(g_u, g_v) = ∏_a g_v(γ_{u,a}) = ∏_{a,b} (γ_{u,a} - γ_{v,b})`.
   * Resultant invariance (`splitResultant_map_eq`): any ring endomorphism `σ` permuting
     the roots of `g_u` and `g_v` fixes `Res(g_u, g_v)`.
   * Cyclic shift sign (`sign_cycleShift : sgn(cycleShift k) = (-1)^{k-1}` for `k ≥ 1`),
     Frobenius cycle-discriminant sign identity
     (`map_vandermondeDiff_cycle : σ(Δ_u) = (-1)^{k_u - 1} Δ_u`), quadratic fixed-field
     invariance (`map_map_vandermondeDiff_cycle : σ(σ(Δ_u)) = Δ_u`), characteristic-`p`
     power specialization (`frobenius_pow_vandermondeDiff_cycle` giving
     `Δ_u^{p^d} = (-1)^{k_u - 1} Δ_u` and `Δ_u^{p^{2d}} = Δ_u`), and full-product
     Stickelberger sign & `σ^2`-invariance (`case3_vandermonde_frobenius_sq`).

## References

* `research/paper_m8/app_transfer.tex`, `lem:tr-lift`, `alg:tr-case3` Step 7, `thm:tr-case3`.
-/

set_option autoImplicit false

noncomputable section

open Finset
open scoped BigOperators
open GaloisGroups.E2E.Primitive.PaperCore.AffineKernels

namespace GaloisGroups.E2E.Primitive.PaperCore.DeepProofs

/-! ## 1. Elementary abelian Kummer `𝔽_p` linear-shift alignment (`lem:tr-lift`) -/

section KummerAlignment

/-- Conjugation shift `q'_c = u_c h_c u_c⁻¹` inside a group `H`. -/
def conjShift {H : Type*} [Group H] (u h : H) : H :=
  u * h * u⁻¹

theorem conjShift_mul {H : Type*} [Group H] (u h₁ h₂ : H) :
    conjShift u (h₁ * h₂) = conjShift u h₁ * conjShift u h₂ := by
  simp only [conjShift]
  group

theorem conjShift_inv {H : Type*} [Group H] (u h : H) :
    conjShift u h⁻¹ = (conjShift u h)⁻¹ := by
  simp only [conjShift]
  group

/-- **`lem:tr-lift` relabeling shift identity**: setting `h₀ = u⁻¹ q₀ u` and
`h_new = h₀⁻¹ h` shifts the conjugated element `u h u⁻¹` by `q₀⁻¹` on the left:
`u h_new u⁻¹ = q₀⁻¹ * (u h u⁻¹)`. -/
theorem kummer_relabel_conjShift {H : Type*} [Group H] (u h q₀ : H) :
    let h₀ : H := u⁻¹ * q₀ * u
    conjShift u (h₀⁻¹ * h) = q₀⁻¹ * conjShift u h := by
  intro h₀
  simp only [conjShift, h₀]
  group

/-- For a `p`-th root of unity `ζ` (`ζ ^ p = 1`) in a commutative ring `R`,
`ζ ^ (n % p) = ζ ^ n`. -/
theorem pow_mod_of_pow_eq_one {R : Type*} [CommRing R] {p : ℕ} {ζ : R}
    (hζ : ζ ^ p = 1) (n : ℕ) : ζ ^ (n % p) = ζ ^ n := by
  have hdiv : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, hζ, one_pow, one_mul]

/-- Multiplicativity of `a ↦ ζ ^ a.val` on `ZMod p` when `ζ ^ p = 1`. -/
theorem pow_zmod_add {R : Type*} [CommRing R] {p : ℕ} [NeZero p] {ζ : R}
    (hζ : ζ ^ p = 1) (a b : ZMod p) :
    ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  rw [ZMod.val_add, pow_mod_of_pow_eq_one hζ, pow_add]

/-- Power rule `((ζ ^ a.val) ^ b.val) = ζ ^ (a * b).val` on `ZMod p` when `ζ ^ p = 1`. -/
theorem pow_zmod_mul {R : Type*} [CommRing R] {p : ℕ} [NeZero p] {ζ : R}
    (hζ : ζ ^ p = 1) (a b : ZMod p) :
    (ζ ^ a.val) ^ b.val = ζ ^ (a * b).val := by
  rw [← pow_mul, ZMod.val_mul, pow_mod_of_pow_eq_one hζ]

/-- Finite-sum multiplicativity: `∏ i ∈ s, ζ ^ (f i).val = ζ ^ (∑ i ∈ s, f i).val`. -/
theorem prod_pow_zmod {R ι : Type*} [CommRing R] {p : ℕ} [NeZero p] {ζ : R}
    (hζ : ζ ^ p = 1) (s : Finset ι) (f : ι → ZMod p) :
    ∏ i ∈ s, ζ ^ (f i).val = ζ ^ (∑ i ∈ s, f i).val := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_zmod_add hζ]

/-- Additive Lagrange resolvent `∑_{q ∈ Q} ζ^{χ(q)} x(q)` for a finite abelian group `Q`
and character `χ : Q →+ ZMod p`. -/
def lagrangeResolvent {R Q : Type*} [CommRing R] [AddCommGroup Q] [Fintype Q]
    {p : ℕ} (ζ : R) (χ : Q →+ ZMod p) (x : Q → R) : R :=
  ∑ q : Q, ζ ^ (χ q).val * x q

/-- **`lem:tr-lift` Lagrange resolvent shift law**: shifting the argument of `x` by `-q'`
multiplies the Lagrange resolvent by `ζ^{χ(q')}`. -/
theorem lagrangeResolvent_shift {R Q : Type*} [CommRing R] [AddCommGroup Q] [Fintype Q]
    {p : ℕ} [NeZero p] {ζ : R} (hζ : ζ ^ p = 1) (χ : Q →+ ZMod p) (x : Q → R) (q' : Q) :
    lagrangeResolvent ζ χ (fun q => x (q - q')) =
      ζ ^ (χ q').val * lagrangeResolvent ζ χ x := by
  simp only [lagrangeResolvent, Finset.mul_sum]
  let e : Q ≃ Q := Equiv.subRight q'
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun q _ => ?_
  have he : e.symm q = q + q' := rfl
  rw [he, add_sub_cancel_right, map_add, pow_zmod_add hζ]
  ring

/-- **`lem:tr-lift` Kummer monomial shift law** (`app_transfer.tex`, line 170):
if `y'' i = ζ^{δ_i} y_i` with `ζ ^ p = 1`, then for any exponent vector `w : ι → ZMod p`,
`∏_i (y''_i)^{w_i} = ζ^{⟨w, δ⟩} ∏_i y_i^{w_i}`. -/
theorem kummer_monomial_shift {R ι : Type*} [CommRing R] [Fintype ι]
    {p : ℕ} [NeZero p] {ζ : R} (hζ : ζ ^ p = 1)
    (w δ : ι → ZMod p) (y : ι → R) :
    ∏ i : ι, (ζ ^ (δ i).val * y i) ^ (w i).val =
      ζ ^ (dotProduct w δ).val * ∏ i : ι, y i ^ (w i).val := by
  have hsplit : ∏ i : ι, (ζ ^ (δ i).val * y i) ^ (w i).val =
      (∏ i : ι, (ζ ^ (δ i).val) ^ (w i).val) * ∏ i : ι, y i ^ (w i).val := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => mul_pow _ _ _
  rw [hsplit]
  congr 1
  calc ∏ i : ι, (ζ ^ (δ i).val) ^ (w i).val
      = ∏ i : ι, ζ ^ (w i * δ i).val := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [pow_zmod_mul hζ, mul_comm]
    _ = ζ ^ (∑ i : ι, w i * δ i).val := prod_pow_zmod hζ Finset.univ (fun i => w i * δ i)
    _ = ζ ^ (dotProduct w δ).val := rfl

/-- Orthogonal complement of a submodule `S ≤ (ι → ZMod p)` under the standard dot product. -/
def dotOrth {ι : Type*} [Fintype ι] {p : ℕ} [Fact p.Prime]
    (S : Submodule (ZMod p) (ι → ZMod p)) : Submodule (ZMod p) (ι → ZMod p) where
  carrier := {v | ∀ w ∈ S, dotProduct w v = 0}
  zero_mem' := fun w _ => dotProduct_zero w
  add_mem' := fun {v₁ v₂} hv₁ hv₂ w hw => by
    rw [dotProduct_add, hv₁ w hw, hv₂ w hw, add_zero]
  smul_mem' := fun c {v} hv w hw => by
    rw [dotProduct_smul, hv w hw, smul_zero]

@[simp]
theorem mem_dotOrth {ι : Type*} [Fintype ι] {p : ℕ} [Fact p.Prime]
    {S : Submodule (ZMod p) (ι → ZMod p)} {v : ι → ZMod p} :
    v ∈ dotOrth S ↔ ∀ w ∈ S, dotProduct w v = 0 :=
  Iff.rfl

/-- **`lem:tr-lift` elementary abelian `𝔽_p` linear-shift alignment**:
let `R_kum = span (Set.range u)` be spanned by basis vectors `u : Fin d → (ι → ZMod p)`,
let `ε : V ≃ₗ[ZMod p] (ι → ZMod p)` be the Kummer character isomorphism mapping the
Galois subgroup `R_gal ≤ V` onto `R_kum^⊥ = dotOrth R_kum`.
If `δ = ε h` is the unknown shift and `δ̂` solves the linear system
`∀ k, ⟨u_k, δ̂⟩ = ⟨u_k, δ⟩`, then:
1. `δ - δ̂ ∈ dotOrth R_kum`;
2. with `h₀ := ε.symm δ̂`, the aligned shift `h - h₀` lies in `R_gal`! -/
theorem kummer_linear_shift_alignment {ι V : Type*} [Fintype ι] {p d : ℕ} [Fact p.Prime]
    [AddCommGroup V] [Module (ZMod p) V]
    (u : Fin d → (ι → ZMod p))
    (ε : V ≃ₗ[ZMod p] (ι → ZMod p))
    (R_gal : Submodule (ZMod p) V)
    (hduality : R_gal.map ε.toLinearMap = dotOrth (Submodule.span (ZMod p) (Set.range u)))
    (h : V) (δ_hat : ι → ZMod p)
    (hsys : ∀ k : Fin d, dotProduct (u k) δ_hat = dotProduct (u k) (ε h)) :
    (ε h - δ_hat) ∈ dotOrth (Submodule.span (ZMod p) (Set.range u)) ∧
      (h - ε.symm δ_hat) ∈ R_gal := by
  have horth : (ε h - δ_hat) ∈ dotOrth (Submodule.span (ZMod p) (Set.range u)) := by
    rw [mem_dotOrth]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨k, rfl⟩
      rw [dotProduct_sub, hsys k, sub_self]
    | zero =>
      rw [zero_dotProduct]
    | add x y _ _ ihx ihy =>
      rw [add_dotProduct, ihx, ihy, add_zero]
    | smul c x _ ihx =>
      rw [smul_dotProduct, ihx, smul_zero]
  refine ⟨horth, ?_⟩
  rw [← hduality, Submodule.mem_map] at horth
  obtain ⟨r, hr, hεr⟩ := horth
  have heq : h - ε.symm δ_hat = r := by
    apply ε.injective
    rw [map_sub, LinearEquiv.apply_symm_apply]
    exact hεr.symm
  rwa [heq]

/-- **Quotient absorption into `N_j`** (`lem:tr-lift`, chief-series step):
for a group homomorphism `π : N_{j-1} →* Q` with kernel `N_j`, if `h₀` lifts `q₀` and
`r` lifts `q₀⁻¹ * π(h)`, then absorbing `r` puts `r⁻¹ * (h₀⁻¹ * h) ∈ ker π = N_j`. -/
theorem kummer_quotient_absorb {N Q : Type*} [Group N] [Group Q] (π : N →* Q)
    (h h₀ r : N) (hr : π r = (π h₀)⁻¹ * π h) :
    r⁻¹ * (h₀⁻¹ * h) ∈ π.ker := by
  rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_inv, hr]
  group

end KummerAlignment

/-! ## 2. Giant `S_m ≀ P` block-constant `𝔽_2` parity alignment (`lem:tr-lift`) -/

section GiantParityAlignment

/-- Additive `ZMod 2` permutation sign: `0` for even permutations, `1` for odd ones. -/
def permSignZMod2 {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) : ZMod 2 :=
  if Equiv.Perm.sign σ = 1 then 0 else 1

theorem permSignZMod2_one {α : Type*} [Fintype α] [DecidableEq α] :
    permSignZMod2 (1 : Equiv.Perm α) = 0 := by
  simp [permSignZMod2]

theorem permSignZMod2_eq_zero_iff {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    permSignZMod2 σ = 0 ↔ σ ∈ alternatingGroup α := by
  rw [Equiv.Perm.mem_alternatingGroup]
  unfold permSignZMod2
  by_cases h : Equiv.Perm.sign σ = 1
  · simp [h]
  · simp [h]

theorem permSignZMod2_eq_one_iff {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    permSignZMod2 σ = 1 ↔ Equiv.Perm.sign σ = -1 := by
  unfold permSignZMod2
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simp [h]
  · simp [h]

theorem permSignZMod2_mul {α : Type*} [Fintype α] [DecidableEq α] (σ τ : Equiv.Perm α) :
    permSignZMod2 (σ * τ) = permSignZMod2 σ + permSignZMod2 τ := by
  unfold permSignZMod2
  rw [Equiv.Perm.sign_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hτ | hτ <;>
    simp [hσ, hτ]
  decide

theorem permSignZMod2_swap {α : Type*} [Fintype α] [DecidableEq α] {i j : α} (hij : i ≠ j) :
    permSignZMod2 (Equiv.swap i j) = 1 := by
  rw [permSignZMod2_eq_one_iff, Equiv.Perm.sign_swap hij]

theorem neg_one_pow_permSignZMod2 {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (σ : Equiv.Perm α) :
    (-1 : R) ^ (permSignZMod2 σ).val = ((Equiv.Perm.sign σ : ℤ) : R) := by
  unfold permSignZMod2
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simp [h]
  · simp [h, ZMod.val_one]

/-- **`lem:tr-lift` giant Vandermonde sign ratio**:
if `y'' c = (-1)^{e c} * y c` for `e : C → ZMod 2`, then for any exponent vector
`u : C → ZMod 2`, `∏_c (y'' c)^{u c} = (-1)^{⟨u, e⟩} ∏_c (y c)^{u c}`. -/
theorem giant_vandermonde_sign_ratio {C R : Type*} [Fintype C] [CommRing R]
    (u e : C → ZMod 2) (y : C → R) :
    ∏ c : C, ((-1 : R) ^ (e c).val * y c) ^ (u c).val =
      (-1 : R) ^ (dotProduct u e).val * ∏ c : C, y c ^ (u c).val :=
  kummer_monomial_shift (p := 2) (ζ := (-1 : R)) (by norm_num) u e y

/-- Predicate that a coordinate vector `e : C → ZMod 2` is constant on linking blocks
`blk : C → B` (represented by `rep : B → C`). -/
def IsBlockConstant {C B : Type*} (blk : C → B) (rep : B → C) (e : C → ZMod 2) : Prop :=
  ∀ c : C, e c = e (rep (blk c))

/-- **`lem:tr-lift` giant `S_m ≀ P` block-constant `𝔽_2` parity alignment**
(`app_transfer.tex`, line 175):
given linking blocks `blk : C → B` with representatives `rep : B → C` (`blk (rep j) = j`),
a tuple `σ : C → Perm α` whose sign vector `e c = permSignZMod2 (σ c)` is block-constant,
a square-relation subspace `R_sq = span (Set.range u)`, a block-constant solution `e_hat`
to `∀ k, ⟨u_k, e_hat⟩ = ⟨u_k, e⟩`, and odd flip permutations `τ : C → Perm α`
(`permSignZMod2 (τ c) = 1`), define
`σ_new c := (if e_hat c = 1 then τ c else 1) * σ c`. Then:
1. `permSignZMod2 (σ_new c) = e c - e_hat c` for every `c : C`;
2. the new sign vector `e_new` is block-constant;
3. `e_new ∈ R_sign := dotOrth R_sq`;
4. if `σ` lies in a subgroup `N_M ≤ (C → Perm α)` (the normalizer `N_{S_m^ρ}(M)`) and each
   single-block flip `fun c => if blk c = j then τ c else 1` lies in `N_M`, then
   `σ_new ∈ N_M`. -/
theorem giant_block_parity_alignment {C B α : Type*} [Fintype C] [Fintype B] [DecidableEq B]
    [Fintype α] [DecidableEq α] {d : ℕ}
    (blk : C → B) (rep : B → C)
    (u : Fin d → (C → ZMod 2))
    (σ τ : C → Equiv.Perm α)
    (hτ_odd : ∀ c : C, permSignZMod2 (τ c) = 1)
    (he_blk : IsBlockConstant blk rep (fun c => permSignZMod2 (σ c)))
    (e_hat : C → ZMod 2) (hehat_blk : IsBlockConstant blk rep e_hat)
    (hsys : ∀ k : Fin d,
      dotProduct (u k) e_hat = dotProduct (u k) (fun c => permSignZMod2 (σ c)))
    (N_M : Subgroup (C → Equiv.Perm α)) (hσ_NM : σ ∈ N_M)
    (hflip_NM : ∀ j : B,
      (fun c : C => if blk c = j then τ c else (1 : Equiv.Perm α)) ∈ N_M) :
    let σ_new : C → Equiv.Perm α := fun c => (if e_hat c = 1 then τ c else 1) * σ c
    let e_new : C → ZMod 2 := fun c => permSignZMod2 (σ_new c)
    (∀ c : C, e_new c = permSignZMod2 (σ c) - e_hat c) ∧
    IsBlockConstant blk rep e_new ∧
    e_new ∈ dotOrth (Submodule.span (ZMod 2) (Set.range u)) ∧
    σ_new ∈ N_M := by
  classical
  intro σ_new e_new
  have he_new_eq : ∀ c : C, e_new c = permSignZMod2 (σ c) - e_hat c := by
    intro c
    change permSignZMod2 ((if e_hat c = 1 then τ c else 1) * σ c) = _
    rw [permSignZMod2_mul]
    have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hz2 (e_hat c) with h0 | h1
    · simp [h0, permSignZMod2_one]
    · simp only [h1, ↓reduceIte, hτ_odd c]
      rcases hz2 (permSignZMod2 (σ c)) with hs | hs
      · rw [hs]; rfl
      · rw [hs]; rfl
  have hblk_new : IsBlockConstant blk rep e_new := by
    intro c
    have hbc : permSignZMod2 (σ c) = permSignZMod2 (σ (rep (blk c))) := he_blk c
    rw [he_new_eq c, he_new_eq (rep (blk c)), hbc, hehat_blk c]
  have horth_new : e_new ∈ dotOrth (Submodule.span (ZMod 2) (Set.range u)) := by
    have hEq : e_new = (fun c => permSignZMod2 (σ c)) - e_hat := by
      funext c
      exact he_new_eq c
    rw [hEq, mem_dotOrth]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨k, rfl⟩
      rw [dotProduct_sub, hsys k, sub_self]
    | zero =>
      rw [zero_dotProduct]
    | add x y _ _ ihx ihy =>
      rw [add_dotProduct, ihx, ihy, add_zero]
    | smul c x _ ihx =>
      rw [smul_dotProduct, ihx, smul_zero]
  -- Express the combined flip `fun c => if e_hat c = 1 then τ c else 1` as a finite product
  -- of commuting disjoint-support single-block flips in `N_M`.
  have hflip_prod : (fun c : C => if e_hat c = 1 then τ c else (1 : Equiv.Perm α)) ∈ N_M := by
    let S : Finset B := Finset.univ.filter (fun j : B => e_hat (rep j) = 1)
    let blockFlip : B → (C → Equiv.Perm α) := fun j c => if blk c = j then τ c else 1
    have hprod_mem : ∀ (T : Finset B),
        (fun c : C => if blk c ∈ T then τ c else (1 : Equiv.Perm α)) ∈ N_M := by
      intro T
      induction T using Finset.induction with
      | empty =>
        simp only [Finset.notMem_empty, ↓reduceIte]
        exact N_M.one_mem
      | insert j T hj ih =>
        have hmul : (fun c : C => if blk c ∈ insert j T then τ c else (1 : Equiv.Perm α)) =
            blockFlip j * (fun c : C => if blk c ∈ T then τ c else (1 : Equiv.Perm α)) := by
          funext c
          simp only [Pi.mul_apply, blockFlip, Finset.mem_insert]
          by_cases hcj : blk c = j
          · simp [hcj, hj]
          · simp [hcj]
        rw [hmul]
        exact N_M.mul_mem (hflip_NM j) ih
    have heqS : (fun c : C => if e_hat c = 1 then τ c else (1 : Equiv.Perm α)) =
        (fun c : C => if blk c ∈ S then τ c else (1 : Equiv.Perm α)) := by
      funext c
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ← hehat_blk c]
    rw [heqS]
    exact hprod_mem S
  have hσnew_NM : σ_new ∈ N_M := N_M.mul_mem hflip_prod hσ_NM
  exact ⟨he_new_eq, hblk_new, horth_new, hσnew_NM⟩

/-- **Invariance under `A_m^ρ`**: multiplying any fibre tuple `σ : C → Perm α` by an
element `a` of `A_α^C` leaves both the sign vector `c ↦ permSignZMod2 (σ c)` and every
coordinate Vandermonde product unchanged. -/
theorem giant_parity_invariant_under_alt {C α R : Type*} [Fintype α] [DecidableEq α]
    [CommRing R] {m : ℕ}
    (σ a : C → Equiv.Perm (Fin m))
    (ha : ∀ c : C, a c ∈ alternatingGroup (Fin m)) :
    (∀ c : C, permSignZMod2 (a c * σ c) = permSignZMod2 (σ c)) ∧
    (∀ (c : C) (x : Fin m → R), altProduct (x ∘ ⇑(a c * σ c)) = altProduct (x ∘ ⇑(σ c))) := by
  constructor
  · intro c
    rw [permSignZMod2_mul, (permSignZMod2_eq_zero_iff (a c)).mpr (ha c), zero_add]
  · intro c x
    rw [altProduct_comp, altProduct_comp, Equiv.Perm.sign_mul,
      Equiv.Perm.mem_alternatingGroup.mp (ha c), one_mul]

end GiantParityAlignment

/-! ## 3. Case 3 Step 7: cycle-discriminant / resultant Vandermonde factorization -/

section CycleDiscriminant

/-- The paper's alternating Vandermonde product `Δ(x) = ∏_{i < j} (x_i - x_j)` on any
finite linearly ordered index type `α`. -/
def vandermondeDiffOn {α R : Type*} [LinearOrder α] [Fintype α] [CommRing R] (x : α → R) : R :=
  ∏ i : α, ∏ j ∈ Finset.univ.filter (fun j : α => i < j), (x i - x j)

/-- Specialization of `vandermondeDiffOn` to `Fin m → R`. -/
def vandermondeDiff {m : ℕ} {R : Type*} [CommRing R] (x : Fin m → R) : R :=
  vandermondeDiffOn x

/-- Relation between `vandermondeDiff x = ∏_{i < j} (x_i - x_j)` and
`AffineKernels.altProduct x = ∏_{i < j} (x_j - x i)`: they differ by `(-1)^(∑ i, |Ioi i|)`. -/
theorem vandermondeDiff_eq_neg_one_pow_mul_altProduct {m : ℕ} {R : Type*} [CommRing R]
    (x : Fin m → R) :
    vandermondeDiff x =
      (-1 : R) ^ (∑ i : Fin m, (Finset.Ioi i).card) * altProduct x := by
  unfold vandermondeDiff vandermondeDiffOn altProduct
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hIoi : Finset.univ.filter (fun j : Fin m => i < j) = Finset.Ioi i := by
    ext j; simp
  rw [hIoi]
  calc ∏ j ∈ Finset.Ioi i, (x i - x j)
      = ∏ j ∈ Finset.Ioi i, ((-1 : R) * (x j - x i)) :=
        Finset.prod_congr rfl fun j _ => by ring
    _ = (∏ _j ∈ Finset.Ioi i, (-1 : R)) * ∏ j ∈ Finset.Ioi i, (x j - x i) :=
        Finset.prod_mul_distrib
    _ = (-1 : R) ^ (Finset.Ioi i).card * ∏ j ∈ Finset.Ioi i, (x j - x i) := by
        rw [Finset.prod_const]

/-- **Permutation sign law for `vandermondeDiff`**:
`Δ(x ∘ τ) = sgn(τ) · Δ(x)` for every permutation `τ : Perm (Fin m)`. -/
theorem vandermondeDiff_comp {m : ℕ} {R : Type*} [CommRing R]
    (x : Fin m → R) (τ : Equiv.Perm (Fin m)) :
    vandermondeDiff (x ∘ τ) = ((Equiv.Perm.sign τ : ℤ) : R) * vandermondeDiff x := by
  rw [vandermondeDiff_eq_neg_one_pow_mul_altProduct,
    vandermondeDiff_eq_neg_one_pow_mul_altProduct, altProduct_comp]
  ring

/-- Order isomorphisms preserve `vandermondeDiffOn` verbatim. -/
theorem vandermondeDiffOn_orderIso {α β R : Type*} [LinearOrder α] [Fintype α]
    [LinearOrder β] [Fintype β] [CommRing R] (e : α ≃o β) (x : β → R) :
    vandermondeDiffOn x = vandermondeDiffOn (x ∘ e) := by
  unfold vandermondeDiffOn
  rw [← Equiv.prod_comp e.toEquiv]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hflt : Finset.univ.filter (fun j : β => e i < j) =
      (Finset.univ.filter (fun j : α => i < j)).map e.toEquiv.toEmbedding := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding]
    constructor
    · intro hb
      refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
      exact (e.lt_iff_lt).mp (by simpa using hb)
    · rintro ⟨a, ha, rfl⟩
      exact e.lt_iff_lt.mpr ha
  change ∏ j ∈ Finset.univ.filter (fun j : β => e i < j), (x (e i) - x j) = _
  rw [hflt, Finset.prod_map]
  rfl

/-- Ring homomorphisms commute with `vandermondeDiff`. -/
theorem map_vandermondeDiff {m : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (σ : R →+* S) (x : Fin m → R) :
    σ (vandermondeDiff x) = vandermondeDiff (σ ∘ x) := by
  simp only [vandermondeDiff, vandermondeDiffOn, map_prod, map_sub, Function.comp_apply]

/-- Lexicographically ordered index type for `r` grouped cycles/factors of lengths
`k : Fin r → ℕ`. -/
@[ext]
structure CycleIdx {r : ℕ} (k : Fin r → ℕ) where
  block : Fin r
  pos : Fin (k block)

instance CycleIdx.instDecidableEq {r : ℕ} {k : Fin r → ℕ} : DecidableEq (CycleIdx k) :=
  fun a b =>
    if hb : a.block = b.block then
      if hp : a.pos.val = b.pos.val then
        isTrue (by cases a; cases b; cases hb; congr; exact Fin.ext hp)
      else
        isFalse (fun h => hp (by cases h; rfl))
    else
      isFalse (fun h => hb (congrArg CycleIdx.block h))

/-- Equivalence between `CycleIdx k` and the dependent sum `Σ u : Fin r, Fin (k u)`. -/
def CycleIdx.equivSigma {r : ℕ} (k : Fin r → ℕ) :
    CycleIdx k ≃ Σ u : Fin r, Fin (k u) where
  toFun p := ⟨p.block, p.pos⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance CycleIdx.instFintype {r : ℕ} (k : Fin r → ℕ) : Fintype (CycleIdx k) :=
  Fintype.ofEquiv (Σ u : Fin r, Fin (k u)) (CycleIdx.equivSigma k).symm

theorem CycleIdx.card_eq_sum {r : ℕ} (k : Fin r → ℕ) :
    Fintype.card (CycleIdx k) = ∑ u : Fin r, k u := by
  rw [Fintype.card_congr (CycleIdx.equivSigma k), Fintype.card_sigma]
  simp

/-- Lexicographic strict order on `CycleIdx k`: `(u, a) < (v, b)` iff `u < v` or
`u = v ∧ a.val < b.val`. -/
instance CycleIdx.instLinearOrder {r : ℕ} (k : Fin r → ℕ) : LinearOrder (CycleIdx k) where
  le p q := p.block < q.block ∨ (p.block = q.block ∧ p.pos.val ≤ q.pos.val)
  lt p q := p.block < q.block ∨ (p.block = q.block ∧ p.pos.val < q.pos.val)
  le_refl p := Or.inr ⟨rfl, le_rfl⟩
  le_trans p q s hpq hqs := by
    rcases hpq with h1 | ⟨h1, h2⟩ <;> rcases hqs with h3 | ⟨h3, h4⟩
    · exact Or.inl (lt_trans h1 h3)
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inl (h1 ▸ h3)
    · exact Or.inr ⟨h1.trans h3, le_trans h2 h4⟩
  lt_iff_le_not_ge p q := by
    constructor
    · rintro (h | ⟨heq, hlt⟩)
      · exact ⟨Or.inl h, fun hqp => by
          rcases hqp with h' | ⟨heq', _⟩
          · exact lt_asymm h h'
          · exact ne_of_lt h heq'.symm⟩
      · exact ⟨Or.inr ⟨heq, le_of_lt hlt⟩, fun hqp => by
          rcases hqp with h' | ⟨_, hle⟩
          · exact ne_of_lt h' heq.symm
          · exact not_le_of_gt hlt hle⟩
    · rintro ⟨hpq, hnot⟩
      rcases hpq with h | ⟨heq, hle⟩
      · exact Or.inl h
      · refine Or.inr ⟨heq, lt_of_le_of_ne hle fun hval => hnot ?_⟩
        exact Or.inr ⟨heq.symm, le_of_eq hval.symm⟩
  le_antisymm p q hpq hqp := by
    rcases hpq with h1 | ⟨h1, h2⟩ <;> rcases hqp with h3 | ⟨h3, h4⟩
    · exact absurd h3 (lt_asymm h1)
    · exact absurd h3.symm (ne_of_lt h1)
    · exact absurd h1.symm (ne_of_lt h3)
    · cases p; cases q; dsimp at h1 h2 h4; subst h1
      congr; exact Fin.ext (le_antisymm h2 h4)
  le_total p q := by
    rcases lt_trichotomy p.block q.block with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total p.pos.val q.pos.val with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
    · exact Or.inr (Or.inl h)
  toDecidableLE p q := inferInstanceAs (Decidable (p.block < q.block ∨ (p.block = q.block ∧ p.pos.val ≤ q.pos.val)))
  toDecidableLT p q := inferInstanceAs (Decidable (p.block < q.block ∨ (p.block = q.block ∧ p.pos.val < q.pos.val)))
  toDecidableEq := inferInstance

/-- Split monic polynomial `g(X) = ∏_a (X - C (γ a))` associated to a root tuple `γ`. -/
def splitPoly {k : ℕ} {R : Type*} [CommRing R] (γ : Fin k → R) : Polynomial R :=
  ∏ a : Fin k, (Polynomial.X - Polynomial.C (γ a))

/-- Resultant `Res(g_u, g_v) = ∏_a g_v(γ_{u,a}) = ∏_{a,b} (γ_{u,a} - γ_{v,b})` of two monic
split polynomials. -/
def splitResultant {k₁ k₂ : ℕ} {R : Type*} [CommRing R]
    (γ₁ : Fin k₁ → R) (γ₂ : Fin k₂ → R) : R :=
  ∏ a : Fin k₁, ∏ b : Fin k₂, (γ₁ a - γ₂ b)

theorem splitResultant_eq_prod_eval {k₁ k₂ : ℕ} {R : Type*} [CommRing R]
    (γ₁ : Fin k₁ → R) (γ₂ : Fin k₂ → R) :
    splitResultant γ₁ γ₂ = ∏ a : Fin k₁, (splitPoly γ₂).eval (γ₁ a) := by
  unfold splitResultant splitPoly
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun b _ => ?_
  simp

/-- **Resultant invariance under root-permuting endomorphisms** (`Res(g_u, g_v) ∈ E_{d_c}`):
if a ring endomorphism `σ : R →+* R` permutes the roots `γ₁` (by `π₁`) and `γ₂` (by `π₂`),
then `σ (Res(g₁, g₂)) = Res(g₁, g₂)`. -/
theorem splitResultant_map_eq {k₁ k₂ : ℕ} {R : Type*} [CommRing R]
    (σ : R →+* R) (γ₁ : Fin k₁ → R) (γ₂ : Fin k₂ → R)
    (π₁ : Equiv.Perm (Fin k₁)) (π₂ : Equiv.Perm (Fin k₂))
    (h₁ : ∀ a, σ (γ₁ a) = γ₁ (π₁ a)) (h₂ : ∀ b, σ (γ₂ b) = γ₂ (π₂ b)) :
    σ (splitResultant γ₁ γ₂) = splitResultant γ₁ γ₂ := by
  unfold splitResultant
  simp only [map_prod, map_sub, h₁, h₂]
  rw [Equiv.prod_comp π₁ (fun a => ∏ b : Fin k₂, (γ₁ a - γ₂ (π₂ b)))]
  refine Finset.prod_congr rfl fun a _ => Equiv.prod_comp π₂ (fun b => γ₁ a - γ₂ b)

/-- Exact decomposition of `vandermondeDiffOn` on `CycleIdx k` into intra-block
Vandermonde products `∏_u Δ_u` and inter-block resultants `∏_{u < v} Res(g_u, g_v)`. -/
theorem vandermondeDiffOn_cycleIdx {r : ℕ} {k : Fin r → ℕ} {R : Type*} [CommRing R]
    (γ : ∀ u : Fin r, Fin (k u) → R) :
    vandermondeDiffOn (fun p : CycleIdx k => γ p.block p.pos) =
      (∏ u : Fin r, vandermondeDiff (γ u)) *
        (∏ u : Fin r, ∏ v ∈ Finset.Ioi u, splitResultant (γ u) (γ v)) := by
  classical
  unfold vandermondeDiffOn vandermondeDiff splitResultant
  have houter : ∀ f : CycleIdx k → R,
      (∏ p : CycleIdx k, f p) = ∏ u : Fin r, ∏ a : Fin (k u), f ⟨u, a⟩ := by
    intro f
    rw [← Equiv.prod_comp (CycleIdx.equivSigma k).symm]
    rw [Fintype.prod_sigma]
    rfl
  rw [houter]
  have hsplit : ∀ (u : Fin r) (a : Fin (k u)),
      (∏ q ∈ Finset.univ.filter (fun q : CycleIdx k => (⟨u, a⟩ : CycleIdx k) < q),
          (γ u a - γ q.block q.pos)) =
        (∏ b ∈ Finset.univ.filter (fun b : Fin (k u) => a < b), (γ u a - γ u b)) *
          (∏ v ∈ Finset.Ioi u, ∏ b : Fin (k v), (γ u a - γ v b)) := by
    intro u a
    let same : Finset (CycleIdx k) :=
      (Finset.univ.filter (fun b : Fin (k u) => a < b)).map
        ⟨fun b => ⟨u, b⟩, fun _ _ h => by cases h; rfl⟩
    let later : Finset (CycleIdx k) :=
      (Finset.Ioi u).biUnion fun v =>
        Finset.univ.map ⟨fun b : Fin (k v) => ⟨v, b⟩, fun _ _ h => by cases h; rfl⟩
    have hdisj : Disjoint same later := by
      rw [Finset.disjoint_left]
      intro q hqs hql
      simp only [same, Finset.mem_map] at hqs
      simp only [later, Finset.mem_biUnion, Finset.mem_Ioi, Finset.mem_map, Finset.mem_univ,
        true_and] at hql
      rcases hqs with ⟨b, _, rfl⟩
      rcases hql with ⟨v, huv, b', hEq⟩
      have hv : v = u := congrArg CycleIdx.block hEq
      exact ne_of_lt huv hv.symm
    have hunion : Finset.univ.filter (fun q : CycleIdx k => (⟨u, a⟩ : CycleIdx k) < q) =
        same ∪ later := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, same, later,
        Finset.mem_map, Finset.mem_biUnion, Finset.mem_Ioi]
      change (u < q.block ∨ (u = q.block ∧ a.val < q.pos.val)) ↔ _
      constructor
      · rintro (hlt | ⟨heq, hpos⟩)
        · exact Or.inr ⟨q.block, hlt, q.pos, by cases q; rfl⟩
        · cases q with | mk qb qp =>
          dsimp at heq hpos; subst heq
          exact Or.inl ⟨qp, hpos, rfl⟩
      · rintro (⟨b, hb, rfl⟩ | ⟨v, hv, b, rfl⟩)
        · exact Or.inr ⟨rfl, hb⟩
        · exact Or.inl hv
    rw [hunion, Finset.prod_union hdisj]
    congr 1
    · rw [Finset.prod_map]
      rfl
    · have hpair : Set.PairwiseDisjoint (Finset.Ioi u : Set (Fin r))
          (fun v => Finset.univ.map
            ⟨fun b : Fin (k v) => (⟨v, b⟩ : CycleIdx k), fun _ _ h => by cases h; rfl⟩) := by
        intro v₁ _ v₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro q h1 h2
        simp only [Finset.mem_map, Finset.mem_univ, true_and] at h1 h2
        rcases h1 with ⟨b₁, rfl⟩
        rcases h2 with ⟨b₂, hEq⟩
        exact hne (congrArg CycleIdx.block hEq).symm
      rw [Finset.prod_biUnion hpair]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [Finset.prod_map]
      rfl
  calc ∏ u : Fin r, ∏ a : Fin (k u),
          ∏ q ∈ Finset.univ.filter (fun q : CycleIdx k => (⟨u, a⟩ : CycleIdx k) < q),
            (γ u a - γ q.block q.pos)
      = ∏ u : Fin r, ∏ a : Fin (k u),
          ((∏ b ∈ Finset.univ.filter (fun b : Fin (k u) => a < b), (γ u a - γ u b)) *
            (∏ v ∈ Finset.Ioi u, ∏ b : Fin (k v), (γ u a - γ v b))) := by
        refine Finset.prod_congr rfl fun u _ => Finset.prod_congr rfl fun a _ => hsplit u a
    _ = ∏ u : Fin r,
          ((∏ a : Fin (k u), ∏ b ∈ Finset.univ.filter (fun b : Fin (k u) => a < b),
              (γ u a - γ u b)) *
            (∏ a : Fin (k u), ∏ v ∈ Finset.Ioi u, ∏ b : Fin (k v), (γ u a - γ v b))) := by
        refine Finset.prod_congr rfl fun u _ => Finset.prod_mul_distrib
    _ = (∏ u : Fin r, ∏ a : Fin (k u), ∏ b ∈ Finset.univ.filter (fun b : Fin (k u) => a < b),
            (γ u a - γ u b)) *
          (∏ u : Fin r, ∏ a : Fin (k u), ∏ v ∈ Finset.Ioi u, ∏ b : Fin (k v),
            (γ u a - γ v b)) :=
        Finset.prod_mul_distrib
    _ = (∏ u : Fin r, ∏ a : Fin (k u), ∏ b ∈ Finset.univ.filter (fun b : Fin (k u) => a < b),
            (γ u a - γ u b)) *
          (∏ u : Fin r, ∏ v ∈ Finset.Ioi u, ∏ a : Fin (k u), ∏ b : Fin (k v),
            (γ u a - γ v b)) := by
        congr 1
        refine Finset.prod_congr rfl fun u _ => Finset.prod_comm

/-- **`alg:tr-case3` Step 7 — exact cycle-discriminant / resultant Vandermonde
factorization** (`app_transfer.tex`, eq. line 288):
for any root tuple `x : Fin m → R`, factor-grouped root family `γ : ∀ u : Fin r, Fin (k u) → R`
with `∑ u, k u = m`, order isomorphism `e : CycleIdx k ≃o Fin m` (which exists uniquely
since `card (CycleIdx k) = ∑ k_u = m`), and sorting permutation `π_ord : Perm (Fin m)`
relating `x` to the factor-grouped ordering (`∀ p, x (π_ord.symm (e p)) = γ p.block p.pos`),
`Δ(x) = sgn(π_ord) · (∏_{u} Δ(γ_u)) · (∏_{u < v} Res(g_u, g_v))`. -/
theorem vandermondeDiff_cycle_resultant_factorization {r m : ℕ} {k : Fin r → ℕ} {R : Type*}
    [CommRing R] (e : CycleIdx k ≃o Fin m)
    (γ : ∀ u : Fin r, Fin (k u) → R)
    (x : Fin m → R) (π_ord : Equiv.Perm (Fin m))
    (hsort : ∀ p : CycleIdx k, x (π_ord.symm (e p)) = γ p.block p.pos) :
    vandermondeDiff x =
      ((Equiv.Perm.sign π_ord : ℤ) : R) *
        (∏ u : Fin r, vandermondeDiff (γ u)) *
        (∏ u : Fin r, ∏ v ∈ Finset.Ioi u, splitResultant (γ u) (γ v)) := by
  have hcomp : x ∘ ⇑π_ord.symm ∘ ⇑e = fun p : CycleIdx k => γ p.block p.pos := by
    funext p
    exact hsort p
  have hx_ord : vandermondeDiff (x ∘ ⇑π_ord.symm) =
      (∏ u : Fin r, vandermondeDiff (γ u)) *
        (∏ u : Fin r, ∏ v ∈ Finset.Ioi u, splitResultant (γ u) (γ v)) := by
    change vandermondeDiffOn (x ∘ ⇑π_ord.symm) = _
    rw [vandermondeDiffOn_orderIso e, Function.comp_assoc, hcomp]
    exact vandermondeDiffOn_cycleIdx γ
  have hsign : vandermondeDiff x =
      ((Equiv.Perm.sign π_ord : ℤ) : R) * vandermondeDiff (x ∘ ⇑π_ord.symm) := by
    have h := vandermondeDiff_comp (x ∘ ⇑π_ord.symm) π_ord
    have hcomp2 : (x ∘ ⇑π_ord.symm) ∘ ⇑π_ord = x := by
      funext i
      simp
    rw [hcomp2] at h
    exact h
  rw [hsign, hx_ord, mul_assoc]

/-- Canonical existence of the order isomorphism `CycleIdx k ≃o Fin m` when `∑ k_u = m`. -/
def CycleIdx.orderIsoFin {r m : ℕ} {k : Fin r → ℕ} (hcard : ∑ u : Fin r, k u = m) :
    CycleIdx k ≃o Fin m :=
  (Fintype.orderIsoFinOfCardEq (CycleIdx k) (by rw [CycleIdx.card_eq_sum, hcard])).symm

/-! ## 4. Cyclic shift sign and Frobenius cycle-discriminant identity (`alg:tr-case3` Step 7) -/

/-- The cyclic shift permutation `i ↦ (i + 1) mod k` on `Fin k`. -/
def cycleShift : ∀ k : ℕ, Equiv.Perm (Fin k)
  | 0 => 1
  | n + 1 =>
    { toFun := fun i => if h : i.val < n then ⟨i.val + 1, by omega⟩ else ⟨0, Nat.zero_lt_succ n⟩
      invFun := fun i => if h : i.val = 0 then ⟨n, Nat.lt_succ_self n⟩ else ⟨i.val - 1, by omega⟩
      left_inv := fun i => by
        dsimp
        by_cases h : i.val < n
        · simp [h]
        · have hi : i.val = n := by omega
          simp [Fin.ext_iff, hi]
      right_inv := fun i => by
        dsimp
        by_cases h : i.val = 0
        · simp [h, Fin.ext_iff]
        · have hlt : i.val - 1 < n := by omega
          simp [h, hlt, Nat.sub_add_cancel (Nat.pos_of_ne_zero h)] }

theorem cycleShift_apply_lt {n : ℕ} (i : Fin (n + 1)) (h : i.val < n) :
    cycleShift (n + 1) i = ⟨i.val + 1, by omega⟩ := by
  simp [cycleShift, h]

theorem cycleShift_apply_last (n : ℕ) :
    cycleShift (n + 1) ⟨n, Nat.lt_succ_self n⟩ = ⟨0, Nat.zero_lt_succ n⟩ := by
  simp [cycleShift]

/-- Embedding a permutation of `Fin n` into `Fin (n + 1)` by fixing the last element `n`. -/
def permCastSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun i := if h : i.val < n then Fin.castSucc (σ ⟨i.val, h⟩) else Fin.last n
  invFun i := if h : i.val < n then Fin.castSucc (σ.symm ⟨i.val, h⟩) else Fin.last n
  left_inv i := by
    dsimp
    by_cases h : i.val < n
    · simp [h]
    · have hi : i = Fin.last n := Fin.ext (by show i.val = n; omega)
      simp [hi]
  right_inv i := by
    dsimp
    by_cases h : i.val < n
    · simp [h]
    · have hi : i = Fin.last n := Fin.ext (by show i.val = n; omega)
      simp [hi]

theorem permCastSucc_hom {n : ℕ} :
    ∀ σ τ : Equiv.Perm (Fin n), permCastSucc (σ * τ) = permCastSucc σ * permCastSucc τ := by
  intro σ τ
  ext i
  simp only [permCastSucc, Equiv.Perm.mul_apply, Equiv.coe_fn_mk]
  by_cases h : i.val < n
  · simp [h]
  · simp [h]

/-- `permCastSucc` preserves permutation sign. -/
theorem sign_permCastSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (permCastSucc σ) = Equiv.Perm.sign σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    have h1 : permCastSucc (1 : Equiv.Perm (Fin n)) = 1 := by
      ext i
      simp only [permCastSucc, Equiv.coe_fn_mk, Equiv.Perm.coe_one, id_eq]
      by_cases h : i.val < n
      · simp [h]
      · simp [h]; omega
    rw [h1, Equiv.Perm.sign_one, Equiv.Perm.sign_one]
  | swap_mul f a b hab ih =>
    rw [permCastSucc_hom, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, ih]
    congr 1
    have hsw : permCastSucc (Equiv.swap a b) =
        Equiv.swap (Fin.castSucc a) (Fin.castSucc b) := by
      ext i
      simp only [permCastSucc, Equiv.coe_fn_mk]
      by_cases h : i.val < n
      · by_cases ha : (⟨i.val, h⟩ : Fin n) = a
        · have hia : i = Fin.castSucc a := Fin.ext (show i.val = a.val from congrArg Fin.val ha)
          simp [hia]
        · by_cases hb : (⟨i.val, h⟩ : Fin n) = b
          · have hib : i = Fin.castSucc b := Fin.ext (show i.val = b.val from congrArg Fin.val hb)
            simp [hib]
          · have hia : i ≠ Fin.castSucc a := fun heq =>
              ha (Fin.ext (show i.val = a.val from congrArg Fin.val heq))
            have hib : i ≠ Fin.castSucc b := fun heq =>
              hb (Fin.ext (show i.val = b.val from congrArg Fin.val heq))
            simp only [h, ↓reduceDIte, Equiv.swap_apply_of_ne_of_ne ha hb,
              Equiv.swap_apply_of_ne_of_ne hia hib]
            rfl
      · have hia : i ≠ Fin.castSucc a := fun heq => h (heq ▸ a.isLt)
        have hib : i ≠ Fin.castSucc b := fun heq => h (heq ▸ b.isLt)
        simp [h, Equiv.swap_apply_of_ne_of_ne hia hib]
        omega
    rw [hsw, Equiv.Perm.sign_swap hab,
      Equiv.Perm.sign_swap (Fin.castSucc_injective n |>.ne hab)]

/-- **Sign of the `k`-cycle shift**: for `k ≥ 1`, `sgn(cycleShift k) = (-1)^{k - 1}`. -/
theorem sign_cycleShift : ∀ n : ℕ, Equiv.Perm.sign (cycleShift (n + 1)) = (-1 : ℤˣ) ^ n
  | 0 => by
    have h : cycleShift 1 = 1 := by
      ext i; fin_cases i; simp [cycleShift]
    rw [h, Equiv.Perm.sign_one, pow_zero]
  | n + 1 => by
    let sw : Equiv.Perm (Fin (n + 2)) :=
      Equiv.swap ⟨n, by omega⟩ ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    have hne : (⟨n, by omega⟩ : Fin (n + 2)) ≠ ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by
      simp [Fin.ext_iff]
    have hcomp : cycleShift (n + 2) * sw = permCastSucc (cycleShift (n + 1)) := by
      ext i
      simp only [Equiv.Perm.mul_apply, sw, permCastSucc, Equiv.coe_fn_mk]
      by_cases hi : i.val < n
      · have h1 : i ≠ ⟨n, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have h2 : i ≠ ⟨n + 1, Nat.lt_succ_self _⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        have hlt1 : i.val < n + 1 := by omega
        have hle : i.val ≤ n := Nat.le_of_lt hi
        simp [cycleShift, hi, hle, hlt1]
      · by_cases hin : i.val = n
        · have h1 : i = ⟨n, by omega⟩ := Fin.ext hin
          rw [h1, Equiv.swap_apply_left, cycleShift_apply_last]
          have hlt2 : n < n + 1 := by omega
          simp [hlt2, cycleShift]
        · have hin1 : i.val = n + 1 := by omega
          have h2 : i = ⟨n + 1, Nat.lt_succ_self _⟩ := Fin.ext hin1
          rw [h2, Equiv.swap_apply_right]
          simp [cycleShift]
    have hsign := congrArg Equiv.Perm.sign hcomp
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne, sign_permCastSucc,
      sign_cycleShift n] at hsign
    calc Equiv.Perm.sign (cycleShift (n + 2))
        = Equiv.Perm.sign (cycleShift (n + 2)) * (-1) * (-1) := by
          rw [mul_assoc]; simp
      _ = (-1 : ℤˣ) ^ n * (-1) := by rw [hsign]
      _ = (-1 : ℤˣ) ^ (n + 1) := by rw [pow_succ]

/-- **`alg:tr-case3` Step 7 — Frobenius cycle-discriminant sign identity**:
if a ring endomorphism `σ : R →+* R` shifts a `k`-tuple `γ : Fin k → R` (`k ≥ 1`) cyclically
(`∀ a, σ (γ a) = γ (cycleShift k a)`), then
`σ (Δ(γ)) = (-1)^{k - 1} · Δ(γ)`. -/
theorem map_vandermondeDiff_cycle {k : ℕ} (hk : 1 ≤ k) {R : Type*} [CommRing R]
    (σ : R →+* R) (γ : Fin k → R)
    (hcyc : ∀ a : Fin k, σ (γ a) = γ (cycleShift k a)) :
    σ (vandermondeDiff γ) = (-1 : R) ^ (k - 1) * vandermondeDiff γ := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [map_vandermondeDiff]
  have hcomp : σ ∘ γ = γ ∘ ⇑(cycleShift (n + 1)) := funext hcyc
  rw [hcomp, vandermondeDiff_comp, sign_cycleShift n]
  simp

/-- **Quadratic fixed-field invariance (`Δ_u ∈ E_{2 d_c}`)**:
under the hypotheses of `map_vandermondeDiff_cycle`, `σ (σ (Δ(γ))) = Δ(γ)`. -/
theorem map_map_vandermondeDiff_cycle {k : ℕ} (hk : 1 ≤ k) {R : Type*} [CommRing R]
    (σ : R →+* R) (γ : Fin k → R)
    (hcyc : ∀ a : Fin k, σ (γ a) = γ (cycleShift k a)) :
    σ (σ (vandermondeDiff γ)) = vandermondeDiff γ := by
  rw [map_vandermondeDiff_cycle hk σ γ hcyc, map_mul, map_pow, map_neg, map_one,
    map_vandermondeDiff_cycle hk σ γ hcyc, ← mul_assoc, ← pow_add]
  have heven : Even ((k - 1) + (k - 1)) := ⟨k - 1, rfl⟩
  rw [heven.neg_one_pow, one_mul]

/-- **Characteristic-`p` Frobenius power specialization** (`Δ_u^{p^d} = (-1)^{k_u - 1} Δ_u`
and `Δ_u^{p^{2d}} = Δ_u`):
in any commutative ring `R` of prime characteristic `p` (`CharP R p`), let `q = p ^ d`
(e.g. `p = p_0, d = d_c`). If `γ : Fin k → R` (`k ≥ 1`) is a `q`-Frobenius cycle
(`∀ a, (γ a) ^ q = γ (cycleShift k a)`), then:
1. `(Δ(γ)) ^ (p ^ d) = (-1)^{k - 1} · Δ(γ)`;
2. `(Δ(γ)) ^ (p ^ (2 * d)) = Δ(γ)` (so `Δ(γ)` lies in the quadratic extension `E_{2 d}`). -/
theorem frobenius_pow_vandermondeDiff_cycle {p d k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {R : Type*} [CommRing R] [CharP R p]
    (γ : Fin k → R)
    (hcyc : ∀ a : Fin k, (γ a) ^ (p ^ d) = γ (cycleShift k a)) :
    (vandermondeDiff γ) ^ (p ^ d) = (-1 : R) ^ (k - 1) * vandermondeDiff γ ∧
      (vandermondeDiff γ) ^ (p ^ (2 * d)) = vandermondeDiff γ := by
  let σ : R →+* R := iterateFrobenius R p d
  have hσ_apply : ∀ z : R, σ z = z ^ (p ^ d) := fun _ => rfl
  have hcyc' : ∀ a : Fin k, σ (γ a) = γ (cycleShift k a) := by
    intro a
    rw [hσ_apply]
    exact hcyc a
  have h1 := map_vandermondeDiff_cycle hk σ γ hcyc'
  have h2 := map_map_vandermondeDiff_cycle hk σ γ hcyc'
  rw [hσ_apply] at h1
  rw [hσ_apply, hσ_apply, ← pow_mul, ← pow_add, ← two_mul] at h2
  exact ⟨h1, h2⟩

/-- **Combined Case 3 Step 7 Frobenius invariance of `y''_c`** (`alg:tr-case3` Step 7,
`app_transfer.tex` lines 288–295):
for a root tuple `x : Fin m → R` grouped into `r` non-empty `σ`-cycles `γ_1, …, γ_r` of
lengths `k_1, …, k_r ≥ 1` (`∑ k_u = m`), the full Vandermonde product `Δ(x)` satisfies:
1. `σ (Δ(x)) = (-1)^{∑_u (k_u - 1)} · Δ(x)` (the Stickelberger parity sign of Frobenius);
2. `σ (σ (Δ(x))) = Δ(x)` (so `bar y''_c ∈ E_{2 d_c}`, avoiding any splitting field!). -/
theorem case3_vandermonde_frobenius_sq {r m : ℕ} {k : Fin r → ℕ} {R : Type*} [CommRing R]
    (hk : ∀ u : Fin r, 1 ≤ k u) (e : CycleIdx k ≃o Fin m)
    (σ : R →+* R) (γ : ∀ u : Fin r, Fin (k u) → R)
    (hcyc : ∀ (u : Fin r) (a : Fin (k u)), σ (γ u a) = γ u (cycleShift (k u) a))
    (x : Fin m → R) (π_ord : Equiv.Perm (Fin m))
    (hsort : ∀ p : CycleIdx k, x (π_ord.symm (e p)) = γ p.block p.pos) :
    σ (vandermondeDiff x) = (-1 : R) ^ (∑ u : Fin r, (k u - 1)) * vandermondeDiff x ∧
      σ (σ (vandermondeDiff x)) = vandermondeDiff x := by
  have hfac := vandermondeDiff_cycle_resultant_factorization e γ x π_ord hsort
  have hres_fix : σ (∏ u : Fin r, ∏ v ∈ Finset.Ioi u, splitResultant (γ u) (γ v)) =
      ∏ u : Fin r, ∏ v ∈ Finset.Ioi u, splitResultant (γ u) (γ v) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun v _ =>
      splitResultant_map_eq σ (γ u) (γ v) (cycleShift (k u)) (cycleShift (k v))
        (hcyc u) (hcyc v)
  have hΔ_sig : σ (∏ u : Fin r, vandermondeDiff (γ u)) =
      (-1 : R) ^ (∑ u : Fin r, (k u - 1)) * ∏ u : Fin r, vandermondeDiff (γ u) := by
    rw [map_prod]
    calc ∏ u : Fin r, σ (vandermondeDiff (γ u))
        = ∏ u : Fin r, ((-1 : R) ^ (k u - 1) * vandermondeDiff (γ u)) :=
          Finset.prod_congr rfl fun u _ => map_vandermondeDiff_cycle (hk u) σ (γ u) (hcyc u)
      _ = (∏ u : Fin r, (-1 : R) ^ (k u - 1)) * ∏ u : Fin r, vandermondeDiff (γ u) :=
          Finset.prod_mul_distrib
      _ = (-1 : R) ^ (∑ u : Fin r, (k u - 1)) * ∏ u : Fin r, vandermondeDiff (γ u) := by
          rw [Finset.prod_pow_eq_pow_sum]
  have h1 : σ (vandermondeDiff x) =
      (-1 : R) ^ (∑ u : Fin r, (k u - 1)) * vandermondeDiff x := by
    conv_lhs => rw [hfac]
    rw [map_mul, map_mul, map_intCast, hΔ_sig, hres_fix, hfac]
    ring
  have h2 : σ (σ (vandermondeDiff x)) = vandermondeDiff x := by
    rw [h1, map_mul, map_pow, map_neg, map_one, h1, ← mul_assoc, ← pow_add]
    have heven : Even ((∑ u : Fin r, (k u - 1)) + ∑ u : Fin r, (k u - 1)) := ⟨_, rfl⟩
    rw [heven.neg_one_pow, one_mul]
  exact ⟨h1, h2⟩

end CycleDiscriminant

end GaloisGroups.E2E.Primitive.PaperCore.DeepProofs
