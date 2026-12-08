import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.BoseMesner

/-!
# Shared Even-Characteristic Orthogonal `K_{SN}` Bridge: Induction Layer
(`OuterShared.Orth2fKSN.Induction`)

This module is component (B1) of the shared bridge of
`handoff/blueprints/orth2f_ksn_blueprint.md`. It supplies the algebraic infrastructure on which the
`O^ε_{2m₀}(2^f)` non-vanishing induction rests:

1. **Basis independence of `det M_KSN ≠ 0`** (`OuterShared.mProjKSNMatrix`). Replacing the three
   blocks `B₁`, `W_θ`, `V_S` by invertible row changes multiplies the determinant by the product of
   the three determinants, so the property `det M_proj(x) ≠ 0` does not depend on the chosen bases
   of `U₁ = 1 ⊕ V₂`, `W_θ` and `V_S`
   (`mProjKSNMatrix_basis_change`, `mProjKSNMatrix_det_basis_change`,
   `ksnNonvanishing_basis_independent`).
2. **The additive Fourier transform on `(V', +)`.** For `V' = 𝔽₂^n` the Walsh character
   `χ_u(v) = (-1)^{u · v}` is additive in `u`, the characters are orthogonal
   (`∑_v χ_u(v) χ_w(v) = 2^n [u = w]`), and the Walsh matrix is invertible with non-zero
   determinant (`walshMatrix_mul_transpose`, `walshMatrix_det_ne_zero`). This is the `G_{S'}`
   eigenvalue computation of Theorem 3.2 in its abstract form: the dual group of `(V', +)` is
   `(V', +)` itself, and Fourier inversion is invertible linear algebra.
3. **The Schur reduction.** For a block matrix with identity top-left corner, the kernel is the graph
   of `y ↦ -(B y)` over `ker (D - C B)`, the determinant is `det (D - C B)`, and non-vanishing
   transfers between the two (`fromBlocks_one_mulVec_eq_zero_iff`, `fromBlocks_one_det`,
   `fromBlocks_one_det_ne_zero_iff`). This is the algebraic content of Theorem 3.2(1)–(2):
   `ker M_proj(1_{S_out})` reduces to the Schur complement on `S'`.
4. **Pullback scaling.** A left and right multiplication by invertible diagonal matrices preserves
   `det ≠ 0` (`pullback_diagonal_nonvanishing`). This is the algebraic content of Theorem 3.2(3):
   the restriction of `M_proj(y_{S'})` to the lifted blocks is the smaller `M_{m₀-1}(y_{S'})`
   conjugated by `diag(q c₀, q², ..., q²)` and `diag(I, q⁻¹ I)`, whose entries are non-zero.
5. **Bounded evaluation point.** A non-zero polynomial of degree `< N` has a non-zero value at some
   `t ∈ {1, ..., N}` (`exists_eval_ne_zero_of_natDegree_lt`), the mechanism producing the inductive
   `t ∈ {1, ..., D + 1}` witness of Theorem 3.2.
6. **The reduction principles.** `O⁺_{2m₀}` reduces to the `m₀ = 1` base
   (`m1_plus_base_nonzero`, `oPlus_witness_of_base_and_step`) and `O⁻_{2m₀}` (`m₀ ≥ 4`) to the
   `O⁻_6` base `m₀ = 3` (`oMinus_witness_of_base_and_step`), matching Corollary 3.3.

The geometric identifications of Theorem 3.2 — that `M_proj(1_{S_out})` *is* the block matrix of
item 3 for the singular-point partition `S = {e₁} ⊔ S_cone ⊔ S_out`, and that the entrywise
eigenvalues of the incidence matrix `M₀` give the stated kernel dimensions — are recorded as
explicit hypotheses in the reduction theorems and are not formalized here. The module proves the
linear-algebraic consequences in full generality, so a later geometric layer only has to supply the
block factorization and the rank computations.
-/

set_option autoImplicit false

open scoped BigOperators
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups.E2E.Primitive.OuterShared

/-! ## 1. The Additive Fourier Transform on `(Fin n → ZMod 2, +)` -/

section Walsh

/-- The sign of an element of `𝔽₂ = ZMod 2`, written as `(-1)^x`: `zmod2Sign 0 = 1` and
`zmod2Sign 1 = -1`. -/
def zmod2Sign (b : ZMod 2) : ℤ := if b = 0 then 1 else -1

theorem zmod2Sign_add (a b : ZMod 2) :
    zmod2Sign (a + b) = zmod2Sign a * zmod2Sign b := by
  revert a b
  decide

theorem zmod2Sign_neg_eq_self (x : ZMod 2) : -x = x := by
  revert x
  decide

theorem sum_zmod2Sign : (∑ b : ZMod 2, zmod2Sign b) = 0 := by
  decide

theorem sum_zmod2Sign_mul (c : ZMod 2) :
    (∑ a : ZMod 2, zmod2Sign (c * a)) = if c = 0 then 2 else 0 := by
  revert c
  decide

theorem zmod2Sign_mul_self (b : ZMod 2) : zmod2Sign b * zmod2Sign b = 1 := by
  revert b
  decide

/-- The `𝔽₂`-valued dot product `u · v = ∑ᵢ uᵢ vᵢ` on `(Fin n → ZMod 2)`. -/
def walshDot {n : ℕ} (u v : Fin n → ZMod 2) : ZMod 2 := ∑ i, u i * v i

/-- The additive character `χ_u(v) = (-1)^{u · v}` of `(Fin n → ZMod 2, +)`. -/
def walshChar {n : ℕ} (u v : Fin n → ZMod 2) : ℤ := zmod2Sign (walshDot u v)

theorem walshChar_zero_left {n : ℕ} (v : Fin n → ZMod 2) :
    walshChar 0 v = 1 := by
  simp [walshChar, walshDot, zmod2Sign]

theorem walshDot_add_left {n : ℕ} (u u' v : Fin n → ZMod 2) :
    walshDot (u + u') v = walshDot u v + walshDot u' v := by
  simp only [walshDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem walshDot_comm {n : ℕ} (u v : Fin n → ZMod 2) : walshDot u v = walshDot v u := by
  simp only [walshDot, mul_comm]

theorem walshChar_comm {n : ℕ} (u v : Fin n → ZMod 2) :
    walshChar u v = walshChar v u := by
  simp only [walshChar, walshDot_comm]

theorem walshChar_eq_one_or_neg_one {n : ℕ} (u v : Fin n → ZMod 2) :
    walshChar u v = 1 ∨ walshChar u v = -1 := by
  unfold walshChar zmod2Sign
  split_ifs <;> simp

theorem walshChar_add_left {n : ℕ} (u u' v : Fin n → ZMod 2) :
    walshChar (u + u') v = walshChar u v * walshChar u' v := by
  simp only [walshChar, walshDot_add_left, zmod2Sign_add]

theorem walshDot_cons {n : ℕ} (u : Fin (n + 1) → ZMod 2) (a : ZMod 2)
    (w : Fin n → ZMod 2) :
    walshDot u (Fin.cons a w) = u 0 * a + walshDot (fun i => u i.succ) w := by
  simp [walshDot, Fin.sum_univ_succ]

theorem walshChar_cons {n : ℕ} (u : Fin (n + 1) → ZMod 2) (a : ZMod 2)
    (w : Fin n → ZMod 2) :
    walshChar u (Fin.cons a w) =
      zmod2Sign (u 0 * a) * walshChar (fun i => u i.succ) w := by
  simp only [walshChar, walshDot_cons, zmod2Sign_add]

/-- Splitting a vector of `𝔽₂^{n+1}` into its first coordinate and its tail. -/
def finSuccArrowEquiv (n : ℕ) :
    (Fin (n + 1) → ZMod 2) ≃ ZMod 2 × (Fin n → ZMod 2) where
  toFun v := (v 0, fun i => v i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv v := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp
  right_inv p := by
    ext <;> simp

/-- The addition law `u + w = 0 ↔ u = w` in the elementary abelian group `(𝔽₂^n, +)`. -/
theorem add_eq_zero_iff_eq_of_zmod_two {n : ℕ} (u w : Fin n → ZMod 2) :
    u + w = 0 ↔ u = w := by
  constructor
  · intro h
    funext i
    have hi : u i + w i = 0 := by
      have := congrFun h i
      simpa using this
    rw [add_eq_zero_iff_eq_neg] at hi
    rw [hi, zmod2Sign_neg_eq_self]
  · intro h
    rw [h]
    funext i
    exact CharTwo.add_self_eq_zero _

/-- **Character orthogonality / vanishing of the non-trivial additive Fourier coefficient**:
for `u ≠ 0`, `∑_{v ∈ 𝔽₂^n} (-1)^{u · v} = 0`. -/
theorem sum_walshChar_eq_zero {n : ℕ} (u : Fin n → ZMod 2) (hu : u ≠ 0) :
    ∑ v : Fin n → ZMod 2, walshChar u v = 0 := by
  induction n with
  | zero =>
    have h0 : u = 0 := _root_.funext fun i => Fin.elim0 i
    exact absurd h0 hu
  | succ n ih =>
    rw [Fintype.sum_equiv (finSuccArrowEquiv n) (fun v => walshChar u v)
      (fun p => walshChar u (Fin.cons p.1 p.2))
      (fun v => congrArg (walshChar u) (Fin.cons_self_tail v).symm)]
    simp only [walshChar_cons]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum]
    by_cases h0 : u 0 = 0
    · have htail : (fun i : Fin n => u i.succ) ≠ 0 := by
        intro h
        apply hu
        funext i
        refine Fin.cases h0 ?_ i
        intro j
        exact congrFun h j
      rw [sum_zmod2Sign_mul, if_pos h0, ih _ htail, mul_zero]
    · rw [sum_zmod2Sign_mul, if_neg h0, zero_mul]

/-- The Walsh (Hadamard) matrix of `(𝔽₂^n, +)`, with entries `(-1)^{u · v}`. -/
def walshMatrix (n : ℕ) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℤ :=
  fun u v => walshChar u v

theorem walshMatrix_mul_transpose_apply {n : ℕ} (u w : Fin n → ZMod 2) :
    (walshMatrix n * (walshMatrix n)ᵀ) u w = if u = w then (2 : ℤ) ^ n else 0 := by
  rw [Matrix.mul_apply]
  have hterm : ∀ v, walshMatrix n u v * (walshMatrix n)ᵀ v w = walshChar (u + w) v := by
    intro v
    simp only [walshMatrix, Matrix.transpose_apply, ← walshChar_add_left]
  simp only [hterm]
  by_cases h : u = w
  · subst h
    have hone : ∀ v, walshChar (u + u) v = 1 := by
      intro v
      rw [walshChar_add_left]
      exact zmod2Sign_mul_self _
    have hcard : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by simp
    simp [hone, hcard]
  · rw [if_neg h]
    have hne : u + w ≠ 0 := fun hz => h ((add_eq_zero_iff_eq_of_zmod_two u w).mp hz)
    exact sum_walshChar_eq_zero (u + w) hne

/-- **Orthogonality of the Walsh characters**: `W Wᵀ = 2^n • 1`. -/
theorem walshMatrix_mul_transpose (n : ℕ) :
    walshMatrix n * (walshMatrix n)ᵀ =
      (2 ^ n : ℤ) • (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℤ) := by
  ext u w
  rw [walshMatrix_mul_transpose_apply, Matrix.smul_apply, Matrix.one_apply]
  by_cases h : u = w <;> simp [h]

/-- The squared determinant of the Walsh matrix: `det(W)^2 = (2^n)^(2^n)`. -/
theorem walshMatrix_det_mul_self (n : ℕ) :
    (walshMatrix n).det * (walshMatrix n).det = ((2 : ℤ) ^ n) ^ (2 ^ n) := by
  have h := congrArg Matrix.det (walshMatrix_mul_transpose n)
  have hcard : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by simp
  rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, mul_one,
    hcard] at h

/-- **The Walsh matrix is symmetric**, because the dot product is symmetric. -/
theorem walshMatrix_transpose (n : ℕ) : (walshMatrix n)ᵀ = walshMatrix n := by
  ext u v
  simp only [Matrix.transpose_apply, walshMatrix, walshChar_comm]

/-- **Orthogonality of the Walsh characters on both sides**: `Wᵀ W = 2^n • 1`. -/
theorem walshMatrix_transpose_mul (n : ℕ) :
    (walshMatrix n)ᵀ * walshMatrix n =
      (2 ^ n : ℤ) • (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℤ) := by
  simpa [walshMatrix_transpose] using walshMatrix_mul_transpose n

/-- **The additive Fourier transform on `(𝔽₂^n, +)` is invertible**: the Walsh matrix has
non-zero determinant. -/
theorem walshMatrix_det_ne_zero (n : ℕ) : (walshMatrix n).det ≠ 0 := by
  intro h
  have hsq := walshMatrix_det_mul_self n
  rw [h, mul_zero] at hsq
  have hpow : ((2 : ℤ) ^ n) ^ (2 ^ n) ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ (by norm_num))
  exact hpow hsq.symm

end Walsh

/-! ## 2. Basis Independence of `det M_KSN ≠ 0` -/

section BasisIndependence

variable {K : Type*} [Field K] {d₀ dS S N₁ : ℕ}

/-- **Basis change of the three `M_proj` blocks.** If `B₁' = L_B B₁`, `W_θ' = Q W_θ` and
`V_S' = R V_S`, then `M_proj(x)` is conjugated by `L_B` on the left and by the block matrix
`diag(Qᵀ, Rᵀ)` on the right. -/
theorem mProjKSNMatrix_basis_change (transvAct : Fin N₁ → Fin S → Fin S)
    (B₁ B₁' : Matrix (Fin (d₀ + dS)) (Fin S) K)
    (LB : Matrix (Fin (d₀ + dS)) (Fin (d₀ + dS)) K) (hB₁ : B₁' = LB * B₁)
    (Wθ Wθ' : Matrix (Fin d₀) (Fin N₁) K) (Q : Matrix (Fin d₀) (Fin d₀) K)
    (hWθ : Wθ' = Q * Wθ)
    (VS VS' : Matrix (Fin dS) (Fin S) K) (R : Matrix (Fin dS) (Fin dS) K)
    (hVS : VS' = R * VS) (x : Fin S → K) :
    mProjKSNMatrix transvAct B₁' Wθ' VS' x =
      LB * mProjKSNMatrix transvAct B₁ Wθ VS x *
        (Matrix.fromBlocks Qᵀ 0 0 Rᵀ).submatrix
          (finSumFinEquiv (m := d₀) (n := dS)).symm
          (finSumFinEquiv (m := d₀) (n := dS)).symm := by
  subst hB₁
  subst hWθ
  subst hVS
  have hmul₁ :
      (LB * B₁) * mProjKSNOp transvAct x * (Q * Wθ)ᵀ =
        LB * (B₁ * mProjKSNOp transvAct x * Wθᵀ) * Qᵀ := by
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hmul₂ :
      (LB * B₁) * Matrix.diagonal x * (R * VS)ᵀ =
        LB * (B₁ * Matrix.diagonal x * VSᵀ) * Rᵀ := by
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hfrom :
      Matrix.fromCols
          ((LB * B₁) * mProjKSNOp transvAct x * (Q * Wθ)ᵀ)
          ((LB * B₁) * Matrix.diagonal x * (R * VS)ᵀ) =
        LB * Matrix.fromCols
          ((B₁ * mProjKSNOp transvAct x * Wθᵀ) * Qᵀ)
          ((B₁ * Matrix.diagonal x * VSᵀ) * Rᵀ) := by
    rw [hmul₁, hmul₂]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_fromCols]
  have hblock :
      Matrix.fromCols ((B₁ * mProjKSNOp transvAct x * Wθᵀ) * Qᵀ)
          ((B₁ * Matrix.diagonal x * VSᵀ) * Rᵀ) =
        Matrix.fromCols (B₁ * mProjKSNOp transvAct x * Wθᵀ)
          (B₁ * Matrix.diagonal x * VSᵀ) * Matrix.fromBlocks Qᵀ 0 0 Rᵀ := by
    ext i j
    rcases j with j | j <;>
      simp [Matrix.fromCols, Matrix.fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type]
  unfold mProjKSNMatrix
  rw [hfrom, hblock, ← Matrix.mul_assoc]
  rw [← Matrix.submatrix_mul_equiv (LB * Matrix.fromCols
      (B₁ * mProjKSNOp transvAct x * Wθᵀ) (B₁ * Matrix.diagonal x * VSᵀ))
      (Matrix.fromBlocks Qᵀ 0 0 Rᵀ) id
      (finSumFinEquiv (m := d₀) (n := dS)).symm
      (finSumFinEquiv (m := d₀) (n := dS)).symm]
  rw [← Matrix.submatrix_mul_equiv LB
      (Matrix.fromCols (B₁ * mProjKSNOp transvAct x * Wθᵀ)
        (B₁ * Matrix.diagonal x * VSᵀ)) id (Equiv.refl (Fin (d₀ + dS)))
      (finSumFinEquiv (m := d₀) (n := dS)).symm]
  simp

/-- **Determinant under a basis change**: `det M_proj' = det L_B · det Q · det R · det M_proj`. -/
theorem mProjKSNMatrix_det_basis_change (transvAct : Fin N₁ → Fin S → Fin S)
    (B₁ B₁' : Matrix (Fin (d₀ + dS)) (Fin S) K)
    (LB : Matrix (Fin (d₀ + dS)) (Fin (d₀ + dS)) K) (hB₁ : B₁' = LB * B₁)
    (Wθ Wθ' : Matrix (Fin d₀) (Fin N₁) K) (Q : Matrix (Fin d₀) (Fin d₀) K)
    (hWθ : Wθ' = Q * Wθ)
    (VS VS' : Matrix (Fin dS) (Fin S) K) (R : Matrix (Fin dS) (Fin dS) K)
    (hVS : VS' = R * VS) (x : Fin S → K) :
    (mProjKSNMatrix transvAct B₁' Wθ' VS' x).det =
      LB.det * Q.det * R.det * (mProjKSNMatrix transvAct B₁ Wθ VS x).det := by
  rw [mProjKSNMatrix_basis_change transvAct B₁ B₁' LB hB₁ Wθ Wθ' Q hWθ VS VS' R hVS x,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_submatrix_equiv_self,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_transpose, Matrix.det_transpose]
  ring

/-- **Basis independence of `det M_KSN ≠ 0`**: the non-vanishing of `det M_proj(x)` is invariant
under invertible changes of the three blocks. -/
theorem ksnNonvanishing_basis_independent (transvAct : Fin N₁ → Fin S → Fin S)
    (B₁ B₁' : Matrix (Fin (d₀ + dS)) (Fin S) K)
    (LB : Matrix (Fin (d₀ + dS)) (Fin (d₀ + dS)) K) (hB₁ : B₁' = LB * B₁)
    (Wθ Wθ' : Matrix (Fin d₀) (Fin N₁) K) (Q : Matrix (Fin d₀) (Fin d₀) K)
    (hWθ : Wθ' = Q * Wθ)
    (VS VS' : Matrix (Fin dS) (Fin S) K) (R : Matrix (Fin dS) (Fin dS) K)
    (hVS : VS' = R * VS) (x : Fin S → K)
    (hLB : LB.det ≠ 0) (hQ : Q.det ≠ 0) (hR : R.det ≠ 0) :
    (mProjKSNMatrix transvAct B₁' Wθ' VS' x).det ≠ 0 ↔
      (mProjKSNMatrix transvAct B₁ Wθ VS x).det ≠ 0 := by
  rw [mProjKSNMatrix_det_basis_change transvAct B₁ B₁' LB hB₁ Wθ Wθ' Q hWθ VS VS' R hVS x]
  constructor
  · intro h
    exact right_ne_zero_of_mul h
  · intro h
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hLB hQ) hR) h

end BasisIndependence

/-! ## 2b. Gram Matrices and Kernels -/

section Gram

/-- **Kernel of a Gram matrix `Fᵀ F` over `ℝ`**: it equals the kernel of `F`. This is the algebraic
identity behind the decomposition `ker(E_θ) = W̃_{θ'} ⊕ Ṽ_{S'}` of Theorem 3.2(2): a positive
semi-definite Gram matrix has no kernel beyond that of its factor. -/
theorem transpose_mul_self_mulVec_eq_zero_iff {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    (Fᵀ * F) *ᵥ v = 0 ↔ F *ᵥ v = 0 := by
  constructor
  · intro h
    have hgram : dotProduct v ((Fᵀ * F) *ᵥ v) =
        dotProduct (F *ᵥ v) (F *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hzero : dotProduct (F *ᵥ v) (F *ᵥ v) = 0 := by
      rw [← hgram, h]
      simp
    have hsum : ∑ j, ((F *ᵥ v) j) ^ 2 = 0 := by
      simpa [dotProduct, pow_two] using hzero
    funext i
    have hterm : ((F *ᵥ v) i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => sq_nonneg ((F *ᵥ v) j))).mp hsum i (Finset.mem_univ i)
    have hterm' : (F *ᵥ v) i * (F *ᵥ v) i = 0 := by
      simpa [pow_two] using hterm
    exact mul_self_eq_zero.mp hterm'
  · intro h
    rw [← Matrix.mulVec_mulVec, h]
    simp

/-- **A non-zero Gram matrix has a non-zero diagonal**: if `Fᵀ F = 0` then `F = 0`. -/
theorem eq_zero_of_transpose_mul_self_eq_zero {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℝ)
    (h : Fᵀ * F = 0) : F = 0 := by
  ext i j
  have hdiag : (Fᵀ * F) j j = 0 := by rw [h]; rfl
  have hsum : ∑ k, F k j * F k j = 0 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using hdiag
  have hterm : F i j * F i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => mul_self_nonneg (F k j))).mp hsum i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hterm

end Gram

/-! ## 3. Schur Reduction for the `1_{S_out}` Block Matrix -/

section Schur

variable {K : Type*} [Field K] {n m : ℕ}

/-- **Kernel of a block matrix with identity top-left corner.** The kernel of
`[[1, B], [C, D]]` is the graph of `y ↦ -(B y)` over the kernel of the Schur complement
`D - C B`. -/
theorem fromBlocks_one_mulVec_eq_zero_iff (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (D : Matrix (Fin m) (Fin m) K)
    (x : Fin n → K) (y : Fin m → K) :
    (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) K) B C D) *ᵥ Sum.elim x y = 0 ↔
      x = -(B *ᵥ y) ∧ (D - C * B) *ᵥ y = 0 := by
  rw [Matrix.fromBlocks_mulVec]
  constructor
  · intro h
    have h1 : x + B *ᵥ y = 0 := by
      funext i
      have := congrFun h (Sum.inl i)
      simpa using this
    have h2 : C *ᵥ x + D *ᵥ y = 0 := by
      funext i
      have := congrFun h (Sum.inr i)
      simpa using this
    refine ⟨eq_neg_of_add_eq_zero_left h1, ?_⟩
    have hB : B *ᵥ y = -x := by
      simpa using (congrArg Neg.neg (eq_neg_of_add_eq_zero_left h1)).symm
    have hsub : (D - C * B) *ᵥ y = D *ᵥ y - C *ᵥ (B *ᵥ y) := by
      simp [Matrix.sub_mulVec, Matrix.mulVec_mulVec]
    rw [hsub, hB, Matrix.mulVec_neg, sub_neg_eq_add, add_comm]
    exact h2
  · rintro ⟨hx, hs⟩
    have hB : B *ᵥ y = -x := by
      simpa using (congrArg Neg.neg hx).symm
    have h1 : x + B *ᵥ y = 0 := by rw [hB, add_neg_cancel]
    have h2 : C *ᵥ x + D *ᵥ y = 0 := by
      have hsub : (D - C * B) *ᵥ y = D *ᵥ y - C *ᵥ (B *ᵥ y) := by
        simp [Matrix.sub_mulVec, Matrix.mulVec_mulVec]
      rw [hsub, hB, Matrix.mulVec_neg, sub_neg_eq_add, add_comm] at hs
      exact hs
    funext i
    rcases i with i | i
    · simpa [Matrix.one_mulVec] using congrFun h1 i
    · simpa using congrFun h2 i

/-- **Schur determinant formula** for a block matrix with identity top-left corner:
`det [[1, B], [C, D]] = det (D - C B)`. -/
theorem fromBlocks_one_det (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (D : Matrix (Fin m) (Fin m) K) :
    (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) K) B C D).det = (D - C * B).det :=
  Matrix.det_fromBlocks_one₁₁ B C D

/-- **Schur non-vanishing criterion**: `det [[1, B], [C, D]] ≠ 0 ↔ det (D - C B) ≠ 0`. -/
theorem fromBlocks_one_det_ne_zero_iff (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (D : Matrix (Fin m) (Fin m) K) :
    (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) K) B C D).det ≠ 0 ↔
      (D - C * B).det ≠ 0 := by
  rw [fromBlocks_one_det]

/-- **The kernel of the Schur-reduced block matrix at a point** is the graph of `y ↦ -(B y)`;
consequently `ker M_proj(1_{S_out})` is determined by `ker (D - C B)`. This is the exact algebraic
form of Theorem 3.2(2): the cokernel contribution of the `S_out` columns is the kernel of the
smaller matrix on `S'`. -/
theorem fromBlocks_one_ker_eq_zero_iff (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (D : Matrix (Fin m) (Fin m) K)
    (x : Fin n → K) (y : Fin m → K) :
    (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) K) B C D) *ᵥ Sum.elim x y = 0 ↔
      (D - C * B) *ᵥ y = 0 ∧ x = -(B *ᵥ y) := by
  rw [fromBlocks_one_mulVec_eq_zero_iff]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

end Schur

/-! ## 4. Pullback Scaling -/

section Pullback

variable {K : Type*} [Field K] {N : ℕ}

/-- A diagonal matrix is invertible exactly when all its diagonal entries are non-zero. -/
theorem diagonal_det_ne_zero_iff (d : Fin N → K) :
    (Matrix.diagonal d).det ≠ 0 ↔ ∀ i, d i ≠ 0 := by
  rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
  simp

/-- **Pullback scaling preserves non-vanishing**: if the restriction of `M_proj(y_{S'})` to the
lifted blocks is `diag(q c₀, q², ..., q²) M_{m₀-1}(y_{S'}) diag(I, q⁻¹ I)` with all scalar
factors non-zero, then `det ≠ 0` transfers to the smaller matrix. This is the algebraic content of
Theorem 3.2(3). -/
theorem pullback_diagonal_nonvanishing (M : Matrix (Fin N) (Fin N) K)
    (dl dr : Fin N → K) (hl : ∀ i, dl i ≠ 0) (hr : ∀ i, dr i ≠ 0) :
    (Matrix.diagonal dl * M * Matrix.diagonal dr).det ≠ 0 ↔ M.det ≠ 0 := by
  have hdl : (Matrix.diagonal dl).det ≠ 0 := (diagonal_det_ne_zero_iff dl).mpr hl
  have hdr : (Matrix.diagonal dr).det ≠ 0 := (diagonal_det_ne_zero_iff dr).mpr hr
  rw [Matrix.det_mul, Matrix.det_mul]
  constructor
  · intro h hM
    exact h (by rw [hM, mul_zero, zero_mul])
  · intro h
    exact mul_ne_zero (mul_ne_zero hdl h) hdr

end Pullback

/-! ## 5. Bounded Evaluation Points -/

section BoundedEval

/-- **A non-zero polynomial of degree `< N` is non-zero at some `t ∈ {1, ..., N}`.** This is the
root-counting step that produces the inductive bounded witness `t ∈ {1, ..., D + 1}`. -/
theorem exists_eval_ne_zero_of_natDegree_lt {p : ℂ[X]} (hp : p ≠ 0) {N : ℕ}
    (hdeg : p.natDegree < N) :
    ∃ t ∈ Finset.Icc 1 N, p.eval (t : ℂ) ≠ 0 := by
  classical
  let S : Finset ℂ := (Finset.Icc 1 N).image (fun t : ℕ => (t : ℂ))
  have hScard : S.card = N := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]
    omega
  have hnot : ¬ (∀ x ∈ S, x ∈ p.roots.toFinset) := by
    intro hsub
    have h1 : S.card ≤ p.roots.toFinset.card := Finset.card_le_card hsub
    have h2 : p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le _
    have h3 : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
    omega
  push_neg at hnot
  obtain ⟨x, hxS, hxnot⟩ := hnot
  rw [Finset.mem_image] at hxS
  obtain ⟨t, ht, rfl⟩ := hxS
  refine ⟨t, ht, fun hev => hxnot ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
  exact hev

end BoundedEval

/-! ## 6. The `O⁺` and `O⁻` Reduction Principles -/

section Reduction

/-- The `O⁺_2` base matrix: the scalar `a - b`. In the `m₀ = 1` model of Corollary 3.3 this is
`M₁(y_{S'}) = y_{e₂} - y_{f₂}`. -/
def o2PlusBaseMatrix (K : Type*) [Ring K] (a b : K) : Matrix (Fin 1) (Fin 1) K :=
  Matrix.of fun _ _ => a - b

/-- **The `O⁺_2` base case**: the scalar `a - b` is non-zero whenever `a ≠ b`. This is the base of
the `O⁺_{2m₀}` induction (`m₀ = 1`). -/
theorem m1_plus_base_nonzero {K : Type*} [Field K] (a b : K) (h : a ≠ b) :
    (o2PlusBaseMatrix K a b).det ≠ 0 := by
  have hdet : (o2PlusBaseMatrix K a b).det = a - b := by
    simp [o2PlusBaseMatrix]
  rw [hdet]
  exact sub_ne_zero.mpr h

/-- **Vanishing criterion of the `O⁺_2` base**: the scalar `a - b` vanishes exactly when `a = b`. -/
theorem m1_plus_base_zero_iff {K : Type*} [Field K] (a b : K) :
    (o2PlusBaseMatrix K a b).det = 0 ↔ a = b := by
  have hdet : (o2PlusBaseMatrix K a b).det = a - b := by
    simp [o2PlusBaseMatrix]
  rw [hdet]
  exact sub_eq_zero

/-- **`O⁺_{2m₀}` witness existence, reduced to its two induction inputs.** Given the
`m₀ = 1` base and the hyperbolic-plane induction step `m₀ → m₀ + 1`, the non-vanishing predicate
holds for every `m₀ ≥ 1`. This is Corollary 3.3(1). -/
theorem oPlus_witness_of_base_and_step (P : ℕ → Prop) (hbase : P 1)
    (hstep : ∀ m, 1 ≤ m → P m → P (m + 1)) :
    ∀ m, 1 ≤ m → P m := by
  intro m hm
  exact Nat.le_induction hbase hstep m hm

/-- **`O⁻_{2m₀}` witness existence reduced to the `O⁻_6` base.** Given the `m₀ = 3` base and the
hyperbolic-plane step for `m₀ ≥ 3`, the non-vanishing predicate holds for every `m₀ ≥ 3`. This is
Corollary 3.3(2). -/
theorem oMinus_witness_of_base_and_step (P : ℕ → Prop) (hbase : P 3)
    (hstep : ∀ m, 3 ≤ m → P m → P (m + 1)) :
    ∀ m, 3 ≤ m → P m := by
  intro m hm
  exact Nat.le_induction hbase hstep m hm

/-- The non-vanishing predicate of the bridge: `M_proj(x)` has non-zero determinant for some
point `x`. -/
def KSNNonvanishing (K : Type*) [Field K] {d₀ dS S N₁ : ℕ}
    (transvAct : Fin N₁ → Fin S → Fin S) (B₁ : Matrix (Fin (d₀ + dS)) (Fin S) K)
    (Wθ : Matrix (Fin d₀) (Fin N₁) K) (VS : Matrix (Fin dS) (Fin S) K) : Prop :=
  ∃ x : Fin S → K, (mProjKSNMatrix transvAct B₁ Wθ VS x).det ≠ 0

end Reduction

/-! ## 7. Computability Audit, Smoke Tests, and Axiom Checks -/

section ComputabilityChecks

#assert_computable zmod2Sign walshDot walshChar finSuccArrowEquiv walshMatrix o2PlusBaseMatrix

end ComputabilityChecks

/-! ## 6. Theorem 3.2 Geometric Identifications and Schur Block Reduction -/

section Theorem32Geom

/-- Lift an `O6QuadModel F V'` into a `Char2QuadSpace F (F × F × V')` for the hyperbolic split
`V = ⟨e₁, f₁⟩ ⊕ V'` with `Q(a, b, u') = a * b + Q'(u')`. -/
def splitChar2QuadSpace {F V' : Type*} [Field F] [CharP F 2] [AddCommGroup V'] [Module F V']
    (M : O6QuadModel F V') : Char2QuadSpace F (F × F × V') where
  Q := M.Q6
  B := M.B6
  polar := M.Q6_add
  Q_smul := M.Q6_smul
  B_add_left u₁ u₂ v := by
    rcases u₁ with ⟨a₁, b₁, x₁⟩; rcases u₂ with ⟨a₂, b₂, x₂⟩; rcases v with ⟨a₃, b₃, x₃⟩
    simp only [O6QuadModel.B6, Prod.fst_add, Prod.snd_add, M.B'_add_left]
    ring
  B_smul_left c u v := by
    rcases u with ⟨a₁, b₁, x₁⟩; rcases v with ⟨a₂, b₂, x₂⟩
    simp only [O6QuadModel.B6, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, M.B'_smul_left]
    ring
  B_symm u v := by
    rcases u with ⟨a₁, b₁, x₁⟩; rcases v with ⟨a₂, b₂, x₂⟩
    simp only [O6QuadModel.B6, M.B'_symm]
    ring

/-- Canonical representative `s_out(z) = (Q'(z), 1, z) ∈ S_{out} = S \ e₁^⊥`. -/
def sOutRep {F V' : Type*} [Field F] [CharP F 2] [AddCommGroup V'] [Module F V']
    (M : O6QuadModel F V') (z : V') : F × F × V' :=
  (M.Q' z, 1, z)

theorem Q6_sOutRep {F V' : Type*} [Field F] [CharP F 2] [AddCommGroup V'] [Module F V']
    (M : O6QuadModel F V') (z : V') :
    M.Q6 (sOutRep M z) = 0 := by
  simp [sOutRep, O6QuadModel.Q6, CharTwo.add_self_eq_zero]

theorem sOutRep_injective {F V' : Type*} [Field F] [CharP F 2] [AddCommGroup V'] [Module F V']
    (M : O6QuadModel F V') : Function.Injective (sOutRep M) := by
  intro z₁ z₂ h
  exact congrArg (fun p : F × F × V' => p.2.2) h

theorem sOut_characterization {F V' : Type*} [Field F] [CharP F 2] [AddCommGroup V'] [Module F V']
    (M : O6QuadModel F V') {a b : F} {z : V'} (hQ : M.Q6 (a, b, z) = 0) (hb : b ≠ 0) :
    (a, b, z) = b • sOutRep M (b⁻¹ • z) := by
  simp only [O6QuadModel.Q6] at hQ
  have hba : a * b + M.Q' z = 0 := hQ
  have ha : a = b * M.Q' (b⁻¹ • z) := by
    rw [M.Q'_smul, inv_pow, ← mul_assoc]
    have hqz : M.Q' z = a * b := by
      have h := congrArg (· + M.Q' z) hba
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at h
      exact h.symm
    rw [hqz]
    have hb2 : b ^ 2 = b * b := sq b
    field_simp [hb]
  ext
  · simpa [sOutRep] using ha
  · simp [sOutRep]
  · simp [sOutRep, smul_smul, hb]

theorem card_SOut_eq {F : Type*} [Fintype F] (q m' : ℕ) (hq : Fintype.card F = q) :
    Fintype.card (Fin (2 * m') → F) = q ^ (2 * m') := by
  rw [Fintype.card_fun, hq, Fintype.card_fin]

/-- Canonical representative `s_cone(c, s') = (c, 0, s') ∈ S_{cone}`. -/
def sConeRep {F V' : Type*} [Zero F] (c : F) (s' : V') : F × F × V' := (c, 0, s')

theorem Q6_sConeRep_iff {F V' : Type*} [Field F] [CharP F 2] [AddCommGroup V'] [Module F V']
    (M : O6QuadModel F V') (c : F) (s' : V') :
    M.Q6 (sConeRep c s') = 0 ↔ M.Q' s' = 0 := by
  simp [sConeRep, O6QuadModel.Q6]

/-- Lift `z' : Fin S' → ℂ` to `e₁ ∪ S_{cone} ∪ S_{out}`: zero on `e₁` and `S_{out}`, constant
along rays `(c, s') ↦ z' s'`. -/
def liftRayVec {F V' : Type*} {S' : ℕ} (z' : Fin S' → ℂ) :
    Unit ⊕ (F × Fin S') ⊕ V' → ℂ
  | Sum.inl () => 0
  | Sum.inr (Sum.inl (_, s')) => z' s'
  | Sum.inr (Sum.inr _) => 0

theorem liftRayVec_injective {F V' : Type*} [Nonempty F] {S' : ℕ} :
    Function.Injective (liftRayVec (F := F) (V' := V') (S' := S')) := by
  intro z₁ z₂ h
  ext s'
  obtain ⟨c₀⟩ := ‹Nonempty F›
  exact congrFun h (Sum.inr (Sum.inl (c₀, s')))

theorem liftRayVec_eq_of_ray_const {F V' : Type*} {S' : ℕ} [Nonempty F]
    (z : Unit ⊕ (F × Fin S') ⊕ V' → ℂ)
    (he1 : z (Sum.inl ()) = 0)
    (hSOut : ∀ v : V', z (Sum.inr (Sum.inr v)) = 0)
    (hconst : ∀ (c₁ c₂ : F) (s' : Fin S'), z (Sum.inr (Sum.inl (c₁, s'))) = z (Sum.inr (Sum.inl (c₂, s')))) :
    z = liftRayVec (fun s' => z (Sum.inr (Sum.inl (Classical.arbitrary F, s')))) := by
  ext x
  rcases x with ⟨⟩ | ⟨⟨c, s'⟩ | v⟩
  · exact he1
  · exact hconst c (Classical.arbitrary F) s'
  · exact hSOut v

/-- Complex Walsh-character matrix on `Fin n → ZMod 2`. -/
def walshMatrixC (n : ℕ) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  (walshMatrix n).map Int.cast

private theorem smul_mulVec_eq {α R : Type*} [Fintype α] [CommRing R]
    (c : R) (M : Matrix α α R) (v : α → R) : (c • M) *ᵥ v = c • (M *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem walshMatrixC_mul_transpose (n : ℕ) :
    walshMatrixC n * (walshMatrixC n)ᵀ = ((2 ^ n : ℕ) : ℂ) • 1 := by
  ext u v
  have h := congrArg (fun M : Matrix _ _ ℤ => (M u v : ℂ)) (walshMatrix_mul_transpose n)
  simpa [walshMatrixC, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using h

theorem walshMatrixC_det_ne_zero (n : ℕ) : (walshMatrixC n).det ≠ 0 := by
  have h := congrArg Matrix.det (walshMatrixC_mul_transpose n)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, mul_one] at h
  intro hdet
  rw [hdet, zero_mul] at h
  have hpow : (((2 ^ n : ℕ) : ℂ) ^ Fintype.card (Fin n → ZMod 2)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (pow_ne_zero n (by decide)))
  exact hpow h.symm

theorem walshMatrixC_mulVec_eq_zero_iff (n : ℕ) (f : (Fin n → ZMod 2) → ℂ) :
    walshMatrixC n *ᵥ f = 0 ↔ f = 0 := by
  constructor
  · intro hf
    have hmul : (walshMatrixC n)ᵀ *ᵥ (walshMatrixC n *ᵥ f) = 0 := by rw [hf, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec] at hmul
    have hcomm : (walshMatrixC n)ᵀ * walshMatrixC n = ((2 ^ n : ℕ) : ℂ) • 1 := by
      have h := walshMatrixC_mul_transpose n
      have htC : (walshMatrixC n)ᵀ = walshMatrixC n := by
        ext u v; simp [walshMatrixC, walshMatrix, walshChar_comm]
      rw [htC] at h ⊢
      exact h
    rw [hcomm, smul_mulVec_eq, Matrix.one_mulVec] at hmul
    have h2 : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero n (by decide))
    ext u
    have hu := congrFun hmul u
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hu
    exact hu.resolve_left h2
  · intro hf; subst hf; exact Matrix.mulVec_zero _

/-- **SRG `1 + A` invertibility**: for any SRG adjacency matrix `A` with parameters `(k, r, s)`
satisfying `k ≠ -1`, `r ≠ -1`, `s ≠ -1`, the operator `1 + A` has trivial kernel. -/
theorem thm32_srg_one_add_adj_invertible {S : ℕ} (A : Matrix (Fin S) (Fin S) ℂ)
    (hSymm : Aᵀ = A) (k r s μ : ℂ)
    (hreg : A * allOnesMat S ℂ = k • allOnesMat S ℂ)
    (hsrg : (A - r • 1) * (A - s • 1) = μ • allOnesMat S ℂ)
    (hk : k + 1 ≠ 0) (hr : r + 1 ≠ 0) (hs : s + 1 ≠ 0) :
    ∀ g : Fin S → ℂ, (1 + A) *ᵥ g = 0 → g = 0 := by
  intro g hg
  have hAg : A *ᵥ g = -g := by
    have h1 := hg
    rw [Matrix.add_mulVec, Matrix.one_mulVec] at h1
    exact eq_neg_of_add_eq_zero_right h1
  have hJA : allOnesMat S ℂ * A = k • allOnesMat S ℂ := by
    have ht := congrArg Matrix.transpose hreg
    rw [Matrix.transpose_mul, Matrix.transpose_smul, allOnesMat_transpose, hSymm] at ht
    exact ht
  have hJg : allOnesMat S ℂ *ᵥ g = 0 := by
    have hkJ : (k + 1) • (allOnesMat S ℂ *ᵥ g) = 0 := by
      calc (k + 1) • (allOnesMat S ℂ *ᵥ g)
          = k • (allOnesMat S ℂ *ᵥ g) + 1 • (allOnesMat S ℂ *ᵥ g) := add_smul k 1 _
        _ = (k • allOnesMat S ℂ) *ᵥ g + allOnesMat S ℂ *ᵥ g := by rw [one_smul, smul_mulVec_eq]
        _ = (allOnesMat S ℂ * A) *ᵥ g + allOnesMat S ℂ *ᵥ g := by rw [hJA]
        _ = allOnesMat S ℂ *ᵥ (A *ᵥ g) + allOnesMat S ℂ *ᵥ g := by rw [Matrix.mulVec_mulVec]
        _ = allOnesMat S ℂ *ᵥ (-g) + allOnesMat S ℂ *ᵥ g := by rw [hAg]
        _ = -(allOnesMat S ℂ *ᵥ g) + allOnesMat S ℂ *ᵥ g := by rw [Matrix.mulVec_neg]
        _ = 0 := neg_add_cancel _
    ext i
    have hi := congrFun hkJ i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hi
    exact hi.resolve_left hk
  have hquad : ((A - r • 1) * (A - s • 1)) *ᵥ g = 0 := by
    rw [hsrg, smul_mulVec_eq, hJg, smul_zero]
  have hAs : (A - s • 1) *ᵥ g = (-(s + 1)) • g := by
    rw [Matrix.sub_mulVec, hAg, smul_mulVec_eq, Matrix.one_mulVec]
    ext i; simp; ring
  have hArs : ((A - r • 1) * (A - s • 1)) *ᵥ g = ((-(r + 1)) * (-(s + 1))) • g := by
    rw [← Matrix.mulVec_mulVec, hAs, Matrix.mulVec_smul, Matrix.sub_mulVec, hAg,
      smul_mulVec_eq, Matrix.one_mulVec]
    ext i; simp; ring
  rw [hArs] at hquad
  ext i
  have hi := congrFun hquad i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hi
  exact hi.resolve_left (not_or.2 ⟨neg_ne_zero.2 hr, neg_ne_zero.2 hs⟩)

private theorem orthSCard_nonneg_of_ge_one (m q : ℕ) (ε : ℤ) (hm : 1 ≤ m) (hq : 2 ≤ q)
    (hε : ε = 1 ∨ ε = -1) : 0 ≤ orthSCard m q ε := by
  have hmul := orthSCard_mul_sub_one m q ε hε hm hq
  have hq1 : (0 : ℤ) < (q : ℤ) - 1 := by omega
  have h1 : (1 : ℤ) ≤ (q : ℤ) ^ (m - 1) := one_le_pow₀ (by omega)
  have h2 : (1 : ℤ) ≤ (q : ℤ) ^ m := one_le_pow₀ (by omega)
  have hprod : 0 ≤ ((q : ℤ) ^ m - ε) * ((q : ℤ) ^ (m - 1) + ε) :=
    mul_nonneg (by rcases hε with rfl | rfl <;> omega) (by rcases hε with rfl | rfl <;> omega)
  nlinarith

/-- For `O^ε_{2m₀}(q)` with `3 ≤ m₀ ∨ (m₀ = 2 ∧ ε = 1)` and `2 ≤ q`, the parameters
`(k, r_S, s₂)` of `Adj_{S'}` satisfy `k + 1 ≠ 0`, `r_S + 1 ≠ 0`, `s₂ + 1 ≠ 0`. -/
theorem orth_srg_one_add_adj_invertible {m' q S' : ℕ} {ε : ℤ}
    (hm : 3 ≤ m' ∨ (m' = 2 ∧ ε = 1)) (hq : 2 ≤ q) (hε : ε = 1 ∨ ε = -1)
    (A : Matrix (Fin S') (Fin S') ℂ) (hSymm : Aᵀ = A) (μ : ℂ)
    (hreg : A * allOnesMat S' ℂ = ((q : ℂ) * (orthSCard (m' - 1) q ε : ℂ)) • allOnesMat S' ℂ)
    (hsrg : (A - ((ε * (q : ℤ) ^ (m' - 1) - 1 : ℤ) : ℂ) • (1 : Matrix (Fin S') (Fin S') ℂ)) *
      (A - ((-ε * (q : ℤ) ^ (m' - 2) - 1 : ℤ) : ℂ) • (1 : Matrix (Fin S') (Fin S') ℂ)) =
      μ • allOnesMat S' ℂ) :
    ∀ g : Fin S' → ℂ, (1 + A) *ᵥ g = 0 → g = 0 := by
  have hSprev : 0 ≤ orthSCard (m' - 1) q ε := by
    rcases hm with hm3 | ⟨rfl, rfl⟩
    · exact orthSCard_nonneg_of_ge_one (m' - 1) q ε (by omega) hq hε
    · exact orthSCard_nonneg_of_ge_one 1 q 1 (by omega) hq (Or.inl rfl)
  have hk : ((q : ℂ) * (orthSCard (m' - 1) q ε : ℂ)) + 1 ≠ 0 := by
    have hk_int : (0 : ℤ) < (q : ℤ) * orthSCard (m' - 1) q ε + 1 := by
      have : (0 : ℤ) ≤ (q : ℤ) * orthSCard (m' - 1) q ε := mul_nonneg (by omega) hSprev
      omega
    have hk_cast : ((q : ℂ) * (orthSCard (m' - 1) q ε : ℂ)) + 1 =
        (((q : ℤ) * orthSCard (m' - 1) q ε + 1 : ℤ) : ℂ) := by push_cast; ring
    rw [hk_cast]
    exact Int.cast_ne_zero.2 hk_int.ne'
  have hr : ((ε * (q : ℤ) ^ (m' - 1) - 1 : ℤ) : ℂ) + 1 ≠ 0 := by
    have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hε_ne : (ε : ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    have heq : ((ε * (q : ℤ) ^ (m' - 1) - 1 : ℤ) : ℂ) + 1 = (ε : ℂ) * (q : ℂ) ^ (m' - 1) := by
      push_cast; ring
    rw [heq]
    exact mul_ne_zero hε_ne (pow_ne_zero _ hq_ne)
  have hs : ((-ε * (q : ℤ) ^ (m' - 2) - 1 : ℤ) : ℂ) + 1 ≠ 0 := by
    have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hε_ne : (ε : ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    have heq : ((-ε * (q : ℤ) ^ (m' - 2) - 1 : ℤ) : ℂ) + 1 = -(ε : ℂ) * (q : ℂ) ^ (m' - 2) := by
      push_cast; ring
    rw [heq]
    exact mul_ne_zero (neg_ne_zero.2 hε_ne) (pow_ne_zero _ hq_ne)
  exact thm32_srg_one_add_adj_invertible A hSymm _ _ _ μ hreg hsrg hk hr hs

/-- **Theorem 3.2(1a) (`V_S ∩ ℂ^{S_{out}} = {0}`)**: if `f : (Fin d₂ → ZMod 2) → ℂ` has its
Walsh transform `fhat := walshMatrixC d₂ *ᵥ f` vanishing at `0`, on non-singular vectors, and
satisfying `(1 + A') *ᵥ g = 0` on the `S'`-ray projection `g`, then `f = 0`. -/
theorem thm32_VS_cap_SOut_eq_zero {d₂ S' : ℕ}
    (Qzero : (Fin d₂ → ZMod 2) → Prop)
    (rayRep : (Fin d₂ → ZMod 2) → Fin S')
    (A' : Matrix (Fin S') (Fin S') ℂ)
    (hInv : ∀ g : Fin S' → ℂ, (1 + A') *ᵥ g = 0 → g = 0)
    (f : (Fin d₂ → ZMod 2) → ℂ)
    (hZero : (walshMatrixC d₂ *ᵥ f) 0 = 0)
    (hNonSing : ∀ v, v ≠ 0 → ¬ Qzero v → (walshMatrixC d₂ *ᵥ f) v = 0)
    (hSingConst : ∃ g : Fin S' → ℂ,
      (∀ v, v ≠ 0 → Qzero v → (walshMatrixC d₂ *ᵥ f) v = g (rayRep v)) ∧
      (1 + A') *ᵥ g = 0) :
    f = 0 := by
  obtain ⟨g, hray, hg0⟩ := hSingConst
  have hg : g = 0 := hInv g hg0
  have hfhat : walshMatrixC d₂ *ᵥ f = 0 := by
    ext v
    by_cases hv0 : v = 0
    · subst hv0; exact hZero
    · by_cases hQ : Qzero v
      · rw [hray v hv0 hQ, hg]; rfl
      · exact hNonSing v hv0 hQ
  exact (walshMatrixC_mulVec_eq_zero_iff d₂ f).1 hfhat

private theorem natDegree_prod_le_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, (f i).natDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add_left ih _)

private theorem coeff_prod_top_of_deg_le_one {ι : Type*} (s : Finset ι) (f : ι → ℂ[X])
    (hdeg : ∀ i ∈ s, (f i).natDegree ≤ 1) :
    (∏ i ∈ s, f i).coeff s.card = ∏ i ∈ s, (f i).coeff 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
    have ha_deg : (f a).natDegree ≤ 1 := hdeg a (Finset.mem_insert_self a s)
    have hprod_deg : (∏ i ∈ s, f i).natDegree ≤ s.card := by
      calc (∏ i ∈ s, f i).natDegree
          ≤ ∑ i ∈ s, (f i).natDegree := natDegree_prod_le_sum s f
        _ ≤ ∑ _ ∈ s, 1 := Finset.sum_le_sum fun i hi => hdeg i (Finset.mem_insert_of_mem hi)
        _ = s.card := by simp
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l => (f a).coeff k * (∏ i ∈ s, f i).coeff l)]
    rw [Finset.sum_eq_single 1]
    · simp [ih fun i hi => hdeg i (Finset.mem_insert_of_mem hi)]
    · intro k hk hk1
      have hkle : k ≤ s.card + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      by_cases hk0 : k = 0
      · subst hk0
        have hlt : s.card < s.card + 1 := Nat.lt_succ_self _
        have hc : (∏ i ∈ s, f i).coeff (s.card + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hprod_deg hlt)
        simp [hc]
      · have hgt : (f a).natDegree < k := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
    · intro h1
      exfalso; apply h1; exact Finset.mem_range.2 (by omega)

set_option maxHeartbeats 400000 in
/-- **Theorem 3.2(2)–(3) Schur Block Determinant Expansion**:
For `M(X) = fromBlocks (X • A₀ + A₁) B₁ C₁ D₁` with `A₀ : Matrix (Fin n) (Fin n) ℂ` and
`D₁ : Matrix (Fin m) (Fin m) ℂ`, `deg(det M(X)) ≤ n` and `[X^n] det(M(X)) = det(A₀) * det(D₁)`. -/
theorem det_fromBlocks_linear_t {n m : ℕ}
    (A₀ A₁ : Matrix (Fin n) (Fin n) ℂ) (B₁ : Matrix (Fin n) (Fin m) ℂ)
    (C₁ : Matrix (Fin m) (Fin n) ℂ) (D₁ : Matrix (Fin m) (Fin m) ℂ) :
    let Mpoly : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ[X] :=
      Matrix.fromBlocks ((Polynomial.X : ℂ[X]) • A₀.map Polynomial.C + A₁.map Polynomial.C)
        (B₁.map Polynomial.C) (C₁.map Polynomial.C) (D₁.map Polynomial.C)
    Mpoly.det.natDegree ≤ n ∧ Mpoly.det.coeff n = A₀.det * D₁.det := by
  classical
  intro Mpoly
  let term : Equiv.Perm (Fin n ⊕ Fin m) → ℂ[X] := fun σ =>
    Equiv.Perm.sign σ • ∏ x : Fin n ⊕ Fin m, Mpoly (σ x) x
  have hdet_eq : Mpoly.det = ∑ σ : Equiv.Perm (Fin n ⊕ Fin m), term σ := Matrix.det_apply Mpoly
  have hunit_deg : ∀ (u : ℤˣ) (P : ℂ[X]), (u • P).natDegree ≤ P.natDegree := fun u P => by
    rw [Units.smul_def, zsmul_eq_mul]
    exact (Polynomial.natDegree_mul_le).trans (by simp)
  have hdeg_11 : ∀ i j, (Mpoly (Sum.inl i) (Sum.inl j)).natDegree ≤ 1 := fun i j => by
    simp only [Mpoly, Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_mul_le).trans (by simp)) (by simp))
  have hdeg_01 : ∀ i j, (Mpoly (Sum.inl i) (Sum.inr j)).natDegree = 0 := fun i j => by simp [Mpoly]
  have hdeg_10 : ∀ i j, (Mpoly (Sum.inr i) (Sum.inl j)).natDegree = 0 := fun i j => by simp [Mpoly]
  have hdeg_00 : ∀ i j, (Mpoly (Sum.inr i) (Sum.inr j)).natDegree = 0 := fun i j => by simp [Mpoly]
  have hdeg_term : ∀ σ : Equiv.Perm (Fin n ⊕ Fin m), (term σ).natDegree ≤ n := by
    intro σ
    refine (hunit_deg _ _).trans ?_
    refine (natDegree_prod_le_sum Finset.univ (fun x => Mpoly (σ x) x)).trans ?_
    rw [Fintype.sum_sum_type]
    have h1 : (∑ i : Fin n, (Mpoly (σ (Sum.inl i)) (Sum.inl i)).natDegree) ≤ n := by
      calc ∑ i : Fin n, (Mpoly (σ (Sum.inl i)) (Sum.inl i)).natDegree
          ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => by
            cases hσ : σ (Sum.inl i) with
            | inl i' => exact hdeg_11 i' i
            | inr j' => simp [hdeg_10 j' i]
        _ = n := by simp
    have h2 : (∑ j : Fin m, (Mpoly (σ (Sum.inr j)) (Sum.inr j)).natDegree) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        cases hσ : σ (Sum.inr j) with
        | inl i' => exact hdeg_01 i' j
        | inr j' => exact hdeg_00 j' j
    omega
  refine ⟨?_, ?_⟩
  · rw [hdet_eq]
    exact Polynomial.natDegree_sum_le_of_forall_le Finset.univ term fun σ _ => hdeg_term σ
  · rw [hdet_eq, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    let isBlock (σ : Equiv.Perm (Fin n ⊕ Fin m)) : Prop := ∀ i : Fin n, ∃ i', σ (Sum.inl i) = Sum.inl i'
    have hoff : ∀ σ : Equiv.Perm (Fin n ⊕ Fin m), ¬ isBlock σ → (term σ).coeff n = 0 := by
      intro σ hnot
      simp only [isBlock, not_forall, not_exists] at hnot
      obtain ⟨i₀, hi₀⟩ := hnot
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, σ (Sum.inl i₀) = Sum.inr j₀ := by
        cases h : σ (Sum.inl i₀) with
        | inl i' => exact absurd h (hi₀ i')
        | inr j' => exact ⟨j', rfl⟩
      have hlt : (term σ).natDegree < n := by
        refine (hunit_deg _ _).trans_lt ?_
        refine (natDegree_prod_le_sum Finset.univ (fun x => Mpoly (σ x) x)).trans_lt ?_
        rw [Fintype.sum_sum_type]
        have h2 : (∑ j : Fin m, (Mpoly (σ (Sum.inr j)) (Sum.inr j)).natDegree) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            cases hσ : σ (Sum.inr j) with
            | inl i' => exact hdeg_01 i' j
            | inr j' => exact hdeg_00 j' j
        rw [h2, add_zero, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hi₀_deg : (Mpoly (σ (Sum.inl i₀)) (Sum.inl i₀)).natDegree = 0 := by
          rw [hj₀]; exact hdeg_10 j₀ i₀
        have hrest : (∑ i ∈ Finset.univ.erase i₀, (Mpoly (σ (Sum.inl i)) (Sum.inl i)).natDegree) ≤ n - 1 := by
          calc ∑ i ∈ Finset.univ.erase i₀, (Mpoly (σ (Sum.inl i)) (Sum.inl i)).natDegree
              ≤ ∑ _i ∈ Finset.univ.erase i₀, 1 := Finset.sum_le_sum fun i _ => by
                cases hσ : σ (Sum.inl i) with
                | inl i' => exact hdeg_11 i' i
                | inr j' => simp [hdeg_10 j' i]
            _ = (Finset.univ.erase i₀).card := by simp
            _ = n - 1 := by simp [Finset.card_erase_of_mem]
        have hn : 1 ≤ n := Fin.pos i₀
        omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    have heq_block : ∀ σ : Equiv.Perm (Fin n ⊕ Fin m), isBlock σ →
        ∃ (σ₁ : Equiv.Perm (Fin n)) (σ₂ : Equiv.Perm (Fin m)), σ = Equiv.Perm.sumCongr σ₁ σ₂ := by
      intro σ hblk
      let f₁ : Fin n → Fin n := fun i => (hblk i).choose
      have hf₁ : ∀ i, σ (Sum.inl i) = Sum.inl (f₁ i) := fun i => (hblk i).choose_spec
      have hf₁_inj : Function.Injective f₁ := fun i₁ i₂ h => by
        have h1 : σ (Sum.inl i₁) = σ (Sum.inl i₂) := by rw [hf₁, hf₁, h]
        exact Sum.inl.inj (σ.injective h1)
      let σ₁ : Equiv.Perm (Fin n) := Equiv.ofBijective f₁ ((Fintype.bijective_iff_injective_and_card f₁).2 ⟨hf₁_inj, rfl⟩)
      have hblkR : ∀ j : Fin m, ∃ j', σ (Sum.inr j) = Sum.inr j' := fun j => by
        cases h : σ (Sum.inr j) with
        | inr j' => exact ⟨j', rfl⟩
        | inl i' =>
          obtain ⟨i₀, hi₀⟩ := ((Fintype.bijective_iff_surjective_and_card f₁).1 σ₁.bijective).1 i'
          have h1 : σ (Sum.inl i₀) = σ (Sum.inr j) := by rw [hf₁, hi₀, h]
          exact absurd (σ.injective h1) (by simp)
      let f₂ : Fin m → Fin m := fun j => (hblkR j).choose
      have hf₂ : ∀ j, σ (Sum.inr j) = Sum.inr (f₂ j) := fun j => (hblkR j).choose_spec
      have hf₂_inj : Function.Injective f₂ := fun j₁ j₂ h => by
        have h1 : σ (Sum.inr j₁) = σ (Sum.inr j₂) := by rw [hf₂, hf₂, h]
        exact Sum.inr.inj (σ.injective h1)
      let σ₂ : Equiv.Perm (Fin m) := Equiv.ofBijective f₂ ((Fintype.bijective_iff_injective_and_card f₂).2 ⟨hf₂_inj, rfl⟩)
      refine ⟨σ₁, σ₂, Equiv.ext fun x => ?_⟩
      rcases x with i | j
      · exact hf₁ i
      · exact hf₂ j
    have hcoeff_prod : ∀ (σ₁ : Equiv.Perm (Fin n)) (σ₂ : Equiv.Perm (Fin m)),
        (term (Equiv.Perm.sumCongr σ₁ σ₂)).coeff n =
          ((Equiv.Perm.sign σ₁ : ℤ) : ℂ) * (∏ i : Fin n, A₀ (σ₁ i) i) *
          (((Equiv.Perm.sign σ₂ : ℤ) : ℂ) * (∏ j : Fin m, D₁ (σ₂ j) j)) := by
      intro σ₁ σ₂
      have hprod_split : (∏ x : Fin n ⊕ Fin m, Mpoly (Equiv.Perm.sumCongr σ₁ σ₂ x) x) =
          (∏ i : Fin n, (Polynomial.X * Polynomial.C (A₀ (σ₁ i) i) + Polynomial.C (A₁ (σ₁ i) i))) *
          Polynomial.C (∏ j : Fin m, D₁ (σ₂ j) j) := by
        rw [Fintype.prod_sum_type]
        refine congrArg₂ (· * ·) ?_ ?_
        · refine Finset.prod_congr rfl fun i _ => ?_
          simp only [Mpoly, Equiv.Perm.sumCongr_apply, Sum.map_inl, Matrix.fromBlocks_apply₁₁,
            Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
        · rw [map_prod]
          refine Finset.prod_congr rfl fun j _ => ?_
          simp [Mpoly]
      have hcoeff_L := coeff_prod_top_of_deg_le_one Finset.univ
        (fun i : Fin n => Polynomial.X * Polynomial.C (A₀ (σ₁ i) i) + Polynomial.C (A₁ (σ₁ i) i))
        fun i _ => (Polynomial.natDegree_add_le _ _).trans
          (max_le ((Polynomial.natDegree_mul_le).trans (by simp)) (by simp))
      have hcoeff_L' : (∏ i : Fin n, (Polynomial.X * Polynomial.C (A₀ (σ₁ i) i) + Polynomial.C (A₁ (σ₁ i) i))).coeff n =
          ∏ i : Fin n, A₀ (σ₁ i) i := by
        simpa using hcoeff_L
      dsimp only [term]
      rw [Units.smul_def, AddMonoidAlgebra.coeff_smul_apply, Equiv.Perm.sign_sumCongr, Units.val_mul,
        hprod_split, Polynomial.coeff_mul_C, hcoeff_L', zsmul_eq_mul, Int.cast_mul]
      ring
    have hsplit_sum : (∑ σ : Equiv.Perm (Fin n ⊕ Fin m), (term σ).coeff n) =
        ∑ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin m), (term (Equiv.Perm.sumCongr p.1 p.2)).coeff n := by
      rw [← Finset.sum_filter_of_ne (p := fun σ => isBlock σ)
        (fun σ _ hne => not_imp_comm.1 (hoff σ) hne)]
      symm
      refine Finset.sum_bij (fun p _ => Equiv.Perm.sumCongr p.1 p.2)
        (fun p _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i => ⟨p.1 i, rfl⟩⟩)
        (fun p₁ _ p₂ _ h => by
          rcases p₁ with ⟨σ₁, σ₂⟩; rcases p₂ with ⟨τ₁, τ₂⟩
          simp only [Prod.mk.injEq]
          constructor
          · refine Equiv.ext fun x => ?_
            have hx := congrArg (fun q : Equiv.Perm (Fin n ⊕ Fin m) => q (Sum.inl x)) h
            simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl] at hx
            exact Sum.inl.inj hx
          · refine Equiv.ext fun x => ?_
            have hx := congrArg (fun q : Equiv.Perm (Fin n ⊕ Fin m) => q (Sum.inr x)) h
            simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr] at hx
            exact Sum.inr.inj hx)
        (fun σ hσ => by
          obtain ⟨σ₁, σ₂, rfl⟩ := heq_block σ (Finset.mem_filter.1 hσ).2
          exact ⟨(σ₁, σ₂), Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hsplit_sum, Fintype.sum_prod_type]
    simp_rw [hcoeff_prod]
    have hsep : (∑ x : Equiv.Perm (Fin n), ∑ y : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign x : ℤ) : ℂ) * (∏ i : Fin n, A₀ (x i) i) *
        (((Equiv.Perm.sign y : ℤ) : ℂ) * (∏ j : Fin m, D₁ (y j) j))) =
        (∑ x : Equiv.Perm (Fin n), ((Equiv.Perm.sign x : ℤ) : ℂ) * (∏ i : Fin n, A₀ (x i) i)) *
        (∑ y : Equiv.Perm (Fin m), ((Equiv.Perm.sign y : ℤ) : ℂ) * (∏ j : Fin m, D₁ (y j) j)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
    rw [hsep, Matrix.det_apply, Matrix.det_apply]
    simp only [Units.smul_def, zsmul_eq_mul]

/-- **Theorem 3.2(3) Left/Right Pullback Scales Nonzero**:
For `2 ≤ q`, `ε ∈ {1, -1}`, `2 ≤ m₀`, the scaling factor `c₀ = -ε q^{m₀-2}(q - 1)` and left/right
diagonal multipliers `diag(q c₀, q², ..., q²)` and `diag(1_{d₀'}, q⁻¹_{dS'})` are all non-zero. -/
theorem thm32_left_right_scales_nonzero {m₀ q d₀' dS' : ℕ} {ε : ℤ}
    (_hm : 2 ≤ m₀) (hq : 2 ≤ q) (hε : ε = 1 ∨ ε = -1) :
    let c₀ : ℂ := -(ε : ℂ) * (q : ℂ) ^ (m₀ - 2) * ((q : ℂ) - 1)
    let dL : Fin (d₀' + dS') → ℂ := fun i => if i.1 = 0 then (q : ℂ) * c₀ else (q : ℂ) ^ 2
    let dR : Fin (d₀' + dS') → ℂ := fun j => if j.1 < d₀' then 1 else (q : ℂ)⁻¹
    c₀ ≠ 0 ∧ (∀ i, dL i ≠ 0) ∧ (∀ j, dR j ≠ 0) := by
  intro c₀ dL dR
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hq1 : (q : ℂ) - 1 ≠ 0 := by
    have : (1 : ℕ) < q := by omega
    intro h
    have heq : (q : ℂ) = 1 := sub_eq_zero.1 h
    have : q = 1 := Nat.cast_injective heq
    omega
  have hε0 : (ε : ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hc₀ : c₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hε0) (pow_ne_zero _ hq0)) hq1
  refine ⟨hc₀, fun i => ?_, fun j => ?_⟩
  · dsimp only [dL]
    split_ifs
    · exact mul_ne_zero hq0 hc₀
    · exact pow_ne_zero 2 hq0
  · dsimp only [dR]
    split_ifs
    · exact one_ne_zero
    · exact inv_ne_zero hq0

/-- **Theorem 3.2(2)–(3) Inductive Non-Vanishing Step**:
If `M(t) = L⁻¹ * fromBlocks (t • A₀ + A₁) B₁ C₁ (diag dL * M' * diag dR) * R⁻¹` with
`A₀.det ≠ 0`, `M'.det ≠ 0`, `L.det * R.det ≠ 0`, and `∀ i, dL i ≠ 0`, `∀ j, dR j ≠ 0`, then
`∃ t ∈ Finset.Icc 1 (n + 1), (fromBlocks ((t : ℂ) • A₀ + A₁) B₁ C₁ (diag dL * M' * diag dR)).det ≠ 0`. -/
theorem thm32_pullback_det_step {n m : ℕ}
    (A₀ A₁ : Matrix (Fin n) (Fin n) ℂ) (B₁ : Matrix (Fin n) (Fin m) ℂ)
    (C₁ : Matrix (Fin m) (Fin n) ℂ) (M' : Matrix (Fin m) (Fin m) ℂ)
    (dL dR : Fin m → ℂ)
    (hA₀ : A₀.det ≠ 0) (hM' : M'.det ≠ 0) (hdL : ∀ i, dL i ≠ 0) (hdR : ∀ j, dR j ≠ 0) :
    ∃ t ∈ Finset.Icc 1 (n + 1),
      (Matrix.fromBlocks ((t : ℂ) • A₀ + A₁) B₁ C₁ (Matrix.diagonal dL * M' * Matrix.diagonal dR)).det ≠ 0 := by
  let D₁ := Matrix.diagonal dL * M' * Matrix.diagonal dR
  have hD₁ : D₁.det ≠ 0 := (pullback_diagonal_nonvanishing M' dL dR hdL hdR).2 hM'
  let Mpoly : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ[X] :=
    Matrix.fromBlocks ((Polynomial.X : ℂ[X]) • A₀.map Polynomial.C + A₁.map Polynomial.C)
      (B₁.map Polynomial.C) (C₁.map Polynomial.C) (D₁.map Polynomial.C)
  obtain ⟨hdeg, hcoeff⟩ := det_fromBlocks_linear_t A₀ A₁ B₁ C₁ D₁
  have hne0 : Mpoly.det ≠ 0 := by
    intro h0
    have hcn : Mpoly.det.coeff n = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [hcoeff] at hcn
    exact mul_ne_zero hA₀ hD₁ hcn
  obtain ⟨t, ht, heval⟩ := exists_eval_ne_zero_of_natDegree_lt hne0 (Nat.lt_succ_of_le hdeg)
  refine ⟨t, ht, ?_⟩
  have hmap : (Matrix.fromBlocks ((t : ℂ) • A₀ + A₁) B₁ C₁ D₁) =
      Mpoly.map (Polynomial.evalRingHom (t : ℂ)) := by
    ext x y
    rcases x with i | i <;> rcases y with j | j <;> simp [Mpoly]
    ring
  rw [hmap]
  have hdetmap : (Mpoly.map (Polynomial.evalRingHom (t : ℂ))).det =
      (Polynomial.evalRingHom (t : ℂ)) Mpoly.det :=
    (RingHom.map_det (Polynomial.evalRingHom (t : ℂ)) Mpoly).symm
  rw [hdetmap]
  exact heval

end Theorem32Geom

/-! ## 7. Transvection `S`-Parity and Dickson Determinant Anti-Invariance -/

section TransvectionParity

/-- If `σ : Equiv.Perm (Fin S)` is an involution (`σ ^ 2 = 1`) whose number of moved points
`S - |Fix(σ)|` is divisible by `4` (even number of 2-cycles), then `(σ.permMatrix ℂ).det = 1`. -/
theorem permMatrix_det_eq_one_of_four_dvd_moved {S : ℕ} (σ : Equiv.Perm (Fin S))
    (hinv : σ ^ 2 = 1)
    (h4 : 4 ∣ (Fintype.card (Fin S) - Fintype.card (Function.fixedPoints σ))) :
    (σ.permMatrix ℂ).det = 1 := by
  rw [Matrix.det_permutation, Equiv.Perm.sign_of_pow_two_eq_one hinv]
  obtain ⟨k, hk⟩ := h4
  have hdiv : (Fintype.card (Fin S) - Fintype.card (Function.fixedPoints σ)) / 2 = 2 * k := by
    omega
  rw [hdiv, pow_mul]
  norm_num

/-- **Transvection `S`-Parity (`q = 2^f`, `3 ≤ m₀` or `m₀ = 2 ∧ 4 ∣ q`)**:
Whenever `transvection_on_S_even_cycles` holds (`2 ∣ q` and `3 ≤ m₀ ∨ (m₀ = 2 ∧ 4 ∣ q)`), any
involution `σ : Equiv.Perm (Fin S)` moving `((q : ℤ)^(m₀-1) * ((q : ℤ)^(m₀-1) + ε)).toNat` points
has `det_{ℂ^S}(σ) = +1`. -/
theorem transvection_S_det_eq_one {m₀ q S : ℕ} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hq2 : 2 ∣ q) (hm : 3 ≤ m₀ ∨ (m₀ = 2 ∧ 4 ∣ q))
    (σ : Equiv.Perm (Fin S)) (hinv : σ ^ 2 = 1)
    (hmoved : (Fintype.card (Fin S) - Fintype.card (Function.fixedPoints σ) : ℤ) =
      (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ (m₀ - 1) + ε)) :
    (σ.permMatrix ℂ).det = 1 := by
  have h4z : (4 : ℤ) ∣ (Fintype.card (Fin S) - Fintype.card (Function.fixedPoints σ) : ℤ) := by
    rw [hmoved]
    exact transvection_on_S_even_cycles ε hε hq2 hm
  have hle : Fintype.card (Function.fixedPoints σ) ≤ Fintype.card (Fin S) :=
    Fintype.card_subtype_le _
  have h4z' : ((4 : ℕ) : ℤ) ∣ ((Fintype.card (Fin S) - Fintype.card (Function.fixedPoints σ) : ℕ) : ℤ) := by
    zify [hle]
    exact h4z
  exact permMatrix_det_eq_one_of_four_dvd_moved σ hinv (Int.ofNat_dvd.1 h4z')

/-- **`M_proj` Transvection Dickson Anti-Invariance**:
If a basis change `(B₁, W_θ, V_S)` satisfies `det_{W_θ}(t_{w₀}) = -1` (from `eTheta_tr_involution`
and `involution_det_eq_neg_one_of_trace`) and `det_{V_S}(t_{w₀}) * det_{U₁}(t_{w₀}) = det_S(t_{w₀}) = 1`,
then `det M_proj(x ∘ t_{w₀}) = - det M_proj(x)`. -/
theorem mProj_transvection_dickson_sign {N₁ S d₀ dS : ℕ}
    (transvAct : Fin N₁ → Fin S → Fin S)
    (B₁ : Matrix (Fin (d₀ + dS)) (Fin S) ℂ)
    (Wθ : Matrix (Fin d₀) (Fin N₁) ℂ)
    (VS : Matrix (Fin dS) (Fin S) ℂ)
    (w₀ : Fin N₁) (σ : Equiv.Perm (Fin S))
    (hσ : ∀ s, transvAct w₀ s = σ s)
    (L : Matrix (Fin (d₀ + dS)) (Fin (d₀ + dS)) ℂ)
    (R₀ : Matrix (Fin d₀) (Fin d₀) ℂ) (RS : Matrix (Fin dS) (Fin dS) ℂ)
    (hB₁ : ∀ x, mProjKSNMatrix transvAct B₁ Wθ VS (x ∘ σ) =
      L * mProjKSNMatrix transvAct B₁ Wθ VS x *
        (Matrix.fromBlocks R₀ 0 0 RS).reindex finSumFinEquiv finSumFinEquiv)
    (hL_RS : L.det * RS.det = 1) (hR₀ : R₀.det = -1) :
    ∀ x, (mProjKSNMatrix transvAct B₁ Wθ VS (x ∘ σ)).det =
      -(mProjKSNMatrix transvAct B₁ Wθ VS x).det := by
  intro x
  have _ := hσ
  rw [hB₁ x, Matrix.det_mul, Matrix.det_mul, Matrix.det_reindex_self,
    Matrix.det_fromBlocks_zero₁₂, hR₀]
  calc L.det * (mProjKSNMatrix transvAct B₁ Wθ VS x).det * (-1 * RS.det)
      = -(L.det * RS.det) * (mProjKSNMatrix transvAct B₁ Wθ VS x).det := by ring
    _ = -(mProjKSNMatrix transvAct B₁ Wθ VS x).det := by rw [hL_RS]; ring

end TransvectionParity

/-! ## 8. `O^+_{2m₀}(2^f)` Base-and-Step and Inductive `O^-_{2m₀}(2^f)` Reduction -/

section InductionReduction

private theorem inductive_schur_witness_step {S₁ S₂ D₁ D₂ : ℕ}
    (M₁ : (Fin S₁ → ℂ) → Matrix (Fin D₁) (Fin D₁) ℂ)
    (M₂ : (Fin S₂ → ℂ) → Matrix (Fin D₂) (Fin D₂) ℂ)
    {y' : Fin S₁ → ℂ}
    (hstep : ∃ (n m : ℕ) (e : Fin D₂ ≃ Fin n ⊕ Fin m) (e' : Fin m ≃ Fin D₁)
      (A₀ A₁ : Matrix (Fin n) (Fin n) ℂ) (B₁ : Matrix (Fin n) (Fin m) ℂ)
      (C₁ : Matrix (Fin m) (Fin n) ℂ) (dL dR : Fin m → ℂ)
      (L R : Matrix (Fin D₂) (Fin D₂) ℂ)
      (embed : (Fin S₁ → ℂ) → (Fin S₂ → ℂ))
      (indOut : Fin S₂ → ℂ),
      A₀.det ≠ 0 ∧ L.det ≠ 0 ∧ R.det ≠ 0 ∧ (∀ i, dL i ≠ 0) ∧ (∀ j, dR j ≠ 0) ∧
      ∀ t : ℂ, L * M₂ (t • indOut + embed y') * R =
        (Matrix.fromBlocks ((t : ℂ) • A₀ + A₁) B₁ C₁
          (Matrix.diagonal dL * (M₁ y').reindex e'.symm e'.symm * Matrix.diagonal dR)).reindex
            e.symm e.symm)
    (hy' : (M₁ y').det ≠ 0) :
    ∃ x : Fin S₂ → ℂ, (M₂ x).det ≠ 0 := by
  obtain ⟨n, m, e, e', A₀, A₁, B₁, C₁, dL, dR, L, R, embed, indOut,
    hA₀, _hL, _hR, hdL, hdR, hblk⟩ := hstep
  let M' : Matrix (Fin m) (Fin m) ℂ := (M₁ y').reindex e'.symm e'.symm
  have hM' : M'.det ≠ 0 := by
    rw [Matrix.det_reindex_self]; exact hy'
  obtain ⟨t, _, ht_det⟩ := thm32_pullback_det_step A₀ A₁ B₁ C₁ M' dL dR hA₀ hM' hdL hdR
  refine ⟨(t : ℂ) • indOut + embed y', ?_⟩
  have hprod := congrArg Matrix.det (hblk (t : ℂ))
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_reindex_self] at hprod
  intro h0
  rw [h0, mul_zero, zero_mul] at hprod
  exact ht_det hprod.symm

/-- **`O^+_{2m₀}(2^f)` Non-Vanishing from Base and Step**:
Starting from an `m₀ = 1` base witness (`M 1 y₁`) and a Theorem 3.2 block Schur step for `m₀ ≥ 2`,
non-vanishing holds for every `m₀ ≥ 1` (in particular for all `m₀ ≥ 2` and all `q = 2^f`). -/
theorem oPlus_nonvanishing_of_base_and_step
    (Sfn Dfn : ℕ → ℕ)
    (M : ∀ m₀, (Fin (Sfn m₀) → ℂ) → Matrix (Fin (Dfn m₀)) (Fin (Dfn m₀)) ℂ)
    (hbase : ∃ y₁ : Fin (Sfn 1) → ℂ, (M 1 y₁).det ≠ 0)
    (hstep : ∀ m₀, 2 ≤ m₀ → ∀ y' : Fin (Sfn (m₀ - 1)) → ℂ, (M (m₀ - 1) y').det ≠ 0 →
      ∃ (n m : ℕ) (e : Fin (Dfn m₀) ≃ Fin n ⊕ Fin m) (e' : Fin m ≃ Fin (Dfn (m₀ - 1)))
        (A₀ A₁ : Matrix (Fin n) (Fin n) ℂ) (B₁ : Matrix (Fin n) (Fin m) ℂ)
        (C₁ : Matrix (Fin m) (Fin n) ℂ) (dL dR : Fin m → ℂ)
        (L R : Matrix (Fin (Dfn m₀)) (Fin (Dfn m₀)) ℂ)
        (embed : (Fin (Sfn (m₀ - 1)) → ℂ) → (Fin (Sfn m₀) → ℂ))
        (indOut : Fin (Sfn m₀) → ℂ),
        A₀.det ≠ 0 ∧ L.det ≠ 0 ∧ R.det ≠ 0 ∧ (∀ i, dL i ≠ 0) ∧ (∀ j, dR j ≠ 0) ∧
        ∀ t : ℂ, L * M m₀ (t • indOut + embed y') * R =
          (Matrix.fromBlocks ((t : ℂ) • A₀ + A₁) B₁ C₁
            (Matrix.diagonal dL * (M (m₀ - 1) y').reindex e'.symm e'.symm * Matrix.diagonal dR)).reindex
              e.symm e.symm) :
    ∀ m₀, 1 ≤ m₀ → ∃ x : Fin (Sfn m₀) → ℂ, (M m₀ x).det ≠ 0 := by
  refine oPlus_witness_of_base_and_step (fun m₀ => ∃ x : Fin (Sfn m₀) → ℂ, (M m₀ x).det ≠ 0) hbase ?_
  intro m₀ hm₀ ⟨y', hy'⟩
  exact inductive_schur_witness_step (M m₀) (M (m₀ + 1)) (hstep (m₀ + 1) (by omega) y' (by simpa using hy')) hy'

/-- **Inductive `O^-_{2m₀}(2^f)` Reduction to `O^-_6(2^f)`**:
Given non-vanishing at `m₀ = 3` (`O^-_6(q)`) and the Theorem 3.2 block Schur step for `m₀ ≥ 4`,
non-vanishing holds for all `m₀ ≥ 3`. -/
theorem oMinus_reduction_to_o6m
    (Sfn Dfn : ℕ → ℕ)
    (M : ∀ m₀, (Fin (Sfn m₀) → ℂ) → Matrix (Fin (Dfn m₀)) (Fin (Dfn m₀)) ℂ)
    (hbase3 : ∃ y₃ : Fin (Sfn 3) → ℂ, (M 3 y₃).det ≠ 0)
    (hstep : ∀ m₀, 4 ≤ m₀ → ∀ y' : Fin (Sfn (m₀ - 1)) → ℂ, (M (m₀ - 1) y').det ≠ 0 →
      ∃ (n m : ℕ) (e : Fin (Dfn m₀) ≃ Fin n ⊕ Fin m) (e' : Fin m ≃ Fin (Dfn (m₀ - 1)))
        (A₀ A₁ : Matrix (Fin n) (Fin n) ℂ) (B₁ : Matrix (Fin n) (Fin m) ℂ)
        (C₁ : Matrix (Fin m) (Fin n) ℂ) (dL dR : Fin m → ℂ)
        (L R : Matrix (Fin (Dfn m₀)) (Fin (Dfn m₀)) ℂ)
        (embed : (Fin (Sfn (m₀ - 1)) → ℂ) → (Fin (Sfn m₀) → ℂ))
        (indOut : Fin (Sfn m₀) → ℂ),
        A₀.det ≠ 0 ∧ L.det ≠ 0 ∧ R.det ≠ 0 ∧ (∀ i, dL i ≠ 0) ∧ (∀ j, dR j ≠ 0) ∧
        ∀ t : ℂ, L * M m₀ (t • indOut + embed y') * R =
          (Matrix.fromBlocks ((t : ℂ) • A₀ + A₁) B₁ C₁
            (Matrix.diagonal dL * (M (m₀ - 1) y').reindex e'.symm e'.symm * Matrix.diagonal dR)).reindex
              e.symm e.symm) :
    ∀ m₀, 3 ≤ m₀ → ∃ x : Fin (Sfn m₀) → ℂ, (M m₀ x).det ≠ 0 := by
  refine oMinus_witness_of_base_and_step (fun m₀ => ∃ x : Fin (Sfn m₀) → ℂ, (M m₀ x).det ≠ 0) hbase3 ?_
  intro m₀ hm₀ ⟨y', hy'⟩
  exact inductive_schur_witness_step (M m₀) (M (m₀ + 1)) (hstep (m₀ + 1) (by omega) y' (by simpa using hy')) hy'

end InductionReduction

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN
