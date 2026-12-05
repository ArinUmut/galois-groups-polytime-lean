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

/-- **Unconditional `O⁺_{2m₀}` witness existence, reduced to its two induction inputs.** Given the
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

#eval (walshMatrix 2) 0 1
#eval (walshMatrix 3) (fun i => if i = 0 then 1 else 0) (fun i => if i = 1 then 1 else 0)
#eval (walshMatrix 2).det

end ComputabilityChecks

#print axioms mProjKSNMatrix_basis_change
#print axioms mProjKSNMatrix_det_basis_change
#print axioms ksnNonvanishing_basis_independent
#print axioms sum_walshChar_eq_zero
#print axioms walshMatrix_mul_transpose
#print axioms walshMatrix_det_ne_zero
#print axioms fromBlocks_one_mulVec_eq_zero_iff
#print axioms fromBlocks_one_det_ne_zero_iff
#print axioms pullback_diagonal_nonvanishing
#print axioms transpose_mul_self_mulVec_eq_zero_iff
#print axioms eq_zero_of_transpose_mul_self_eq_zero
#print axioms exists_eval_ne_zero_of_natDegree_lt
#print axioms m1_plus_base_nonzero
#print axioms oPlus_witness_of_base_and_step
#print axioms oMinus_witness_of_base_and_step

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN
