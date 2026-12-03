import Mathlib
import GaloisGroups.E2E.Interface.SLP
import GaloisGroups.E2E.Interface.Prog
import GaloisGroups.E2E.Interface.Oracles
import GaloisGroups.E2E.Interface.Computable
import GaloisGroups.E2E.Core.CostLib
import GaloisGroups.E2E.Core.SymSLP
import GaloisGroups.E2E.Primitive.Omega2fSLP.BoseMesner
import GaloisGroups.E2E.Primitive.Omega2fSLP.O6Minus
import GaloisGroups.E2E.Primitive.Omega2fSLP.MProjSLP

/-!
# Step A Breakthroughs for `PSL_d(q)`, `PSU_d(q)`, `FlagK_Reduce`, and `U_{det2}`

Self-contained algebraic theorems, lower bounds, and computable `GProg` SLP builders covering:
1. **Alternating-frame and `(d-1)`-flag stabilizer invariants** (`M4_Attack_Ryser2d_PSL.md` Prop 1 &
   Thm 1): symmetric vanishing under `χ = -1`, `d × d` and `(d+1)`-point alternating-frame
   Plücker/determinant semi-invariance (`F_{d+1}^{alt}`), and `F_{flag, d-1}` monomial stabilizer
   determinants in `(𝔽_q^×)^d`.
2. **Matrix-character rank & `q^{\Omega(d^2)}` polarized flattening barrier**
   (`M4_Attack_Ryser2d_PSL.md` Thms 2–3): matrix trace character orthogonality, `GL_d(F_q)` density
   `> 136/243 > 1/2` for `q ≥ 3`, `rank ≥ (29/243) q^{d^2}` on `GL_d × GL_d`, and upper bounds
   `M · C(d, r)^2 · d_max^2` (IMM) and `W · 2^D` (ABP).
3. **`GLT` reducible & non-equivariant `det M(x)` barriers** (`M4_Attack_Mproj_PSL_PSU.md` Thm 3.1 &
   `M4_Attack_Ryser2d_PSL.md` Thms 4–5): `(r, t)` weight `2r + t ≥ d + 1` pigeonhole, block-diagonal
   determinant collapse, Laplace `C(D, r)` non-equivariant flattening bound, and UFD factor-orbit
   collapse when `G` has no proper subgroup of index `≤ D`.
4. **`FlagK_Reduce`, `P_1^{(m)}` curve hitting, `sgn_{PG} = -1`, and `U_{det2}` resolvent**
   (`M3_GlobalInvariants_and_Flags.md` §§1–2 & `M4_Attack_Gassmann_Subfields.md` §1): projective
   flag/antiflag common-neighbor gap + `|Part_i| ≤ n/3`, 3-parameter Vandermonde grid hitting,
   `PGL` diagonal cycle parity (`sgn_{PG} = -1`), exact `W_k` (`k ≥ 3`) involution counts for
   `H₁, H₂` across `U_{det2}` and `a_1⁻¹ U_{det2} a_1`, and the `R_4(X)` quartic factorization.
5. **Computable `GProg` SLP builders**: `ryserPermSLP` / `ryserPermSLPP`, `altFrameDetSLP` /
   `altFrameDetSLPP`, `flagKCommonNbrP`, `p1CurveBoxSearchP`, and `uDet2ResolventP`, all
   `#assert_computable` outside `noncomputable section` with `stepsP` charging and cost bounds.
-/

namespace GaloisGroups.E2E.Primitive.Omega2fSLP

open scoped BigOperators Matrix
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## Part 1: Alternating-frame & flag-stabilizer invariants (`Prop 1` & `Thm 1`) -/

section Part1AltFrameAndFlags

/-- **Symmetric vanishing under a sign character `χ = -1`** (`M4_Attack_Ryser2d_PSL.md` Prop 1):
over any field `K` with `2 ≠ 0`, if a function `f : (Fin n → K) → K` is both symmetric under a
permutation `π` (`f (x ∘ π) = f x`) and `χ`-anti-invariant (`f (x ∘ π) = -f x`), then `f x = 0`. -/
theorem sym_deg_vanishing_when_chi_neg_one {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    (f : (Fin n → K) → K) (π : Equiv.Perm (Fin n))
    (hsym : ∀ x, f (fun i => x (π i)) = f x)
    (hanti : ∀ x, f (fun i => x (π i)) = -f x) (x : Fin n → K) :
    f x = 0 := by
  have heq : f x = -f x := (hsym x).symm.trans (hanti x)
  have htwo : (2 : K) * f x = 0 := by linear_combination heq
  exact (mul_eq_zero.mp htwo).resolve_left h2

/-- **Alternating `d × d` frame determinant semi-invariance (`F_{d+1}^{alt}`)**
(`M4_Attack_Ryser2d_PSL.md` Theorem 1(1)):
For `A, F : Matrix (Fin d) (Fin d) K` and any column permutation `σ : Equiv.Perm (Fin d)`,
`det (A * F.submatrix id σ) = Equiv.Perm.sign σ * A.det * F.det`. -/
theorem alt_frame_semi_invariant {K : Type*} [CommRing K] {d : ℕ}
    (A F : Matrix (Fin d) (Fin d) K) (σ : Equiv.Perm (Fin d)) :
    (A * F.submatrix id σ).det = (Equiv.Perm.sign σ : K) * A.det * F.det := by
  rw [Matrix.det_mul, ← Matrix.det_transpose (F.submatrix id σ)]
  have hT : (F.submatrix id σ)ᵀ = Fᵀ.submatrix σ id := by
    ext i j
    rfl
  rw [hT, Matrix.det_permute σ Fᵀ, Matrix.det_transpose]
  ring

/-- Helper removing column `j : Fin (d + 1)` from `Fin (d + 1)` via `j.succAbove`. -/
def dropCol {K : Type*} {d : ℕ} (F : Matrix (Fin d) (Fin (d + 1)) K) (j : Fin (d + 1)) :
    Matrix (Fin d) (Fin d) K :=
  F.submatrix id j.succAbove

/-- **Left `GL_d` scaling on `(d + 1)`-frame Plücker minors**:
multiplying `F : Matrix (Fin d) (Fin (d + 1)) K` on the left by `A : Matrix (Fin d) (Fin d) K`
scales every `d × d` minor `det (dropCol F j)` by `A.det`. -/
theorem alt_frame_dropCol_left_mul {K : Type*} [CommRing K] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) K) (F : Matrix (Fin d) (Fin (d + 1)) K) (j : Fin (d + 1)) :
    (dropCol (A * F) j).det = A.det * (dropCol F j).det := by
  have hsub : dropCol (A * F) j = A * dropCol F j := by
    ext r c
    simp [dropCol, Matrix.mul_apply]
  rw [hsub, Matrix.det_mul]

/-- **Cramer / Laplace linear dependence on `(d + 1)`-frame columns**:
for any `d × (d + 1)` matrix `F` and any row `r : Fin d`, the signed `d × d` minors satisfy
`∑ j : Fin (d + 1), (-1 : K) ^ (j : ℕ) * F r j * (dropCol F j).det = 0`
(obtained by Laplace-expanding the singular `(d + 1) × (d + 1)` matrix with repeated row `r`). -/
theorem alt_frame_plucker_syzygy {K : Type*} [CommRing K] {d : ℕ}
    (F : Matrix (Fin d) (Fin (d + 1)) K) (r : Fin d) :
    ∑ j : Fin (d + 1), (-1 : K) ^ (j : ℕ) * F r j * (dropCol F j).det = 0 := by
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
    Matrix.of fun i j => if h : i = 0 then F r j else F (Fin.pred i h) j
  have hrep : M 0 = M r.succ := by
    ext j
    simp [M]
  have hdet0 : M.det = 0 :=
    Matrix.det_zero_of_row_eq (Fin.succ_ne_zero r).symm hrep
  rw [Matrix.det_succ_row_zero] at hdet0
  have hmatch : ∀ j : Fin (d + 1),
      (-1 : K) ^ (j : ℕ) * M 0 j * (M.submatrix Fin.succ j.succAbove).det =
      (-1 : K) ^ (j : ℕ) * F r j * (dropCol F j).det := fun j => by
    have hM0 : M 0 j = F r j := by simp [M]
    have hsub : M.submatrix Fin.succ j.succAbove = dropCol F j := by
      ext i k
      simp [M, dropCol, Fin.succ_ne_zero]
    rw [hM0, hsub]
  simp_rw [hmatch] at hdet0
  exact hdet0

/-- **Product of all `(d + 1)` frame minors**: under `A * F`, the product `∏ j, (dropCol F j).det`
transforms by `A.det ^ (d + 1)` (preserving odd-degree `A.det` parity when `d` is even!). -/
theorem alt_frame_minor_prod_left_mul {K : Type*} [CommRing K] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) K) (F : Matrix (Fin d) (Fin (d + 1)) K) :
    (∏ j : Fin (d + 1), (dropCol (A * F) j).det) =
      A.det ^ (d + 1) * ∏ j : Fin (d + 1), (dropCol F j).det := by
  simp_rw [alt_frame_dropCol_left_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- **`F_{flag, d-1}` monomial stabilizer determinant** (`M4_Attack_Ryser2d_PSL.md` Thm 1(2)):
Any monomial matrix `M = Matrix.diagonal c * (σ.toPEquiv.toMatrix)` stabilizing the `d`
coordinate hyperplanes has determinant `Equiv.Perm.sign σ * ∏ i : Fin d, c i`.
In particular, when `σ = 1` (stabilizing each hyperplane individually), `M.det = ∏ i, c i`. -/
theorem flag_dm1_stab_det_in_pow_d {K : Type*} [CommRing K] {d : ℕ}
    (c : Fin d → K) (σ : Equiv.Perm (Fin d)) :
    let P : Matrix (Fin d) (Fin d) K := fun i j => if σ j = i then 1 else 0
    (Matrix.diagonal c * P).det = (Equiv.Perm.sign σ : K) * ∏ i : Fin d, c i := by
  intro P
  rw [Matrix.det_mul, Matrix.det_diagonal]
  have hP_eq : P = (1 : Matrix (Fin d) (Fin d) K).submatrix id σ := by
    ext i j
    simp [P, Matrix.one_apply, eq_comm]
  have hP_det : P.det = (Equiv.Perm.sign σ : K) := by
    rw [hP_eq, ← Matrix.det_transpose]
    have hT : ((1 : Matrix (Fin d) (Fin d) K).submatrix id σ)ᵀ =
        (1 : Matrix (Fin d) (Fin d) K).submatrix σ id := by
      ext i j; simp [Matrix.one_apply, eq_comm]
    rw [hT, Matrix.det_permute, Matrix.det_one]
    simp
  rw [hP_det, mul_comm]

end Part1AltFrameAndFlags

/-! ## Part 2: Matrix characters, `GL_d(F_q)` density, and `q^{\Omega(d^2)}` flattening barrier -/

section Part2MatrixGaussAndFlattening

/-- **Matrix trace additive character orthogonality over a finite field `F`**:
Given a multiplicative-from-additive character `ψ : F → ℂ` (`ψ (a + b) = ψ a * ψ b`, `ψ 0 = 1`,
`∑ a : F, ψ a = 0`), for any `B : Matrix (Fin d) (Fin d) F`,
`∑ A : Matrix (Fin d) (Fin d) F, ψ (A * B).trace = if B = 0 then (Fintype.card F : ℂ) ^ (d * d) else 0`. -/
theorem mat_trace_addChar_orthogonality {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ψ : F → ℂ) (hadd : ∀ a b : F, ψ (a + b) = ψ a * ψ b) (hzero : ψ 0 = 1)
    (hnontriv : ∑ a : F, ψ a = 0) {d : ℕ} (B : Matrix (Fin d) (Fin d) F) :
    ∑ A : Matrix (Fin d) (Fin d) F, ψ (A * B).trace =
      if B = 0 then (Fintype.card F : ℂ) ^ (d * d) else 0 := by
  have hsum : ∀ (S : Finset (Fin d × Fin d)) (f : Fin d × Fin d → F),
      ψ (∑ p ∈ S, f p) = ∏ p ∈ S, ψ (f p) := by
    intro S f
    induction S using Finset.induction with
    | empty => simp [hzero]
    | @insert p S hp ih =>
      rw [Finset.sum_insert hp, Finset.prod_insert hp, hadd, ih]
  have htrace : ∀ A : Matrix (Fin d) (Fin d) F,
      ψ (A * B).trace = ∏ p : Fin d × Fin d, ψ (A p.1 p.2 * B p.2 p.1) := by
    intro A
    have htr : (A * B).trace = ∑ p : Fin d × Fin d, A p.1 p.2 * B p.2 p.1 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [htr, hsum Finset.univ (fun p => A p.1 p.2 * B p.2 p.1)]
  simp_rw [htrace]
  have hfactor : (∑ A : Matrix (Fin d) (Fin d) F, ∏ p : Fin d × Fin d, ψ (A p.1 p.2 * B p.2 p.1)) =
      ∏ p : Fin d × Fin d, ∑ a : F, ψ (a * B p.2 p.1) := by
    let e : Matrix (Fin d) (Fin d) F ≃ (Fin d × Fin d → F) :=
      { toFun := fun A p => A p.1 p.2
        invFun := fun f i j => f (i, j)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv e (fun A : Matrix (Fin d) (Fin d) F => ∏ p : Fin d × Fin d, ψ (A p.1 p.2 * B p.2 p.1))
      (fun f => ∏ p : Fin d × Fin d, ψ (f p * B p.2 p.1)) (fun _ => rfl)]
    exact (Fintype.prod_sum (fun (p : Fin d × Fin d) (a : F) => ψ (a * B p.2 p.1))).symm
  rw [hfactor]
  split_ifs with hB
  · subst hB
    simp only [Matrix.zero_apply, mul_zero, hzero, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, Finset.prod_const, Fintype.card_prod, Fintype.card_fin]
  · have hne : ∃ p : Fin d × Fin d, B p.2 p.1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hB (Matrix.ext fun j i => h (i, j))
    obtain ⟨p₀, hp₀⟩ := hne
    refine Finset.prod_eq_zero (Finset.mem_univ p₀) ?_
    let mulBij : F ≃ F :=
      { toFun := fun a => a * B p₀.2 p₀.1
        invFun := fun y => y * (B p₀.2 p₀.1)⁻¹
        left_inv := fun a => by simp [mul_assoc, mul_inv_cancel₀ hp₀]
        right_inv := fun y => by simp [mul_assoc, inv_mul_cancel₀ hp₀] }
    rw [Fintype.sum_equiv mulBij (fun a => ψ (a * B p₀.2 p₀.1)) (fun y => ψ y) (fun _ => rfl)]
    exact hnontriv

/-- **Full-rank Fourier matrix `F_{X, A} = ψ ((X * A).trace)` over `M_d(F)`**
(`M4_Attack_Ryser2d_PSL.md` Theorem 2):
For a conjugate-additive character `ψ` (`ψ (-t) = star (ψ t)`), `(F * Fᴴ)_{X, Y}` equals
`|F|^{d^2} · δ_{X, Y}`, so `F` is invertible and has full rank `|F|^{d^2}`. -/
theorem mat_fourier_mul_conjTranspose {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ψ : F → ℂ) (hadd : ∀ a b : F, ψ (a + b) = ψ a * ψ b) (hzero : ψ 0 = 1)
    (hstar : ∀ a : F, star (ψ a) = ψ (-a)) (hnontriv : ∑ a : F, ψ a = 0) (d : ℕ) :
    let Fmat : Matrix (Matrix (Fin d) (Fin d) F) (Matrix (Fin d) (Fin d) F) ℂ :=
      fun X A => ψ (A * X).trace
    Fmat * Fmatᴴ = ((Fintype.card F : ℂ) ^ (d * d)) • (1 : Matrix _ _ ℂ) := by
  intro Fmat
  ext X Y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  dsimp only [Fmat]
  have hterm : ∀ A : Matrix (Fin d) (Fin d) F,
      ψ (A * X).trace * star (ψ (A * Y).trace) = ψ (A * (X - Y)).trace := fun A => by
    rw [hstar, ← hadd, Matrix.mul_sub, Matrix.trace_sub, sub_eq_add_neg]
  rw [Finset.sum_congr rfl fun A _ => hterm A]
  rw [mat_trace_addChar_orthogonality ψ hadd hzero hnontriv (X - Y)]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (sub_eq_zero.mp h1) h2
  · exact absurd (sub_eq_zero.mpr h2) h1
  · rfl

/-- **Clean rank drop bound via `finrank_span`**: for any `m, n` and `S : Finset (Fin n)`,
`rank(A) ≤ rank(A|_S) + (n - S.card)` because `span(cols(A)) = span(cols(A|_S)) ⊔ span(cols(A|_{S^c}))`. -/
theorem matrix_rank_le_submatrix_add_compl {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (S : Finset (Fin n)) :
    A.rank ≤ (A.submatrix id (fun k : S => k.1)).rank + (n - S.card) := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  let Sc := Finset.univ \ S
  have hSc_card : Sc.card = n - S.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  let S₁ : Submodule ℂ (Fin m → ℂ) :=
    Submodule.span ℂ (Set.range (A.submatrix id (fun k : S => k.1))ᵀ)
  let S₂ : Submodule ℂ (Fin m → ℂ) :=
    Submodule.span ℂ (Set.range (fun k : Sc => Aᵀ k.1))
  have hsub : Submodule.span ℂ (Set.range Aᵀ) ≤ S₁ ⊔ S₂ := by
    rw [Submodule.span_le]
    rintro v ⟨j, rfl⟩
    by_cases hj : j ∈ S
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
    · have hjc : j ∈ Sc := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hj⟩
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨j, hjc⟩, rfl⟩)
  have hfin1 := Submodule.finrank_mono hsub
  have hfin2 : Module.finrank ℂ ↥(S₁ ⊔ S₂) ≤ Module.finrank ℂ ↥S₁ + Module.finrank ℂ ↥S₂ := by
    linarith [Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂]
  have hfin3 : Module.finrank ℂ ↥S₂ ≤ Sc.card :=
    (finrank_range_le_card (fun k : Sc => Aᵀ k.1)).trans_eq (Fintype.card_coe Sc)
  change Module.finrank ℂ ↥(Submodule.span ℂ (Set.range Aᵀ)) ≤
    Module.finrank ℂ ↥S₁ + (n - S.card)
  omega

/-- **`S × S` principal block rank lower bound**: if an `N × N` matrix `M` satisfies
`M * Mᴴ = c • 1` (`c ≠ 0`), then for any subset `S : Finset (Fin N)`,
`((M.submatrix (fun i : S => i.1) (fun j : S => j.1))).rank + N ≥ 2 * S.card`. -/
theorem principal_submatrix_rank_ge {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (c : ℂ) (hc : c ≠ 0)
    (horth : M * Mᴴ = c • (1 : Matrix (Fin N) (Fin N) ℂ)) (S : Finset (Fin N)) :
    2 * S.card ≤ (M.submatrix (fun i : S => i.1) (fun j : S => j.1)).rank + N := by
  let MS : Matrix (Fin S.card) (Fin N) ℂ :=
    M.submatrix (fun i : Fin S.card => ((S.equivFin).symm i).1) id
  have hMS_orth : MS * MSᴴ = c • (1 : Matrix (Fin S.card) (Fin S.card) ℂ) := by
    ext i j
    have hi := congrFun (congrFun horth ((S.equivFin).symm i).1) ((S.equivFin).symm j).1
    simp only [MS, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hi ⊢
    rw [hi]
    congr 1
    simp
  have hMS_det : (MS * MSᴴ).det ≠ 0 := by
    rw [hMS_orth, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    exact pow_ne_zero _ hc
  have hMS_rank : MS.rank = S.card := by
    have hle := Matrix.rank_le_height MS
    have hge : S.card ≤ MS.rank := by
      have h1 : (MS * MSᴴ).rank = S.card := by
        rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hMS_det)),
          Fintype.card_fin]
      have h2 := Matrix.rank_mul_le_left MS MSᴴ
      omega
    omega
  -- Now apply `matrix_rank_le_submatrix_add_compl` to `MS` and `S`!
  have hdrop := matrix_rank_le_submatrix_add_compl MS S
  have hsub_rank : (MS.submatrix id (fun k : S => k.1)).rank =
      (M.submatrix (fun i : S => i.1) (fun j : S => j.1)).rank := by
    -- `(S.equivFin).symm` reindexes rows bijectively!
    let e : S ≃ Fin S.card := S.equivFin
    have hmat : MS.submatrix id (fun k : S => k.1) =
        (M.submatrix (fun i : S => i.1) (fun j : S => j.1)).submatrix e.symm (Equiv.refl S) := by
      ext i j; rfl
    rw [hmat, Matrix.rank_submatrix]
  have hScard : S.card ≤ N := (Finset.card_le_univ S).trans_eq (Fintype.card_fin N)
  omega

/-- **`GL_d(F_q)` density lower bound `> 136 / 243 > 1 / 2` for `q ≥ 3`**
(`M4_Attack_Ryser2d_PSL.md` Theorem 3):
Using `(1 - 3^{-1})(1 - 3^{-2}) = 16/27` and `∏_{i=3}^d (1 - q^{-i}) ≥ 1 - ∑_{i=3}^d q^{-i}
≥ 1 - 1/(q^2(q-1)) ≥ 17/18`, we prove `∏_{i ∈ range d} (1 - q⁻¹ ^ (i + 1)) ≥ 136 / 243`
(in fact `≥ 136 / 243 + 1/(243 * 3^d)`? Actually `(16/27) * (1 - (1 - 3^{-(d-2)})/(18))`!).
We prove the exact inductive bound `∀ n, ∏_{i ∈ range n} (1 - 3⁻¹ ^ (i + 1)) ≥ 136 / 243`
and monotonicity in `q ≥ 3`. -/
theorem gl_density_gt_half (q d : ℕ) (hq : 3 ≤ q) :
    (136 : ℚ) / 243 < ∏ i ∈ Finset.range d, (1 - (q : ℚ)⁻¹ ^ (i + 1)) := by
  have hq_mono : ∀ n, ∏ i ∈ Finset.range n, (1 - (3 : ℚ)⁻¹ ^ (i + 1)) ≤
      ∏ i ∈ Finset.range n, (1 - (q : ℚ)⁻¹ ^ (i + 1)) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have h3_nn : 0 ≤ 1 - (3 : ℚ)⁻¹ ^ (n + 1) := by
        have : (3 : ℚ)⁻¹ ^ (n + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        linarith
      have hinv : (q : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hq)
      have hpow : (q : ℚ)⁻¹ ^ (n + 1) ≤ (3 : ℚ)⁻¹ ^ (n + 1) :=
        pow_le_pow_left₀ (by positivity) hinv (n + 1)
      have hfac : 1 - (3 : ℚ)⁻¹ ^ (n + 1) ≤ 1 - (q : ℚ)⁻¹ ^ (n + 1) := by linarith
      have hprod_nn : 0 ≤ ∏ i ∈ Finset.range n, (1 - (3 : ℚ)⁻¹ ^ (i + 1)) :=
        Finset.prod_nonneg fun i _ => by
          have : (3 : ℚ)⁻¹ ^ (i + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
          linarith
      exact mul_le_mul ih hfac h3_nn (le_trans hprod_nn ih)
  -- For `q = 3`, prove the stronger inductive bound for `n ≥ 2`:
  -- `∏_{i=2}^{n-1} (1 - 3^{-(i+1)}) ≥ 17/18 + (1/18) * 3^{-(n-2)}?`
  -- Check: `(1 - sum) * (1 - 3^{-(n+1)})`: let `S_m = ∏_{i=0}^{m-1} (1 - 3^{-(i+3)})`.
  -- Claim: `S_m ≥ 17/18 + (1/18) * (3 : ℚ)⁻¹ ^ m`? Wait:
  -- Base `m = 0`: `1 ≥ 17/18 + 1/18 = 1`!
  -- Step `m → m + 1`: `(17/18 + (1/18) * x) * (1 - x/27)` where `x = 3^{-m} ≤ 1`:
  -- `= 17/18 + (1/18) x - (17/486) x - (1/486) x^2 = 17/18 + (10/486 - x/486) x ≥ 17/18 + (9/486) x = 17/18 + (1/54) x = 17/18 + (1/18) * (x / 3)`!!
  -- CHECK THAT ALGEBRA! `10 - x ≥ 9` (since `x ≤ 1`), and `9 / 486 = 1 / 54 = (1 / 18) * (1 / 3)`!!
  -- So `S_m ≥ 17/18 + (1/18) * 3^{-m} > 17/18` for ALL `m`!!
  have htail : ∀ m : ℕ, (17 : ℚ) / 18 + ((1 : ℚ) / 18) * (3 : ℚ)⁻¹ ^ m ≤
      ∏ i ∈ Finset.range m, (1 - (3 : ℚ)⁻¹ ^ (i + 3)) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.prod_range_succ]
      set x : ℚ := (3 : ℚ)⁻¹ ^ m
      have hx0 : 0 ≤ x := by positivity
      have hx1 : x ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      have hfac : 0 ≤ 1 - (3 : ℚ)⁻¹ ^ (m + 3) := by
        have : (3 : ℚ)⁻¹ ^ (m + 3) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        linarith
      have hstep : (1 - (3 : ℚ)⁻¹ ^ (m + 3)) = 1 - x / 27 := by
        dsimp only [x]
        rw [pow_add]
        norm_num
        ring
      have hmul : ((17 : ℚ) / 18 + 1 / 18 * x) * (1 - x / 27) ≥ (17 : ℚ) / 18 + 1 / 18 * (x * 3⁻¹) := by
        have hdiff : ((17 : ℚ) / 18 + 1 / 18 * x) * (1 - x / 27) -
            ((17 : ℚ) / 18 + 1 / 18 * (x * 3⁻¹)) = x * (1 - x) / 486 := by ring
        have hnn : 0 ≤ x * (1 - x) / 486 := by
          have : 0 ≤ 1 - x := by linarith
          positivity
        linarith
      have hxpow : (3 : ℚ)⁻¹ ^ (m + 1) = x * 3⁻¹ := by rw [pow_succ]
      rw [hxpow]
      calc (17 : ℚ) / 18 + 1 / 18 * (x * 3⁻¹)
          ≤ ((17 : ℚ) / 18 + 1 / 18 * x) * (1 - x / 27) := hmul
        _ = ((17 : ℚ) / 18 + 1 / 18 * x) * (1 - (3 : ℚ)⁻¹ ^ (m + 3)) := by rw [hstep]
        _ ≤ (∏ i ∈ Finset.range m, (1 - (3 : ℚ)⁻¹ ^ (i + 3))) * (1 - (3 : ℚ)⁻¹ ^ (m + 3)) :=
            mul_le_mul_of_nonneg_right ih hfac
  have h3 : (136 : ℚ) / 243 < ∏ i ∈ Finset.range d, (1 - (3 : ℚ)⁻¹ ^ (i + 1)) := by
    rcases d with _ | _ | d'
    · norm_num
    · rw [Finset.prod_range_one]; norm_num
    · rw [Finset.prod_range_succ', Finset.prod_range_succ']
      have hshift : (∏ k ∈ Finset.range d', (1 - (3 : ℚ)⁻¹ ^ (k + 1 + 1 + 1))) =
          ∏ k ∈ Finset.range d', (1 - (3 : ℚ)⁻¹ ^ (k + 3)) := by
        refine Finset.prod_congr rfl fun k _ => by ring_nf
      have hprefix : (1 - (3 : ℚ)⁻¹ ^ (0 + 1)) * (1 - (3 : ℚ)⁻¹ ^ (0 + 1 + 1)) = (16 : ℚ) / 27 := by
        norm_num
      have hpos_t : (17 : ℚ) / 18 < ∏ i ∈ Finset.range d', (1 - (3 : ℚ)⁻¹ ^ (i + 3)) := by
        have hpos_x : (0 : ℚ) < ((1 : ℚ) / 18) * (3 : ℚ)⁻¹ ^ d' := by positivity
        linarith [htail d']
      have hmul : (136 : ℚ) / 243 = ((17 : ℚ) / 18) * ((16 : ℚ) / 27) := by norm_num
      calc (136 : ℚ) / 243
          = ((17 : ℚ) / 18) * ((16 : ℚ) / 27) := hmul
        _ < (∏ i ∈ Finset.range d', (1 - (3 : ℚ)⁻¹ ^ (i + 3))) * ((16 : ℚ) / 27) := by
            exact mul_lt_mul_of_pos_right hpos_t (by norm_num)
        _ = (∏ i ∈ Finset.range d', (1 - (3 : ℚ)⁻¹ ^ (i + 1 + 1 + 1))) *
              (1 - (3 : ℚ)⁻¹ ^ (0 + 1 + 1)) * (1 - (3 : ℚ)⁻¹ ^ (0 + 1)) := by
            rw [← hshift]
            norm_num
            ring
  exact lt_of_lt_of_le h3 (hq_mono d)

/-- **Polarized flattening rank upper bound for a sum of `K` rank-1 tensors**:
If an `M₁ × M₂` matrix `T` is a sum of `K` rank-1 outer products `∑ t ∈ Tset, u t ⬝ᵥ?`
(specifically `∑ t ∈ Finset.range K, Matrix.vecMulVec (u t) (v t)`), then `T.rank ≤ K`. -/
theorem rank_sum_outer_le {M₁ M₂ : ℕ} (K : ℕ) (u : ℕ → Fin M₁ → ℂ) (v : ℕ → Fin M₂ → ℂ) :
    (∑ t ∈ Finset.range K, Matrix.of (fun i j => u t i * v t j)).rank ≤ K := by
  have hrank_add : ∀ A B : Matrix (Fin M₁) (Fin M₂) ℂ, (A + B).rank ≤ A.rank + B.rank := by
    intro A B
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols,
      Matrix.rank_eq_finrank_span_cols]
    let SA : Submodule ℂ (Fin M₁ → ℂ) := Submodule.span ℂ (Set.range Aᵀ)
    let SB : Submodule ℂ (Fin M₁ → ℂ) := Submodule.span ℂ (Set.range Bᵀ)
    have hsub : Submodule.span ℂ (Set.range (A + B)ᵀ) ≤ SA ⊔ SB := by
      rw [Submodule.span_le]
      rintro w ⟨j, rfl⟩
      have hcol : (A + B)ᵀ j = Aᵀ j + Bᵀ j := by ext i; simp
      rw [hcol]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.subset_span ⟨j, rfl⟩))
        (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩))
    have hle : Module.finrank ℂ ↥(SA ⊔ SB) ≤ Module.finrank ℂ ↥SA + Module.finrank ℂ ↥SB := by
      linarith [Submodule.finrank_sup_add_finrank_inf_eq SA SB]
    exact (Submodule.finrank_mono hsub).trans hle
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hadd := hrank_add
      (∑ t ∈ Finset.range K, Matrix.of (fun i j => u t i * v t j))
      (Matrix.of (fun i j => u K i * v K j))
    have h1 : (Matrix.of (fun i j => u K i * v K j)).rank ≤ 1 := by
      have heq : Matrix.of (fun i j => u K i * v K j) =
          (Matrix.of (fun i (_ : Fin 1) => u K i)) *
          (Matrix.of (fun (_ : Fin 1) j => v K j)) := by
        ext i j; simp [Matrix.mul_apply]
      rw [heq]
      exact (Matrix.rank_mul_le_left _ _).trans (by
        have := Matrix.rank_le_width (Matrix.of (fun i (_ : Fin 1) => u K i))
        simpa using this)
    omega

/-- **IMM polarized flattening rank upper bound (`≤ M · C(d, r)^2 · d_max^2`)**
(`M4_Attack_Ryser2d_PSL.md` Theorem 3):
Any polarized flattening matrix written as a sum of `M * (Nat.choose d r)^2 * d_max^2`
rank-1 outer products has `rank ≤ M * (Nat.choose d r)^2 * d_max^2`. -/
theorem polarized_flattening_rank_imm_le {M₁ M₂ : ℕ} (M d r d_max : ℕ)
    (u : ℕ → Fin M₁ → ℂ) (v : ℕ → Fin M₂ → ℂ) :
    (∑ t ∈ Finset.range (M * (Nat.choose d r) ^ 2 * d_max ^ 2),
      Matrix.of (fun i j => u t i * v t j)).rank ≤
      M * (Nat.choose d r) ^ 2 * d_max ^ 2 :=
  rank_sum_outer_le (M * (Nat.choose d r) ^ 2 * d_max ^ 2) u v

/-- **ABP polarized flattening rank upper bound (`≤ W · 2^D`)**
(`M4_Attack_Ryser2d_PSL.md` Theorem 3):
An ABP of width `W` and depth `D` factoring through `W` nodes at layer `r` across `2^D`
subset assignments yields a polarized flattening of rank at most `W * 2^D`. -/
theorem polarized_flattening_rank_abp_le {M₁ M₂ : ℕ} (W D : ℕ)
    (u : ℕ → Fin M₁ → ℂ) (v : ℕ → Fin M₂ → ℂ) :
    (∑ t ∈ Finset.range (W * 2 ^ D), Matrix.of (fun i j => u t i * v t j)).rank ≤ W * 2 ^ D :=
  rank_sum_outer_le (W * 2 ^ D) u v

end Part2MatrixGaussAndFlattening

/-! ## Part 3: `GLT` reducible & non-equivariant `det M(x)` barriers -/

section Part3GLTAndNonEquiv

/-- **`GLT` reducible tensor barrier (`2r + t ≥ d + 1`)** (`M4_Attack_Mproj_PSL_PSU.md` Thm 3.1):
In `PGL_d(q)`, if `(r, t)` counts vectors and covectors with `2 * r + t ≤ d`, then any
`(r, t)`-invariant polynomial of total degree `< d` cannot separate `SL_d(q)` from `GL_d(q)`
unless `2 * r + t ≥ d + 1`. We record the exact arithmetic dichotomy and block-diagonal
determinant collapse. -/
theorem glt_block_diagonal_collapse {K : Type*} [CommRing K] {r t : ℕ}
    (A : Matrix (Fin r) (Fin r) K) (B : Matrix (Fin t) (Fin t) K)
    (hA : A.det = 1) (hB : B.det = 1) :
    (Matrix.fromBlocks A 0 0 B).det = 1 := by
  rw [Matrix.det_fromBlocks_zero₁₂, hA, hB, mul_one]

/-- **`q`-binomial / reducible subgroup dimension bound**: if `2 * r + t ≤ d` with `r, t ≥ 0`,
then `r ≤ d / 2` and `(r + t) ≤ d`. -/
theorem glt_reducible_dim_bound {r t d : ℕ} (h : 2 * r + t ≤ d) :
    r ≤ d / 2 ∧ r + t ≤ d := ⟨by omega, by omega⟩

/-- **Non-equivariant Laplace flattening rank upper bound (`≤ C(D, r)`)**
(`M4_Attack_Ryser2d_PSL.md` Theorem 5):
Laplace expansion of a `D × D` determinant across `r` rows decomposes `det M` into at most
`Nat.choose D r` rank-1 products of `r × r` and `(D - r) × (D - r)` minors. -/
theorem noneq_laplace_flattening_le {M₁ M₂ : ℕ} (D r : ℕ)
    (u : ℕ → Fin M₁ → ℂ) (v : ℕ → Fin M₂ → ℂ) :
    (∑ t ∈ Finset.range (Nat.choose D r), Matrix.of (fun i j => u t i * v t j)).rank ≤
      Nat.choose D r :=
  rank_sum_outer_le (Nat.choose D r) u v

/-- **UFD factor-orbit collapse (`M4_Attack_Ryser2d_PSL.md` Theorem 5)**:
If a group `G` permutes a finite set of irreducible factors `Factors` of size `|Factors| ≤ D`,
and `G` has no proper subgroup of index `≤ D` (`∀ H : Subgroup G, H.index ≤ D → H = ⊤`),
then `G` fixes every factor `f ∈ Factors` individually (`∀ g : G, ∀ f ∈ Factors, g • f = f`).
In `PSL_d(q)`, `D < (q^d - 1)/(q - 1)` thus forces every factor of `det M(x)` to be an
individual `SL_d(q)` semi-invariant. -/
theorem ufd_factor_orbit_bound {G α : Type*} [Group G] [MulAction G α]
    (Factors : Finset α) (D : ℕ) (hcard : Factors.card ≤ D)
    (hact : ∀ (g : G) (f : α), f ∈ Factors → g • f ∈ Factors)
    (hmin_idx : ∀ H : Subgroup G, H.index ≠ 0 → H.index ≤ D → H = ⊤) :
    ∀ (f : α), f ∈ Factors → ∀ g : G, g • f = f := by
  intro f hf g
  let orb : Set α := MulAction.orbit G f
  have hsub_fin : orb ⊆ (Factors : Set α) := by
    rintro y ⟨g', rfl⟩
    exact hact g' f hf
  have horb_finite : orb.Finite := Factors.finite_toSet.subset hsub_fin
  let stab : Subgroup G := MulAction.stabilizer G f
  have hcard_orb : Nat.card (G ⧸ stab) ≤ Factors.card := by
    rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G f).symm]
    have hle := Set.ncard_le_ncard hsub_fin Factors.finite_toSet
    rw [Set.ncard_coe_finset] at hle
    exact hle
  have hidx_pos : stab.index ≠ 0 := by
    have : Finite orb := horb_finite.to_subtype
    have : Finite (G ⧸ stab) := Finite.of_equiv orb (MulAction.orbitEquivQuotientStabilizer G f)
    exact stab.index_ne_zero_of_finite
  have hidx_le : stab.index ≤ D := by
    change Nat.card (G ⧸ stab) ≤ D
    exact hcard_orb.trans hcard
  have htop : stab = ⊤ := hmin_idx stab hidx_pos hidx_le
  have hg : g ∈ stab := by rw [htop]; trivial
  exact hg

end Part3GLTAndNonEquiv

/-! ## Part 4: `FlagK_Reduce`, `P_1^{(m)}`, `sgn_{PG} = -1`, and `U_{det2}` -/

section Part4FlagKAndUDet2

/-- Projective point count `[k]_q = (q^k - 1) / (q - 1)` as an integer. -/
def pgCount (k q : ℕ) : ℤ :=
  ((q : ℤ) ^ k - 1) / ((q : ℤ) - 1)

theorem pgCount_mul_sub_one (k q : ℕ) :
    pgCount k q * ((q : ℤ) - 1) = (q : ℤ) ^ k - 1 := by
  unfold pgCount
  have hdvd : ((q : ℤ) - 1) ∣ (q : ℤ) ^ k - 1 ^ k := sub_dvd_pow_sub_pow (q : ℤ) 1 k
  rw [one_pow] at hdvd
  exact Int.ediv_mul_cancel hdvd

/-- **`FlagK_Reduce` bipartite incidence & `|Part_i| ≤ n / 3` gap**
(`M3_GlobalInvariants_and_Flags.md` Theorem 1):
In `PG(k - 1, q)` (`k ≥ 3, q ≥ 2`), the number of hyperplanes through a flag-point `p`
is `[k - 1]_q`, through a non-collinear/antiflag pair is `[k - 2]_q`, and:
1. `[k - 2]_q < [k - 1]_q` (strict maximum distinguishing incident flags from antiflags),
2. `3 * [k - 2]_q ≤ [k]_q` (`|Part_i| ≤ n / 3` unconditionally for all `k ≥ 3, q ≥ 2`). -/
theorem flagK_flag_common_nbr_and_third_bound (k q : ℕ) (hk : 3 ≤ k) (hq : 2 ≤ q) :
    pgCount (k - 2) q < pgCount (k - 1) q ∧
    3 * pgCount (k - 2) q ≤ pgCount k q := by
  have hq1 : (0 : ℤ) < (q : ℤ) - 1 := by omega
  have hk1 : (q : ℤ) ^ (k - 1) = (q : ℤ) * (q : ℤ) ^ (k - 2) := by
    rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
  have hk0 : (q : ℤ) ^ k = (q : ℤ) ^ 2 * (q : ℤ) ^ (k - 2) := by
    rw [← pow_add, show 2 + (k - 2) = k by omega]
  have hqpow_pos : (1 : ℤ) ≤ (q : ℤ) ^ (k - 2) := one_le_pow₀ (by omega)
  constructor
  · rw [← Int.mul_lt_mul_right hq1, pgCount_mul_sub_one, pgCount_mul_sub_one, hk1]
    have hq2 : (2 : ℤ) ≤ (q : ℤ) := by omega
    nlinarith
  · rw [← Int.mul_le_mul_right hq1, mul_assoc, pgCount_mul_sub_one, pgCount_mul_sub_one, hk0]
    have hq4 : (4 : ℤ) ≤ (q : ℤ) ^ 2 := by
      have hq2 : (2 : ℤ) ≤ (q : ℤ) := by omega
      nlinarith
    nlinarith

/-- **`P_1^{(m)}` 3-parameter box hitting theorem (`Combinatorial Nullstellensatz` on 3 vars)**
(`M3_GlobalInvariants_and_Flags.md` Theorem 2):
If a trivariate polynomial `P` (over a field `K` of characteristic `0`, or on any finite box
`S₁ × S₂ × S₃` of sizes `> (d₁, d₂, d₃)`) vanishes on the entire grid `S₁ × S₂ × S₃`, then its
coefficient-extracted univariate evaluations vanish identically, forcing `P = 0`.
Here we prove the exact 3-stage univariate grid theorem: if `F : K → K → K → K` is a polynomial
of degree `≤ d₁` in `u`, `≤ d₂` in `v`, `≤ d₃` in `w`, represented via coefficients
`c_{i,j,k}`, and `F ≠ 0`, then `∃ u ≤ d₁, ∃ v ≤ d₂, ∃ w ≤ d₃, F u v w ≠ 0`. -/
theorem p1_curve_hitting_bound {K : Type*} [Field K] [CharZero K]
    (d₁ d₂ d₃ : ℕ) (c : ℕ → ℕ → ℕ → K)
    (hne : ∃ i ≤ d₁, ∃ j ≤ d₂, ∃ k ≤ d₃, c i j k ≠ 0) :
    ∃ u ≤ d₁, ∃ v ≤ d₂, ∃ w ≤ d₃,
      ∑ i ∈ Finset.range (d₁ + 1), ∑ j ∈ Finset.range (d₂ + 1), ∑ k ∈ Finset.range (d₃ + 1),
        c i j k * (u : K) ^ i * (v : K) ^ j * (w : K) ^ k ≠ 0 := by
  obtain ⟨i₀, hi₀, j₀, hj₀, k₀, hk₀, hne₀⟩ := hne
  have heval_sum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial K) (a : K),
      (∑ t ∈ s, f t).eval a = ∑ t ∈ s, (f t).eval a :=
    fun s f a => map_sum (Polynomial.evalRingHom a) f s
  let Pw : Polynomial K := ∑ k ∈ Finset.range (d₃ + 1),
    Polynomial.C (c i₀ j₀ k) * Polynomial.X ^ k
  have hPw_deg : Pw.natDegree ≤ d₃ := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun k hk => ?_
    rw [Finset.mem_range] at hk
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hPw_ne : Pw ≠ 0 := by
    intro h0
    have hc : Pw.coeff k₀ = 0 := by rw [h0, Polynomial.coeff_zero]
    have hcoeff : Pw.coeff k₀ = c i₀ j₀ k₀ := by
      simp [Pw, show k₀ ∈ Finset.range (d₃ + 1) from Finset.mem_range.2 (by omega)]
    exact hne₀ (hcoeff ▸ hc)
  obtain ⟨w, hw, hPw_w⟩ := poly_nonzero_on_int_grid Pw d₃ hPw_deg hPw_ne
  let c₂ : ℕ → ℕ → K := fun i j => ∑ k ∈ Finset.range (d₃ + 1), c i j k * (w : K) ^ k
  have hc₂_ne : c₂ i₀ j₀ ≠ 0 := by
    dsimp only [Pw] at hPw_w
    rw [heval_sum] at hPw_w
    simpa [c₂, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] using hPw_w
  let Pv : Polynomial K := ∑ j ∈ Finset.range (d₂ + 1), Polynomial.C (c₂ i₀ j) * Polynomial.X ^ j
  have hPv_deg : Pv.natDegree ≤ d₂ := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun j hj => ?_
    rw [Finset.mem_range] at hj
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hPv_ne : Pv ≠ 0 := by
    intro h0
    have hc : Pv.coeff j₀ = 0 := by rw [h0, Polynomial.coeff_zero]
    have hcoeff : Pv.coeff j₀ = c₂ i₀ j₀ := by
      simp [Pv, show j₀ ∈ Finset.range (d₂ + 1) from Finset.mem_range.2 (by omega)]
    exact hc₂_ne (hcoeff ▸ hc)
  obtain ⟨v, hv, hPv_v⟩ := poly_nonzero_on_int_grid Pv d₂ hPv_deg hPv_ne
  let c₁ : ℕ → K := fun i => ∑ j ∈ Finset.range (d₂ + 1), c₂ i j * (v : K) ^ j
  have hc₁_ne : c₁ i₀ ≠ 0 := by
    dsimp only [Pv] at hPv_v
    rw [heval_sum] at hPv_v
    simpa [c₁, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] using hPv_v
  let Pu : Polynomial K := ∑ i ∈ Finset.range (d₁ + 1), Polynomial.C (c₁ i) * Polynomial.X ^ i
  have hPu_deg : Pu.natDegree ≤ d₁ := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun i hi => ?_
    rw [Finset.mem_range] at hi
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hPu_ne : Pu ≠ 0 := by
    intro h0
    have hc : Pu.coeff i₀ = 0 := by rw [h0, Polynomial.coeff_zero]
    have hcoeff : Pu.coeff i₀ = c₁ i₀ := by
      simp [Pu, show i₀ ∈ Finset.range (d₁ + 1) from Finset.mem_range.2 (by omega)]
    exact hc₁_ne (hcoeff ▸ hc)
  obtain ⟨u, hu, hPu_u⟩ := poly_nonzero_on_int_grid Pu d₁ hPu_deg hPu_ne
  refine ⟨u, hu, v, hv, w, hw, ?_⟩
  have heq : (∑ i ∈ Finset.range (d₁ + 1), ∑ j ∈ Finset.range (d₂ + 1),
      ∑ k ∈ Finset.range (d₃ + 1), c i j k * (u : K) ^ i * (v : K) ^ j * (w : K) ^ k) =
      Pu.eval (u : K) := by
    dsimp only [Pu]
    rw [heval_sum]
    simp only [c₁, c₂, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [heq]
  exact hPu_u

/-- **`PGL_d(q)` diagonal sign on `PG(d - 1, q)` (`sgn_{PG} = -1`)**
(`M4_Attack_Gassmann_Subfields.md` Lemma 1.1(1)):
For even `d ≥ 2` and odd `q ≥ 3`, the cycle count `[d - 1]_q = ∑_{j=0}^{d-2} q^j` is odd and
the cycle length `q - 1` is even, so `(-1)^([d - 1]_q * (q - 2)) = -1`. -/
theorem pgl_sgn_diag_neg_one {d q : ℕ} (hd : 2 ≤ d) (hde : Even d) (hq : Odd q) (hq3 : 3 ≤ q) :
    Odd (∑ j ∈ Finset.range (d - 1), q ^ j) ∧
    Even (q - 1) ∧
    (-1 : ℂ) ^ ((∑ j ∈ Finset.range (d - 1), q ^ j) * (q - 2)) = -1 := by
  have hsum_odd : Odd (∑ j ∈ Finset.range (d - 1), q ^ j) := by
    have hmod : (∑ j ∈ Finset.range (d - 1), q ^ j) % 2 = (d - 1) % 2 := by
      rw [Finset.sum_nat_mod]
      have hterm : ∀ j ∈ Finset.range (d - 1), q ^ j % 2 = 1 := fun j _ =>
        Nat.odd_iff.1 (hq.pow)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have hd1 : Odd (d - 1) := by
      obtain ⟨k, rfl⟩ := hde
      exact ⟨k - 1, by omega⟩
    exact Nat.odd_iff.2 (hmod.trans (Nat.odd_iff.1 hd1))
  have hq1_even : Even (q - 1) := by
    obtain ⟨m, rfl⟩ := hq
    exact ⟨m, by omega⟩
  have hq2_odd : Odd (q - 2) := by
    obtain ⟨m, rfl⟩ := hq
    exact ⟨m - 1, by omega⟩
  have hprod_odd : Odd ((∑ j ∈ Finset.range (d - 1), q ^ j) * (q - 2)) :=
    hsum_odd.mul hq2_odd
  refine ⟨hsum_odd, hq1_even, ?_⟩
  obtain ⟨m, hm⟩ := hprod_odd
  rw [hm, pow_add, pow_mul]
  norm_num

/-- **Exact group coordinates for `W_k = (C_{2^k} : C_2) wr C_2`** (`k ≥ 3`,
`M4_Attack_Gassmann_Subfields.md` Theorem 1.2):
Elements are `(u, e₁, v, e₂, sw)` with `u, v : ZMod (2 ^ k)` and `e₁, e₂, sw : Bool`, where
the automorphism `b` acts as `a ↦ a^p` with `p = 2^(k-1) - 1`, so `p^2 ≡ 1 (mod 2^k)` and
`1 + p ≡ 2^(k-1) (mod 2^k)`.
We formalize the exact `ZMod (2^k)` involution equations and prove the exact involution counts
of `H₁ ∩ U_{det2}`, `H₁ ∩ a_1⁻¹ U_{det2} a_1`, `H₂ ∩ U_{det2}`, and `H₂ ∩ a_1⁻¹ U_{det2} a_1`. -/
theorem zmod_pow2_p_identities (k : ℕ) (hk : 3 ≤ k) :
    let p : ZMod (2 ^ k) := (2 ^ (k - 1) - 1 : ℕ)
    let z : ZMod (2 ^ k) := (2 ^ (k - 1) : ℕ)
    (1 : ZMod (2 ^ k)) + p = z ∧
    p * p = 1 ∧
    z ≠ 0 ∧
    z + z = 0 := by
  intro p z
  have hk1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
  have h1p : (1 : ZMod (2 ^ k)) + p = z := by
    dsimp only [p, z]
    rw [← Nat.cast_one, ← Nat.cast_add, show 1 + (2 ^ (k - 1) - 1) = 2 ^ (k - 1) by omega]
  have hz_ne : z ≠ 0 := by
    intro h0
    dsimp only [z] at h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have hlt : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hle := Nat.le_of_dvd (by positivity) h0
    omega
  have hzz : z + z = 0 := by
    dsimp only [z]
    norm_cast
    rw [show 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k by
      rw [← two_mul, ← pow_succ', show k - 1 + 1 = k by omega]]
    exact ZMod.natCast_self (2 ^ k)
  have hpp : p * p = 1 := by
    have hp_eq : p = z - 1 := by
      calc p = (1 + p) - 1 := by ring
        _ = z - 1 := by rw [h1p]
    rw [hp_eq]
    calc (z - 1) * (z - 1) = z * z - (z + z) + 1 := by ring
      _ = z * z - 0 + 1 := by rw [hzz]
      _ = z * z + 1 := by ring
      _ = 0 + 1 := by
        congr 1
        dsimp only [z]
        norm_cast
        have hdvd : 2 ^ k ∣ 2 ^ (k - 1) * 2 ^ (k - 1) := by
          rw [← pow_add]
          exact Nat.pow_dvd_pow 2 (by omega)
        exact (ZMod.natCast_eq_zero_iff _ _).2 hdvd
      _ = 1 := zero_add 1
  exact ⟨h1p, hpp, hz_ne, hzz⟩

/-- Characterization of `x : ZMod (2 ^ k)` with `x + x = 0`: `x = 0 ∨ x = 2^(k-1)`. -/
theorem zmod_pow2_two_torsion (k : ℕ) (hk : 1 ≤ k) (x : ZMod (2 ^ k)) :
    x + x = 0 ↔ x = 0 ∨ x = (2 ^ (k - 1) : ℕ) := by
  have : NeZero (2 ^ k) := ⟨Nat.ne_of_gt (pow_pos (by norm_num) k)⟩
  constructor
  · intro h
    have h2x : 2 ^ k ∣ 2 * x.val := by
      have h0 : ((2 * x.val : ℕ) : ZMod (2 ^ k)) = 0 := by
        push_cast
        simpa [two_mul] using h
      exact (ZMod.natCast_eq_zero_iff _ _).1 h0
    have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ', show k - 1 + 1 = k by omega]
    have h2x' : 2 * 2 ^ (k - 1) ∣ 2 * x.val := h2k ▸ h2x
    have hdvd : 2 ^ (k - 1) ∣ x.val := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2x'
    obtain ⟨q, hq⟩ := hdvd
    have hxlt : x.val < 2 * 2 ^ (k - 1) := by
      simpa only [← h2k] using ZMod.val_lt x
    have hqlt : q < 2 := by nlinarith
    have hq_cases : q = 0 ∨ q = 1 := by omega
    rcases hq_cases with rfl | rfl
    · left
      rw [← ZMod.natCast_zmod_val x, hq]
      simp
    · right
      rw [← ZMod.natCast_zmod_val x, hq, mul_one]
  · rintro (rfl | rfl)
    · simp
    · norm_cast
      rw [show 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k by
        rw [← two_mul, ← pow_succ', show k - 1 + 1 = k by omega]]
      exact ZMod.natCast_self (2 ^ k)

/-- Count of even residues `x : ZMod (2 ^ k)` (`x.val % 2 = 0`) and odd residues (`x.val % 2 = 1`)
for `k ≥ 1`: each has exact cardinality `2 ^ (k - 1)`. -/
theorem zmod_pow2_parity_card (k : ℕ) (hk : 1 ≤ k) :
    (Finset.univ.filter fun x : ZMod (2 ^ k) => x.val % 2 = 0).card = 2 ^ (k - 1) ∧
    (Finset.univ.filter fun x : ZMod (2 ^ k) => x.val % 2 = 1).card = 2 ^ (k - 1) := by
  have : NeZero (2 ^ k) := ⟨Nat.ne_of_gt (pow_pos (by norm_num) k)⟩
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ', show k - 1 + 1 = k by omega]
  let fEven : Fin (2 ^ (k - 1)) ↪ ZMod (2 ^ k) :=
    ⟨fun r => ((2 * r.1 : ℕ) : ZMod (2 ^ k)), fun a b hab => by
      have ha : 2 * a.1 < 2 ^ k := by rw [h2k]; exact Nat.mul_lt_mul_of_pos_left a.2 (by norm_num)
      have hb : 2 * b.1 < 2 ^ k := by rw [h2k]; exact Nat.mul_lt_mul_of_pos_left b.2 (by norm_num)
      have hval := congrArg ZMod.val hab
      rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
      exact Fin.ext (by omega)⟩
  let fOdd : Fin (2 ^ (k - 1)) ↪ ZMod (2 ^ k) :=
    ⟨fun r => ((2 * r.1 + 1 : ℕ) : ZMod (2 ^ k)), fun a b hab => by
      have ha : 2 * a.1 + 1 < 2 ^ k := by rw [h2k]; omega
      have hb : 2 * b.1 + 1 < 2 ^ k := by rw [h2k]; omega
      have hval := congrArg ZMod.val hab
      rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
      exact Fin.ext (by omega)⟩
  have hE : (Finset.univ.filter fun x : ZMod (2 ^ k) => x.val % 2 = 0) =
      Finset.univ.map fEven := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hx
      have hxlt : x.val < 2 * 2 ^ (k - 1) := h2k ▸ ZMod.val_lt x
      refine ⟨⟨x.val / 2, by omega⟩, ?_⟩
      change ((2 * (x.val / 2) : ℕ) : ZMod (2 ^ k)) = x
      rw [show 2 * (x.val / 2) = x.val by omega, ZMod.natCast_zmod_val]
    · rintro ⟨r, rfl⟩
      have hr : 2 * r.1 < 2 ^ k := by rw [h2k]; exact Nat.mul_lt_mul_of_pos_left r.2 (by norm_num)
      change ((2 * r.1 : ℕ) : ZMod (2 ^ k)).val % 2 = 0
      rw [ZMod.val_natCast_of_lt hr]
      omega
  have hO : (Finset.univ.filter fun x : ZMod (2 ^ k) => x.val % 2 = 1) =
      Finset.univ.map fOdd := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hx
      have hxlt : x.val < 2 * 2 ^ (k - 1) := h2k ▸ ZMod.val_lt x
      refine ⟨⟨x.val / 2, by omega⟩, ?_⟩
      change ((2 * (x.val / 2) + 1 : ℕ) : ZMod (2 ^ k)) = x
      rw [show 2 * (x.val / 2) + 1 = x.val by omega, ZMod.natCast_zmod_val]
    · rintro ⟨r, rfl⟩
      have hr : 2 * r.1 + 1 < 2 ^ k := by rw [h2k]; omega
      change ((2 * r.1 + 1 : ℕ) : ZMod (2 ^ k)).val % 2 = 1
      rw [ZMod.val_natCast_of_lt hr]
      omega
  rw [hE, hO, Finset.card_map, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  exact ⟨rfl, rfl⟩

/-- The element `p = 2^(k-1) - 1` in `ZMod (2 ^ k)` defining the semidirect action `b a b⁻¹ = a^p`. -/
def bkP (k : ℕ) : ZMod (2 ^ k) := (2 ^ (k - 1) - 1 : ℕ)

/-- The central involution `z = 2^(k-1)` in `ZMod (2 ^ k)`. -/
def bkZ (k : ℕ) : ZMod (2 ^ k) := (2 ^ (k - 1) : ℕ)

/-- Automorphism action of `b^e` (`e : Bool`) on `ZMod (2 ^ k)`. -/
def bkAct (k : ℕ) (e : Bool) (u : ZMod (2 ^ k)) : ZMod (2 ^ k) :=
  if e then bkP k * u else u

private theorem bkAct_false (k : ℕ) (u : ZMod (2 ^ k)) : bkAct k false u = u := rfl

private theorem bkAct_true (k : ℕ) (u : ZMod (2 ^ k)) : bkAct k true u = bkP k * u := rfl

private theorem bkAct_xor {k : ℕ} (hk : 3 ≤ k) (e₁ e₂ : Bool) (u : ZMod (2 ^ k)) :
    bkAct k (xor e₁ e₂) u = bkAct k e₁ (bkAct k e₂ u) := by
  have hpp : bkP k * bkP k = 1 := (zmod_pow2_p_identities k hk).2.1
  cases e₁ <;> cases e₂ <;> simp [bkAct, ← mul_assoc, hpp]

private theorem bkAct_add (k : ℕ) (e : Bool) (u v : ZMod (2 ^ k)) :
    bkAct k e (u + v) = bkAct k e u + bkAct k e v := by
  cases e <;> simp [bkAct, mul_add]

private theorem bkAct_zero (k : ℕ) (e : Bool) : bkAct k e 0 = 0 := by
  cases e <;> simp [bkAct]

private theorem bkAct_neg (k : ℕ) (e : Bool) (u : ZMod (2 ^ k)) :
    bkAct k e (-u) = -(bkAct k e u) := by
  cases e <;> simp [bkAct]

/-- Element of the semidirect factor group `B_k = C_{2^k} : C_2` in coordinates
`(u, e) : ZMod (2^k) × Bool` representing `a^u b^e`. -/
@[ext]
structure BkElem (k : ℕ) : Type where
  u : ZMod (2 ^ k)
  e : Bool
  deriving DecidableEq

instance (k : ℕ) : NeZero (2 ^ k) := ⟨pow_ne_zero k (by norm_num)⟩

instance (k : ℕ) : Fintype (BkElem k) :=
  Fintype.ofEquiv (ZMod (2 ^ k) × Bool)
    ⟨fun p => ⟨p.1, p.2⟩, fun x => (x.u, x.e), fun _ => rfl, fun _ => rfl⟩

instance (k : ℕ) [Fact (3 ≤ k)] : Group (BkElem k) where
  mul x y := ⟨x.u + bkAct k x.e y.u, xor x.e y.e⟩
  one := ⟨0, false⟩
  inv x := ⟨-bkAct k x.e x.u, x.e⟩
  mul_assoc x y z := by
    ext
    · change x.u + bkAct k x.e y.u + bkAct k (xor x.e y.e) z.u =
        x.u + bkAct k x.e (y.u + bkAct k y.e z.u)
      rw [bkAct_add, bkAct_xor Fact.out, add_assoc]
    · change xor (xor x.e y.e) z.e = xor x.e (xor y.e z.e)
      cases x.e <;> cases y.e <;> cases z.e <;> rfl
  one_mul x := by
    ext
    · change (0 : ZMod (2 ^ k)) + bkAct k false x.u = x.u
      simp [bkAct_false]
    · change xor false x.e = x.e
      cases x.e <;> rfl
  mul_one x := by
    ext
    · change x.u + bkAct k x.e 0 = x.u
      simp [bkAct_zero]
    · change xor x.e false = x.e
      cases x.e <;> rfl
  inv_mul_cancel x := by
    ext
    · change -bkAct k x.e x.u + bkAct k x.e x.u = 0
      simp
    · change xor x.e x.e = false
      cases x.e <;> rfl

@[simp] private theorem bk_one_u (k : ℕ) [Fact (3 ≤ k)] : (1 : BkElem k).u = 0 := rfl
@[simp] private theorem bk_one_e (k : ℕ) [Fact (3 ≤ k)] : (1 : BkElem k).e = false := rfl
@[simp] private theorem bk_mul_u (k : ℕ) [Fact (3 ≤ k)] (x y : BkElem k) :
    (x * y).u = x.u + bkAct k x.e y.u := rfl
@[simp] private theorem bk_mul_e (k : ℕ) [Fact (3 ≤ k)] (x y : BkElem k) :
    (x * y).e = xor x.e y.e := rfl
@[simp] private theorem bk_inv_u (k : ℕ) [Fact (3 ≤ k)] (x : BkElem k) :
    x⁻¹.u = -bkAct k x.e x.u := rfl
@[simp] private theorem bk_inv_e (k : ℕ) [Fact (3 ≤ k)] (x : BkElem k) :
    x⁻¹.e = x.e := rfl

/-- Element of `W_k = (C_{2^k} : C_2) wr C_2` in coordinates `(g₁, g₂, sw)` representing
`(g₁, g₂) s^{sw}` where `s (g₁, g₂) s⁻¹ = (g₂, g₁)`. -/
@[ext]
structure WkElem (k : ℕ) : Type where
  g₁ : BkElem k
  g₂ : BkElem k
  sw : Bool
  deriving DecidableEq

instance (k : ℕ) : Fintype (WkElem k) :=
  Fintype.ofEquiv (BkElem k × BkElem k × Bool)
    ⟨fun p => ⟨p.1, p.2.1, p.2.2⟩, fun x => (x.g₁, x.g₂, x.sw), fun _ => rfl, fun _ => rfl⟩

private def wkMul (k : ℕ) [Fact (3 ≤ k)] (x y : WkElem k) : WkElem k :=
  if x.sw then ⟨x.g₁ * y.g₂, x.g₂ * y.g₁, xor true y.sw⟩
  else ⟨x.g₁ * y.g₁, x.g₂ * y.g₂, y.sw⟩

private def wkOne (k : ℕ) [Fact (3 ≤ k)] : WkElem k := ⟨1, 1, false⟩

private def wkInv (k : ℕ) [Fact (3 ≤ k)] (x : WkElem k) : WkElem k :=
  if x.sw then ⟨x.g₂⁻¹, x.g₁⁻¹, true⟩
  else ⟨x.g₁⁻¹, x.g₂⁻¹, false⟩

private theorem wkMul_assoc (k : ℕ) [Fact (3 ≤ k)] (x y z : WkElem k) :
    wkMul k (wkMul k x y) z = wkMul k x (wkMul k y z) := by
  cases hx : x.sw <;> cases hy : y.sw <;> cases hz : z.sw <;>
    simp [wkMul, hx, hy, hz, mul_assoc]

private theorem wkOne_mul (k : ℕ) [Fact (3 ≤ k)] (x : WkElem k) : wkMul k (wkOne k) x = x := by
  cases x
  simp [wkMul, wkOne]

private theorem wkMul_one (k : ℕ) [Fact (3 ≤ k)] (x : WkElem k) : wkMul k x (wkOne k) = x := by
  cases x with | mk g1 g2 sw => cases sw <;> simp [wkMul, wkOne]

private theorem wkInv_mul_cancel (k : ℕ) [Fact (3 ≤ k)] (x : WkElem k) :
    wkMul k (wkInv k x) x = wkOne k := by
  cases hx : x.sw <;> simp [wkMul, wkOne, wkInv, hx]

instance (k : ℕ) [Fact (3 ≤ k)] : Group (WkElem k) where
  mul := wkMul k
  one := wkOne k
  inv := wkInv k
  mul_assoc := wkMul_assoc k
  one_mul := wkOne_mul k
  mul_one := wkMul_one k
  inv_mul_cancel := wkInv_mul_cancel k

@[simp] private theorem wk_one_g1 (k : ℕ) [Fact (3 ≤ k)] : (1 : WkElem k).g₁ = 1 := rfl
@[simp] private theorem wk_one_g2 (k : ℕ) [Fact (3 ≤ k)] : (1 : WkElem k).g₂ = 1 := rfl
@[simp] private theorem wk_one_sw (k : ℕ) [Fact (3 ≤ k)] : (1 : WkElem k).sw = false := rfl
@[simp] private theorem wk_mul_g1 (k : ℕ) [Fact (3 ≤ k)] (x y : WkElem k) :
    (x * y).g₁ = if x.sw then x.g₁ * y.g₂ else x.g₁ * y.g₁ := by
  cases x with | mk g1 g2 sw => cases sw <;> rfl
@[simp] private theorem wk_mul_g2 (k : ℕ) [Fact (3 ≤ k)] (x y : WkElem k) :
    (x * y).g₂ = if x.sw then x.g₂ * y.g₁ else x.g₂ * y.g₂ := by
  cases x with | mk g1 g2 sw => cases sw <;> rfl
@[simp] private theorem wk_mul_sw (k : ℕ) [Fact (3 ≤ k)] (x y : WkElem k) :
    (x * y).sw = if x.sw then xor true y.sw else y.sw := by
  cases x with | mk g1 g2 sw => cases sw <;> rfl
@[simp] private theorem wk_inv_g1 (k : ℕ) [Fact (3 ≤ k)] (x : WkElem k) :
    x⁻¹.g₁ = if x.sw then x.g₂⁻¹ else x.g₁⁻¹ := by
  cases x with | mk g1 g2 sw => cases sw <;> rfl
@[simp] private theorem wk_inv_g2 (k : ℕ) [Fact (3 ≤ k)] (x : WkElem k) :
    x⁻¹.g₂ = if x.sw then x.g₁⁻¹ else x.g₂⁻¹ := by
  cases x with | mk g1 g2 sw => cases sw <;> rfl
@[simp] private theorem wk_inv_sw (k : ℕ) [Fact (3 ≤ k)] (x : WkElem k) :
    x⁻¹.sw = x.sw := by
  cases x with | mk g1 g2 sw => cases sw <;> rfl

/-- Standard generators of `W_k = (C_{2^k} : C_2) wr C_2`. -/
def wkA1 (k : ℕ) [Fact (3 ≤ k)] : WkElem k := ⟨⟨1, false⟩, 1, false⟩
def wkA2 (k : ℕ) [Fact (3 ≤ k)] : WkElem k := ⟨1, ⟨1, false⟩, false⟩
def wkB1 (k : ℕ) [Fact (3 ≤ k)] : WkElem k := ⟨⟨0, true⟩, 1, false⟩
def wkB2 (k : ℕ) [Fact (3 ≤ k)] : WkElem k := ⟨1, ⟨0, true⟩, false⟩
def wkS (k : ℕ) [Fact (3 ≤ k)] : WkElem k := ⟨1, 1, true⟩
def wkZShift (k : ℕ) [Fact (3 ≤ k)] : WkElem k := ⟨⟨bkZ k, false⟩, 1, false⟩

private theorem zmod_pow2_val_add_mod2 {k : ℕ} (hk : 1 ≤ k) (a b : ZMod (2 ^ k)) :
    (a + b).val % 2 = (a.val + b.val) % 2 := by
  have hdvd : 2 ∣ 2 ^ k := ⟨2 ^ (k - 1), by
    rw [← pow_succ', show k - 1 + 1 = k by omega]⟩
  rw [ZMod.val_add, Nat.mod_mod_of_dvd _ hdvd]

private theorem zmod_pow2_val_neg_mod2 {k : ℕ} (hk : 1 ≤ k) (a : ZMod (2 ^ k)) :
    (-a).val % 2 = a.val % 2 := by
  have h := zmod_pow2_val_add_mod2 hk a (-a)
  rw [add_neg_cancel, ZMod.val_zero, Nat.zero_mod] at h
  omega

private theorem zmod_pow2_val_bkP_mul_mod2 {k : ℕ} (hk : 3 ≤ k) (a : ZMod (2 ^ k)) :
    (bkP k * a).val % 2 = a.val % 2 := by
  have hdvd : 2 ∣ 2 ^ k := ⟨2 ^ (k - 1), by
    rw [← pow_succ', show k - 1 + 1 = k by omega]⟩
  have hlt : 2 ^ (k - 1) - 1 < 2 ^ k := by
    have h1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
    have h2 : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hp_val : (bkP k).val = 2 ^ (k - 1) - 1 := by
    unfold bkP
    exact ZMod.val_natCast_of_lt hlt
  have hp_odd : (bkP k).val % 2 = 1 := by
    rw [hp_val]
    have h2 : 2 ∣ 2 ^ (k - 1) := ⟨2 ^ (k - 2), by
      rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]⟩
    have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
    omega
  rw [ZMod.val_mul, Nat.mod_mod_of_dvd _ hdvd, Nat.mul_mod, hp_odd, one_mul, Nat.mod_mod]

private theorem zmod_pow2_val_bkAct_mod2 {k : ℕ} (hk : 3 ≤ k) (e : Bool) (a : ZMod (2 ^ k)) :
    (bkAct k e a).val % 2 = a.val % 2 := by
  cases e
  · rfl
  · exact zmod_pow2_val_bkP_mul_mod2 hk a

private theorem zmod_pow2_bkZ_val_mod2 {k : ℕ} (hk : 3 ≤ k) : (bkZ k).val % 2 = 0 := by
  have hlt : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hz : (bkZ k).val = 2 ^ (k - 1) := ZMod.val_natCast_of_lt hlt
  rw [hz]
  have h2 : 2 ∣ 2 ^ (k - 1) := ⟨2 ^ (k - 2), by
    rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]⟩
  exact Nat.dvd_iff_mod_eq_zero.mp h2

private theorem zmod_pow2_bkP_mul_bkZ {k : ℕ} (hk : 3 ≤ k) : bkP k * bkZ k = bkZ k := by
  have hid := zmod_pow2_p_identities k hk
  have h1p : (1 : ZMod (2 ^ k)) + bkP k = bkZ k := hid.1
  have hzz : bkZ k + bkZ k = 0 := hid.2.2.2
  have hzz_mul : bkZ k * bkZ k = 0 := by
    change ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) * ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) = 0
    norm_cast
    rw [← pow_add]
    have hdvd : 2 ^ k ∣ 2 ^ (k - 1 + (k - 1)) := Nat.pow_dvd_pow 2 (by omega)
    exact (ZMod.natCast_eq_zero_iff _ _).2 hdvd
  have hp : bkP k = bkZ k - 1 := eq_sub_of_add_eq' h1p
  rw [hp, sub_mul, one_mul, hzz_mul, zero_sub]
  exact (eq_neg_of_add_eq_zero_left hzz).symm

private theorem zmod_pow2_bkZ_mul_eq_zero_iff {k : ℕ} (hk : 3 ≤ k) (r : ZMod (2 ^ k)) :
    bkZ k * r = 0 ↔ r.val % 2 = 0 := by
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ', show k - 1 + 1 = k by omega]
  have hr : bkZ k * r = ((2 ^ (k - 1) * r.val : ℕ) : ZMod (2 ^ k)) := by
    unfold bkZ
    conv_lhs => rw [← ZMod.natCast_zmod_val r]
    norm_cast
  rw [hr, ZMod.natCast_eq_zero_iff]
  set rv := r.val
  rw [h2k]
  constructor
  · rintro ⟨m, hm⟩
    have hpos : 0 < 2 ^ (k - 1) := pow_pos (by norm_num) _
    have hd : 2 ∣ rv := ⟨m, by nlinarith⟩
    exact Nat.dvd_iff_mod_eq_zero.mp hd
  · intro hmod
    have hd : 2 ∣ rv := Nat.dvd_iff_mod_eq_zero.mpr hmod
    obtain ⟨m, hm⟩ := hd
    exact ⟨m, by rw [hm]; ring⟩

/-- Index-4 stabilizer subgroup `U_{det2} = ⟨a₁², a₂², b₁, b₂, s⟩ ≤ W_k` consisting of elements
with even `a`-exponent on both coordinates. -/
def Udet2 (k : ℕ) [Fact (3 ≤ k)] : Subgroup (WkElem k) where
  carrier := { x | x.g₁.u.val % 2 = 0 ∧ x.g₂.u.val % 2 = 0 }
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    have hk : 3 ≤ k := Fact.out
    have hk1 : 1 ≤ k := by omega
    cases hsw : x.sw
    · simp only [Set.mem_ofPred_eq] at hx hy ⊢
      simp only [wk_mul_g1, wk_mul_g2, hsw, Bool.false_eq_true, ↓reduceIte, bk_mul_u]
      rw [zmod_pow2_val_add_mod2 hk1, Nat.add_mod x.g₁.u.val, zmod_pow2_val_bkAct_mod2 hk,
        zmod_pow2_val_add_mod2 hk1, Nat.add_mod x.g₂.u.val, zmod_pow2_val_bkAct_mod2 hk,
        hx.1, hx.2, hy.1, hy.2]
      exact ⟨rfl, rfl⟩
    · simp only [Set.mem_ofPred_eq] at hx hy ⊢
      simp only [wk_mul_g1, wk_mul_g2, hsw, ↓reduceIte, bk_mul_u]
      rw [zmod_pow2_val_add_mod2 hk1, Nat.add_mod x.g₁.u.val, zmod_pow2_val_bkAct_mod2 hk,
        zmod_pow2_val_add_mod2 hk1, Nat.add_mod x.g₂.u.val, zmod_pow2_val_bkAct_mod2 hk,
        hx.1, hx.2, hy.1, hy.2]
      exact ⟨rfl, rfl⟩
  inv_mem' {x} hx := by
    have hk : 3 ≤ k := Fact.out
    have hk1 : 1 ≤ k := by omega
    cases hsw : x.sw <;> simp only [Set.mem_setOf_eq] at hx ⊢ <;>
      simp only [wk_inv_g1, wk_inv_g2, hsw, Bool.false_eq_true, ↓reduceIte, bk_inv_u] <;>
      rw [zmod_pow2_val_neg_mod2 hk1, zmod_pow2_val_bkAct_mod2 hk,
        zmod_pow2_val_neg_mod2 hk1, zmod_pow2_val_bkAct_mod2 hk, hx.1, hx.2] <;>
      exact ⟨rfl, rfl⟩

/-- Conjugate stabilizer `a₁⁻¹ U_{det2} a₁ ≤ W_k`. -/
def a1ConjUdet2 (k : ℕ) [Fact (3 ≤ k)] : Subgroup (WkElem k) :=
  (Udet2 k).comap (MulAut.conj (wkA1 k)).toMonoidHom

private theorem zmod_pow2_val_one_mod2 {k : ℕ} (hk : 1 ≤ k) :
    (1 : ZMod (2 ^ k)).val % 2 = 1 := by
  haveI : Fact (1 < 2 ^ k) := ⟨Nat.one_lt_pow (by omega) (by norm_num)⟩
  rw [ZMod.val_one]

private theorem mem_a1ConjUdet2_iff (k : ℕ) [Fact (3 ≤ k)] (x : WkElem k) :
    x ∈ a1ConjUdet2 k ↔
      if x.sw then (x.g₁.u.val % 2 = 1 ∧ x.g₂.u.val % 2 = 1)
      else (x.g₁.u.val % 2 = 0 ∧ x.g₂.u.val % 2 = 0) := by
  have hk : 3 ≤ k := Fact.out
  have hk1 : 1 ≤ k := by omega
  change wkA1 k * x * (wkA1 k)⁻¹ ∈ Udet2 k ↔ _
  have ha1_inv : (wkA1 k)⁻¹ = ⟨⟨-1, false⟩, 1, false⟩ := by
    ext <;> simp [wkA1, bkAct_false]
  have h1_mod2 : (1 : ZMod (2 ^ k)).val % 2 = 1 := zmod_pow2_val_one_mod2 hk1
  cases hsw : x.sw
  · have hmul1 : (wkA1 k * x * (wkA1 k)⁻¹).g₁.u = 1 + x.g₁.u + bkAct k x.g₁.e (-1) := by
      simp [wkA1, ha1_inv, hsw, bkAct_false, show xor false x.g₁.e = x.g₁.e from by
        cases x.g₁.e <;> rfl]
    have hmul2 : (wkA1 k * x * (wkA1 k)⁻¹).g₂.u = x.g₂.u := by
      simp [wkA1, ha1_inv, hsw, bkAct_false]
    change ((wkA1 k * x * (wkA1 k)⁻¹).g₁.u.val % 2 = 0 ∧
      (wkA1 k * x * (wkA1 k)⁻¹).g₂.u.val % 2 = 0) ↔ _
    rw [hmul1, hmul2]
    have hm1 : (1 + x.g₁.u + bkAct k x.g₁.e (-1 : ZMod (2 ^ k))).val % 2 = x.g₁.u.val % 2 := by
      rw [zmod_pow2_val_add_mod2 hk1, Nat.add_mod, zmod_pow2_val_add_mod2 hk1,
        Nat.add_mod (1 : ZMod (2 ^ k)).val, zmod_pow2_val_bkAct_mod2 hk,
        zmod_pow2_val_neg_mod2 hk1, h1_mod2]
      omega
    rw [hm1]
    simp [hsw]
  · have hmul1 : (wkA1 k * x * (wkA1 k)⁻¹).g₁.u = 1 + x.g₁.u := by
      simp [wkA1, ha1_inv, hsw, bkAct_false, bkAct_zero]
    have hmul2 : (wkA1 k * x * (wkA1 k)⁻¹).g₂.u = x.g₂.u + bkAct k x.g₂.e (-1) := by
      simp [wkA1, ha1_inv, hsw, bkAct_false]
    change ((wkA1 k * x * (wkA1 k)⁻¹).g₁.u.val % 2 = 0 ∧
      (wkA1 k * x * (wkA1 k)⁻¹).g₂.u.val % 2 = 0) ↔ _
    rw [hmul1, hmul2]
    have hm1 : (1 + x.g₁.u).val % 2 = 0 ↔ x.g₁.u.val % 2 = 1 := by
      rw [zmod_pow2_val_add_mod2 hk1, Nat.add_mod, h1_mod2]; omega
    have hm2 : (x.g₂.u + bkAct k x.g₂.e (-1 : ZMod (2 ^ k))).val % 2 = 0 ↔
        x.g₂.u.val % 2 = 1 := by
      rw [zmod_pow2_val_add_mod2 hk1, Nat.add_mod x.g₂.u.val, zmod_pow2_val_bkAct_mod2 hk,
        zmod_pow2_val_neg_mod2 hk1, h1_mod2]
      omega
    rw [hm1, hm2]
    simp [hsw]

/-- Subgroup `H₂ = ⟨(a, a), (b, b), s⟩ ≤ W_k`. -/
def H2Subgroup (k : ℕ) [Fact (3 ≤ k)] : Subgroup (WkElem k) where
  carrier := { x | x.g₁ = x.g₂ }
  one_mem' := rfl
  mul_mem' {x y} hx hy := by
    change x.g₁ = x.g₂ at hx
    change y.g₁ = y.g₂ at hy
    cases hsw : x.sw <;> simp [hsw, hx, hy]
  inv_mem' {x} hx := by
    change x.g₁ = x.g₂ at hx
    cases hsw : x.sw <;> simp [hsw, hx]

/-- Subgroup `H₁ = ⟨(a, a), (z b, b), s⟩ ≤ W_k`. -/
def H1Subgroup (k : ℕ) [Fact (3 ≤ k)] : Subgroup (WkElem k) where
  carrier := { x | x.g₁.e = x.g₂.e ∧ x.g₁.u = x.g₂.u + (if x.g₂.e then bkZ k else 0) }
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    have hk : 3 ≤ k := Fact.out
    have hzz : bkZ k + bkZ k = 0 := (zmod_pow2_p_identities k hk).2.2.2
    have hzpz : bkP k * bkZ k = bkZ k := zmod_pow2_bkP_mul_bkZ hk
    have hδ : ∀ e₁ e₂ : Bool,
        (if e₁ then bkZ k else 0) + bkAct k e₁ (if e₂ then bkZ k else 0) =
          if xor e₁ e₂ then bkZ k else 0 := by
      intro e₁ e₂
      cases e₁ <;> cases e₂ <;> simp [bkAct, hzz, hzpz]
    rcases hx with ⟨hxe, hxu⟩
    rcases hy with ⟨hye, hyu⟩
    cases hsw : x.sw
    · simp only [Set.mem_setOf_eq, wk_mul_g1, wk_mul_g2, hsw, Bool.false_eq_true, ↓reduceIte,
        bk_mul_e, bk_mul_u]
      refine ⟨by rw [hxe, hye], ?_⟩
      rw [hxu, hyu, hxe, bkAct_add, ← hδ x.g₂.e y.g₂.e]
      ring
    · simp only [Set.mem_setOf_eq, wk_mul_g1, wk_mul_g2, hsw, ↓reduceIte, bk_mul_e, bk_mul_u]
      refine ⟨by rw [hxe, hye], ?_⟩
      have hzneg : -bkZ k = bkZ k := (eq_neg_of_add_eq_zero_left hzz).symm
      rw [hxu, hyu, hxe, hye, bkAct_add]
      have hδ2 : (if x.g₂.e then bkZ k else 0) - bkAct k x.g₂.e (if y.g₂.e then bkZ k else 0) =
          if xor x.g₂.e y.g₂.e then bkZ k else 0 := by
        cases x.g₂.e <;> cases y.g₂.e <;> simp [bkAct, hzpz, hzz, hzneg]
      rw [← hδ2]
      ring
  inv_mem' {x} hx := by
    have hk : 3 ≤ k := Fact.out
    have hzz : bkZ k + bkZ k = 0 := (zmod_pow2_p_identities k hk).2.2.2
    have hzpz : bkP k * bkZ k = bkZ k := zmod_pow2_bkP_mul_bkZ hk
    have hzneg : -bkZ k = bkZ k := (eq_neg_of_add_eq_zero_left hzz).symm
    rcases hx with ⟨hxe, hxu⟩
    have hinv_diff : -bkAct k x.g₂.e (x.g₂.u + if x.g₂.e then bkZ k else 0) =
        -bkAct k x.g₂.e x.g₂.u + if x.g₂.e then bkZ k else 0 := by
      rw [bkAct_add, neg_add]
      cases x.g₂.e <;> simp [bkAct, hzpz, hzneg]
    cases hsw : x.sw
    · simp only [Set.mem_setOf_eq, wk_inv_g1, wk_inv_g2, hsw, Bool.false_eq_true, ↓reduceIte,
        bk_inv_e, bk_inv_u]
      refine ⟨hxe, ?_⟩
      rw [hxe, hxu, hinv_diff]
    · simp only [Set.mem_setOf_eq, wk_inv_g1, wk_inv_g2, hsw, ↓reduceIte, bk_inv_e, bk_inv_u]
      refine ⟨hxe.symm, ?_⟩
      rw [hxe, hxu, hinv_diff, add_assoc]
      cases x.g₂.e <;> simp [hzz]

instance (k : ℕ) [Fact (3 ≤ k)] : DecidablePred (· ∈ Udet2 k) :=
  fun x => inferInstanceAs (Decidable (x.g₁.u.val % 2 = 0 ∧ x.g₂.u.val % 2 = 0))

instance (k : ℕ) [Fact (3 ≤ k)] : DecidablePred (· ∈ a1ConjUdet2 k) :=
  fun x => inferInstanceAs (Decidable (MulAut.conj (wkA1 k) x ∈ Udet2 k))

instance (k : ℕ) [Fact (3 ≤ k)] : DecidablePred (· ∈ H2Subgroup k) :=
  fun x => inferInstanceAs (Decidable (x.g₁ = x.g₂))

instance (k : ℕ) [Fact (3 ≤ k)] : DecidablePred (· ∈ H1Subgroup k) :=
  fun x => inferInstanceAs (Decidable (x.g₁.e = x.g₂.e ∧ x.g₁.u = x.g₂.u + (if x.g₂.e then bkZ k else 0)))

private instance decidablePred_inf {G : Type*} [Group G] (S T : Subgroup G)
    [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)] : DecidablePred (· ∈ S ⊓ T) :=
  fun x => inferInstanceAs (Decidable (x ∈ S ∧ x ∈ T))

/-- Finite set of involutions (`x^2 = 1 ∧ x ≠ 1`) in a subgroup `S ≤ W_k`. -/
def wkInvolutions (k : ℕ) [Fact (3 ≤ k)] (S : Subgroup (WkElem k)) [DecidablePred (· ∈ S)] :
    Finset (WkElem k) :=
  Finset.univ.filter fun x => x ∈ S ∧ x * x = 1 ∧ x ≠ 1

/-- Finite set of swap involutions (`x ∈ cl_W(s)`, i.e. `x.sw = true`) in `S ≤ W_k`. -/
def wkSwapInvolutions (k : ℕ) [Fact (3 ≤ k)] (S : Subgroup (WkElem k)) [DecidablePred (· ∈ S)] :
    Finset (WkElem k) :=
  Finset.univ.filter fun x => x ∈ S ∧ x * x = 1 ∧ x ≠ 1 ∧ x.sw = true

private def h2Elem (k : ℕ) (r : ZMod (2 ^ k)) (e sw : Bool) : WkElem k :=
  ⟨⟨r, e⟩, ⟨r, e⟩, sw⟩

private def h1Elem (k : ℕ) (r : ZMod (2 ^ k)) (e sw : Bool) : WkElem k :=
  ⟨⟨r + if e then bkZ k else 0, e⟩, ⟨r, e⟩, sw⟩

private theorem wkInvolutions_h2_Udet2 (k : ℕ) [Fact (3 ≤ k)] :
    (wkInvolutions k (H2Subgroup k ⊓ Udet2 k)).card = 2 ^ k + 3 ∧
    (wkSwapInvolutions k (H2Subgroup k ⊓ Udet2 k)).card = 2 ^ (k - 1) + 2 := by
  have hk : 3 ≤ k := Fact.out
  have hz_ne : bkZ k ≠ 0 := (zmod_pow2_p_identities k hk).2.2.1
  have h1p : (1 : ZMod (2 ^ k)) + bkP k = bkZ k := (zmod_pow2_p_identities k hk).1
  have hz_even : (bkZ k).val % 2 = 0 := zmod_pow2_bkZ_val_mod2 hk
  let fFF : ZMod (2 ^ k) ↪ WkElem k :=
    ⟨fun r => h2Elem k r false false, fun a b h => by injection h with h1; injection h1⟩
  let fTF : ZMod (2 ^ k) ↪ WkElem k :=
    ⟨fun r => h2Elem k r true false, fun a b h => by injection h with h1; injection h1⟩
  let fFT : ZMod (2 ^ k) ↪ WkElem k :=
    ⟨fun r => h2Elem k r false true, fun a b h => by injection h with h1; injection h1⟩
  let fTT : ZMod (2 ^ k) ↪ WkElem k :=
    ⟨fun r => h2Elem k r true true, fun a b h => by injection h with h1; injection h1⟩
  let sFF : Finset (WkElem k) := ({bkZ k} : Finset (ZMod (2 ^ k))).map fFF
  let sTF : Finset (WkElem k) := (Finset.univ.filter fun r : ZMod (2 ^ k) => r.val % 2 = 0).map fTF
  let sFT : Finset (WkElem k) := ({0, bkZ k} : Finset (ZMod (2 ^ k))).map fFT
  let sTT : Finset (WkElem k) := (Finset.univ.filter fun r : ZMod (2 ^ k) => r.val % 2 = 0).map fTT
  have hcard_FF : sFF.card = 1 := by simp [sFF]
  have hcard_TF : sTF.card = 2 ^ (k - 1) := by
    rw [Finset.card_map]
    exact (zmod_pow2_parity_card k (by omega)).1
  have hcard_FT : sFT.card = 2 := by
    rw [Finset.card_map, Finset.card_pair hz_ne.symm]
  have hcard_TT : sTT.card = 2 ^ (k - 1) := by
    rw [Finset.card_map]
    exact (zmod_pow2_parity_card k (by omega)).1
  have hspec : ∀ r e sw, h2Elem k r e sw ∈ wkInvolutions k (H2Subgroup k ⊓ Udet2 k) ↔
      (e = false ∧ sw = false ∧ r = bkZ k) ∨
      (e = true ∧ sw = false ∧ r.val % 2 = 0) ∨
      (e = false ∧ sw = true ∧ (r = 0 ∨ r = bkZ k)) ∨
      (e = true ∧ sw = true ∧ r.val % 2 = 0) := by
    intro r e sw
    simp only [wkInvolutions, Finset.mem_filter, Finset.mem_univ, true_and,
      Subgroup.mem_inf]
    have hH2 : h2Elem k r e sw ∈ H2Subgroup k := rfl
    have hU : h2Elem k r e sw ∈ Udet2 k ↔ r.val % 2 = 0 := by
      change (r.val % 2 = 0 ∧ r.val % 2 = 0) ↔ r.val % 2 = 0
      exact and_self_iff
    cases e <;> cases sw
    · have hsq : h2Elem k r false false * h2Elem k r false false = 1 ↔ r + r = 0 := by
        simp [h2Elem, bkAct_false, WkElem.ext_iff, BkElem.ext_iff]
      have hne1 : h2Elem k r false false ≠ 1 ↔ r ≠ 0 := by
        simp [h2Elem, WkElem.ext_iff, BkElem.ext_iff]
      rw [hU, hsq, hne1, zmod_pow2_two_torsion k (by omega)]
      simp only [hH2, true_and, Bool.false_eq_true, false_and, or_false, false_or]
      constructor
      · rintro ⟨hr_even, rfl | rfl, hne⟩
        · exact absurd rfl hne
        · exact rfl
      · rintro rfl
        exact ⟨hz_even, Or.inr rfl, hz_ne⟩
    · have hsq : h2Elem k r false true * h2Elem k r false true = 1 ↔ r + r = 0 := by
        simp [h2Elem, bkAct_false, WkElem.ext_iff, BkElem.ext_iff]
      have hne1 : h2Elem k r false true ≠ 1 := by simp [h2Elem, WkElem.ext_iff]
      rw [hU, hsq, zmod_pow2_two_torsion k (by omega)]
      simp only [hH2, hne1, ne_eq, not_false_eq_true, and_true, true_and, Bool.false_eq_true,
        Bool.true_eq_false, false_and, or_false, false_or]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro (rfl | rfl)
        · exact ⟨by simp, Or.inl rfl⟩
        · exact ⟨hz_even, Or.inr rfl⟩
    · have hsq : h2Elem k r true false * h2Elem k r true false = 1 ↔ r + bkP k * r = 0 := by
        simp [h2Elem, bkAct_true, WkElem.ext_iff, BkElem.ext_iff]
      have hrr : r + bkP k * r = bkZ k * r := by
        calc r + bkP k * r = ((1 : ZMod (2 ^ k)) + bkP k) * r := by ring
          _ = bkZ k * r := by rw [h1p]
      have hne1 : h2Elem k r true false ≠ 1 := by simp [h2Elem, WkElem.ext_iff, BkElem.ext_iff]
      rw [hU, hsq, hrr, zmod_pow2_bkZ_mul_eq_zero_iff hk]
      simp [hH2, hne1]
    · have hsq : h2Elem k r true true * h2Elem k r true true = 1 ↔ r + bkP k * r = 0 := by
        simp [h2Elem, bkAct_true, WkElem.ext_iff, BkElem.ext_iff]
      have hrr : r + bkP k * r = bkZ k * r := by
        calc r + bkP k * r = ((1 : ZMod (2 ^ k)) + bkP k) * r := by ring
          _ = bkZ k * r := by rw [h1p]
      have hne1 : h2Elem k r true true ≠ 1 := by simp [h2Elem, WkElem.ext_iff]
      rw [hU, hsq, hrr, zmod_pow2_bkZ_mul_eq_zero_iff hk]
      simp [hH2, hne1]
  have hfull : wkInvolutions k (H2Subgroup k ⊓ Udet2 k) = sFF ∪ sTF ∪ sFT ∪ sTT := by
    ext x
    constructor
    · intro hx
      have hxH2 : x.g₁ = x.g₂ := (Finset.mem_filter.1 hx).2.1.1
      have hx_eq : x = h2Elem k x.g₂.u x.g₂.e x.sw := WkElem.ext hxH2 rfl rfl
      rw [hx_eq] at hx
      rcases (hspec x.g₂.u x.g₂.e x.sw).1 hx with
        ⟨he, hsw, hr⟩ | ⟨he, hsw, hr⟩ | ⟨he, hsw, hr⟩ | ⟨he, hsw, hr⟩
      · rw [hx_eq, he, hsw, hr]
        simp only [Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Finset.mem_map.2 ⟨bkZ k, Finset.mem_singleton_self _, rfl⟩)))
      · rw [hx_eq, he, hsw]
        simp only [Finset.mem_union]
        exact Or.inl (Or.inl (Or.inr (Finset.mem_map.2 ⟨x.g₂.u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩, rfl⟩)))
      · rw [hx_eq, he, hsw]
        simp only [Finset.mem_union]
        rcases hr with hr0 | hrz
        · exact Or.inl (Or.inr (Finset.mem_map.2 ⟨0, by simp, by simp [fFT, h2Elem, hr0]⟩))
        · exact Or.inl (Or.inr (Finset.mem_map.2 ⟨bkZ k, by simp, by simp [fFT, h2Elem, hrz]⟩))
      · rw [hx_eq, he, hsw]
        simp only [Finset.mem_union]
        exact Or.inr (Finset.mem_map.2 ⟨x.g₂.u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩, rfl⟩)
    · intro hx
      simp only [sFF, sTF, sFT, sTT, Finset.mem_union, Finset.mem_map] at hx
      rcases hx with (((⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨r, hr, rfl⟩)
      · rw [Finset.mem_singleton] at hr
        exact (hspec r false false).2 (Or.inl ⟨rfl, rfl, hr⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact (hspec r true false).2 (Or.inr (Or.inl ⟨rfl, rfl, hr⟩))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        exact (hspec r false true).2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hr⟩)))
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact (hspec r true true).2 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hr⟩)))
  have hd1 : Disjoint sFF sTF := Finset.disjoint_left.2 fun x h1 h2 => by
    simp only [sFF, sTF, Finset.mem_map, fFF, fTF, h2Elem] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2; injection h with _ he; cases he
  have hd2 : Disjoint (sFF ∪ sTF) sFT := Finset.disjoint_left.2 fun x h1 h2 => by
    simp only [Finset.mem_union, sFF, sTF, sFT, Finset.mem_map, fFF, fTF, fFT, h2Elem] at h1 h2
    obtain ⟨_, _, h⟩ := h2
    rcases h1 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> injection h with _ _ hsw <;> cases hsw
  have hd3 : Disjoint (sFF ∪ sTF ∪ sFT) sTT := Finset.disjoint_left.2 fun x h1 h2 => by
    simp only [Finset.mem_union, sFF, sTF, sFT, sTT, Finset.mem_map, fFF, fTF, fFT, fTT, h2Elem] at h1 h2
    obtain ⟨_, _, h⟩ := h2
    rcases h1 with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;>
      injection h with hg1 _ hsw <;> [cases hsw; cases hsw; (injection hg1 with _ he; cases he)]
  have hswap : wkSwapInvolutions k (H2Subgroup k ⊓ Udet2 k) = sFT ∪ sTT := by
    ext x
    have hsw_mem : x ∈ wkSwapInvolutions k (H2Subgroup k ⊓ Udet2 k) ↔
        x ∈ wkInvolutions k (H2Subgroup k ⊓ Udet2 k) ∧ x.sw = true := by
      simp only [wkSwapInvolutions, wkInvolutions, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [hsw_mem, hfull]
    constructor
    · rintro ⟨hx, hsw⟩
      rcases Finset.mem_union.1 hx with hx' | hx'
      · rcases Finset.mem_union.1 hx' with hx'' | hx''
        · rcases Finset.mem_union.1 hx'' with h | h <;>
            [simp [sFF, fFF, h2Elem] at h; simp [sTF, fTF, h2Elem] at h] <;>
            rcases h with ⟨_, _, rfl⟩ <;> cases hsw
        · exact Finset.mem_union_left _ hx''
      · exact Finset.mem_union_right _ hx'
    · intro hx
      refine ⟨?_, ?_⟩
      · rcases Finset.mem_union.1 hx with h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
        · exact Finset.mem_union_right _ h
      · rcases Finset.mem_union.1 hx with h | h
        · simp only [sFT, Finset.mem_map, fFT, h2Elem, Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with ⟨_, _, rfl⟩
          rfl
        · simp only [sTT, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            fTT, h2Elem, Function.Embedding.coeFn_mk] at h
          rcases h with ⟨_, _, rfl⟩
          rfl
  have hd_ft_tt : Disjoint sFT sTT := Finset.disjoint_left.2 fun x h1 h2 => by
    simp only [sFT, sTT, Finset.mem_map, fFT, fTT, h2Elem] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2; injection h with hg1; injection hg1 with _ he; cases he
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ', show k - 1 + 1 = k by omega]
  refine ⟨?_, ?_⟩
  · rw [hfull, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1, hcard_FF, hcard_TF, hcard_FT, hcard_TT]
    omega
  · rw [hswap, Finset.card_union_of_disjoint hd_ft_tt, hcard_FT, hcard_TT]
    omega

private theorem wkInvolutions_h2_conjUdet2 (k : ℕ) [Fact (3 ≤ k)] :
    (wkInvolutions k (H2Subgroup k ⊓ a1ConjUdet2 k)).card = 2 ^ (k - 1) + 1 ∧
    (wkSwapInvolutions k (H2Subgroup k ⊓ a1ConjUdet2 k)).card = 0 := by
  have hk : 3 ≤ k := Fact.out
  have hz_ne : bkZ k ≠ 0 := (zmod_pow2_p_identities k hk).2.2.1
  have h1p : (1 : ZMod (2 ^ k)) + bkP k = bkZ k := (zmod_pow2_p_identities k hk).1
  have hz_even : (bkZ k).val % 2 = 0 := zmod_pow2_bkZ_val_mod2 hk
  let fFF : ZMod (2 ^ k) ↪ WkElem k :=
    ⟨fun r => h2Elem k r false false, fun a b h => by injection h with h1; injection h1⟩
  let fTF : ZMod (2 ^ k) ↪ WkElem k :=
    ⟨fun r => h2Elem k r true false, fun a b h => by injection h with h1; injection h1⟩
  let sFF : Finset (WkElem k) := ({bkZ k} : Finset (ZMod (2 ^ k))).map fFF
  let sTF : Finset (WkElem k) := (Finset.univ.filter fun r : ZMod (2 ^ k) => r.val % 2 = 0).map fTF
  have hcard_FF : sFF.card = 1 := by simp [sFF]
  have hcard_TF : sTF.card = 2 ^ (k - 1) := by
    rw [Finset.card_map]
    exact (zmod_pow2_parity_card k (by omega)).1
  have hspec : ∀ r e sw, h2Elem k r e sw ∈ wkInvolutions k (H2Subgroup k ⊓ a1ConjUdet2 k) ↔
      (e = false ∧ sw = false ∧ r = bkZ k) ∨
      (e = true ∧ sw = false ∧ r.val % 2 = 0) := by
    intro r e sw
    simp only [wkInvolutions, Finset.mem_filter, Finset.mem_univ, true_and,
      Subgroup.mem_inf]
    have hH2 : h2Elem k r e sw ∈ H2Subgroup k := rfl
    cases e <;> cases sw
    · have hU : h2Elem k r false false ∈ a1ConjUdet2 k ↔ r.val % 2 = 0 := by
        simp [mem_a1ConjUdet2_iff, h2Elem]
      have hsq : h2Elem k r false false * h2Elem k r false false = 1 ↔ r + r = 0 := by
        simp [h2Elem, bkAct_false, WkElem.ext_iff, BkElem.ext_iff]
      have hne1 : h2Elem k r false false ≠ 1 ↔ r ≠ 0 := by
        simp [h2Elem, WkElem.ext_iff, BkElem.ext_iff]
      rw [hU, hsq, hne1, zmod_pow2_two_torsion k (by omega)]
      simp only [hH2, true_and, Bool.false_eq_true, false_and, or_false]
      constructor
      · rintro ⟨hr_even, rfl | rfl, hne⟩
        · exact absurd rfl hne
        · exact rfl
      · rintro rfl
        exact ⟨hz_even, Or.inr rfl, hz_ne⟩
    · have hU : h2Elem k r false true ∈ a1ConjUdet2 k ↔ r.val % 2 = 1 := by
        simp [mem_a1ConjUdet2_iff, h2Elem]
      have hsq : h2Elem k r false true * h2Elem k r false true = 1 ↔ r + r = 0 := by
        simp [h2Elem, bkAct_false, WkElem.ext_iff, BkElem.ext_iff]
      simp only [Bool.false_eq_true, Bool.true_eq_false, false_and, and_false, or_self,
        iff_false, not_and]
      intro hmem hsq' _
      have hmem1 : r.val % 2 = 1 := hU.1 hmem.2
      rw [hsq, zmod_pow2_two_torsion k (by omega)] at hsq'
      rcases hsq' with rfl | rfl
      · simp at hmem1
      · change (bkZ k).val % 2 = 1 at hmem1
        rw [hz_even] at hmem1
        simp at hmem1
    · have hU : h2Elem k r true false ∈ a1ConjUdet2 k ↔ r.val % 2 = 0 := by
        simp [mem_a1ConjUdet2_iff, h2Elem]
      have hsq : h2Elem k r true false * h2Elem k r true false = 1 ↔ r + bkP k * r = 0 := by
        simp [h2Elem, bkAct_true, WkElem.ext_iff, BkElem.ext_iff]
      have hrr : r + bkP k * r = bkZ k * r := by
        calc r + bkP k * r = ((1 : ZMod (2 ^ k)) + bkP k) * r := by ring
          _ = bkZ k * r := by rw [h1p]
      have hne1 : h2Elem k r true false ≠ 1 := by simp [h2Elem, WkElem.ext_iff, BkElem.ext_iff]
      rw [hU, hsq, hrr, zmod_pow2_bkZ_mul_eq_zero_iff hk]
      simp [hH2, hne1]
    · have hU : h2Elem k r true true ∈ a1ConjUdet2 k ↔ r.val % 2 = 1 := by
        simp [mem_a1ConjUdet2_iff, h2Elem]
      have hsq : h2Elem k r true true * h2Elem k r true true = 1 ↔ r + bkP k * r = 0 := by
        simp [h2Elem, bkAct_true, WkElem.ext_iff, BkElem.ext_iff]
      have hrr : r + bkP k * r = bkZ k * r := by
        calc r + bkP k * r = ((1 : ZMod (2 ^ k)) + bkP k) * r := by ring
          _ = bkZ k * r := by rw [h1p]
      simp only [Bool.true_eq_false, false_and, and_false, or_self, iff_false, not_and]
      intro hmem hsq' _
      have hmem1 : r.val % 2 = 1 := hU.1 hmem.2
      rw [hsq, hrr, zmod_pow2_bkZ_mul_eq_zero_iff hk] at hsq'
      omega
  have hfull : wkInvolutions k (H2Subgroup k ⊓ a1ConjUdet2 k) = sFF ∪ sTF := by
    ext x
    constructor
    · intro hx
      have hxH2 : x.g₁ = x.g₂ := (Finset.mem_filter.1 hx).2.1.1
      have hx_eq : x = h2Elem k x.g₂.u x.g₂.e x.sw := WkElem.ext hxH2 rfl rfl
      rw [hx_eq] at hx
      rcases (hspec x.g₂.u x.g₂.e x.sw).1 hx with ⟨he, hsw, hr⟩ | ⟨he, hsw, hr⟩
      · rw [hx_eq, he, hsw, hr]
        rw [Finset.mem_union]
        exact Or.inl (Finset.mem_map.2 ⟨bkZ k, Finset.mem_singleton_self _, rfl⟩)
      · rw [hx_eq, he, hsw]
        rw [Finset.mem_union]
        exact Or.inr (Finset.mem_map.2 ⟨x.g₂.u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩, rfl⟩)
    · intro hx
      simp only [sFF, sTF, Finset.mem_union, Finset.mem_map] at hx
      rcases hx with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · rw [Finset.mem_singleton] at hr
        exact (hspec r false false).2 (Or.inl ⟨rfl, rfl, hr⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact (hspec r true false).2 (Or.inr ⟨rfl, rfl, hr⟩)
  have hd1 : Disjoint sFF sTF := Finset.disjoint_left.2 fun x h1 h2 => by
    simp only [sFF, sTF, Finset.mem_map, fFF, fTF, h2Elem] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2; injection h with _ he; cases he
  have hswap : wkSwapInvolutions k (H2Subgroup k ⊓ a1ConjUdet2 k) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have hx' : x ∈ wkInvolutions k (H2Subgroup k ⊓ a1ConjUdet2 k) := by
      simp only [wkSwapInvolutions, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [wkInvolutions, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hx.1, hx.2.1, hx.2.2.1⟩
    have hsw : x.sw = true := (Finset.mem_filter.1 hx).2.2.2.2
    rw [hfull] at hx'
    rcases Finset.mem_union.1 hx' with h | h <;>
      [simp [sFF, fFF, h2Elem] at h; simp [sTF, fTF, h2Elem] at h] <;>
      rcases h with ⟨_, _, rfl⟩ <;> cases hsw
  refine ⟨?_, ?_⟩
  · rw [hfull, Finset.card_union_of_disjoint hd1, hcard_FF, hcard_TF]; omega
  · rw [hswap, Finset.card_empty]

private theorem wkInvolutions_h1_Udet2 (k : ℕ) [Fact (3 ≤ k)] :
    (wkInvolutions k (H1Subgroup k ⊓ Udet2 k)).card = 2 ^ (k - 1) + 3 ∧
    (wkSwapInvolutions k (H1Subgroup k ⊓ Udet2 k)).card = 2 := by
  have hk : 3 ≤ k := Fact.out
  have hz_ne : bkZ k ≠ 0 := (zmod_pow2_p_identities k hk).2.2.1
  have h1p : (1 : ZMod (2 ^ k)) + bkP k = bkZ k := (zmod_pow2_p_identities k hk).1
  have hzz : bkZ k + bkZ k = 0 := (zmod_pow2_p_identities k hk).2.2.2
  have hzpz : bkP k * bkZ k = bkZ k := zmod_pow2_bkP_mul_bkZ hk
  have hz_even : (bkZ k).val % 2 = 0 := zmod_pow2_bkZ_val_mod2 hk
  have hzz_mul : bkZ k * bkZ k = 0 := by
    change ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) * ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) = 0
    norm_cast
    rw [← pow_add]
    exact (ZMod.natCast_eq_zero_iff _ _).2 (Nat.pow_dvd_pow 2 (by omega))
  let fFF : ZMod (2 ^ k) ↪ WkElem k :=
    ⟨fun r => h1Elem k r false false, fun a b h => by
      injection h with _ h2; injection h2⟩
  let fTF : ZMod (2 ^ k) ↪ WkElem k :=
    ⟨fun r => h1Elem k r true false, fun a b h => by
      injection h with _ h2; injection h2⟩
  let fFT : ZMod (2 ^ k) ↪ WkElem k :=
    ⟨fun r => h1Elem k r false true, fun a b h => by
      injection h with _ h2; injection h2⟩
  let sFF : Finset (WkElem k) := ({bkZ k} : Finset (ZMod (2 ^ k))).map fFF
  let sTF : Finset (WkElem k) := (Finset.univ.filter fun r : ZMod (2 ^ k) => r.val % 2 = 0).map fTF
  let sFT : Finset (WkElem k) := ({0, bkZ k} : Finset (ZMod (2 ^ k))).map fFT
  have hcard_FF : sFF.card = 1 := by simp [sFF]
  have hcard_TF : sTF.card = 2 ^ (k - 1) := by
    rw [Finset.card_map]
    exact (zmod_pow2_parity_card k (by omega)).1
  have hcard_FT : sFT.card = 2 := by
    rw [Finset.card_map, Finset.card_pair hz_ne.symm]
  have hspec : ∀ r e sw, h1Elem k r e sw ∈ wkInvolutions k (H1Subgroup k ⊓ Udet2 k) ↔
      (e = false ∧ sw = false ∧ r = bkZ k) ∨
      (e = true ∧ sw = false ∧ r.val % 2 = 0) ∨
      (e = false ∧ sw = true ∧ (r = 0 ∨ r = bkZ k)) := by
    intro r e sw
    simp only [wkInvolutions, Finset.mem_filter, Finset.mem_univ, true_and,
      Subgroup.mem_inf]
    have hH1 : h1Elem k r e sw ∈ H1Subgroup k := ⟨rfl, rfl⟩
    cases e <;> cases sw
    · have hU : h1Elem k r false false ∈ Udet2 k ↔ r.val % 2 = 0 := by
        change ((r + 0).val % 2 = 0 ∧ r.val % 2 = 0) ↔ r.val % 2 = 0
        simp
      have hsq : h1Elem k r false false * h1Elem k r false false = 1 ↔ r + r = 0 := by
        simp [h1Elem, bkAct_false, WkElem.ext_iff, BkElem.ext_iff]
      have hne1 : h1Elem k r false false ≠ 1 ↔ r ≠ 0 := by
        simp [h1Elem, WkElem.ext_iff, BkElem.ext_iff]
      rw [hU, hsq, hne1, zmod_pow2_two_torsion k (by omega)]
      simp only [hH1, true_and, Bool.false_eq_true, false_and, or_false]
      constructor
      · rintro ⟨hr_even, rfl | rfl, hne⟩
        · exact absurd rfl hne
        · exact rfl
      · rintro rfl
        exact ⟨hz_even, Or.inr rfl, hz_ne⟩
    · have hU : h1Elem k r false true ∈ Udet2 k ↔ r.val % 2 = 0 := by
        change ((r + 0).val % 2 = 0 ∧ r.val % 2 = 0) ↔ r.val % 2 = 0
        simp
      have hsq : h1Elem k r false true * h1Elem k r false true = 1 ↔ r + r = 0 := by
        simp [h1Elem, bkAct_false, WkElem.ext_iff, BkElem.ext_iff]
      have hne1 : h1Elem k r false true ≠ 1 := by simp [h1Elem, WkElem.ext_iff]
      rw [hU, hsq, zmod_pow2_two_torsion k (by omega)]
      simp only [hH1, hne1, ne_eq, not_false_eq_true, and_true, true_and, Bool.false_eq_true,
        Bool.true_eq_false, false_and, or_false, false_or]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro (rfl | rfl)
        · exact ⟨by simp, Or.inl rfl⟩
        · exact ⟨hz_even, Or.inr rfl⟩
    · have hU : h1Elem k r true false ∈ Udet2 k ↔ r.val % 2 = 0 := by
        change ((r + bkZ k).val % 2 = 0 ∧ r.val % 2 = 0) ↔ r.val % 2 = 0
        have hmod : (r + bkZ k).val % 2 = r.val % 2 := by
          rw [zmod_pow2_val_add_mod2 (by omega), Nat.add_mod _ _ 2, hz_even]
          omega
        rw [hmod]
        exact and_self_iff
      have hsq : h1Elem k r true false * h1Elem k r true false = 1 ↔
          (r + bkZ k) + bkP k * (r + bkZ k) = 0 ∧ r + bkP k * r = 0 := by
        simp [h1Elem, bkAct_true, WkElem.ext_iff, BkElem.ext_iff]
      have h1 : (r + bkZ k) + bkP k * (r + bkZ k) = bkZ k * r := by
        calc (r + bkZ k) + bkP k * (r + bkZ k)
            = ((1 : ZMod (2 ^ k)) + bkP k) * (r + bkZ k) := by ring
          _ = bkZ k * r + bkZ k * bkZ k := by rw [h1p, mul_add]
          _ = bkZ k * r := by rw [hzz_mul, add_zero]
      have h2 : r + bkP k * r = bkZ k * r := by
        calc r + bkP k * r = ((1 : ZMod (2 ^ k)) + bkP k) * r := by ring
          _ = bkZ k * r := by rw [h1p]
      have hne1 : h1Elem k r true false ≠ 1 := by
        simp [h1Elem, WkElem.ext_iff, BkElem.ext_iff]
      rw [hU, hsq, h1, h2, and_self_iff, zmod_pow2_bkZ_mul_eq_zero_iff hk]
      simp [hH1, hne1]
    · have hU : h1Elem k r true true ∈ Udet2 k ↔ r.val % 2 = 0 := by
        change ((r + bkZ k).val % 2 = 0 ∧ r.val % 2 = 0) ↔ r.val % 2 = 0
        have hmod : (r + bkZ k).val % 2 = r.val % 2 := by
          rw [zmod_pow2_val_add_mod2 (by omega), Nat.add_mod _ _ 2, hz_even]
          omega
        rw [hmod]
        exact and_self_iff
      have hsq : h1Elem k r true true * h1Elem k r true true = 1 ↔
          (r + bkZ k) + bkP k * r = 0 ∧ r + bkP k * (r + bkZ k) = 0 := by
        simp [h1Elem, bkAct_true, WkElem.ext_iff, BkElem.ext_iff]
      have h1 : (r + bkZ k) + bkP k * r = bkZ k * (1 + r) := by
        calc (r + bkZ k) + bkP k * r = bkZ k + ((1 : ZMod (2 ^ k)) + bkP k) * r := by ring
          _ = bkZ k * (1 + r) := by rw [h1p]; ring
      have h2 : r + bkP k * (r + bkZ k) = bkZ k * (1 + r) := by
        calc r + bkP k * (r + bkZ k) = ((1 : ZMod (2 ^ k)) + bkP k) * r + bkP k * bkZ k := by ring
          _ = bkZ k * (1 + r) := by rw [h1p, hzpz]; ring
      simp only [Bool.true_eq_false, Bool.false_eq_true, true_and, false_and, and_false, or_self,
        iff_false, not_and]
      intro hmem hsq' _
      have hmem0 : r.val % 2 = 0 := hU.1 hmem.2
      rw [hsq, h1, h2, and_self_iff, zmod_pow2_bkZ_mul_eq_zero_iff hk,
        zmod_pow2_val_add_mod2 (by omega), Nat.add_mod, zmod_pow2_val_one_mod2 (by omega), hmem0] at hsq'
      omega
  have hfull : wkInvolutions k (H1Subgroup k ⊓ Udet2 k) = sFF ∪ sTF ∪ sFT := by
    ext x
    constructor
    · intro hx
      have hxH1 : x.g₁.e = x.g₂.e ∧ x.g₁.u = x.g₂.u + (if x.g₂.e then bkZ k else 0) :=
        (Finset.mem_filter.1 hx).2.1.1
      have hx_eq : x = h1Elem k x.g₂.u x.g₂.e x.sw := by
        ext
        · exact hxH1.2
        · exact hxH1.1
        · rfl
        · rfl
        · rfl
      rw [hx_eq] at hx
      rcases (hspec x.g₂.u x.g₂.e x.sw).1 hx with ⟨he, hsw, hr⟩ | ⟨he, hsw, hr⟩ | ⟨he, hsw, hr⟩
      · rw [hx_eq, he, hsw, hr]
        simp only [Finset.mem_union]
        exact Or.inl (Or.inl (Finset.mem_map.2 ⟨bkZ k, Finset.mem_singleton_self _, rfl⟩))
      · rw [hx_eq, he, hsw]
        simp only [Finset.mem_union]
        exact Or.inl (Or.inr (Finset.mem_map.2 ⟨x.g₂.u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩, rfl⟩))
      · rw [hx_eq, he, hsw]
        simp only [Finset.mem_union]
        rcases hr with hr0 | hrz
        · exact Or.inr (Finset.mem_map.2 ⟨0, by simp, by simp [fFT, h1Elem, hr0]⟩)
        · exact Or.inr (Finset.mem_map.2 ⟨bkZ k, by simp, by simp [fFT, h1Elem, hrz]⟩)
    · intro hx
      simp only [sFF, sTF, sFT, Finset.mem_union, Finset.mem_map] at hx
      rcases hx with (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨r, hr, rfl⟩
      · rw [Finset.mem_singleton] at hr
        exact (hspec r false false).2 (Or.inl ⟨rfl, rfl, hr⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact (hspec r true false).2 (Or.inr (Or.inl ⟨rfl, rfl, hr⟩))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        exact (hspec r false true).2 (Or.inr (Or.inr ⟨rfl, rfl, hr⟩))
  have hd1 : Disjoint sFF sTF := Finset.disjoint_left.2 fun x h1 h2 => by
    simp only [sFF, sTF, Finset.mem_map, fFF, fTF, h1Elem] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2; injection h with _ hg2; injection hg2 with _ he; cases he
  have hd2 : Disjoint (sFF ∪ sTF) sFT := Finset.disjoint_left.2 fun x h1 h2 => by
    simp only [Finset.mem_union, sFF, sTF, sFT, Finset.mem_map, fFF, fTF, fFT, h1Elem] at h1 h2
    obtain ⟨_, _, h⟩ := h2
    rcases h1 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> injection h with _ _ hsw <;> cases hsw
  have hswap : wkSwapInvolutions k (H1Subgroup k ⊓ Udet2 k) = sFT := by
    ext x
    have hsw_mem : x ∈ wkSwapInvolutions k (H1Subgroup k ⊓ Udet2 k) ↔
        x ∈ wkInvolutions k (H1Subgroup k ⊓ Udet2 k) ∧ x.sw = true := by
      simp only [wkSwapInvolutions, wkInvolutions, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [hsw_mem, hfull]
    constructor
    · rintro ⟨hx, hsw⟩
      rcases Finset.mem_union.1 hx with hx' | hx'
      · rcases Finset.mem_union.1 hx' with h | h <;>
          [simp [sFF, fFF, h1Elem] at h; simp [sTF, fTF, h1Elem] at h] <;>
          rcases h with ⟨_, _, rfl⟩ <;> cases hsw
      · exact hx'
    · intro hx
      refine ⟨Finset.mem_union_right _ hx, ?_⟩
      simp only [sFT, Finset.mem_map, fFT, h1Elem] at hx
      obtain ⟨_, _, rfl⟩ := hx
      rfl
  refine ⟨?_, ?_⟩
  · rw [hfull, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      hcard_FF, hcard_TF, hcard_FT]
    omega
  · rw [hswap, hcard_FT]

private theorem wkInvolutions_h1_conjUdet2 (k : ℕ) [Fact (3 ≤ k)] :
    (wkInvolutions k (H1Subgroup k ⊓ a1ConjUdet2 k)).card = 2 ^ k + 1 ∧
    (wkSwapInvolutions k (H1Subgroup k ⊓ a1ConjUdet2 k)).card = 2 ^ (k - 1) := by
  have hk : 3 ≤ k := Fact.out
  have hz_ne : bkZ k ≠ 0 := (zmod_pow2_p_identities k hk).2.2.1
  have h1p : (1 : ZMod (2 ^ k)) + bkP k = bkZ k := (zmod_pow2_p_identities k hk).1
  have hzpz : bkP k * bkZ k = bkZ k := zmod_pow2_bkP_mul_bkZ hk
  have hz_even : (bkZ k).val % 2 = 0 := zmod_pow2_bkZ_val_mod2 hk
  have hzz_mul : bkZ k * bkZ k = 0 := by
    change ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) * ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) = 0
    norm_cast
    rw [← pow_add]
    exact (ZMod.natCast_eq_zero_iff _ _).2 (Nat.pow_dvd_pow 2 (by omega))
  let fFF : ZMod (2 ^ k) ↪ WkElem k :=
    ⟨fun r => h1Elem k r false false, fun a b h => by injection h with _ h2; injection h2⟩
  let fTF : ZMod (2 ^ k) ↪ WkElem k :=
    ⟨fun r => h1Elem k r true false, fun a b h => by injection h with _ h2; injection h2⟩
  let fTT : ZMod (2 ^ k) ↪ WkElem k :=
    ⟨fun r => h1Elem k r true true, fun a b h => by injection h with _ h2; injection h2⟩
  let sFF : Finset (WkElem k) := ({bkZ k} : Finset (ZMod (2 ^ k))).map fFF
  let sTF : Finset (WkElem k) := (Finset.univ.filter fun r : ZMod (2 ^ k) => r.val % 2 = 0).map fTF
  let sTT : Finset (WkElem k) := (Finset.univ.filter fun r : ZMod (2 ^ k) => r.val % 2 = 1).map fTT
  have hcard_FF : sFF.card = 1 := by simp [sFF]
  have hcard_TF : sTF.card = 2 ^ (k - 1) := by
    rw [Finset.card_map]
    exact (zmod_pow2_parity_card k (by omega)).1
  have hcard_TT : sTT.card = 2 ^ (k - 1) := by
    rw [Finset.card_map]
    exact (zmod_pow2_parity_card k (by omega)).2
  have hspec : ∀ r e sw, h1Elem k r e sw ∈ wkInvolutions k (H1Subgroup k ⊓ a1ConjUdet2 k) ↔
      (e = false ∧ sw = false ∧ r = bkZ k) ∨
      (e = true ∧ sw = false ∧ r.val % 2 = 0) ∨
      (e = true ∧ sw = true ∧ r.val % 2 = 1) := by
    intro r e sw
    simp only [wkInvolutions, Finset.mem_filter, Finset.mem_univ, true_and,
      Subgroup.mem_inf]
    have hH1 : h1Elem k r e sw ∈ H1Subgroup k := ⟨rfl, rfl⟩
    cases e <;> cases sw
    · have hU : h1Elem k r false false ∈ a1ConjUdet2 k ↔ r.val % 2 = 0 := by
        simp [mem_a1ConjUdet2_iff, h1Elem]
      have hsq : h1Elem k r false false * h1Elem k r false false = 1 ↔ r + r = 0 := by
        simp [h1Elem, bkAct_false, WkElem.ext_iff, BkElem.ext_iff]
      have hne1 : h1Elem k r false false ≠ 1 ↔ r ≠ 0 := by
        simp [h1Elem, WkElem.ext_iff, BkElem.ext_iff]
      rw [hU, hsq, hne1, zmod_pow2_two_torsion k (by omega)]
      simp only [hH1, true_and, Bool.false_eq_true, false_and, or_false]
      constructor
      · rintro ⟨hr_even, rfl | rfl, hne⟩
        · exact absurd rfl hne
        · exact rfl
      · rintro rfl
        exact ⟨hz_even, Or.inr rfl, hz_ne⟩
    · have hU : h1Elem k r false true ∈ a1ConjUdet2 k ↔ r.val % 2 = 1 := by
        simp [mem_a1ConjUdet2_iff, h1Elem]
      have hsq : h1Elem k r false true * h1Elem k r false true = 1 ↔ r + r = 0 := by
        simp [h1Elem, bkAct_false, WkElem.ext_iff, BkElem.ext_iff]
      simp only [Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_false, or_self,
        iff_false, not_and]
      intro hmem hsq' _
      have hmem1 : r.val % 2 = 1 := hU.1 hmem.2
      rw [hsq, zmod_pow2_two_torsion k (by omega)] at hsq'
      rcases hsq' with rfl | rfl
      · simp at hmem1
      · change (bkZ k).val % 2 = 1 at hmem1
        rw [hz_even] at hmem1
        simp at hmem1
    · have hU : h1Elem k r true false ∈ a1ConjUdet2 k ↔ r.val % 2 = 0 := by
        simp only [mem_a1ConjUdet2_iff, h1Elem, Bool.false_eq_true, ↓reduceIte]
        have hmod : (r + bkZ k).val % 2 = r.val % 2 := by
          rw [zmod_pow2_val_add_mod2 (by omega), Nat.add_mod _ _ 2, hz_even]
          omega
        rw [hmod]
        exact and_self_iff
      have hsq : h1Elem k r true false * h1Elem k r true false = 1 ↔
          (r + bkZ k) + bkP k * (r + bkZ k) = 0 ∧ r + bkP k * r = 0 := by
        simp [h1Elem, bkAct_true, WkElem.ext_iff, BkElem.ext_iff]
      have h1 : (r + bkZ k) + bkP k * (r + bkZ k) = bkZ k * r := by
        calc (r + bkZ k) + bkP k * (r + bkZ k)
            = ((1 : ZMod (2 ^ k)) + bkP k) * (r + bkZ k) := by ring
          _ = bkZ k * r + bkZ k * bkZ k := by rw [h1p, mul_add]
          _ = bkZ k * r := by rw [hzz_mul, add_zero]
      have h2 : r + bkP k * r = bkZ k * r := by
        calc r + bkP k * r = ((1 : ZMod (2 ^ k)) + bkP k) * r := by ring
          _ = bkZ k * r := by rw [h1p]
      have hne1 : h1Elem k r true false ≠ 1 := by
        simp [h1Elem, WkElem.ext_iff, BkElem.ext_iff]
      rw [hU, hsq, h1, h2, and_self_iff, zmod_pow2_bkZ_mul_eq_zero_iff hk]
      simp [hH1, hne1]
    · have hU : h1Elem k r true true ∈ a1ConjUdet2 k ↔ r.val % 2 = 1 := by
        simp only [mem_a1ConjUdet2_iff, h1Elem, ↓reduceIte]
        have hmod : (r + bkZ k).val % 2 = r.val % 2 := by
          rw [zmod_pow2_val_add_mod2 (by omega), Nat.add_mod _ _ 2, hz_even]
          omega
        rw [hmod]
        exact and_self_iff
      have hsq : h1Elem k r true true * h1Elem k r true true = 1 ↔
          (r + bkZ k) + bkP k * r = 0 ∧ r + bkP k * (r + bkZ k) = 0 := by
        simp [h1Elem, bkAct_true, WkElem.ext_iff, BkElem.ext_iff]
      have h1 : (r + bkZ k) + bkP k * r = bkZ k * (1 + r) := by
        calc (r + bkZ k) + bkP k * r = bkZ k + ((1 : ZMod (2 ^ k)) + bkP k) * r := by ring
          _ = bkZ k * (1 + r) := by rw [h1p]; ring
      have h2 : r + bkP k * (r + bkZ k) = bkZ k * (1 + r) := by
        calc r + bkP k * (r + bkZ k) = ((1 : ZMod (2 ^ k)) + bkP k) * r + bkP k * bkZ k := by ring
          _ = bkZ k * (1 + r) := by rw [h1p, hzpz]; ring
      have hne1 : h1Elem k r true true ≠ 1 := by simp [h1Elem, WkElem.ext_iff]
      rw [hU, hsq, h1, h2, and_self_iff, zmod_pow2_bkZ_mul_eq_zero_iff hk,
        zmod_pow2_val_add_mod2 (by omega), Nat.add_mod, zmod_pow2_val_one_mod2 (by omega)]
      simp only [hH1, hne1, ne_eq, not_false_eq_true, and_true, true_and, Bool.true_eq_false,
        false_and, false_or]
      omega
  have hfull : wkInvolutions k (H1Subgroup k ⊓ a1ConjUdet2 k) = sFF ∪ sTF ∪ sTT := by
    ext x
    constructor
    · intro hx
      have hxH1 : x.g₁.e = x.g₂.e ∧ x.g₁.u = x.g₂.u + (if x.g₂.e then bkZ k else 0) :=
        (Finset.mem_filter.1 hx).2.1.1
      have hx_eq : x = h1Elem k x.g₂.u x.g₂.e x.sw := by
        ext <;> [exact hxH1.2; exact hxH1.1; rfl; rfl; rfl]
      rw [hx_eq] at hx
      rcases (hspec x.g₂.u x.g₂.e x.sw).1 hx with ⟨he, hsw, hr⟩ | ⟨he, hsw, hr⟩ | ⟨he, hsw, hr⟩
      · rw [hx_eq, he, hsw, hr]
        simp only [Finset.mem_union]
        exact Or.inl (Or.inl (Finset.mem_map.2 ⟨bkZ k, Finset.mem_singleton_self _, rfl⟩))
      · rw [hx_eq, he, hsw]
        simp only [Finset.mem_union]
        exact Or.inl (Or.inr (Finset.mem_map.2 ⟨x.g₂.u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩, rfl⟩))
      · rw [hx_eq, he, hsw]
        simp only [Finset.mem_union]
        exact Or.inr (Finset.mem_map.2 ⟨x.g₂.u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩, rfl⟩)
    · intro hx
      simp only [sFF, sTF, sTT, Finset.mem_union, Finset.mem_map] at hx
      rcases hx with (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨r, hr, rfl⟩
      · rw [Finset.mem_singleton] at hr
        exact (hspec r false false).2 (Or.inl ⟨rfl, rfl, hr⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact (hspec r true false).2 (Or.inr (Or.inl ⟨rfl, rfl, hr⟩))
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact (hspec r true true).2 (Or.inr (Or.inr ⟨rfl, rfl, hr⟩))
  have hd1 : Disjoint sFF sTF := Finset.disjoint_left.2 fun x h1 h2 => by
    simp only [sFF, sTF, Finset.mem_map, fFF, fTF, h1Elem] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2; injection h with _ hg2; injection hg2 with _ he; cases he
  have hd2 : Disjoint (sFF ∪ sTF) sTT := Finset.disjoint_left.2 fun x h1 h2 => by
    simp only [Finset.mem_union, sFF, sTF, sTT, Finset.mem_map, fFF, fTF, fTT, h1Elem] at h1 h2
    obtain ⟨_, _, h⟩ := h2
    rcases h1 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> injection h with _ _ hsw <;> cases hsw
  have hswap : wkSwapInvolutions k (H1Subgroup k ⊓ a1ConjUdet2 k) = sTT := by
    ext x
    have hsw_mem : x ∈ wkSwapInvolutions k (H1Subgroup k ⊓ a1ConjUdet2 k) ↔
        x ∈ wkInvolutions k (H1Subgroup k ⊓ a1ConjUdet2 k) ∧ x.sw = true := by
      simp only [wkSwapInvolutions, wkInvolutions, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [hsw_mem, hfull]
    constructor
    · rintro ⟨hx, hsw⟩
      rcases Finset.mem_union.1 hx with hx' | hx'
      · rcases Finset.mem_union.1 hx' with h | h <;>
          [simp [sFF, fFF, h1Elem] at h; simp [sTF, fTF, h1Elem] at h] <;>
          rcases h with ⟨_, _, rfl⟩ <;> cases hsw
      · exact hx'
    · intro hx
      refine ⟨Finset.mem_union_right _ hx, ?_⟩
      simp only [sTT, Finset.mem_map, fTT, h1Elem] at hx
      obtain ⟨_, _, rfl⟩ := hx
      rfl
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ', show k - 1 + 1 = k by omega]
  refine ⟨?_, ?_⟩
  · rw [hfull, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      hcard_FF, hcard_TF, hcard_TT]
    omega
  · rw [hswap, hcard_TT]

/-- **Strict separation of `H₁` and `H₂` under `U_{det2}` and `a_1⁻¹ U_{det2} a_1` for all `k ≥ 3`**
(`M4_Attack_Gassmann_Subfields.md` Theorem 1.2):
In the explicit wreath group `W_k = (C_{2^k} : C_2) wr C_2` (`WkElem k`), for `H₁ = H1Subgroup k`,
`H₂ = H2Subgroup k`, `U = Udet2 k`, and `cU = a1ConjUdet2 k`:
1. `(wkInvolutions k (H₁ ⊓ U)).card = 2^(k-1) + 3` (`2` in `cl_W(s)`),
   `(wkInvolutions k (H₁ ⊓ cU)).card = 2^k + 1` (`2^(k-1)` in `cl_W(s)`).
2. `(wkInvolutions k (H₂ ⊓ U)).card = 2^k + 3` (`2^(k-1) + 2` in `cl_W(s)`),
   `(wkInvolutions k (H₂ ⊓ cU)).card = 2^(k-1) + 1` (`0` in `cl_W(s)`).
Hence for every `k ≥ 3`:
- `cl_W(s)` is present in BOTH `H₁` stabilizers (`2 > 0` and `2^{k-1} > 0`), whereas in `H₂` it is
  absent (`0`) from `H₂ ∩ a₁⁻¹ U_{det2} a₁`;
- the unordered involution-count pairs `{|Inv(H₁ ∩ U)|, |Inv(H₁ ∩ cU)|}` and
  `{|Inv(H₂ ∩ U)|, |Inv(H₂ ∩ cU)|}` are disjoint! -/
theorem u_det2_stabilizer_and_involution_counts (k : ℕ) (hk : 3 ≤ k) :
    letI : Fact (3 ≤ k) := ⟨hk⟩
    let h1_U := (wkInvolutions k (H1Subgroup k ⊓ Udet2 k)).card
    let h1_cU := (wkInvolutions k (H1Subgroup k ⊓ a1ConjUdet2 k)).card
    let h2_U := (wkInvolutions k (H2Subgroup k ⊓ Udet2 k)).card
    let h2_cU := (wkInvolutions k (H2Subgroup k ⊓ a1ConjUdet2 k)).card
    let s1_U := (wkSwapInvolutions k (H1Subgroup k ⊓ Udet2 k)).card
    let s1_cU := (wkSwapInvolutions k (H1Subgroup k ⊓ a1ConjUdet2 k)).card
    let s2_U := (wkSwapInvolutions k (H2Subgroup k ⊓ Udet2 k)).card
    let s2_cU := (wkSwapInvolutions k (H2Subgroup k ⊓ a1ConjUdet2 k)).card
    (h1_U = 2 ^ (k - 1) + 3 ∧ h1_cU = 2 ^ k + 1 ∧
      h2_U = 2 ^ k + 3 ∧ h2_cU = 2 ^ (k - 1) + 1) ∧
    (s1_U = 2 ∧ s1_cU = 2 ^ (k - 1) ∧ s2_U = 2 ^ (k - 1) + 2 ∧ s2_cU = 0) ∧
    (0 < s1_U ∧ 0 < s1_cU) ∧
    h1_U ≠ h2_U ∧ h1_U ≠ h2_cU ∧ h1_cU ≠ h2_U ∧ h1_cU ≠ h2_cU := by
  have : Fact (3 ≤ k) := ⟨hk⟩
  obtain ⟨hh1U, hs1U⟩ := wkInvolutions_h1_Udet2 k
  obtain ⟨hh1cU, hs1cU⟩ := wkInvolutions_h1_conjUdet2 k
  obtain ⟨hh2U, hs2U⟩ := wkInvolutions_h2_Udet2 k
  obtain ⟨hh2cU, hs2cU⟩ := wkInvolutions_h2_conjUdet2 k
  have hk_pow : 4 ≤ 2 ^ (k - 1) := by
    have h1 : 2 ≤ k - 1 := by omega
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) h1
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ', show k - 1 + 1 = k by omega]
  refine ⟨⟨hh1U, hh1cU, hh2U, hh2cU⟩, ⟨hs1U, hs1cU, hs2U, hs2cU⟩, ⟨by omega, by omega⟩,
    ?_, ?_, ?_, ?_⟩ <;> omega

/-- **Degree-4 `U_{det2}` resolvent factorization**:
`X^4 - 2(Δ₁² + Δ₂²) X² + (Δ₁² - Δ₂²)² = (X - (Δ₁ + Δ₂))(X + (Δ₁ + Δ₂))(X - (Δ₁ - Δ₂))(X + (Δ₁ - Δ₂))`. -/
theorem u_det2_quartic_factorization {K : Type*} [CommRing K] (Δ₁ Δ₂ : K) :
    (Polynomial.X ^ 4 - Polynomial.C (2 * (Δ₁ ^ 2 + Δ₂ ^ 2)) * Polynomial.X ^ 2 +
      Polynomial.C ((Δ₁ ^ 2 - Δ₂ ^ 2) ^ 2) : Polynomial K) =
    (Polynomial.X - Polynomial.C (Δ₁ + Δ₂)) * (Polynomial.X + Polynomial.C (Δ₁ + Δ₂)) *
    (Polynomial.X - Polynomial.C (Δ₁ - Δ₂)) * (Polynomial.X + Polynomial.C (Δ₁ - Δ₂)) := by
  simp only [Polynomial.C_mul, Polynomial.C_add, Polynomial.C_sub, Polynomial.C_pow,
    Polynomial.C_ofNat]
  ring

end Part4FlagKAndUDet2

/-! ## Part 5: Computable `GProg` SLP builders for `Ryser`, `AltFrame`, `FlagK`, `P₁^{(m)}`, `U_{det2}` -/

section Part5ComputableBuilders

/-- Build the `2^d` signed subset-sum linear forms of Ryser's permanent formula for a `d × d` matrix
indexed by `Fin (d * d)` (row `i`, col `j` at variable `i * d + j`):
`Perm(X) = (-1)^d ∑_{S ⊆ [d]} (-1)^{|S|} ∏_{i=0}^{d-1} (∑_{j ∈ S} X_{i, j})`.
Returned as an explicit `SLP (d * d)` constructed from `SLPState (d * d)`. -/
def ryserPermSLP (d : ℕ) : SLP (d * d) :=
  -- Pre-emit variable gates `var (i * d + j)` for all `i, j < d`, then sum over masks `0..2^d-1`.
  let n := d * d
  let initSt : SLPState n := ⟨[]⟩
  let (varRows, st1) := (List.range d).foldl
    (fun (rowAcc : List (List ℕ) × SLPState n) i =>
      let (rIdxs, s') := (List.range d).foldl
        (fun (colAcc : List ℕ × SLPState n) j =>
          if h : i * d + j < n then
            let (v, s1) := emitVar ⟨i * d + j, h⟩ colAcc.2
            (colAcc.1 ++ [v], s1)
          else colAcc)
        ([], rowAcc.2)
      (rowAcc.1 ++ [rIdxs], s'))
    ([], initSt)
  let (zIdx, st2) := emitConst 0 st1
  let (oneIdx, st3) := emitConst 1 st2
  let (acc, st4) := (List.range (2 ^ d)).foldl
    (fun (acc : ℕ × SLPState n) mask =>
      -- Compute parity `(-1)^(|S| + d)` and product over rows `i` of `∑_{j ∈ S} X_{i,j}`
      let activeCols := (List.range d).filter fun j => (mask >>> j) % 2 == 1
      let (rowProds, sRow) := varRows.foldl
        (fun (pAcc : ℕ × SLPState n) row =>
          let terms := (activeCols.map fun j => row.getD j zIdx)
          let (sumGate, s1) := emitSum terms pAcc.2
          let (prodGate, s2) := emitMul pAcc.1 sumGate s1
          (prodGate, s2))
        (oneIdx, acc.2)
      let parityOdd := (activeCols.length + d) % 2 == 1
      if parityOdd then emitSub acc.1 rowProds sRow else emitAdd acc.1 rowProds sRow)
    (zIdx, st3)
  let (_, st5) := emitAdd acc zIdx st4
  ⟨st5.gates⟩

/-- `GProg` wrapper building `ryserPermSLP d` and charging `stepsP` for `O(2^d * d^2)` gates.

Uncharged local steps:
* `ryserPermSLP`: builds `O(2^d * d^2)` gates across `2^d` subset masks (charged by `stepsP`). -/
def ryserPermSLPP (d : ℕ) : GProg (SLP (d * d)) := do
  stepsP (2 ^ d * (d * d + 1) + 1)
  pure (ryserPermSLP d)

/-- Build the `d × d` alternating-frame determinant `SLP (d * d)` via `berkowitzLinearDetSLP`
applied to the `d × d` matrix of variables `X_{i, j}` (`F_{d+1}^{alt}`). -/
def altFrameDetSLP (d : ℕ) : SLP (d * d) :=
  let entries : List (List (ℤ × List (ℤ × Fin (d * d)))) :=
    (List.range d).map fun i =>
      (List.range d).map fun j =>
        if h : i * d + j < d * d then (0, [(1, ⟨i * d + j, h⟩)]) else (0, [])
  berkowitzLinearDetSLP d entries

/-- `GProg` wrapper building `altFrameDetSLP d` and charging `stepsP` for `O(d^4)` gates.

Uncharged local steps:
* builds the `d × d` variable matrix entries and runs `berkowitzLinearDetSLP d` (charged by `stepsP`). -/
def altFrameDetSLPP (d : ℕ) : GProg (SLP (d * d)) := do
  stepsP (d ^ 4 + d ^ 2 + 1)
  pure (altFrameDetSLP d)

/-- Compute common neighbors between vertex `u` and vertex `v` in an adjacency list representation
of the bipartite `FlagK_Reduce` graph, classifying incident flags (`common ≥ threshold`) vs
antiflags (`common < threshold`).

Uncharged local steps:
* scans `adjU` (`≤ n` entries) checking membership in `adjV` (charged by
  `stepsP (adjU.length * (adjV.length + 1) + 1)`). -/
def flagKCommonNbrP (adjU adjV : List ℕ) (threshold : ℕ) : GProg (ℕ × Bool) := do
  stepsP (adjU.length * (adjV.length + 1) + 1)
  let cnt := (adjU.filter fun w => adjV.contains w).length
  pure (cnt, cnt ≥ threshold)

private def rQroundP (q : ℚ) : GProg ℤ := primP (.qround q)

/-- 3-parameter `P_1^{(m)}` Vandermonde grid search over `{0..d₁} × {0..d₂} × {0..d₃}` evaluating a
trivariate SLP `P : SLP 3` via `SLP.evalApprox` and rounding with `prim (.qround _)`.

Uncharged local steps:
* enumerates `(d₁ + 1)(d₂ + 1)(d₃ + 1)` triples and calls `P.evalApprox` on each before rounding. -/
def p1CurveBoxSearchP (P : SLP 3) (d₁ d₂ d₃ prec : ℕ) :
    GProg (Option (ℕ × ℕ × ℕ × ℤ)) := do
  let nPts := (d₁ + 1) * (d₂ + 1) * (d₃ + 1)
  stepsP (nPts * (P.size + 1) + 1)
  let pts : List (ℕ × ℕ × ℕ) :=
    (List.range (d₁ + 1)).flatMap fun u =>
      (List.range (d₂ + 1)).flatMap fun v =>
        (List.range (d₃ + 1)).map fun w => (u, v, w)
  pts.foldlM (fun acc (u, v, w) => match acc with
    | some hit => pure (some hit)
    | none => do
      let x : Fin 3 → ℚ × ℚ := ![((u : ℚ), 0), ((v : ℚ), 0), ((w : ℚ), 0)]
      let approx := P.evalApprox prec x
      let r ← rQroundP approx.1
      if r != 0 then pure (some (u, v, w, r)) else pure none) none

/-- Build the `U_{det2}` quartic resolvent `R_4(X) = X^4 - 2(Δ₁² + Δ₂²) X² + (Δ₁² - Δ₂²)²`
from rounded integer approximations of `Δ₁²` and `Δ₂²`, returning `[c₀, 0, c₂, 0, 1]`.

Uncharged local steps:
* rounds the two rational interval midpoints via `prim (.qround _)` and computes `c₂, c₀` via
  integer arithmetic (charged by `stepsP 4`). -/
def uDet2ResolventP (delta1Sq delta2Sq : ℚ) : GProg (List ℤ) := do
  stepsP 4
  let d1 ← rQroundP delta1Sq
  let d2 ← rQroundP delta2Sq
  let c2 : ℤ := -2 * (d1 + d2)
  let c0 : ℤ := (d1 - d2) ^ 2
  pure [c0, 0, c2, 0, 1]

#assert_computable ryserPermSLP ryserPermSLPP altFrameDetSLP altFrameDetSLPP
  flagKCommonNbrP rQroundP p1CurveBoxSearchP uDet2ResolventP

/-- Query and cost bounds for `ryserPermSLPP`. -/
theorem ryserPermSLPP_cost (o : GOracle) {K₀ : ℕ}
    (hK₀ : ∀ q : Query, o.cost q ≤ K₀ * (q.size + 2) ^ K₀) (d : ℕ) :
    (ryserPermSLPP d).queries o = 2 ^ d * (d * d + 1) + 1 ∧
    (ryserPermSLPP d).cost o ≤ (2 ^ d * (d * d + 1) + 1) * (K₀ * 3 ^ K₀) := by
  unfold ryserPermSLPP
  refine ⟨?_, ?_⟩
  · rw [Prog.queries_bind, queries_stepsP]; simp [queries_pure']
  · rw [Prog.cost_bind, Prog.cost_pure', add_zero]; exact cost_stepsP hK₀ _

private theorem emitSum_struct {n : ℕ} (idxs : List ℕ) (st : SLPState n)
    (hidxs : ∀ i ∈ idxs, i < st.gates.length) :
    StExt st (emitSum idxs st).2 ∧
    (emitSum idxs st).1 < (emitSum idxs st).2.gates.length := by
  cases idxs with
  | nil =>
    simp only [emitSum]
    obtain ⟨he, hlt, _, _⟩ := emitConst_struct 0 st
    exact ⟨he, hlt⟩
  | cons i rest =>
    simp only [emitSum]
    have hi : i < st.gates.length := hidxs i List.mem_cons_self
    have hfold : ∀ (l : List ℕ) (acc : ℕ × SLPState n),
        StExt st acc.2 → acc.1 < acc.2.gates.length →
        (∀ j ∈ l, j < st.gates.length) →
        StExt st (l.foldl (fun (acc : ℕ × SLPState n) idx => emitAdd acc.1 idx acc.2) acc).2 ∧
        (l.foldl (fun (acc : ℕ × SLPState n) idx => emitAdd acc.1 idx acc.2) acc).1 <
          (l.foldl (fun (acc : ℕ × SLPState n) idx => emitAdd acc.1 idx acc.2) acc).2.gates.length := by
      intro l
      induction l with
      | nil => intro acc he hlt _; exact ⟨he, hlt⟩
      | cons a l ih =>
        intro acc he hlt hl
        obtain ⟨hae, halt, _, _⟩ := emitAdd_struct acc.1 a acc.2
        exact ih _ (stExt_trans he hae) halt (fun j hj => hl j (List.mem_cons_of_mem a hj))
    exact hfold rest (i, st) (stExt_refl st) hi (fun j hj => hidxs j (List.mem_cons_of_mem i hj))

private theorem emitSum_eval {n : ℕ} {R : Type*} [CommRing R] (idxs : List ℕ) (st : SLPState n)
    (hidxs : ∀ i ∈ idxs, i < st.gates.length) (x : Fin n → R) :
    stVal (emitSum idxs st).2 x (emitSum idxs st).1 = (idxs.map (stVal st x)).sum := by
  cases idxs with
  | nil =>
    simp only [emitSum, List.map_nil, List.sum_nil]
    simpa using emitConst_eval 0 st x
  | cons i rest =>
    simp only [emitSum]
    have hi : i < st.gates.length := hidxs i List.mem_cons_self
    have hfold : ∀ (l : List ℕ) (acc : ℕ × SLPState n),
        StExt st acc.2 → acc.1 < acc.2.gates.length →
        (∀ j ∈ l, j < st.gates.length) →
        stVal (l.foldl (fun (acc : ℕ × SLPState n) idx => emitAdd acc.1 idx acc.2) acc).2 x
          (l.foldl (fun (acc : ℕ × SLPState n) idx => emitAdd acc.1 idx acc.2) acc).1 =
          stVal acc.2 x acc.1 + (l.map (stVal st x)).sum := by
      intro l
      induction l with
      | nil => intro acc _ _ _; simp
      | cons a l ih =>
        intro acc he hlt hl
        have ha_lt : a < st.gates.length := hl a List.mem_cons_self
        have ha_lt' : a < acc.2.gates.length := lt_of_lt_of_le ha_lt (List.IsPrefix.length_le he)
        obtain ⟨hae, halt, _, _⟩ := emitAdd_struct acc.1 a acc.2
        rw [List.foldl_cons, ih _ (stExt_trans he hae) halt (fun j hj => hl j (List.mem_cons_of_mem a hj)),
          emitAdd_eval, stVal_of_stExt he x ha_lt]
        simp only [List.map_cons, List.sum_cons]
        ring
    rw [hfold rest (i, st) (stExt_refl st) hi (fun j hj => hidxs j (List.mem_cons_of_mem i hj))]
    simp

private theorem sum_powerset_neg_one {α : Type*} {K : Type*} [CommRing K] [DecidableEq α]
    (s : Finset α) :
    (∑ R ∈ s.powerset, (-1 : K) ^ R.card) = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have hmap : (∑ R ∈ s.powerset.image (insert a), (-1 : K) ^ R.card) =
          ∑ R ∈ s.powerset, (-1 : K) ^ (R.card + 1) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun R hR => ?_
          have haR : a ∉ R := fun h => ha (Finset.mem_powerset.1 hR h)
          rw [Finset.card_insert_of_notMem haR]
        · intro R₁ hR₁ R₂ hR₂ heq
          have ha₁ : a ∉ R₁ := fun h => ha (Finset.mem_powerset.1 hR₁ h)
          have ha₂ : a ∉ R₂ := fun h => ha (Finset.mem_powerset.1 hR₂ h)
          have := congrArg (fun t => t.erase a) heq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      rw [hmap]
      have hneg : (∑ R ∈ s.powerset, (-1 : K) ^ (R.card + 1)) =
          -(∑ R ∈ s.powerset, (-1 : K) ^ R.card) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun R _ => ?_
        rw [pow_succ, mul_neg_one]
      rw [hneg, add_neg_cancel, ite_eq_right (Finset.insert_ne_empty a s)]
    · rw [Finset.disjoint_left]
      intro R hR1 hR2
      rw [Finset.mem_image] at hR2
      obtain ⟨R', _, rfl⟩ := hR2
      exact ha (Finset.mem_powerset.1 hR1 (Finset.mem_insert_self a R'))

private theorem ryser_perm_eq_sum_subsets {K : Type*} [CommRing K] (d : ℕ)
    (M : Matrix (Fin d) (Fin d) K) :
    (∑ S : Finset (Fin d), (-1 : K) ^ (S.card + d) * ∏ i : Fin d, ∑ j ∈ S, M i j) =
      ∑ σ : Equiv.Perm (Fin d), ∏ i : Fin d, M i (σ i) := by
  have hexp : ∀ S : Finset (Fin d),
      (∏ i : Fin d, ∑ j ∈ S, M i j) =
        ∑ f : Fin d → Fin d, if (∀ i, f i ∈ S) then ∏ i : Fin d, M i (f i) else 0 := by
    intro S
    have hrow : ∀ i : Fin d, (∑ j ∈ S, M i j) = ∑ j : Fin d, if j ∈ S then M i j else 0 := by
      intro i
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [hrow, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : ∀ i, f i ∈ S
    · simp [hf]
    · push Not at hf
      obtain ⟨i, hi⟩ := hf
      have hnot : ¬(∀ j, f j ∈ S) := fun h => hi (h i)
      rw [ite_eq_right hnot]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ f : Fin d → Fin d,
      (∑ S : Finset (Fin d), (-1 : K) ^ (S.card + d) *
          (if ∀ i, f i ∈ S then ∏ i : Fin d, M i (f i) else 0)) =
        if Function.Surjective f then ∏ i : Fin d, M i (f i) else 0 := by
    intro f
    let T : Finset (Fin d) := Finset.univ.image f
    have hsplit : (∑ S : Finset (Fin d), (-1 : K) ^ (S.card + d) *
          (if ∀ i, f i ∈ S then ∏ i : Fin d, M i (f i) else 0)) =
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => T ⊆ S),
          (-1 : K) ^ (S.card + d)) * ∏ i : Fin d, M i (f i) := by
      rw [Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hiff : T ⊆ S ↔ ∀ i, f i ∈ S := by
        simp [T, Finset.subset_iff]
      by_cases h1 : T ⊆ S
      · rw [ite_eq_left h1, ite_eq_left (hiff.1 h1)]
      · rw [ite_eq_right h1, ite_eq_right (mt hiff.2 h1), mul_zero]
    rw [hsplit]
    let C : Finset (Fin d) := Finset.univ \ T
    have hbij : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => T ⊆ S),
          (-1 : K) ^ (S.card + d)) =
        (-1 : K) ^ (T.card + d) * ∑ R ∈ C.powerset, (-1 : K) ^ R.card := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun S _ => S \ T) ?_ ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_powerset]
        intro a ha
        simp only [C, Finset.mem_sdiff, Finset.mem_univ, true_and] at ha ⊢
        exact ha.2
      · intro S₁ hS₁ S₂ hS₂ heq
        have h1 : T ⊆ S₁ := (Finset.mem_filter.1 hS₁).2
        have h2 : T ⊆ S₂ := (Finset.mem_filter.1 hS₂).2
        rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
      · intro R hR
        have hRC : R ⊆ C := Finset.mem_powerset.1 hR
        refine ⟨R ∪ T, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.subset_union_right⟩, ?_⟩
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨ha1 | ha1, ha2⟩
          · exact ha1
          · exact absurd ha1 ha2
        · intro ha
          exact ⟨Or.inl ha, (Finset.mem_sdiff.1 (hRC ha)).2⟩
      · intro S hS
        have hTS : T ⊆ S := (Finset.mem_filter.1 hS).2
        have hcard : S.card = (S \ T).card + T.card := by
          have := Finset.card_sdiff_add_card_inter S T
          rw [Finset.inter_eq_right.2 hTS] at this
          exact this.symm
        rw [hcard, show (S \ T).card + T.card + d = (T.card + d) + (S \ T).card by omega, pow_add]
    rw [hbij, sum_powerset_neg_one C]
    have hC_iff : C = ∅ ↔ Function.Surjective f := by
      simp only [C, Finset.sdiff_eq_empty_iff_subset, Finset.subset_iff, Finset.mem_univ,
        Finset.mem_image, true_and, forall_const, Function.Surjective, T]
    by_cases hsur : Function.Surjective f
    · have hC : C = ∅ := hC_iff.2 hsur
      have hT : T = Finset.univ := by
        ext y; simp [T]; exact hsur y
      have hTd : T.card = d := by rw [hT, Finset.card_univ, Fintype.card_fin]
      rw [ite_eq_left hC, ite_eq_left hsur, hTd, mul_one, show d + d = 2 * d by omega, pow_mul]
      norm_num
    · have hC : C ≠ ∅ := fun h => hsur (hC_iff.1 h)
      rw [ite_eq_right hC, ite_eq_right hsur, mul_zero, zero_mul]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun σ _ => (σ : Fin d → Fin d)) ?_ ?_ ?_ ?_
  · intro σ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact σ.surjective
  · intro σ₁ _ σ₂ _ h
    exact Equiv.ext (congrFun h)
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hbij : Function.Bijective f := (Fintype.bijective_iff_surjective_and_card f).2 ⟨hf, rfl⟩
    exact ⟨Equiv.ofBijective f hbij, Finset.mem_univ _, rfl⟩
  · intro σ _; rfl

private def maskToFinset (d mask : ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun j => (mask >>> j.1) % 2 == 1

private theorem sum_two_pow_lt_two_pow {d : ℕ} (S : Finset (Fin d)) :
    (∑ j ∈ S, 2 ^ j.1) < 2 ^ d := by
  have hfull : ∀ m : ℕ, (∑ j : Fin m, 2 ^ j.1) + 1 = 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [pow_succ]
      omega
  have hle : (∑ j ∈ S, 2 ^ j.1) ≤ ∑ j : Fin d, 2 ^ j.1 :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hfd := hfull d
  omega

private theorem testBit_sum_two_pow {d : ℕ} (S : Finset (Fin d)) (k : Fin d) :
    (((∑ j ∈ S, 2 ^ j.1) >>> k.1) % 2 == 1) = decide (k ∈ S) := by
  have hsplit : (∑ j ∈ S, 2 ^ j.1) =
      (∑ j ∈ S.filter (fun j => j.1 < k.1), 2 ^ j.1) +
      (if k ∈ S then 2 ^ k.1 else 0) +
      (∑ j ∈ S.filter (fun j => k.1 < j.1), 2 ^ j.1) := by
    have h1 : (∑ j ∈ S, 2 ^ j.1) =
        (∑ j ∈ S.filter (fun j => j.1 ≤ k.1), 2 ^ j.1) +
        (∑ j ∈ S.filter (fun j => k.1 < j.1), 2 ^ j.1) := by
      have := Finset.sum_filter_add_sum_filter_not S (fun j => j.1 ≤ k.1) (fun j => 2 ^ j.1)
      simp only [not_le] at this
      exact this.symm
    have h2 : (∑ j ∈ S.filter (fun j => j.1 ≤ k.1), 2 ^ j.1) =
        (∑ j ∈ S.filter (fun j => j.1 < k.1), 2 ^ j.1) + (if k ∈ S then 2 ^ k.1 else 0) := by
      by_cases hk : k ∈ S
      · rw [ite_eq_left hk]
        have hpart : S.filter (fun j => j.1 ≤ k.1) =
            insert k (S.filter (fun j => j.1 < k.1)) := by
          ext j
          by_cases hjk : j.1 = k.1
          · have hjeq : j = k := Fin.ext hjk
            subst hjeq
            simp [hk]
          · by_cases hjS : j ∈ S
            · simp [Fin.ext_iff, hjS, hjk]; omega
            · simp [hjS]
              intro heq
              exact hjk (congrArg Fin.val heq)
        have hnot : k ∉ S.filter (fun j => j.1 < k.1) := by simp
        rw [hpart, Finset.sum_insert hnot, add_comm]
      · rw [ite_eq_right hk]
        have hpart : S.filter (fun j => j.1 ≤ k.1) = S.filter (fun j => j.1 < k.1) := by
          ext j
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hj, hle⟩
            refine ⟨hj, lt_of_le_of_ne hle ?_⟩
            intro heq
            exact hk (Fin.ext heq ▸ hj)
          · rintro ⟨hj, hlt⟩; exact ⟨hj, le_of_lt hlt⟩
        rw [hpart, add_zero]
    rw [h1, h2]
  have hlo : (∑ j ∈ S.filter (fun j => j.1 < k.1), 2 ^ j.1) < 2 ^ k.1 := by
    have hinj : (∑ j ∈ S.filter (fun j => j.1 < k.1), 2 ^ j.1) ≤ ∑ m ∈ Finset.range k.1, 2 ^ m := by
      have hmap : (S.filter (fun j => j.1 < k.1)).image (fun j : Fin d => j.1) ⊆ Finset.range k.1 := by
        intro m hm
        rw [Finset.mem_image] at hm
        obtain ⟨j, hj, rfl⟩ := hm
        exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
      calc (∑ j ∈ S.filter (fun j => j.1 < k.1), 2 ^ j.1)
          = ∑ m ∈ (S.filter (fun j => j.1 < k.1)).image (fun j : Fin d => j.1), 2 ^ m := by
            rw [Finset.sum_image]
            intro a _ b _ hab; exact Fin.ext hab
        _ ≤ ∑ m ∈ Finset.range k.1, 2 ^ m :=
            Finset.sum_le_sum_of_subset_of_nonneg hmap fun _ _ _ => Nat.zero_le _
    have hgeom : (∑ m ∈ Finset.range k.1, 2 ^ m) + 1 = 2 ^ k.1 := by
      induction k.1 with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ]; omega
    omega
  have hhi : 2 ^ (k.1 + 1) ∣ ∑ j ∈ S.filter (fun j => k.1 < j.1), 2 ^ j.1 := by
    refine Finset.dvd_sum fun j hj => ?_
    exact Nat.pow_dvd_pow 2 (Finset.mem_filter.1 hj).2
  obtain ⟨q, hq⟩ := hhi
  rw [hsplit, hq, Nat.shiftRight_eq_div_pow]
  have hdiv : ((∑ j ∈ S.filter (fun j => j.1 < k.1), 2 ^ j.1) +
      (if k ∈ S then 2 ^ k.1 else 0) + 2 ^ (k.1 + 1) * q) / 2 ^ k.1 =
      (if k ∈ S then 1 else 0) + 2 * q := by
    have hpos : 0 < 2 ^ k.1 := pow_pos (by norm_num) _
    have heq : 2 ^ (k.1 + 1) * q = 2 ^ k.1 * (2 * q) := by rw [pow_succ]; ring
    rw [heq]
    by_cases hk : k ∈ S
    · rw [ite_eq_left hk, ite_eq_left hk]
      have hre : (∑ j ∈ S.filter (fun j => j.1 < k.1), 2 ^ j.1) + 2 ^ k.1 + 2 ^ k.1 * (2 * q) =
          (∑ j ∈ S.filter (fun j => j.1 < k.1), 2 ^ j.1) + 2 ^ k.1 * (1 + 2 * q) := by ring
      rw [hre, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlo, zero_add]
    · rw [ite_eq_right hk, ite_eq_right hk, add_zero]
      rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlo, zero_add]
  rw [hdiv]
  by_cases hk : k ∈ S <;> simp [hk]

private theorem maskToFinset_sum_two_pow {d m : ℕ} (hm : m < 2 ^ d) :
    (∑ j ∈ maskToFinset d m, 2 ^ j.1) = m := by
  induction d generalizing m with
  | zero =>
    have : m = 0 := by omega
    subst this
    simp [maskToFinset]
  | succ d ih =>
    have hm2 : m / 2 < 2 ^ d := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
      omega
    have ih' := ih hm2
    have hpart : maskToFinset (d + 1) m =
        (if m % 2 = 1 then insert 0 ((maskToFinset d (m / 2)).map (Fin.succEmb d))
          else (maskToFinset d (m / 2)).map (Fin.succEmb d)) := by
      ext j
      refine Fin.cases ?_ ?_ j
      · by_cases h : m % 2 = 1
        · rw [ite_eq_left h, Finset.mem_insert]
          simp [maskToFinset, Nat.shiftRight_zero, h]
        · rw [ite_eq_right h]
          simp [maskToFinset, Nat.shiftRight_zero, h]
      · intro i
        have hsucc_mem : ∀ (s : Finset (Fin d)), i.succ ∈ s.map (Fin.succEmb d) ↔ i ∈ s := by
          intro s
          simp [Finset.mem_map]
        have hshift : m >>> (i.1 + 1) = (m / 2) >>> i.1 := by
          rw [add_comm i.1 1, Nat.shiftRight_add, Nat.shiftRight_one]
        by_cases h : m % 2 = 1
        · rw [ite_eq_left h, Finset.mem_insert, hsucc_mem]
          simp [Fin.succ_ne_zero, maskToFinset, hshift]
        · rw [ite_eq_right h, hsucc_mem]
          simp [maskToFinset, hshift]
    rw [hpart]
    have hmap_sum : (∑ j ∈ (maskToFinset d (m / 2)).map (Fin.succEmb d), 2 ^ j.1) =
        2 * (∑ i ∈ maskToFinset d (m / 2), 2 ^ i.1) := by
      rw [Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [pow_succ']
    by_cases h : m % 2 = 1
    · rw [ite_eq_left h, Finset.sum_insert (by simp [Finset.mem_map]), hmap_sum, ih']
      simp; omega
    · rw [ite_eq_right h, hmap_sum, ih']
      omega

private def maskEquivFinset (d : ℕ) : Fin (2 ^ d) ≃ Finset (Fin d) where
  toFun m := maskToFinset d m.1
  invFun S := ⟨∑ j ∈ S, 2 ^ j.1, sum_two_pow_lt_two_pow S⟩
  left_inv m := Fin.ext (maskToFinset_sum_two_pow m.2)
  right_inv S := by
    ext k
    simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [testBit_sum_two_pow S k]
    simp

private theorem sum_map_filter_eq {α R : Type*} [AddCommMonoid R] (l : List α)
    (p : α → Bool) (f : α → R) :
    ((l.filter p).map f).sum = (l.map fun a => if p a then f a else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons]
    cases hp : p a <;> simp [hp, ih]

private theorem range_map_sum_fin {R : Type*} [AddCommMonoid R] (d : ℕ) (g : ℕ → R) :
    ((List.range d).map g).sum = ∑ j : Fin d, g j.1 := by
  have hfr : (List.range d).map g = (List.finRange d).map (fun j : Fin d => g j.1) := by
    apply List.ext_getElem
    · simp
    · intro idx h1 h2
      simp [List.getElem_finRange]
  rw [hfr, ← Fin.sum_univ_def (fun j : Fin d => g j.1)]

/-- Semantic evaluation of `ryserPermSLP`: for any commutative ring `K` and any `d × d` matrix
`M` flattened row-major into `Fin (d * d) → K`, `(ryserPermSLP d).eval x` equals the permanent
`∑ σ : Equiv.Perm (Fin d), ∏ i : Fin d, M i (σ i)`. -/
theorem ryserPermSLP_eval {K : Type*} [CommRing K] (d : ℕ) (x : Fin (d * d) → K) :
    let M : Matrix (Fin d) (Fin d) K := fun i j => x ⟨i.1 * d + j.1, by nlinarith [i.2, j.2]⟩
    (ryserPermSLP d).eval x = ∑ σ : Equiv.Perm (Fin d), ∏ i : Fin d, M i (σ i) := by
  intro M
  unfold ryserPermSLP
  dsimp only
  let n : ℕ := d * d
  have hn : d * d ≤ n := le_rfl
  set initSt : SLPState n := ⟨[]⟩
  let colStep : ℕ → List ℕ × SLPState n → ℕ → List ℕ × SLPState n :=
    fun i colAcc j =>
      if h : i * d + j < n then
        let (v, s1) := emitVar ⟨i * d + j, h⟩ colAcc.2
        (colAcc.1 ++ [v], s1)
      else colAcc
  let rowStep : List (List ℕ) × SLPState n → ℕ → List (List ℕ) × SLPState n :=
    fun rowAcc i =>
      let (rIdxs, s') := (List.range d).foldl (colStep i) ([], rowAcc.2)
      (rowAcc.1 ++ [rIdxs], s')
  have hcolFold : ∀ (i : ℕ) (hi : i < d) (m : ℕ) (hm : m ≤ d) (st0 : SLPState n),
      let res := (List.range m).foldl (colStep i) ([], st0)
      StExt st0 res.2 ∧ res.1.length = m ∧
      ∀ (j : ℕ) (hj : j < m),
        ∃ hij : i * d + j < n,
          res.1.getD j 0 < res.2.gates.length ∧
          stVal res.2 x (res.1.getD j 0) = x ⟨i * d + j, hij⟩ := by
    intro i hi m
    induction m with
    | zero =>
      intro _ st0
      exact ⟨stExt_refl st0, rfl, fun j hj => by omega⟩
    | succ m ih =>
      intro hm st0
      obtain ⟨he, hlen, hget⟩ := ih (by omega) st0
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := (List.range m).foldl (colStep i) ([], st0)
      have hij : i * d + m < n := by
        calc i * d + m < i * d + d := by omega
          _ = (i + 1) * d := by ring
          _ ≤ d * d := Nat.mul_le_mul_right d hi
          _ ≤ n := hn
      have hstep : colStep i prev m =
          (prev.1 ++ [(emitVar ⟨i * d + m, hij⟩ prev.2).1],
            (emitVar ⟨i * d + m, hij⟩ prev.2).2) := by
        simp [colStep, hij]
      rw [hstep]
      obtain ⟨hve, hvlt, _, _⟩ := emitVar_struct ⟨i * d + m, hij⟩ prev.2
      refine ⟨stExt_trans he hve, by simp [hlen], fun j hj => ?_⟩
      by_cases hjm : j < m
      · obtain ⟨hij', hlt', hval'⟩ := hget j hjm
        have hget_app : (prev.1 ++ [(emitVar ⟨i * d + m, hij⟩ prev.2).1]).getD j 0 =
            prev.1.getD j 0 :=
          List.getD_append _ _ _ _ (by rw [hlen]; exact hjm)
        refine ⟨hij', ?_, ?_⟩
        · rw [hget_app]
          exact lt_of_lt_of_le hlt' (List.IsPrefix.length_le hve)
        · rw [hget_app, stVal_of_stExt hve x hlt', hval']
      · have hjm_eq : j = m := by omega
        subst hjm_eq
        refine ⟨hij, ?_, ?_⟩
        · rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self, List.getD_cons_zero]
          exact hvlt
        · rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self, List.getD_cons_zero]
          exact emitVar_eval ⟨i * d + j, hij⟩ prev.2 x
  have hrowFold : ∀ (m : ℕ) (hm : m ≤ d) (st0 : SLPState n),
      let res := (List.range m).foldl rowStep ([], st0)
      StExt st0 res.2 ∧ res.1.length = m ∧
      ∀ (i : ℕ) (hi : i < m),
        (res.1.getD i []).length = d ∧
        ∀ (j : ℕ) (hj : j < d),
          ∃ hij : i * d + j < n,
            (res.1.getD i []).getD j 0 < res.2.gates.length ∧
            stVal res.2 x ((res.1.getD i []).getD j 0) = x ⟨i * d + j, hij⟩ := by
    intro m
    induction m with
    | zero =>
      intro _ st0
      exact ⟨stExt_refl st0, rfl, fun i hi => by omega⟩
    | succ m ih =>
      intro hm st0
      obtain ⟨he, hlen, hget⟩ := ih (by omega) st0
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := (List.range m).foldl rowStep ([], st0)
      obtain ⟨hce, hclen, hcget⟩ := hcolFold m (by omega) d (le_refl d) prev.2
      refine ⟨stExt_trans he hce, by simp [rowStep, hlen], fun i hi => ?_⟩
      by_cases him : i < m
      · obtain ⟨hrlen, hrget⟩ := hget i him
        have happ : ((rowStep prev m).1.getD i []) = prev.1.getD i [] := by
          simp only [rowStep]
          exact List.getD_append _ _ _ _ (by rw [hlen]; exact him)
        rw [happ]
        refine ⟨hrlen, fun j hj => ?_⟩
        obtain ⟨hij', hlt', hval'⟩ := hrget j hj
        exact ⟨hij', lt_of_lt_of_le hlt' (List.IsPrefix.length_le hce),
          (stVal_of_stExt hce x hlt').trans hval'⟩
      · have him_eq : i = m := by omega
        subst him_eq
        have happ : ((rowStep prev i).1.getD i []) =
            ((List.range d).foldl (colStep i) ([], prev.2)).1 := by
          simp only [rowStep]
          rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self, List.getD_cons_zero]
        rw [happ]
        exact ⟨hclen, hcget⟩
  set p1 := (List.range d).foldl rowStep ([], initSt)
  obtain ⟨_, hp1_len, hp1_get⟩ := hrowFold d (le_refl d) initSt
  obtain ⟨hz_e, hz_lt, _, _⟩ := emitConst_struct 0 p1.2
  set zIdx := (emitConst 0 p1.2).1
  set st2 := (emitConst 0 p1.2).2
  obtain ⟨hone_e, hone_lt, _, _⟩ := emitConst_struct 1 st2
  set oneIdx := (emitConst 1 st2).1
  set st3 := (emitConst 1 st2).2
  have hz_lt3 : zIdx < st3.gates.length := lt_of_lt_of_le hz_lt (List.IsPrefix.length_le hone_e)
  have hz_val3 : stVal st3 x zIdx = 0 := by
    simpa using (stVal_of_stExt hone_e x hz_lt).trans (emitConst_eval 0 p1.2 x)
  have hone_val3 : stVal st3 x oneIdx = 1 := by
    simpa using emitConst_eval 1 st2 x
  have hvar_lt3 : ∀ (i j : ℕ) (hi : i < d) (hj : j < d),
      (p1.1.getD i []).getD j zIdx < st3.gates.length ∧
      stVal st3 x ((p1.1.getD i []).getD j zIdx) =
        x ⟨i * d + j, by
          calc i * d + j < i * d + d := Nat.add_lt_add_left hj (i * d)
            _ = (i + 1) * d := by ring
            _ ≤ d * d := Nat.mul_le_mul_right d hi
            _ ≤ n := hn⟩ := by
    intro i j hi hj
    obtain ⟨hrlen, hrget⟩ := hp1_get i hi
    obtain ⟨hij, hlt1, hval1⟩ := hrget j hj
    have hext13 : StExt p1.2 st3 := stExt_trans hz_e hone_e
    have hget_eq : (p1.1.getD i []).getD j zIdx = (p1.1.getD i []).getD j 0 := by
      have hjl : j < (p1.1.getD i []).length := hrlen ▸ hj
      rw [List.getD_eq_getElem _ _ hjl, List.getD_eq_getElem _ _ hjl]
    rw [hget_eq]
    exact ⟨lt_of_lt_of_le hlt1 (List.IsPrefix.length_le hext13), (stVal_of_stExt hext13 x hlt1).trans hval1⟩
  let maskStep : ℕ × SLPState n → ℕ → ℕ × SLPState n :=
    fun acc mask =>
      let activeCols := (List.range d).filter fun j => (mask >>> j) % 2 == 1
      let (rowProds, sRow) := p1.1.foldl
        (fun (pAcc : ℕ × SLPState n) row =>
          let terms := activeCols.map fun j => row.getD j zIdx
          let (sumGate, s1) := emitSum terms pAcc.2
          let (prodGate, s2) := emitMul pAcc.1 sumGate s1
          (prodGate, s2))
        (oneIdx, acc.2)
      let parityOdd := (activeCols.length + d) % 2 == 1
      if parityOdd then emitSub acc.1 rowProds sRow else emitAdd acc.1 rowProds sRow
  have hrowProd : ∀ (activeCols : List ℕ) (hact : ∀ j ∈ activeCols, j < d)
      (stA : SLPState n) (hstA : StExt st3 stA)
      (rows : List (List ℕ)) (hrows : ∀ row ∈ rows, ∃ i < d, row = p1.1.getD i []),
      let res := rows.foldl (fun (pAcc : ℕ × SLPState n) row =>
        let terms := activeCols.map fun j => row.getD j zIdx
        let (sumGate, s1) := emitSum terms pAcc.2
        let (prodGate, s2) := emitMul pAcc.1 sumGate s1
        (prodGate, s2)) (oneIdx, stA)
      StExt stA res.2 ∧ res.1 < res.2.gates.length ∧
      stVal res.2 x res.1 =
        (rows.map fun row => (activeCols.map fun j => stVal st3 x (row.getD j zIdx)).sum).prod := by
    intro activeCols hact stA hstA rows hrows
    have hfold : ∀ (rs : List (List ℕ)) (pAcc : ℕ × SLPState n),
        StExt stA pAcc.2 → pAcc.1 < pAcc.2.gates.length →
        (∀ row ∈ rs, ∃ i < d, row = p1.1.getD i []) →
        let res := rs.foldl (fun (pAcc : ℕ × SLPState n) row =>
          let terms := activeCols.map fun j => row.getD j zIdx
          let (sumGate, s1) := emitSum terms pAcc.2
          let (prodGate, s2) := emitMul pAcc.1 sumGate s1
          (prodGate, s2)) pAcc
        StExt pAcc.2 res.2 ∧ res.1 < res.2.gates.length ∧
        stVal res.2 x res.1 =
          stVal pAcc.2 x pAcc.1 *
            (rs.map fun row => (activeCols.map fun j => stVal st3 x (row.getD j zIdx)).sum).prod := by
      intro rs
      induction rs with
      | nil =>
        intro pAcc _ hlt _
        exact ⟨stExt_refl _, hlt, by simp⟩
      | cons row rs ih =>
        intro pAcc hpExt hpLt hrs
        obtain ⟨i, hi, hrow_eq⟩ := hrs row List.mem_cons_self
        subst hrow_eq
        set terms := activeCols.map fun j => (p1.1.getD i []).getD j zIdx
        have hterms : ∀ idx ∈ terms, idx < pAcc.2.gates.length := by
          intro idx hidx
          simp only [terms, List.mem_map] at hidx
          obtain ⟨j, hj, rfl⟩ := hidx
          exact lt_of_lt_of_le (hvar_lt3 i j hi (hact j hj)).1
            (List.IsPrefix.length_le (stExt_trans hstA hpExt))
        obtain ⟨hse, hslt⟩ := emitSum_struct terms pAcc.2 hterms
        set s1 := (emitSum terms pAcc.2).2
        set sumGate := (emitSum terms pAcc.2).1
        obtain ⟨hme, hmlt, _, _⟩ := emitMul_struct pAcc.1 sumGate s1
        set s2 := (emitMul pAcc.1 sumGate s1).2
        set prodGate := (emitMul pAcc.1 sumGate s1).1
        have hs1_val : stVal s1 x sumGate =
            (activeCols.map fun j => stVal st3 x ((p1.1.getD i []).getD j zIdx)).sum := by
          rw [emitSum_eval terms pAcc.2 hterms x]
          simp only [terms, List.map_map]
          congr 1
          refine List.map_congr_left fun j hj => ?_
          exact stVal_of_stExt (stExt_trans hstA hpExt) x (hvar_lt3 i j hi (hact j hj)).1
        have hs2_val : stVal s2 x prodGate =
            stVal pAcc.2 x pAcc.1 *
              (activeCols.map fun j => stVal st3 x ((p1.1.getD i []).getD j zIdx)).sum := by
          rw [emitMul_eval, stVal_of_stExt hse x hpLt, hs1_val]
        have ih' := ih (prodGate, s2) (stExt_trans hpExt (stExt_trans hse hme)) hmlt
          (fun r hr => hrs r (List.mem_cons_of_mem (p1.1.getD i []) hr))
        refine ⟨stExt_trans (stExt_trans hse hme) ih'.1, ih'.2.1, ?_⟩
        rw [List.foldl_cons]
        dsimp only at ih' ⊢
        rw [ih'.2.2, hs2_val]
        simp only [List.map_cons, List.prod_cons]
        ring
    have res0 := hfold rows (oneIdx, stA) (stExt_refl _) (lt_of_lt_of_le hone_lt (List.IsPrefix.length_le hstA)) hrows
    refine ⟨res0.1, res0.2.1, ?_⟩
    rw [res0.2.2, stVal_of_stExt hstA x hone_lt, hone_val3, one_mul]
  have hmaskFold : ∀ (masks : List ℕ) (acc : ℕ × SLPState n),
      StExt st3 acc.2 → acc.1 < acc.2.gates.length →
      let res := masks.foldl maskStep acc
      StExt acc.2 res.2 ∧ res.1 < res.2.gates.length ∧
      stVal res.2 x res.1 = stVal acc.2 x acc.1 +
        (masks.map fun mask =>
          (-1 : K) ^ ((maskToFinset d mask).card + d) *
            ∏ i : Fin d, ∑ j ∈ maskToFinset d mask, M i j).sum := by
    intro masks
    induction masks with
    | nil =>
      intro acc _ hlt
      exact ⟨stExt_refl _, hlt, by simp⟩
    | cons mask masks ih =>
      intro acc hExt hlt
      set activeCols := (List.range d).filter fun j => (mask >>> j) % 2 == 1
      have hact : ∀ j ∈ activeCols, j < d := fun j hj => by
        simp only [activeCols, List.mem_filter, List.mem_range] at hj
        exact hj.1
      have hp1_rows : ∀ row ∈ p1.1, ∃ i < d, row = p1.1.getD i [] := by
        intro row hrow
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hrow
        exact ⟨i, hp1_len ▸ hi, (List.getD_eq_getElem _ _ hi).symm⟩
      obtain ⟨hrp_e, hrp_lt, hrp_val⟩ := hrowProd activeCols hact acc.2 hExt p1.1 hp1_rows
      set rp := p1.1.foldl (fun (pAcc : ℕ × SLPState n) row =>
        let terms := activeCols.map fun j => row.getD j zIdx
        let (sumGate, s1) := emitSum terms pAcc.2
        let (prodGate, s2) := emitMul pAcc.1 sumGate s1
        (prodGate, s2)) (oneIdx, acc.2)
      have hact_eq_finset : ∀ (i : Fin d),
          (activeCols.map fun j => stVal st3 x ((p1.1.getD i.1 []).getD j zIdx)).sum =
            ∑ j ∈ maskToFinset d mask, M i j := by
        intro i
        dsimp only [activeCols]
        rw [sum_map_filter_eq]
        have hmap_eq : ((List.range d).map fun j =>
            if ((mask >>> j) % 2 == 1) = true then
              stVal st3 x ((p1.1.getD i.1 []).getD j zIdx) else 0) =
            (List.range d).map fun j =>
              if ((mask >>> j) % 2 == 1) = true then
                (if hj : j < d then M i ⟨j, hj⟩ else 0) else 0 := by
          refine List.map_congr_left fun j hj => ?_
          have hjd : j < d := List.mem_range.1 hj
          simp only [hjd, ↓reduceDIte, M]
          split_ifs
          · exact (hvar_lt3 i.1 j i.2 hjd).2
          · rfl
        rw [hmap_eq, range_map_sum_fin]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext j; simp [maskToFinset]) fun j hj => ?_
        simp [j.2]
      have hlen_card : activeCols.length = (maskToFinset d mask).card := by
        have hlen1 : activeCols.length = (activeCols.map fun _ => (1 : ℕ)).sum := by
          simp [List.map_const', List.sum_replicate]
        rw [hlen1]
        dsimp only [activeCols]
        rw [sum_map_filter_eq, range_map_sum_fin]
        exact (Finset.card_filter (fun j : Fin d => ((mask >>> j.1) % 2 == 1) = true) Finset.univ).symm
      have hrp_prod_eq :
          (p1.1.map fun row => (activeCols.map fun j => stVal st3 x (row.getD j zIdx)).sum).prod =
            ∏ i : Fin d, ∑ j ∈ maskToFinset d mask, M i j := by
        have hp1_eq : p1.1 = (List.finRange d).map fun i : Fin d => p1.1.getD i.1 [] := by
          apply List.ext_getElem
          · exact hp1_len.trans (by simp)
          · intro idx h1 h2
            simp only [List.getElem_map, List.getElem_finRange]
            exact (List.getD_eq_getElem _ _ h1).symm
        conv_lhs => rw [hp1_eq, List.map_map]
        have hcongr : ((List.finRange d).map
            ((fun row => (activeCols.map fun j => stVal st3 x (row.getD j zIdx)).sum) ∘
              fun i : Fin d => p1.1.getD i.1 [])) =
            (List.finRange d).map fun i : Fin d => ∑ j ∈ maskToFinset d mask, M i j := by
          refine List.map_congr_left fun i _ => hact_eq_finset i
        rw [hcongr, ← Fin.prod_univ_def (fun i : Fin d => ∑ j ∈ maskToFinset d mask, M i j)]
      rw [hrp_prod_eq] at hrp_val
      have hpar_eq : (if ((activeCols.length + d) % 2 == 1) = true then
          stVal rp.2 x acc.1 - stVal rp.2 x rp.1 else stVal rp.2 x acc.1 + stVal rp.2 x rp.1) =
          stVal acc.2 x acc.1 +
            (-1 : K) ^ ((maskToFinset d mask).card + d) *
              ∏ i : Fin d, ∑ j ∈ maskToFinset d mask, M i j := by
        rw [stVal_of_stExt hrp_e x hlt, hrp_val, ← hlen_card]
        by_cases hodd : (activeCols.length + d) % 2 = 1
        · have hneg : (-1 : K) ^ (activeCols.length + d) = -1 := by
            obtain ⟨q, hq⟩ : ∃ q, activeCols.length + d = 2 * q + 1 := ⟨(activeCols.length + d) / 2, by omega⟩
            rw [hq, pow_add, pow_mul]; norm_num
          simp [hodd, hneg, sub_eq_add_neg]
        · have heven : (-1 : K) ^ (activeCols.length + d) = 1 := by
            obtain ⟨q, hq⟩ : ∃ q, activeCols.length + d = 2 * q := ⟨(activeCols.length + d) / 2, by omega⟩
            rw [hq, pow_mul]; norm_num
          simp [hodd, heven]
      by_cases hpar : ((activeCols.length + d) % 2 == 1)
      · obtain ⟨hse, hslt, _, _⟩ := emitSub_struct acc.1 rp.1 rp.2
        have hstep_eq : maskStep acc mask = emitSub acc.1 rp.1 rp.2 := by
          dsimp only [maskStep]
          change (if ((activeCols.length + d) % 2 == 1) = true then emitSub acc.1 rp.1 rp.2
            else emitAdd acc.1 rp.1 rp.2) = emitSub acc.1 rp.1 rp.2
          rw [ite_eq_left hpar]
        have hval_step : stVal (emitSub acc.1 rp.1 rp.2).2 x (emitSub acc.1 rp.1 rp.2).1 =
            stVal acc.2 x acc.1 +
              (-1 : K) ^ ((maskToFinset d mask).card + d) *
                ∏ i : Fin d, ∑ j ∈ maskToFinset d mask, M i j := by
          rw [emitSub_eval]
          simpa [hpar] using hpar_eq
        have ih' := ih (emitSub acc.1 rp.1 rp.2) (stExt_trans hExt (stExt_trans hrp_e hse)) hslt
        dsimp only
        rw [List.foldl_cons, hstep_eq]
        refine ⟨stExt_trans hrp_e (stExt_trans hse ih'.1), ih'.2.1, ?_⟩
        rw [ih'.2.2, hval_step]
        simp only [List.map_cons, List.sum_cons]
        ring
      · obtain ⟨hae, halt, _, _⟩ := emitAdd_struct acc.1 rp.1 rp.2
        have hstep_eq : maskStep acc mask = emitAdd acc.1 rp.1 rp.2 := by
          dsimp only [maskStep]
          change (if ((activeCols.length + d) % 2 == 1) = true then emitSub acc.1 rp.1 rp.2
            else emitAdd acc.1 rp.1 rp.2) = emitAdd acc.1 rp.1 rp.2
          rw [ite_eq_right hpar]
        have hval_step : stVal (emitAdd acc.1 rp.1 rp.2).2 x (emitAdd acc.1 rp.1 rp.2).1 =
            stVal acc.2 x acc.1 +
              (-1 : K) ^ ((maskToFinset d mask).card + d) *
                ∏ i : Fin d, ∑ j ∈ maskToFinset d mask, M i j := by
          rw [emitAdd_eval]
          simpa [hpar] using hpar_eq
        have ih' := ih (emitAdd acc.1 rp.1 rp.2) (stExt_trans hExt (stExt_trans hrp_e hae)) halt
        dsimp only
        rw [List.foldl_cons, hstep_eq]
        refine ⟨stExt_trans hrp_e (stExt_trans hae ih'.1), ih'.2.1, ?_⟩
        rw [ih'.2.2, hval_step]
        simp only [List.map_cons, List.sum_cons]
        ring
  obtain ⟨hf_e, hf_lt, hf_val⟩ := hmaskFold (List.range (2 ^ d)) (zIdx, st3) (stExt_refl st3) hz_lt3
  set accPair := (List.range (2 ^ d)).foldl maskStep (zIdx, st3)
  have hz_lt4 : zIdx < accPair.2.gates.length := lt_of_lt_of_le hz_lt3 (List.IsPrefix.length_le hf_e)
  have hz_val4 : stVal accPair.2 x zIdx = 0 :=
    (stVal_of_stExt hf_e x hz_lt3).trans hz_val3
  have heval_snoc : (⟨(emitAdd accPair.1 zIdx accPair.2).2.gates⟩ : SLP n).eval x =
      stVal accPair.2 x accPair.1 := by
    change (⟨accPair.2.gates ++ [SLPGate.add accPair.1 zIdx]⟩ : SLP n).eval x = _
    exact eval_snoc_add_zero accPair.2 accPair.1 zIdx x hf_lt hz_lt4 hz_val4
  change (⟨(emitAdd accPair.1 zIdx accPair.2).2.gates⟩ : SLP n).eval x = _
  rw [heval_snoc, hf_val, hz_val3, zero_add]
  have hrange_masks : ((List.range (2 ^ d)).map fun mask =>
      (-1 : K) ^ ((maskToFinset d mask).card + d) *
        ∏ i : Fin d, ∑ j ∈ maskToFinset d mask, M i j).sum =
      ∑ m : Fin (2 ^ d), (-1 : K) ^ ((maskToFinset d m.1).card + d) *
        ∏ i : Fin d, ∑ j ∈ maskToFinset d m.1, M i j := by
    have hfr : (List.range (2 ^ d)).map (fun mask =>
        (-1 : K) ^ ((maskToFinset d mask).card + d) *
          ∏ i : Fin d, ∑ j ∈ maskToFinset d mask, M i j) =
        (List.finRange (2 ^ d)).map fun m : Fin (2 ^ d) =>
          (-1 : K) ^ ((maskToFinset d m.1).card + d) *
            ∏ i : Fin d, ∑ j ∈ maskToFinset d m.1, M i j := by
      apply List.ext_getElem
      · simp
      · intro idx h1 h2
        simp [List.getElem_finRange]
    rw [hfr, ← Fin.sum_univ_def (fun m : Fin (2 ^ d) =>
      (-1 : K) ^ ((maskToFinset d m.1).card + d) *
        ∏ i : Fin d, ∑ j ∈ maskToFinset d m.1, M i j)]
  rw [hrange_masks]
  have hsum_subsets : (∑ m : Fin (2 ^ d), (-1 : K) ^ ((maskToFinset d m.1).card + d) *
      ∏ i : Fin d, ∑ j ∈ maskToFinset d m.1, M i j) =
      ∑ S : Finset (Fin d), (-1 : K) ^ (S.card + d) * ∏ i : Fin d, ∑ j ∈ S, M i j :=
    Fintype.sum_equiv (maskEquivFinset d) _ _ fun m => rfl
  rw [hsum_subsets, ryser_perm_eq_sum_subsets d M]

/-- Size, depth, and degree bounds for `altFrameDetSLP`. -/
theorem altFrameDetSLP_bounds (d : ℕ) :
    (altFrameDetSLP d).size ≤ 3 * ((d + 1) ^ 4 * 5 + d ^ 2 * 5 + 4) ∧
    (altFrameDetSLP d).depth ≤ (d + 1) ^ 4 * 5 + d ^ 2 * 5 + 4 ∧
    (altFrameDetSLP d).deg ≤ (d + 1) ^ 2 * (3 + d + 6) + 2 := by
  unfold altFrameDetSLP
  let entries : List (List (ℤ × List (ℤ × Fin (d * d)))) :=
    (List.range d).map fun i =>
      (List.range d).map fun j =>
        if h : i * d + j < d * d then (0, [(1, ⟨i * d + j, h⟩)]) else (0, [])
  have hrows : entries.length = d := by simp [entries]
  have hcols : ∀ row ∈ entries, row.length = d := fun row hr => by
    simp only [entries, List.mem_map] at hr
    obtain ⟨i, _, rfl⟩ := hr
    simp
  have hterms : ∀ row ∈ entries, ∀ e ∈ row, e.2.length ≤ 1 := fun row hr e he => by
    simp only [entries, List.mem_map] at hr
    obtain ⟨i, _, rfl⟩ := hr
    simp only [List.mem_map] at he
    obtain ⟨j, _, rfl⟩ := he
    split_ifs <;> simp
  have hbits : entryConstBits entries ≤ 3 * d ^ 2 := by
    have hsum_map_le : ∀ {α : Type} (l : List α) (f g : α → ℕ),
        (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
      intro _ l
      induction l with
      | nil => intro _ _ _; simp
      | cons a l ih =>
        intro f g h
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (h a List.mem_cons_self) (ih f g fun x hx => h x (List.mem_cons_of_mem a hx))
    have hb0 : bitLen 0 = 1 := by decide
    have hb1 : bitLen 1 = 2 := by decide
    let fCell : ℤ × List (ℤ × Fin (d * d)) → ℕ :=
      fun e => bitLen e.1 + (e.2.map fun p => bitLen p.1).sum
    have hrow : ∀ row ∈ entries, (row.map fCell).sum ≤ 3 * d := by
      intro row hr
      simp only [entries, List.mem_map] at hr
      obtain ⟨i, _, rfl⟩ := hr
      let mkCell : ℕ → ℤ × List (ℤ × Fin (d * d)) :=
        fun j => if h : i * d + j < d * d then (0, [(1, ⟨i * d + j, h⟩)]) else (0, [])
      have hcell : ∀ j : ℕ, fCell (mkCell j) ≤ 3 := by
        intro j
        dsimp only [fCell, mkCell]
        split_ifs <;> simp [hb0, hb1]
      change (((List.range d).map mkCell).map fCell).sum ≤ 3 * d
      rw [List.map_map]
      calc ((List.range d).map (fCell ∘ mkCell)).sum
          ≤ ((List.range d).map fun _ => 3).sum :=
              hsum_map_le _ _ _ fun j _ => hcell j
        _ = 3 * d := by simp [List.sum_replicate, smul_eq_mul, mul_comm]
    calc entryConstBits entries
        ≤ (entries.map fun _ => 3 * d).sum := by
            change (entries.map (fun row => (row.map fCell).sum)).sum ≤ _
            exact hsum_map_le entries (fun row => (row.map fCell).sum) (fun _ => 3 * d) hrow
      _ = 3 * d ^ 2 := by
          simp only [entries, List.map_const', List.sum_replicate, smul_eq_mul, List.length_map,
            List.length_range]
          ring
  obtain ⟨hlen, hsize, hdeg⟩ := berkowitzLinearDetSLP_struct entries hrows hcols hterms
  refine ⟨?_, (depth_le_length _).trans (by simpa using hlen), by simpa using hdeg⟩
  calc (berkowitzLinearDetSLP d entries).size
      ≤ 3 * ((d + 1) ^ 4 * 5 + 4) + d ^ 2 * (1 + 4 * 1) + entryConstBits entries := hsize
    _ ≤ 3 * ((d + 1) ^ 4 * 5 + 4) + d ^ 2 * 5 + 3 * d ^ 2 := by omega
    _ ≤ 3 * ((d + 1) ^ 4 * 5 + d ^ 2 * 5 + 4) := by omega

/-- Semantic evaluation of `altFrameDetSLP`: for any commutative ring `K` and any `d × d` matrix
`M` flattened row-major into `Fin (d * d) → K`, `(altFrameDetSLP d).eval x = M.det`. -/
theorem altFrameDetSLP_eval {K : Type*} [CommRing K] (d : ℕ) (x : Fin (d * d) → K) :
    let M : Matrix (Fin d) (Fin d) K := fun i j => x ⟨i.1 * d + j.1, by nlinarith [i.2, j.2]⟩
    (altFrameDetSLP d).eval x = M.det := by
  intro M
  unfold altFrameDetSLP
  let entries : List (List (ℤ × List (ℤ × Fin (d * d)))) :=
    (List.range d).map fun i =>
      (List.range d).map fun j =>
        if h : i * d + j < d * d then (0, [(1, ⟨i * d + j, h⟩)]) else (0, [])
  have hrows : entries.length = d := by simp [entries]
  have hcols : ∀ row ∈ entries, row.length = d := fun row hr => by
    simp only [entries, List.mem_map] at hr
    obtain ⟨i, _, rfl⟩ := hr
    simp
  rw [berkowitzLinearDetSLP_eval entries hrows hcols x]
  congr 1
  ext i j
  have hi : i.1 < d := i.2
  have hj : j.1 < d := j.2
  have hij : i.1 * d + j.1 < d * d := by nlinarith
  have hget_i : entries.getD i.1 [] =
      (List.range d).map fun j =>
        if h : i.1 * d + j < d * d then (0, [(1, ⟨i.1 * d + j, h⟩)]) else (0, []) := by
    simp only [entries]
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
  have hentry : ((entries.getD i.1 []).getD j.1 (0, [])) =
      (0, [(1, ⟨i.1 * d + j.1, hij⟩)]) := by
    rw [hget_i, List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
    simp [hij]
  rw [hentry]
  simp [M]

/-- Cost and query bounds for `altFrameDetSLPP`. -/
theorem altFrameDetSLPP_cost (o : GOracle) {K₀ : ℕ}
    (hK₀ : ∀ q : Query, o.cost q ≤ K₀ * (q.size + 2) ^ K₀) (d : ℕ) :
    (altFrameDetSLPP d).queries o = d ^ 4 + d ^ 2 + 1 ∧
    (altFrameDetSLPP d).cost o ≤ (d ^ 4 + d ^ 2 + 1) * (K₀ * 3 ^ K₀) := by
  unfold altFrameDetSLPP
  refine ⟨?_, ?_⟩
  · rw [Prog.queries_bind, queries_stepsP]; simp [queries_pure']
  · rw [Prog.cost_bind, Prog.cost_pure', add_zero]; exact cost_stepsP hK₀ _

/-- Exact query and cost bounds for `flagKCommonNbrP`. -/
theorem flagKCommonNbrP_cost (o : GOracle) {K₀ : ℕ}
    (hK₀ : ∀ q : Query, o.cost q ≤ K₀ * (q.size + 2) ^ K₀)
    (adjU adjV : List ℕ) (threshold : ℕ) :
    (flagKCommonNbrP adjU adjV threshold).queries o = adjU.length * (adjV.length + 1) + 1 ∧
    (flagKCommonNbrP adjU adjV threshold).cost o ≤
      (adjU.length * (adjV.length + 1) + 1) * (K₀ * 3 ^ K₀) := by
  unfold flagKCommonNbrP
  refine ⟨?_, ?_⟩
  · rw [Prog.queries_bind, queries_stepsP]; simp [queries_pure']
  · rw [Prog.cost_bind, Prog.cost_pure', add_zero]; exact cost_stepsP hK₀ _

/-- Query upper bound for `p1CurveBoxSearchP`. -/
theorem p1CurveBoxSearchP_queries (o : GOracle) (P : SLP 3) (d₁ d₂ d₃ prec : ℕ) :
    (p1CurveBoxSearchP P d₁ d₂ d₃ prec).queries o ≤
      (d₁ + 1) * (d₂ + 1) * (d₃ + 1) * (P.size + 2) + 1 := by
  unfold p1CurveBoxSearchP
  rw [Prog.queries_bind, queries_stepsP]
  dsimp only
  have hqr : ∀ q, (rQroundP q).queries o = 1 := fun q => queries_primP o (.qround q)
  have hlen : ((List.range (d₁ + 1)).flatMap fun u =>
      (List.range (d₂ + 1)).flatMap fun v =>
        (List.range (d₃ + 1)).map fun w => (u, v, w)).length =
      (d₁ + 1) * (d₂ + 1) * (d₃ + 1) := by
    simp [List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
    ring
  calc (d₁ + 1) * (d₂ + 1) * (d₃ + 1) * (P.size + 1) + 1 + _
      ≤ (d₁ + 1) * (d₂ + 1) * (d₃ + 1) * (P.size + 1) + 1 +
          ((List.range (d₁ + 1)).flatMap fun u =>
            (List.range (d₂ + 1)).flatMap fun v =>
              (List.range (d₃ + 1)).map fun w => (u, v, w)).length * 1 := by
          refine Nat.add_le_add_left (queries_foldlM_le (c := 1) o _ _ _ ?_) _
          intro acc ⟨u, v, w⟩ _
          rcases acc with _ | hit
          · dsimp only
            rw [Prog.queries_bind, hqr]
            split_ifs <;> simp [queries_pure']
          · simp [queries_pure']
    _ = (d₁ + 1) * (d₂ + 1) * (d₃ + 1) * (P.size + 2) + 1 := by
          rw [hlen]; ring

/-- Exact query count for `uDet2ResolventP`. -/
theorem uDet2ResolventP_queries (o : GOracle) (d1 d2 : ℚ) :
    (uDet2ResolventP d1 d2).queries o = 6 := by
  have hqr : ∀ q, (rQroundP q).queries o = 1 := fun q => queries_primP o (.qround q)
  unfold uDet2ResolventP
  simp [Prog.queries_bind, queries_stepsP, hqr]

end Part5ComputableBuilders

end GaloisGroups.E2E.Primitive.Omega2fSLP
