import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.Induction

/-!
# Shared Even-Characteristic Orthogonal `K_{SN}` Bridge: `O⁻_6` Base and Unified API
(`OuterShared.Orth2fKSN.Bridge`)

This module is component (B2) of the shared bridge of
`handoff/blueprints/orth2f_ksn_blueprint.md`. It supplies

1. the concrete `O⁻_6(2^f)` base of the induction, packaged from
   `Omega2fSLP.O6Minus` (`o6m_E0_vanishes`, `o6m_pullback_exact`,
   `o6m_g0_schur_symmetry`, `o4m_three_point_rank_bump`,
   `o6m_nonvanishing_bounded_t`), together with the assembled base datum
   `O6mBaseData` and its bounded witness theorem `o6m_base_nonvanishing`
   (Theorem 1.4 of `notes/M4_Attack_O6m_and_Clifford2m.md`);
2. the cost of the validating builder `orth2fKSNBuildP` (`orth2fKSNBuildP_cost`);
3. the `PolyB` bound on the working precision (`orth2fKSNPrecBound_polyB`);
4. the unified Dickson-SLP API of the bridge `orth2fKSNDicksonSLPP`:
   `_invariant`, `_antiinvariant`, `_nonvanishing_dyadic`, `_measure_le`,
   `_cost`, all direct corollaries of `OuterShared.mProjKSNTschirnhausP_*`.
   `orth2fKSNDicksonSLPP_eval` is exported by `Orth2fKSN.Defs`.

The two local-model lemmas of `notes/M4_Attack_O6m_and_Clifford2m.md` (Lemma 1.1
`o6m_E0_vanishes`, Lemma 1.2 `g = -q⁻¹ h`) are used in their matrix form proved in
`Omega2fSLP.O6Minus`; the `q = 2^f` arithmetic of the decomposition is supplied by the
structure `O6mBaseData`.
-/

set_option autoImplicit false

open scoped BigOperators
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups.E2E.Primitive.OuterShared

/-! ## 1. The Concrete `O⁻_6(2^f)` Base -/

/- The local-model lemmas of `notes/M4_Attack_O6m_and_Clifford2m.md` §1, re-exported in the
`Orth2fKSN` namespace for the unified bridge API:

* `o6m_E0_vanishes` (Lemma 1.1): the constant term of the Schur expansion vanishes;
* `o6m_pullback_exact` (Lemma 1.2): the pullback multiplier is `-2 q (q² - 1) ≠ 0`, i.e.
  the exact form `g = -q⁻¹ h` of the base computation;
* `o6m_g0_schur_symmetry` (Lemma 1.2): the `g₀`-Schur complement is symmetric;
* `o4m_three_point_rank_bump` (Lemma 1.3): the `O⁻_4(q)` three-point rank bump to `q²`;
* `o6m_nonvanishing_bounded_t` (Theorem 1.4): the bounded witness `t ∈ {1, ..., q⁴}`;
* `o4m_gram_submatrix_det_ne_zero`, `block_e0_zero_det_coeff_ge`,
  `block_e0_zero_top_schur`, `det_scalar_add_const_allOnes`: the auxiliary matrix identities. -/
export GaloisGroups.E2E.Primitive.Omega2fSLP
  (o6m_E0_vanishes o6m_pullback_exact o6m_g0_schur_symmetry o4m_three_point_rank_bump
    o6m_nonvanishing_bounded_t o4m_gram_submatrix_det_ne_zero block_e0_zero_det_coeff_ge
    block_e0_zero_top_schur block_e0_zero_top_schur_inv det_scalar_add_const_allOnes)

/-- The assembled base datum of the `O⁻_6(2^f)` non-vanishing theorem: the field size `q`, the
matrix `A₀` with inverse `A₀inv`, the perturbation `A₁`, the `V_2'` block `B₁`, the row `c₀`, and the
`O⁻_4(q)` blocks `C', D'`, together with the hypothesis that the Schur factor at `t^{q⁴-1}` is
non-zero. This is the exact input of `o6m_nonvanishing_bounded_t`. -/
structure O6mBaseData where
  q : ℕ
  hq : 2 ≤ q
  A₀ : Matrix (Fin (q ^ 4)) (Fin (q ^ 4)) ℂ
  A₀inv : Matrix (Fin (q ^ 4)) (Fin (q ^ 4)) ℂ
  A₁ : Matrix (Fin (q ^ 4)) (Fin (q ^ 4)) ℂ
  hA₀l : A₀inv * A₀ = 1
  hA₀r : A₀ * A₀inv = 1
  B₁ : Matrix (Fin (q ^ 4)) (Fin (q ^ 2 + 1)) ℂ
  c₀ : Fin (q ^ 4) → ℂ
  C' : Matrix (Fin (q ^ 2)) (Fin (q ^ 4)) ℂ
  D' : Matrix (Fin (q ^ 2)) (Fin (q ^ 2 + 1)) ℂ
  hS_det : (Matrix.of (fun r j => Fin.cases
    (∑ i : Fin (q ^ 4), c₀ i * (A₀inv * B₁) i j) (fun k => D' k j) r) :
      Matrix (Fin (q ^ 2 + 1)) (Fin (q ^ 2 + 1)) ℂ).det ≠ 0

namespace O6mBaseData

/-- The lower-left block `[(c₀ j), (C' i j)]` of the `O⁻_6` matrix. -/
def botLeft (D : O6mBaseData) : Matrix (Fin (D.q ^ 2 + 1)) (Fin (D.q ^ 4)) ℂ :=
  fun r j => Fin.cases (D.c₀ j) (fun i => D.C' i j) r

/-- The lower-right block `[0, (D' i j)]` of the `O⁻_6` matrix. -/
def botRight (D : O6mBaseData) : Matrix (Fin (D.q ^ 2 + 1)) (Fin (D.q ^ 2 + 1)) ℂ :=
  fun r j => Fin.cases 0 (fun i => D.D' i j) r

/-- The `O⁻_6(2^f)` matrix polynomial `t • A₀ + A₁` in the top-left block. -/
noncomputable def Mpoly (D : O6mBaseData) :
    Matrix (Fin (D.q ^ 4) ⊕ Fin (D.q ^ 2 + 1)) (Fin (D.q ^ 4) ⊕ Fin (D.q ^ 2 + 1)) ℂ[X] :=
  Matrix.fromBlocks
    ((Polynomial.X : ℂ[X]) • (D.A₀.map Polynomial.C) + D.A₁.map Polynomial.C)
    (D.B₁.map Polynomial.C)
    (D.botLeft.map Polynomial.C)
    (D.botRight.map Polynomial.C)

/-- **The `O⁻_6(2^f)` base is non-vanishing at a bounded witness**: there is
`t ∈ {1, ..., q⁴}` with `det M_poly(t) ≠ 0`. This is Theorem 1.4 of
`notes/M4_Attack_O6m_and_Clifford2m.md`, in the matrix form proved by
`Omega2fSLP.o6m_nonvanishing_bounded_t`. -/
theorem nonvanishing (D : O6mBaseData) :
    ∃ t ∈ Finset.Icc 1 (D.q ^ 4), D.Mpoly.det.eval (t : ℂ) ≠ 0 :=
  o6m_nonvanishing_bounded_t D.q D.hq (D.q ^ 4) (D.q ^ 2) rfl rfl D.A₀ D.A₀inv D.A₁
    D.hA₀l D.hA₀r D.B₁ D.c₀ D.C' D.D' D.hS_det

end O6mBaseData

/-- **Theorem 1.4, packaged**: every consistent `O⁻_6(2^f)` base datum has a bounded non-vanishing
witness. Together with `Induction.oMinus_witness_of_base_and_step` this closes the `O⁻_{2m₀}(2^f)`
non-vanishing for all `m₀ ≥ 3` once the hyperbolic-plane step is supplied. -/
theorem o6m_base_nonvanishing (D : O6mBaseData) :
    ∃ t ∈ Finset.Icc 1 (D.q ^ 4), D.Mpoly.det.eval (t : ℂ) ≠ 0 :=
  D.nonvanishing

/-! ### 1b. Block Structure and Multipliers of the Base -/

namespace O6mBaseData

@[simp] theorem botLeft_apply_zero (D : O6mBaseData) (j : Fin (D.q ^ 4)) :
    D.botLeft 0 j = D.c₀ j := rfl

@[simp] theorem botLeft_apply_succ (D : O6mBaseData) (i : Fin (D.q ^ 2))
    (j : Fin (D.q ^ 4)) :
    D.botLeft i.succ j = D.C' i j := rfl

@[simp] theorem botRight_apply_zero (D : O6mBaseData) (j : Fin (D.q ^ 2 + 1)) :
    D.botRight 0 j = 0 := rfl

@[simp] theorem botRight_apply_succ (D : O6mBaseData) (i : Fin (D.q ^ 2))
    (j : Fin (D.q ^ 2 + 1)) :
    D.botRight i.succ j = D.D' i j := rfl

end O6mBaseData

/-! ### 1c. Lemma 1.2 Multipliers -/

/-- **Lemma 1.2, exact form `g = -q⁻¹ h`**: with `A₀ y = (q - 1) y`, the pullback row is
`-(q - 1)((q² + 1) y + (q - 1) y) = -q (q² - 1) y`, the form used by the base computation. -/
theorem o6m_pullback_exact_form {R : Type*} [CommRing R] (q y A0y : R)
    (hA0 : A0y = (q - 1) * y) :
    -(q - 1) * ((q ^ 2 + 1) * y + A0y) = -q * (q ^ 2 - 1) * y := by
  rw [hA0]
  ring

/-- **The pullback multiplier `-q(q² - 1)` is non-zero** for every `q ≥ 2`. -/
theorem o6m_pullback_multiplier_ne_zero (q : ℤ) (hq : 2 ≤ q) :
    -q * (q ^ 2 - 1) ≠ 0 := by
  have hq0 : q ≠ 0 := by omega
  have hq2 : q ^ 2 - 1 ≠ 0 := by nlinarith
  exact mul_ne_zero (neg_ne_zero.mpr hq0) hq2

/-- **The doubled pullback multiplier `-2 q (q² - 1)` is non-zero** for every `q ≥ 2`; this is the
constant appearing in `o6m_pullback_exact`. -/
theorem o6m_pullback_multiplier_two_ne_zero (q : ℤ) (hq : 2 ≤ q) :
    -2 * q * (q ^ 2 - 1) ≠ 0 := by
  have hq0 : q ≠ 0 := by omega
  have hq2 : q ^ 2 - 1 ≠ 0 := by nlinarith
  exact mul_ne_zero (mul_ne_zero (by norm_num) hq0) hq2

/-- **Theorem 1.4 in `Icc` form**: the bounded witness satisfies `1 ≤ t` and `t ≤ q⁴`. -/
theorem o6m_base_witness_bounded (D : O6mBaseData) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ D.q ^ 4 ∧ D.Mpoly.det.eval (t : ℂ) ≠ 0 := by
  obtain ⟨t, ht, hne⟩ := D.nonvanishing
  rw [Finset.mem_Icc] at ht
  exact ⟨t, ht.1, ht.2, hne⟩

/-! ### 1d. The `O⁻_4(q)` Gram Block -/

/-- The `O⁻_4(q)` Gram submatrix of Lemma 1.3: the `(q² - 1) × (q² - 1)` matrix
`(a - b) I + b J` with `a = (q - 1)/q` and `b = -a/(q² - 1)`. -/
structure O4mGramData where
  q : ℕ
  a : ℂ
  b : ℂ
  Gsub : Matrix (Fin (q ^ 2 - 1)) (Fin (q ^ 2 - 1)) ℂ

/-- **The `O⁻_4(q)` Gram block is invertible** (Lemma 1.3, first part): for the parameters
`a = (q - 1)/q`, `b = -a/(q² - 1)` its determinant is non-zero, as proved by
`o4m_gram_submatrix_det_ne_zero`. -/
theorem O4mGramData.det_ne_zero (D : O4mGramData) (hq : 2 ≤ D.q)
    (ha : D.a = ((D.q : ℂ) - 1) / (D.q : ℂ))
    (hb : D.b = -D.a / ((D.q : ℂ) ^ 2 - 1))
    (hG : D.Gsub = (D.a - D.b) •
        (1 : Matrix (Fin (D.q ^ 2 - 1)) (Fin (D.q ^ 2 - 1)) ℂ) +
      D.b • Matrix.of (fun _ _ => (1 : ℂ))) :
    D.Gsub.det ≠ 0 := by
  simpa [hG, ha, hb] using o4m_gram_submatrix_det_ne_zero D.q hq

/-! ## 2. Cost of `orth2fKSNBuildP` -/

/-- **Uniform `PolyB` cost of the validating builder `orth2fKSNBuildP`.** The builder scans the
enumerated norm-one vectors, the three `M_proj` blocks and the singular point count; its cost is
bounded by a single polynomial in the input-size bound `X`. -/
theorem orth2fKSNBuildP_cost {O : GOracle} (hO : Level0Spec O)
    {B_m₀ B_S B_r B_mat B_N1 : ℕ → ℕ}
    (hm₀ : PolyB B_m₀) (hS : PolyB B_S) (hr : PolyB B_r) (hmat : PolyB B_mat)
    (hN1 : PolyB B_N1) :
    ∃ K : ℕ, ∀ (X : ℕ) (inp : Orth2fInput),
      inp.m₀ ≤ B_m₀ X → (orthSCard inp.m₀ inp.q inp.ε).toNat ≤ B_S X →
      inp.ψ.length ≤ B_r X → inp.B₁.length ≤ B_S X → inp.Wθ.length ≤ B_S X →
      inp.VS.length ≤ B_S X →
      (enumN1Vecs inp.ops inp.qMat).length ≤ B_N1 X →
      ringEntryConstBits (mProjKSNRingEntries inp.ψ.length
        (orthSCard inp.m₀ inp.q inp.ε).toNat (enumN1Vecs inp.ops inp.qMat).length
        (buildTransvAct inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)
          (fun s => inp.sReps.getD s.1 (fun _ => inp.ops.zero)))
        inp.B₁ inp.Wθ inp.VS) ≤ B_mat X →
      (orth2fKSNBuildP inp).cost O ≤ K * (X + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hstep : O.cost (.prim .step) ≤ K₀ * 3 ^ K₀ := by
    have := hK₀ (.prim .step); simpa [Query.size, PrimOp.size] using this
  let G : ℕ → ℕ := fun X =>
    (B_N1 X + 4 * B_S X + 1) * (K₀ * 3 ^ K₀)
  have hG : PolyB G := by
    dsimp only [G]
    exact polyB_mul (polyB_add (polyB_add hN1 (polyB_mul (polyB_const 4) hS))
      (polyB_const 1)) (polyB_const _)
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun X inp hmX hSX hrX hB1X hWθX hVSX hN1X hcbX => ?_⟩
  unfold orth2fKSNBuildP
  rw [Prog.cost_bind]
  have hc : (stepsP ((enumN1Vecs inp.ops inp.qMat).length + inp.B₁.length +
      inp.Wθ.length + inp.VS.length + (orthSCard inp.m₀ inp.q inp.ε).toNat + 1)).cost O ≤
      (B_N1 X + 4 * B_S X + 1) * (K₀ * 3 ^ K₀) :=
    (cost_stepsP hK₀ _).trans (Nat.mul_le_mul_right _ (by omega))
  split_ifs <;> simp only [Prog.cost_pure', add_zero] <;> exact hc.trans (hK X)

/-! ## 3. `PolyB` Bound on the Working Precision -/

/-- **Uniform `PolyB` bound on `orth2fKSNPrecBound`.** The closed-form precision bound is a
polynomial in the input-size bound `X` as soon as the dimensions, the modulus length, the modulus
coefficient size and the ring-entry constant size are. -/
theorem orth2fKSNPrecBound_polyB
    {B_d₀ B_dS B_S B_N1 B_M B_r B_mat : ℕ → ℕ}
    (hd₀ : PolyB B_d₀) (hdS : PolyB B_dS) (hS : PolyB B_S)
    (hN1 : PolyB B_N1) (hM : PolyB B_M) (hr : PolyB B_r) (hmat : PolyB B_mat) :
    ∃ B_p : ℕ → ℕ, PolyB B_p ∧ ∀ (X : ℕ) (d : Orth2fKSNData) (M_bits : ℕ),
      d.d₀ ≤ B_d₀ X → d.dS ≤ B_dS X → d.S ≤ B_S X → d.N₁ ≤ B_N1 X →
      M_bits ≤ B_M X → d.ψ.length ≤ B_r X →
      (d.ψ.map bitLen).foldr max 2 ≤ B_mat X →
      ringEntryConstBits (mProjKSNRingEntries d.ψ.length d.S d.N₁ d.transvAct d.B₁ d.Wθ d.VS) ≤
        B_mat X →
      orth2fKSNPrecBound d M_bits ≤ B_p X := by
  let BD : ℕ → ℕ := fun X => B_d₀ X + B_dS X
  let BGb : ℕ → ℕ := fun X =>
    BD X ^ 2 * B_r X + 4 * BD X ^ 2 * B_r X * B_S X +
      (BD X + 1) ^ 4 * (22 * B_r X ^ 2 + 12) + B_r X + 4
  let BDep : ℕ → ℕ := fun X => 1 + B_S X * (B_S X * (2 * B_S X + 3) + 1) + BGb X + 1
  let BSz : ℕ → ℕ := fun X =>
    3 + B_S X * (B_S X * (2 * B_S X + 3) + 1) + B_S X * (2 * B_S X + 1) +
      (BGb X + B_mat X + B_mat X * BGb X) + 2
  let BDeg : ℕ → ℕ := fun X =>
    (2 * B_S X + 3) + ((BD X + 1) ^ 2 * (2 + B_S X + 3 * B_r X + BD X + 6) + 2) * (2 * B_S X + 4)
  let B_p : ℕ → ℕ := fun X =>
    3 + B_S X * (2 + BD X + BD X * (B_M X + BD X + 1)) +
      BDep X * (2 + BDeg X * (BSz X + 1 + B_M X + BD X))
  have hBD : PolyB BD := polyB_add hd₀ hdS
  have hBGb : PolyB BGb :=
    polyB_add (polyB_add (polyB_add (polyB_add
      (polyB_mul (polyB_pow hBD 2) hr)
      (polyB_mul (polyB_mul (polyB_mul (polyB_const 4) (polyB_pow hBD 2)) hr) hS))
      (polyB_mul (polyB_pow (polyB_add hBD (polyB_const 1)) 4)
        (polyB_add (polyB_mul (polyB_const 22) (polyB_pow hr 2)) (polyB_const 12))))
      hr) (polyB_const 4)
  have hS3B : PolyB (fun X => B_S X * (B_S X * (2 * B_S X + 3) + 1)) :=
    polyB_mul hS (polyB_add (polyB_mul hS (polyB_add (polyB_mul (polyB_const 2) hS)
      (polyB_const 3))) (polyB_const 1))
  have hBDep : PolyB BDep :=
    polyB_add (polyB_add (polyB_add (polyB_const 1) hS3B) hBGb) (polyB_const 1)
  have hBSz : PolyB BSz :=
    polyB_add (polyB_add (polyB_add (polyB_add (polyB_const 3) hS3B)
      (polyB_mul hS (polyB_add (polyB_mul (polyB_const 2) hS) (polyB_const 1))))
      (polyB_add (polyB_add hBGb hmat) (polyB_mul hmat hBGb))) (polyB_const 2)
  have hBDeg : PolyB BDeg :=
    polyB_add (polyB_add (polyB_mul (polyB_const 2) hS) (polyB_const 3))
      (polyB_mul (polyB_add (polyB_mul (polyB_pow (polyB_add hBD (polyB_const 1)) 2)
        (polyB_add (polyB_add (polyB_add (polyB_add (polyB_const 2) hS)
          (polyB_mul (polyB_const 3) hr)) hBD) (polyB_const 6)))
        (polyB_const 2)) (polyB_add (polyB_mul (polyB_const 2) hS) (polyB_const 4)))
  have hBp : PolyB B_p :=
    polyB_add (polyB_add (polyB_const 3)
      (polyB_mul hS (polyB_add (polyB_add (polyB_const 2) hBD)
        (polyB_mul hBD (polyB_add (polyB_add hM hBD) (polyB_const 1))))))
      (polyB_mul hBDep (polyB_add (polyB_const 2)
        (polyB_mul hBDeg (polyB_add (polyB_add (polyB_add hBSz (polyB_const 1)) hM) hBD))))
  refine ⟨B_p, hBp, fun X d M_bits hd0X hdSX hSX hN1X hMX hrX hψX hcbX => ?_⟩
  unfold orth2fKSNPrecBound mProjTschirnhausPrecBound
  dsimp only
  have hD : d.d₀ + d.dS ≤ BD X := by dsimp only [BD]; omega
  have hGb : (d.d₀ + d.dS) ^ 2 * d.ψ.length + 4 * (d.d₀ + d.dS) ^ 2 * d.ψ.length * d.S +
      (d.d₀ + d.dS + 1) ^ 4 * (22 * d.ψ.length ^ 2 + 12) + d.ψ.length + 4 ≤ BGb X := by
    have h1 := Nat.mul_le_mul (Nat.pow_le_pow_left hD 2) hrX
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4
      (Nat.pow_le_pow_left hD 2)) hrX) hSX
    have h3 := Nat.mul_le_mul (Nat.pow_le_pow_left (show d.d₀ + d.dS + 1 ≤ BD X + 1 by omega) 4)
      (show 22 * d.ψ.length ^ 2 + 12 ≤ 22 * B_r X ^ 2 + 12 by
        have := Nat.pow_le_pow_left hrX 2; omega)
    dsimp only [BGb]; omega
  have hS3 : d.S * (d.S * (2 * d.S + 3) + 1) ≤ B_S X * (B_S X * (2 * B_S X + 3) + 1) :=
    Nat.mul_le_mul hSX (by
      have := Nat.mul_le_mul hSX (show 2 * d.S + 3 ≤ 2 * B_S X + 3 by omega); omega)
  have hS2 : d.S * (2 * d.S + 1) ≤ B_S X * (2 * B_S X + 1) :=
    Nat.mul_le_mul hSX (by omega)
  have hDep : 1 + d.S * (d.S * (2 * d.S + 3) + 1) +
      ((d.d₀ + d.dS) ^ 2 * d.ψ.length + 4 * (d.d₀ + d.dS) ^ 2 * d.ψ.length * d.S +
        (d.d₀ + d.dS + 1) ^ 4 * (22 * d.ψ.length ^ 2 + 12) + d.ψ.length + 4) + 1 ≤ BDep X := by
    dsimp only [BDep]; omega
  have hSz : 3 + d.S * (d.S * (2 * d.S + 3) + 1) + d.S * (2 * d.S + 1) +
      (((d.d₀ + d.dS) ^ 2 * d.ψ.length + 4 * (d.d₀ + d.dS) ^ 2 * d.ψ.length * d.S +
        (d.d₀ + d.dS + 1) ^ 4 * (22 * d.ψ.length ^ 2 + 12) + d.ψ.length + 4) +
        ringEntryConstBits (mProjKSNRingEntries d.ψ.length d.S d.N₁ d.transvAct d.B₁ d.Wθ d.VS) +
        (d.ψ.map bitLen).foldr max 2 *
          ((d.d₀ + d.dS) ^ 2 * d.ψ.length + 4 * (d.d₀ + d.dS) ^ 2 * d.ψ.length * d.S +
            (d.d₀ + d.dS + 1) ^ 4 * (22 * d.ψ.length ^ 2 + 12) + d.ψ.length + 4)) + 2 ≤ BSz X := by
    have := Nat.mul_le_mul hψX hGb; dsimp only [BSz]; omega
  have hDeg : max (2 * d.S + 3)
      (((d.d₀ + d.dS + 1) ^ 2 * (2 + d.S + 3 * d.ψ.length + (d.d₀ + d.dS) + 6) + 2) *
        (2 * d.S + 4)) ≤ BDeg X := by
    have h1 := Nat.mul_le_mul (Nat.pow_le_pow_left
      (show d.d₀ + d.dS + 1 ≤ BD X + 1 by omega) 2)
      (show 2 + d.S + 3 * d.ψ.length + (d.d₀ + d.dS) + 6 ≤
        2 + B_S X + 3 * B_r X + BD X + 6 by omega)
    have h2 := Nat.mul_le_mul (Nat.add_le_add_right h1 2)
      (show 2 * d.S + 4 ≤ 2 * B_S X + 4 by omega)
    exact max_le (by dsimp only [BDeg]; omega) (by dsimp only [BDeg]; omega)
  have ht1 := Nat.mul_le_mul hSX (show 2 + (d.d₀ + d.dS) +
      (d.d₀ + d.dS) * (M_bits + (d.d₀ + d.dS) + 1) ≤
      2 + BD X + BD X * (B_M X + BD X + 1) by
    have := Nat.mul_le_mul hD (show M_bits + (d.d₀ + d.dS) + 1 ≤ B_M X + BD X + 1 by omega)
    omega)
  have hSzAdd := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right hSz 1) hMX) hD
  have ht2 := Nat.mul_le_mul hDep (Nat.add_le_add_left (Nat.mul_le_mul hDeg hSzAdd) 2)
  dsimp only [B_p]; omega

/-! ## 4. The Unified Dickson-SLP API -/

/-- **`Ω^ε_{2m₀}(2^f)`-invariance** of every component SLP produced by the `K_{SN}`-coupled
Dickson-SLP family `orth2fKSNDicksonSLPP` (direct corollary of
`mProjKSNTschirnhausP_invariant`). -/
theorem orth2fKSNDicksonSLPP_invariant {n : ℕ} (O : GOracle) (data : Orth2fKSNData)
    (hinv : ∀ w s, data.transvAct w (data.transvAct w s) = s)
    (hψ : 1 ≤ data.ψ.length) (hB₁ : data.B₁.length = data.d₀ + data.dS)
    (hWθ : data.Wθ.length = data.d₀) (hVS : data.VS.length = data.dS)
    (pts : List (SLP n)) (yApprox : List (ℚ × ℚ)) (M_bits : ℕ)
    (α : ℂ) (hα : Polynomial.aeval α (monicPolyOfList data.ψ) = 0)
    (hlin : LinearIndependent ℚ (fun j : Fin data.ψ.length => α ^ j.1))
    (π_n : Perm (Fin n)) (π_S : Perm (Fin data.S)) (π_N : Perm (Fin data.N₁))
    (hact : ∀ w s, π_S (data.transvAct w s) = data.transvAct (π_N w) (π_S s))
    (hpts_eqv : ∀ (s : Fin data.S) (x : Fin n → ℤ),
      (pts.getD s.1 ⟨[]⟩).eval (fun i => x (π_n i)) =
        (pts.getD (π_S s).1 ⟨[]⟩).eval x)
    (L : Matrix (Fin (data.d₀ + data.dS)) (Fin (data.d₀ + data.dS)) ℂ)
    (Q : Matrix (Fin data.d₀) (Fin data.d₀) ℂ) (R : Matrix (Fin data.dS) (Fin data.dS) ℂ)
    (hB₁_ev : ∀ r t, mProjB1Mat (K := ℂ) (data.d₀ + data.dS) data.S data.B₁ r (π_S⁻¹ t) =
      (L * mProjB1Mat (K := ℂ) (data.d₀ + data.dS) data.S data.B₁) r t)
    (hWθ_ev : ∀ a u, mProjKSNWθMat (K := ℂ) data.ψ.length data.d₀ data.N₁ data.Wθ α a
        (π_N⁻¹ u) =
      (Q * mProjKSNWθMat (K := ℂ) data.ψ.length data.d₀ data.N₁ data.Wθ α) a u)
    (hVS_ev : ∀ b t, mProjVSMat (K := ℂ) data.dS data.S data.VS b (π_S⁻¹ t) =
      (R * mProjVSMat (K := ℂ) data.dS data.S data.VS) b t)
    (hS_even : L.det * R.det = 1) (hQ_one : Q.det = 1) :
    ∀ F ∈ (orth2fKSNDicksonSLPP data pts yApprox M_bits).run O |>.2,
      ∀ (K : Type*) [CommRing K] (x : Fin n → K), F.eval (fun i => x (π_n i)) = F.eval x :=
  mProjKSNTschirnhausP_invariant O data.transvAct hinv data.ψ hψ data.B₁ data.Wθ data.VS
    hB₁ hWθ hVS pts data.z₀ yApprox (orth2fKSNPrecBound data M_bits) α hα hlin
    π_n π_S π_N hact hpts_eqv L Q R hB₁_ev hWθ_ev hVS_ev hS_even hQ_one

/-- **`O^ε_{2m₀}(2^f) \ Ω^ε_{2m₀}(2^f)`-anti-invariance** of every component SLP produced by
`orth2fKSNDicksonSLPP` (direct corollary of `mProjKSNTschirnhausP_antiinvariant`). -/
theorem orth2fKSNDicksonSLPP_antiinvariant {n : ℕ} (O : GOracle) (data : Orth2fKSNData)
    (hinv : ∀ w s, data.transvAct w (data.transvAct w s) = s)
    (hψ : 1 ≤ data.ψ.length) (hB₁ : data.B₁.length = data.d₀ + data.dS)
    (hWθ : data.Wθ.length = data.d₀) (hVS : data.VS.length = data.dS)
    (pts : List (SLP n)) (yApprox : List (ℚ × ℚ)) (M_bits : ℕ)
    (α : ℂ) (hα : Polynomial.aeval α (monicPolyOfList data.ψ) = 0)
    (hlin : LinearIndependent ℚ (fun j : Fin data.ψ.length => α ^ j.1))
    (π_n : Perm (Fin n)) (π_S : Perm (Fin data.S)) (π_N : Perm (Fin data.N₁))
    (hact : ∀ w s, π_S (data.transvAct w s) = data.transvAct (π_N w) (π_S s))
    (hpts_eqv : ∀ (s : Fin data.S) (x : Fin n → ℤ),
      (pts.getD s.1 ⟨[]⟩).eval (fun i => x (π_n i)) =
        (pts.getD (π_S s).1 ⟨[]⟩).eval x)
    (L : Matrix (Fin (data.d₀ + data.dS)) (Fin (data.d₀ + data.dS)) ℂ)
    (Q : Matrix (Fin data.d₀) (Fin data.d₀) ℂ) (R : Matrix (Fin data.dS) (Fin data.dS) ℂ)
    (hB₁_ev : ∀ r t, mProjB1Mat (K := ℂ) (data.d₀ + data.dS) data.S data.B₁ r (π_S⁻¹ t) =
      (L * mProjB1Mat (K := ℂ) (data.d₀ + data.dS) data.S data.B₁) r t)
    (hWθ_ev : ∀ a u, mProjKSNWθMat (K := ℂ) data.ψ.length data.d₀ data.N₁ data.Wθ α a
        (π_N⁻¹ u) =
      (Q * mProjKSNWθMat (K := ℂ) data.ψ.length data.d₀ data.N₁ data.Wθ α) a u)
    (hVS_ev : ∀ b t, mProjVSMat (K := ℂ) data.dS data.S data.VS b (π_S⁻¹ t) =
      (R * mProjVSMat (K := ℂ) data.dS data.S data.VS) b t)
    (hS_even : L.det * R.det = 1) (hQ_neg : Q.det = -1) :
    ∀ F ∈ (orth2fKSNDicksonSLPP data pts yApprox M_bits).run O |>.2,
      ∀ (K : Type*) [CommRing K] (x : Fin n → K), F.eval (fun i => x (π_n i)) = -F.eval x :=
  mProjKSNTschirnhausP_antiinvariant O data.transvAct hinv data.ψ hψ data.B₁ data.Wθ data.VS
    hB₁ hWθ hVS pts data.z₀ yApprox (orth2fKSNPrecBound data M_bits) α hα hlin
    π_n π_S π_N hact hpts_eqv L Q R hB₁_ev hWθ_ev hVS_ev hS_even hQ_neg

/-- **Dyadic non-vanishing** of `orth2fKSNDicksonSLPP`, with the precision hypothesis discharged by
`orth2fKSNPrecBound_ge` (direct corollary of `mProjKSNTschirnhausP_nonvanishing_dyadic`). -/
theorem orth2fKSNDicksonSLPP_nonvanishing_dyadic {O : GOracle} (hO : Level0Spec O)
    {n : ℕ} (data : Orth2fKSNData)
    (hinv : ∀ w s, data.transvAct w (data.transvAct w s) = s)
    (hψ : 1 ≤ data.ψ.length) (hB₁ : data.B₁.length = data.d₀ + data.dS)
    (hWθ : data.Wθ.length = data.d₀) (hVS : data.VS.length = data.dS)
    (pts : List (SLP n)) (yApprox : List (ℚ × ℚ)) (M_bits : ℕ)
    (α : ℂ) (hα : Polynomial.aeval α (monicPolyOfList data.ψ) = 0)
    (hirr : Irreducible ((monicPolyOfList data.ψ).map (Int.castRingHom ℚ))) (ℓ : Fin n → ℂ)
    (hz₀ : (mProjKSNMatrix data.transvAct (mProjB1Mat (data.d₀ + data.dS) data.S data.B₁)
      (mProjKSNWθMat data.ψ.length data.d₀ data.N₁ data.Wθ α)
      (mProjVSMat data.dS data.S data.VS) (fun s => (data.z₀.getD s.1 0 : ℂ))).det ≠ 0)
    (hdist : ∀ u v : Fin data.S, u ≠ v →
      toC (yApprox.getD u.1 (0, 0)) ≠ toC (yApprox.getD v.1 (0, 0)))
    (hc_norm : ∀ k : Fin data.S, ‖toC ((lagrangeCoeffsQ
      ((List.range data.S).map fun s => yApprox.getD s (0, 0))
      ((List.range data.S).map fun s => data.z₀.getD s 0)).getD k.1 (0, 0))‖ ≤
        (2 : ℝ) ^ M_bits)
    (hy_norm : ∀ s : Fin data.S, ‖toC (yApprox.getD s.1 (0, 0))‖ ≤ (2 : ℝ) ^ M_bits)
    (hy_ex_norm : ∀ s : Fin data.S, ‖(pts.getD s.1 ⟨[]⟩).eval ℓ‖ ≤
      (2 : ℝ) ^ M_bits)
    (hy_approx : ∀ s : Fin data.S,
      ‖toC (yApprox.getD s.1 (0, 0)) - (pts.getD s.1 ⟨[]⟩).eval ℓ‖ ≤
        (2 : ℝ) ^ (-(orth2fKSNPrecBound data M_bits : ℤ))) :
    let res := (orth2fKSNDicksonSLPP data pts yApprox M_bits).run O
    res.1.length = data.S ∧ (∀ c ∈ res.1, 0 ≤ c ∧ c ≤ (data.d₀ + data.dS : ℤ)) ∧
      ∃ j < data.ψ.length, ((res.2.getD j ⟨[]⟩).eval ℓ : ℂ) ≠ 0 :=
  mProjKSNTschirnhausP_nonvanishing_dyadic hO data.transvAct hinv data.ψ hψ data.B₁ data.Wθ
    data.VS hB₁ hWθ hVS pts data.z₀ yApprox (orth2fKSNPrecBound data M_bits)
    M_bits α hα hirr ℓ hz₀ hdist hc_norm hy_norm hy_ex_norm hy_approx
    (fun G hG => orth2fKSNPrecBound_ge data M_bits hψ hB₁ hWθ hVS G hG)

/-- **Explicit polynomial SLP measure bounds** for every component SLP produced by
`orth2fKSNDicksonSLPP` (direct corollary of `mProjKSNTschirnhausP_measure_le`). -/
theorem orth2fKSNDicksonSLPP_measure_le {n : ℕ} (O : GOracle) (data : Orth2fKSNData)
    (pts : List (SLP n)) (yApprox : List (ℚ × ℚ)) (M_bits : ℕ)
    (hψ : 1 ≤ data.ψ.length) (hB₁ : data.B₁.length = data.d₀ + data.dS)
    (hWθ : data.Wθ.length = data.d₀) (hVS : data.VS.length = data.dS) :
    let D := data.d₀ + data.dS; let rr := data.ψ.length
    let Bψ := (data.ψ.map bitLen).foldr max 2
    let Gbase := D ^ 2 * rr + 4 * D ^ 2 * rr * data.S + (D + 1) ^ 4 * (22 * rr ^ 2 + 12) + rr + 4
    let ptsG := ((List.range data.S).map fun s => (pts.getD s ⟨[]⟩).gates.length).sum
    let ptsCB := ((List.range data.S).map fun s =>
      ((pts.getD s ⟨[]⟩).gates.map SLPGate.constBits).sum).sum
    let ptsD := ((List.range data.S).map fun s => (pts.getD s ⟨[]⟩).deg).foldr max 1
    let hG := data.S * (2 * data.S + 3) + 1; let Dz := (2 * data.S + 3) * (ptsD + 1)
    let Gtot := 1 + (ptsG + data.S * (hG + 2)) + Gbase + 1
    ∀ F ∈ (orth2fKSNDicksonSLPP data pts yApprox M_bits).run O |>.2,
      F.gates.length ≤ Gtot ∧ F.depth ≤ Gtot ∧
      F.deg ≤ max Dz (((D + 1) ^ 2 * (2 + data.S + 3 * rr + D + 6) + 2) * (Dz + 1)) ∧
      F.size ≤ 3 + (ptsG + data.S * (hG + 2)) +
        (ptsCB + data.S * (data.S * bitLen (D : ℤ) + 2 * data.S + 6)) +
        (Gbase + ringEntryConstBits (mProjKSNRingEntries rr data.S data.N₁ data.transvAct
          data.B₁ data.Wθ data.VS) + Bψ * Gbase) + 2 :=
  mProjKSNTschirnhausP_measure_le O data.transvAct data.ψ hψ data.B₁ data.Wθ data.VS hB₁ hWθ hVS
    pts data.z₀ yApprox (orth2fKSNPrecBound data M_bits)

/-- **Uniform `PolyB` cost bound** for `orth2fKSNDicksonSLPP` (direct corollary of
`mProjKSNTschirnhausP_cost` combined with `orth2fKSNPrecBound_polyB`). -/
theorem orth2fKSNDicksonSLPP_cost {O : GOracle} (hO : Level0Spec O)
    {B_d₀ B_dS B_S B_N1 B_M B_r B_mat B_pts B_z B_y : ℕ → ℕ}
    (hd₀ : PolyB B_d₀) (hdS : PolyB B_dS) (hS : PolyB B_S) (hN1 : PolyB B_N1)
    (hM : PolyB B_M) (hr : PolyB B_r) (hmat : PolyB B_mat) (hpts : PolyB B_pts)
    (hz : PolyB B_z) (hy : PolyB B_y) :
    ∃ K : ℕ, ∀ (X n : ℕ) (data : Orth2fKSNData)
      (pts : List (SLP n)) (yApprox : List (ℚ × ℚ)) (M_bits : ℕ),
      1 ≤ data.ψ.length → data.B₁.length = data.d₀ + data.dS →
      data.Wθ.length = data.d₀ → data.VS.length = data.dS →
      data.d₀ ≤ B_d₀ X → data.dS ≤ B_dS X → data.S ≤ B_S X → data.N₁ ≤ B_N1 X →
      M_bits ≤ B_M X → data.ψ.length ≤ B_r X →
      (data.ψ.map bitLen).foldr max 2 ≤ B_mat X →
      ringEntryConstBits (mProjKSNRingEntries data.ψ.length data.S data.N₁ data.transvAct
        data.B₁ data.Wθ data.VS) ≤ B_mat X →
      (pts.map SLP.size).sum ≤ B_pts X →
      (data.z₀.map bitLen).foldr max 1 ≤ B_z X →
      (yApprox.map approxSize).foldr max 1 ≤ B_y X →
      (orth2fKSNDicksonSLPP data pts yApprox M_bits).cost O ≤ K * (X + 2) ^ K := by
  obtain ⟨B_p, hBp, hBp_le⟩ :=
    orth2fKSNPrecBound_polyB hd₀ hdS hS hN1 hM hr hmat
  obtain ⟨K, hK⟩ := mProjKSNTschirnhausP_cost hO hd₀ hdS hS hN1 hr hmat hpts hz hy hBp
  exact ⟨K, fun X n data pts yApprox M_bits hψ hB₁ hWθ hVS hd0X hdSX hSX hN1X hMX hrX hψX hcbX hptsX hzX hyX =>
    hK X n data.d₀ data.dS data.S data.N₁ data.transvAct data.ψ data.B₁ data.Wθ data.VS pts
      data.z₀ yApprox (orth2fKSNPrecBound data M_bits) hψ hB₁ hWθ hVS hd0X hdSX hSX
      hN1X hrX hψX hcbX hptsX hzX hyX
      (hBp_le X data M_bits hd0X hdSX hSX hN1X hMX hrX hψX hcbX)⟩

/-! ## 5. Data Projections and Specialized Ring Entries -/

section DataProjections

@[simp] theorem orth2fKSNDataOf_m0 (inp : Orth2fInput) :
    (orth2fKSNDataOf inp).m₀ = inp.m₀ := rfl

@[simp] theorem orth2fKSNDataOf_q (inp : Orth2fInput) :
    (orth2fKSNDataOf inp).q = inp.q := rfl

@[simp] theorem orth2fKSNDataOf_ε (inp : Orth2fInput) :
    (orth2fKSNDataOf inp).ε = inp.ε := rfl

@[simp] theorem orth2fKSNDataOf_d0 (inp : Orth2fInput) :
    (orth2fKSNDataOf inp).d₀ = (orthD0 inp.m₀ inp.q inp.ε).toNat := rfl

@[simp] theorem orth2fKSNDataOf_dS (inp : Orth2fInput) :
    (orth2fKSNDataOf inp).dS = (orthDS inp.m₀ inp.q inp.ε).toNat := rfl

@[simp] theorem orth2fKSNDataOf_S (inp : Orth2fInput) :
    (orth2fKSNDataOf inp).S = (orthSCard inp.m₀ inp.q inp.ε).toNat := rfl

@[simp] theorem orth2fKSNDataOf_N1 (inp : Orth2fInput) :
    (orth2fKSNDataOf inp).N₁ = (enumN1Vecs inp.ops inp.qMat).length := rfl

@[simp] theorem orth2fKSNDataOf_n1Vecs (inp : Orth2fInput) :
    (orth2fKSNDataOf inp).n1Vecs = enumN1Vecs inp.ops inp.qMat := rfl

@[simp] theorem orth2fKSNDataOf_ψ (inp : Orth2fInput) :
    (orth2fKSNDataOf inp).ψ = inp.ψ := rfl

@[simp] theorem orth2fKSNDataOf_B1 (inp : Orth2fInput) :
    (orth2fKSNDataOf inp).B₁ = inp.B₁ := rfl

@[simp] theorem orth2fKSNDataOf_Wθ (inp : Orth2fInput) :
    (orth2fKSNDataOf inp).Wθ = inp.Wθ := rfl

@[simp] theorem orth2fKSNDataOf_VS (inp : Orth2fInput) :
    (orth2fKSNDataOf inp).VS = inp.VS := rfl

@[simp] theorem orth2fKSNDataOf_z0 (inp : Orth2fInput) :
    (orth2fKSNDataOf inp).z₀ = inp.z₀ := rfl

@[simp] theorem orth2fKSNDataOf_transvAct (inp : Orth2fInput) :
    (orth2fKSNDataOf inp).transvAct = buildTransvAct inp.ops inp.qMat
      (enumN1Vecs inp.ops inp.qMat) (fun s => inp.sReps.getD s.1 (fun _ => inp.ops.zero)) := rfl

end DataProjections

/- **Block projections of the assembled `O⁻_6` matrix polynomial** `M_poly`. -/
namespace O6mBaseData

@[simp] theorem Mpoly_apply_inl_inl (D : O6mBaseData) (i j : Fin (D.q ^ 4)) :
    D.Mpoly (Sum.inl i) (Sum.inl j) =
      ((Polynomial.X : ℂ[X]) • (D.A₀.map Polynomial.C) + D.A₁.map Polynomial.C) i j := by
  simp [Mpoly]

@[simp] theorem Mpoly_apply_inl_inr (D : O6mBaseData) (i : Fin (D.q ^ 4))
    (j : Fin (D.q ^ 2 + 1)) :
    D.Mpoly (Sum.inl i) (Sum.inr j) = D.B₁.map Polynomial.C i j := by
  simp [Mpoly]

@[simp] theorem Mpoly_apply_inr_inl (D : O6mBaseData) (i : Fin (D.q ^ 2 + 1))
    (j : Fin (D.q ^ 4)) :
    D.Mpoly (Sum.inr i) (Sum.inl j) = D.botLeft.map Polynomial.C i j := by
  simp [Mpoly]

@[simp] theorem Mpoly_apply_inr_inr (D : O6mBaseData) (i j : Fin (D.q ^ 2 + 1)) :
    D.Mpoly (Sum.inr i) (Sum.inr j) = D.botRight.map Polynomial.C i j := by
  simp [Mpoly]

end O6mBaseData

/-- **Ring-entry dimensions of the bridge matrix** on the assembled `Orth2fKSNData`: the entries
have `B₁.length` rows, `Wθ.length + VS.length` columns and `ψ.length` coefficients, and each linear
form has `S` terms. -/
theorem orth2fKSNRingEntries_dims (d : Orth2fKSNData) :
    (mProjKSNRingEntries d.ψ.length d.S d.N₁ d.transvAct d.B₁ d.Wθ d.VS).length = d.B₁.length ∧
    (∀ row ∈ mProjKSNRingEntries d.ψ.length d.S d.N₁ d.transvAct d.B₁ d.Wθ d.VS,
      row.length = d.Wθ.length + d.VS.length) ∧
    (∀ row ∈ mProjKSNRingEntries d.ψ.length d.S d.N₁ d.transvAct d.B₁ d.Wθ d.VS,
      ∀ e ∈ row, e.length = d.ψ.length) ∧
    (∀ row ∈ mProjKSNRingEntries d.ψ.length d.S d.N₁ d.transvAct d.B₁ d.Wθ d.VS,
      ∀ e ∈ row, ∀ lin ∈ e, lin.2.length = d.S) :=
  mProjKSNRingEntries_dims d.ψ.length d.S d.N₁ d.transvAct d.B₁ d.Wθ d.VS

/-- **The `O⁻_4(q)` Gram block with the standard parameters**: `Gsub = (a - b) I + b J`. -/
noncomputable def O4mGramData.standard (q : ℕ) : O4mGramData where
  q := q
  a := ((q : ℂ) - 1) / (q : ℂ)
  b := -(((q : ℂ) - 1) / (q : ℂ)) / ((q : ℂ) ^ 2 - 1)
  Gsub := (((q : ℂ) - 1) / (q : ℂ) - (-(((q : ℂ) - 1) / (q : ℂ)) / ((q : ℂ) ^ 2 - 1))) •
      (1 : Matrix (Fin (q ^ 2 - 1)) (Fin (q ^ 2 - 1)) ℂ) +
    (-(((q : ℂ) - 1) / (q : ℂ)) / ((q : ℂ) ^ 2 - 1)) • Matrix.of (fun _ _ => (1 : ℂ))

/-- **The standard `O⁻_4(q)` Gram block is invertible** for all `q ≥ 2`. -/
theorem o4m_standard_det_ne_zero (q : ℕ) (hq : 2 ≤ q) :
    (O4mGramData.standard q).Gsub.det ≠ 0 :=
  (O4mGramData.standard q).det_ne_zero hq rfl rfl rfl

/-! ## 6. Computability Audit and Axiom Checks -/

section ComputabilityChecks

#assert_computable O6mBaseData.botLeft O6mBaseData.botRight

end ComputabilityChecks

#print axioms orth2fKSNBuildP_cost
#print axioms orth2fKSNPrecBound_polyB
#print axioms o6m_base_nonvanishing
#print axioms o6m_base_witness_bounded
#print axioms O4mGramData.det_ne_zero
#print axioms o4m_standard_det_ne_zero
#print axioms orth2fKSNRingEntries_dims
#print axioms orth2fKSNDicksonSLPP_invariant
#print axioms orth2fKSNDicksonSLPP_antiinvariant
#print axioms orth2fKSNDicksonSLPP_nonvanishing_dyadic
#print axioms orth2fKSNDicksonSLPP_measure_le
#print axioms orth2fKSNDicksonSLPP_cost

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN
