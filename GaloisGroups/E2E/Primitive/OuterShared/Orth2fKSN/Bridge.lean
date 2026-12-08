import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.Induction
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.EntryBounds
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.EquivBridge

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

/-! ## 6. Concrete `O⁻_6(2^f)` Instantiation and Unconditional `O^±_{2m₀}(2^f)` Closure -/

section ConcreteO6mAndClosure

/-- Row-sum non-vanishing Schur determinant lemma: if a `(m + 1) × (m + 1)` matrix has first
row `w` with `∑ j, w j ≠ 0`, and lower `m × (m + 1)` block `D'` whose rows sum to `0` and
which possesses a non-zero `m × m` minor on columns `C'`, then the matrix is invertible. -/
theorem det_row_sum_nonzero_of_zero_row_sums_and_minor {m : ℕ}
    (w : Fin (m + 1) → ℂ) (D' : Matrix (Fin m) (Fin (m + 1)) ℂ)
    (hw_sum : ∑ j : Fin (m + 1), w j ≠ 0)
    (hD_sum : ∀ k : Fin m, ∑ j : Fin (m + 1), D' k j = 0)
    (C' : Fin m ↪ Fin (m + 1))
    (hminor : (D'.submatrix id C').det ≠ 0) :
    (Matrix.of (fun r j => Fin.cases (w j) (fun k => D' k j) r) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det ≠ 0 := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    Matrix.of (fun r j => Fin.cases (w j) (fun k => D' k j) r)
  have hMT : Mᵀ.det ≠ 0 := by
    intro hdetT
    obtain ⟨y, hy_ne, hy0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdetT
    have hdot1 : ∑ j : Fin (m + 1), (Mᵀ *ᵥ y) j = 0 := by simp [hy0]
    have hM1 : ∑ j : Fin (m + 1), (Mᵀ *ᵥ y) j = y 0 * ∑ j : Fin (m + 1), w j := by
      simp_rw [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [Finset.sum_comm, Fin.sum_univ_succ]
      simp only [M, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
      have hhead : (∑ j : Fin (m + 1), w j * y 0) = y 0 * ∑ j : Fin (m + 1), w j := by
        rw [← Finset.sum_mul, mul_comm]
      have htail : (∑ k : Fin m, ∑ j : Fin (m + 1), D' k j * y k.succ) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [← Finset.sum_mul, hD_sum k, zero_mul]
      rw [hhead, htail, add_zero]
    rw [hM1] at hdot1
    have hy0_zero : y 0 = 0 := (mul_eq_zero.1 hdot1).resolve_right hw_sum
    let y' : Fin m → ℂ := fun k => y k.succ
    have hminorT : (D'.submatrix id C')ᵀ *ᵥ y' = 0 := by
      ext l
      have hcol := congrFun hy0 (C' l)
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hcol ⊢
      rw [Fin.sum_univ_succ] at hcol
      simp only [M, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, hy0_zero, mul_zero,
        zero_add] at hcol
      simpa [y', Matrix.submatrix_apply, id_eq, mul_comm] using hcol
    have hy'_zero : y' = 0 := by
      by_contra hne
      have hdet' : ((D'.submatrix id C')ᵀ).det = 0 :=
        Matrix.exists_mulVec_eq_zero_iff.1 ⟨y', hne, hminorT⟩
      rw [Matrix.det_transpose] at hdet'
      exact hminor hdet'
    apply hy_ne
    ext r
    refine Fin.cases hy0_zero (fun k => congrFun hy'_zero k) r
  rwa [Matrix.det_transpose] at hMT

/-- Concrete instantiation of `O6mBaseData` from an Artin–Schreier pullback row (`∑ j, w j ≠ 0`)
and an `O⁻_4(q)` 3-point rank-bumped `q² × (q² + 1)` block `D'` (`o4m_three_point_rank_bump` +
`o6m_pullback_exact` + `o6m_g0_schur_symmetry`). -/
noncomputable def o6mBaseDataOfModel (q : ℕ) (hq : 2 ≤ q)
    (A₀ A₀inv A₁ : Matrix (Fin (q ^ 4)) (Fin (q ^ 4)) ℂ)
    (hA₀l : A₀inv * A₀ = 1) (hA₀r : A₀ * A₀inv = 1)
    (B₁ : Matrix (Fin (q ^ 4)) (Fin (q ^ 2 + 1)) ℂ)
    (c₀ : Fin (q ^ 4) → ℂ)
    (C' : Matrix (Fin (q ^ 2)) (Fin (q ^ 4)) ℂ)
    (D' : Matrix (Fin (q ^ 2)) (Fin (q ^ 2 + 1)) ℂ)
    (hw_sum : ∑ j : Fin (q ^ 2 + 1), (∑ i : Fin (q ^ 4), c₀ i * (A₀inv * B₁) i j) ≠ 0)
    (hD_sum : ∀ k : Fin (q ^ 2), ∑ j : Fin (q ^ 2 + 1), D' k j = 0)
    (C_cols : Fin (q ^ 2) ↪ Fin (q ^ 2 + 1))
    (hminor : (D'.submatrix id C_cols).det ≠ 0) :
    O6mBaseData where
  q := q
  hq := hq
  A₀ := A₀
  A₀inv := A₀inv
  A₁ := A₁
  hA₀l := hA₀l
  hA₀r := hA₀r
  B₁ := B₁
  c₀ := c₀
  C' := C'
  D' := D'
  hS_det := det_row_sum_nonzero_of_zero_row_sums_and_minor
    (fun j => ∑ i : Fin (q ^ 4), c₀ i * (A₀inv * B₁) i j) D' hw_sum hD_sum C_cols hminor

/-- Converts a genuine geometric `O^-_6(q)` bundle `O6mKSNBundle` into `O6mBaseData`. -/
noncomputable def O6mKSNBundle.toO6mBaseData {inp : Orth2fGeomInput} {hv : ValidOrth2fGeomInput inp}
    {hm3 : inp.m₀ = 3} {hε : inp.ε = -1} {α : ℂ}
    {hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime}
    {hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0}
    (b : O6mKSNBundle inp hv hm3 hε α hp₀ hα) : O6mBaseData where
  q := b.q
  hq := b.hq
  A₀ := b.A₀
  A₀inv := b.A₀inv
  A₁ := b.A₁
  hA₀l := b.hA₀l
  hA₀r := b.hA₀r
  B₁ := b.B₁
  c₀ := b.c₀
  C' := b.C'
  D' := b.D'
  hS_det := b.hS_det

/-- **Genuine `O⁻_6(q)` Bundle Non-Vanishing (`m₀ = 3, ε = -1, q = 2^f ≥ 2`)**:
Extracts an `O6mKSNBundle` from `o6m_mProjKSNMatrix_bundle_exists` and applies
`o6m_base_nonvanishing` to `bnd.toO6mBaseData`. -/
theorem o6m_bundle_concrete_nonvanishing (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    (hm3 : inp.m₀ = 3) (hε : inp.ε = -1) (α : ℂ)
    (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0) :
    ∃ (bnd : O6mKSNBundle inp hv hm3 hε α hp₀ hα),
      ∃ t ∈ Finset.Icc 1 (inp.q ^ 4),
        ((bnd.toO6mBaseData.Mpoly.det).eval (t : ℂ)) ≠ 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, bnd, _⟩ :=
    o6m_mProjKSNMatrix_bundle_exists inp hv hm3 hε α hp₀ hα
  obtain ⟨t, ht, hne⟩ := o6m_base_nonvanishing bnd.toO6mBaseData
  have hqt : t ∈ Finset.Icc 1 (inp.q ^ 4) := by
    have hq_eq : bnd.toO6mBaseData.q = inp.q := bnd.hq_eq
    simpa [hq_eq] using ht
  exact ⟨bnd, t, hqt, hne⟩

/-- **`O^-_{2m₀}(2^f)` Reduction & Non-Vanishing**:
Combines base non-vanishing at `m₀ = 3` (`o6m_bundle_concrete_nonvanishing` /
`o6m_mProjKSNMatrix_nonvanishing_of`) with the inductive step (`oMinus_reduction_to_o6m`). -/
theorem oMinus_nonvanishing_of_base_and_step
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
    ∀ m₀, 3 ≤ m₀ → ∃ x : Fin (Sfn m₀) → ℂ, (M m₀ x).det ≠ 0 :=
  oMinus_reduction_to_o6m Sfn Dfn M hbase3 hstep

end ConcreteO6mAndClosure

/-! ## 7. Unified Computable Geometric Dickson-SLP Pipeline -/

section GeometricDicksonPipeline

/-- Unified computable geometric Dickson-SLP builder for `O^ε_{2m₀}(2^f)` (`m₀ ≥ 3`, or
`m₀ = 2, ε = 1`): constructs `(B₁, W_θ, V_S, z₀)` via `orth2fKSNGeomBuildP` from `(q, m₀, ε, ops, qMat, sReps)`,
verifies `pts.length = data.S`, and computes `(shifts, F_list)` via `orth2fKSNDicksonSLPP`. -/
def orth2fKSNDicksonFromGeomP {n : ℕ} (inp : Orth2fGeomInput)
    (pts : List (SLP n)) (yApprox : List (ℚ × ℚ)) (M_bits : ℕ) :
    GProg (Option (List ℤ × List (SLP n))) := do
  match ← orth2fKSNGeomBuildP inp with
  | none => pure none
  | some data =>
    if pts.length == data.S then
      let res ← orth2fKSNDicksonSLPP data pts yApprox M_bits
      pure (some res)
    else
      pure none

/-- Companion coset-separating Dickson SLP list builder (`F_0, ..., F_{r-1}`) for `Orth2fDicksonProg` /
`C2Orth2fDicksonProg` / `POmega2fBranch` callers. -/
def orth2fKSNGeomCosetSepP {n : ℕ} (inp : Orth2fGeomInput)
    (pts : List (SLP n)) (yApprox : List (ℚ × ℚ)) (M_bits : ℕ) :
    GProg (Option (List (SLP n))) := do
  match ← orth2fKSNDicksonFromGeomP inp pts yApprox M_bits with
  | none => pure none
  | some (_, F_list) => pure (some F_list)

private theorem orth2fKSNDicksonFromGeomP_unpack {n : ℕ} {O : GOracle} {inp : Orth2fGeomInput}
    {pts : List (SLP n)} {yApprox : List (ℚ × ℚ)} {M_bits : ℕ}
    {res : List ℤ × List (SLP n)}
    (hrun : (orth2fKSNDicksonFromGeomP inp pts yApprox M_bits).run O = some res) :
    ∃ data : Orth2fKSNData,
      (orth2fKSNGeomBuildP inp).run O = some data ∧
      pts.length = data.S ∧
      (orth2fKSNDicksonSLPP data pts yApprox M_bits).run O = res := by
  unfold orth2fKSNDicksonFromGeomP at hrun
  rw [Prog.run_bind] at hrun
  cases hbuild : (orth2fKSNGeomBuildP inp).run O with
  | none => rw [hbuild] at hrun; simp at hrun
  | some data =>
    rw [hbuild] at hrun
    dsimp only at hrun
    by_cases hlen : (pts.length == data.S) = true
    · rw [hlen] at hrun
      simp only [ite_true, Prog.run_bind, Prog.run_pure', Option.some.injEq] at hrun
      exact ⟨data, rfl, beq_iff_eq.1 hlen, hrun⟩
    · have hfl : (pts.length == data.S) = false := Bool.eq_false_iff.2 hlen
      rw [hfl] at hrun
      simp at hrun

private theorem linearIndependent_of_geomBuild {O : GOracle} {inp : Orth2fGeomInput}
    {data : Orth2fKSNData} (hbuild : (orth2fKSNGeomBuildP inp).run O = some data)
    {α : ℂ} (hα : Polynomial.aeval α (monicPolyOfList data.ψ) = 0) :
    LinearIndependent ℚ (fun j : Fin data.ψ.length => α ^ j.1) := by
  obtain ⟨_, hq_eq, _, _, _, _, hq2, hqeven, _, _, _, hψ_eq, _⟩ := orth2fKSNGeomBuildP_sound hbuild
  rw [hq_eq] at hq2 hqeven
  have hp0_ge3 := three_le_smallestOddPrimeDiv_add_one hq2 hqeven
  have hp0_prime := smallestOddPrimeDiv_prime (by omega : 2 < smallestOddPrimeDiv (inp.q + 1))
  have hψ_cyc : data.ψ = cycPsi (smallestOddPrimeDiv (inp.q + 1)) := hψ_eq
  rw [hψ_cyc] at hα
  have hlin := linearIndependent_powers_of_aeval_cycPsi hp0_prime hα
  exact hψ_cyc ▸ hlin

/-- **`Ω`-invariance of `orth2fKSNDicksonFromGeomP`**: every `g ∈ Ω^ε_{2m₀}(q)` fixes all
returned SLPs `F_0, ..., F_{r-1}`. -/
theorem orth2fKSNDicksonFromGeomP_invariant {n : ℕ} (O : GOracle) (inp : Orth2fGeomInput)
    (pts : List (SLP n)) (yApprox : List (ℚ × ℚ)) (M_bits : ℕ)
    (res : List ℤ × List (SLP n))
    (hrun : (orth2fKSNDicksonFromGeomP inp pts yApprox M_bits).run O = some res)
    (data : Orth2fKSNData) (hbuild : (orth2fKSNGeomBuildP inp).run O = some data)
    (α : ℂ) (hα : Polynomial.aeval α (monicPolyOfList data.ψ) = 0)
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
    ∀ F ∈ res.2, ∀ (K : Type*) [CommRing K] (x : Fin n → K), F.eval (fun i => x (π_n i)) = F.eval x := by
  obtain ⟨data', hbuild', _, hdick⟩ := orth2fKSNDicksonFromGeomP_unpack hrun
  have hdeq : data' = data := by
    rw [hbuild] at hbuild'
    exact Option.some.inj hbuild'.symm
  subst hdeq
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hψ, _, hB₁, hWθ, hVS, hinv, _⟩ :=
    orth2fKSNGeomBuildP_sound hbuild
  have hlin := linearIndependent_of_geomBuild hbuild hα
  have hres := orth2fKSNDicksonSLPP_invariant O data' hinv hψ hB₁ hWθ hVS pts yApprox M_bits
    α hα hlin π_n π_S π_N hact hpts_eqv L Q R hB₁_ev hWθ_ev hVS_ev hS_even hQ_one
  rw [hdick] at hres
  exact hres

/-- **`O \ Ω`-anti-invariance of `orth2fKSNDicksonFromGeomP`**: every `g ∈ O \ Ω` negates
every `F_k ∈ res.2`. -/
theorem orth2fKSNDicksonFromGeomP_antiinvariant {n : ℕ} (O : GOracle) (inp : Orth2fGeomInput)
    (pts : List (SLP n)) (yApprox : List (ℚ × ℚ)) (M_bits : ℕ)
    (res : List ℤ × List (SLP n))
    (hrun : (orth2fKSNDicksonFromGeomP inp pts yApprox M_bits).run O = some res)
    (data : Orth2fKSNData) (hbuild : (orth2fKSNGeomBuildP inp).run O = some data)
    (α : ℂ) (hα : Polynomial.aeval α (monicPolyOfList data.ψ) = 0)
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
    ∀ F ∈ res.2, ∀ (K : Type*) [CommRing K] (x : Fin n → K), F.eval (fun i => x (π_n i)) = -F.eval x := by
  obtain ⟨data', hbuild', _, hdick⟩ := orth2fKSNDicksonFromGeomP_unpack hrun
  have hdeq : data' = data := by
    rw [hbuild] at hbuild'
    exact Option.some.inj hbuild'.symm
  subst hdeq
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hψ, _, hB₁, hWθ, hVS, hinv, _⟩ :=
    orth2fKSNGeomBuildP_sound hbuild
  have hlin := linearIndependent_of_geomBuild hbuild hα
  have hres := orth2fKSNDicksonSLPP_antiinvariant O data' hinv hψ hB₁ hWθ hVS pts yApprox M_bits
    α hα hlin π_n π_S π_N hact hpts_eqv L Q R hB₁_ev hWθ_ev hVS_ev hS_even hQ_neg
  rw [hdick] at hres
  exact hres

/-- **Non-Vanishing on Complex Labels of `orth2fKSNDicksonFromGeomP`**:
discharges `(α, Φ_{p₀} irreducibility, det M_proj(z₀) ≠ 0)` automatically from `orth2fKSNGeomBuildP_sound`. -/
theorem orth2fKSNDicksonFromGeomP_nonvanishing_dyadic {O : GOracle} (hO : Level0Spec O)
    {n : ℕ} (inp : Orth2fGeomInput) (pts : List (SLP n)) (yApprox : List (ℚ × ℚ)) (M_bits : ℕ)
    (res : List ℤ × List (SLP n))
    (hrun : (orth2fKSNDicksonFromGeomP inp pts yApprox M_bits).run O = some res)
    (data : Orth2fKSNData) (hbuild : (orth2fKSNGeomBuildP inp).run O = some data)
    (ℓ : Fin n → ℂ)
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
    res.1.length = data.S ∧ (∀ c ∈ res.1, 0 ≤ c ∧ c ≤ (data.d₀ + data.dS : ℤ)) ∧
      ∃ j < data.ψ.length, ((res.2.getD j ⟨[]⟩).eval ℓ : ℂ) ≠ 0 := by
  obtain ⟨data', hbuild', _, hdick⟩ := orth2fKSNDicksonFromGeomP_unpack hrun
  have hdeq : data' = data := by
    rw [hbuild] at hbuild'
    exact Option.some.inj hbuild'.symm
  subst hdeq
  obtain ⟨_, hq_eq, _, _, _, _, hq2, hqeven, _, _, hψ, hψ_eq, hB₁, hWθ, hVS, hinv, hdet⟩ :=
    orth2fKSNGeomBuildP_sound hbuild
  rw [hq_eq] at hq2 hqeven
  have hp0_ge3 := three_le_smallestOddPrimeDiv_add_one hq2 hqeven
  have hp0_prime := smallestOddPrimeDiv_prime (by omega : 2 < smallestOddPrimeDiv (inp.q + 1))
  have hirr : Irreducible ((monicPolyOfList data'.ψ).map (Int.castRingHom ℚ)) := by
    rw [hψ_eq, buildPsi]
    exact irreducible_cycPsi hp0_prime
  have hnat_pos : 0 < ((monicPolyOfList data'.ψ).map (Int.castRingHom ℂ)).natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective,
      ← Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective]
    exact hirr.natDegree_pos
  have hp_ne : (monicPolyOfList data'.ψ).map (Int.castRingHom ℂ) ≠ 0 := fun h => by
    simp [h] at hnat_pos
  have hdeg_ne : ((monicPolyOfList data'.ψ).map (Int.castRingHom ℂ)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hp_ne]
    exact Nat.cast_ne_zero.2 hnat_pos.ne'
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root
    ((monicPolyOfList data'.ψ).map (Int.castRingHom ℂ)) hdeg_ne
  have hα : Polynomial.aeval α (monicPolyOfList data'.ψ) = 0 := by
    simpa [Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.aeval_def] using hα_root
  have hz₀ := hdet α hα
  have hnv := orth2fKSNDicksonSLPP_nonvanishing_dyadic hO data' hinv hψ hB₁ hWθ hVS pts yApprox M_bits
    α hα hirr ℓ hz₀ hdist hc_norm hy_norm hy_ex_norm hy_approx
  simpa [hdick] using hnv

/-- **Coset-separation corollary**: if `Q ∈ F_list` is non-zero at `x ∘ g₀` and negated by `tw₀`
at `x ∘ g₀`, then `Q.eval (x ∘ (g₀ * tw₀)) ≠ Q.eval (x ∘ g₀)`. -/
theorem exists_dickson_ne_of_antiinvariant_nonvanishing {n : ℕ}
    {F_list : List (SLP n)} {x : Fin n → ℂ} {g₀ tw₀ : Equiv.Perm (Fin n)}
    (hne : ∃ Q ∈ F_list, Q.eval (x ∘ ⇑g₀) ≠ 0)
    (hanti : ∀ Q ∈ F_list, Q.eval (x ∘ ⇑(g₀ * tw₀)) = -Q.eval (x ∘ ⇑g₀)) :
    ∃ Q ∈ F_list, Q.eval (x ∘ ⇑(g₀ * tw₀)) ≠ Q.eval (x ∘ ⇑g₀) := by
  obtain ⟨Q, hQ, hQne⟩ := hne
  refine ⟨Q, hQ, ?_⟩
  rw [hanti Q hQ]
  intro heq
  apply hQne
  have h2 : (2 : ℂ) * Q.eval (x ∘ ⇑g₀) = 0 := by linear_combination -heq
  exact (mul_eq_zero.1 h2).resolve_left (by norm_num)

private theorem slp_eval_empty_zero {n : ℕ} (x : Fin n → ℂ) : (⟨[]⟩ : SLP n).eval x = 0 := by
  simp [SLP.eval, SLP.values]

theorem exists_mem_ne_of_getD_ne {n : ℕ} {F_list : List (SLP n)} {j : ℕ} {ℓ : Fin n → ℂ}
    (hne : (F_list.getD j ⟨[]⟩).eval ℓ ≠ 0) :
    ∃ F ∈ F_list, F.eval ℓ ≠ 0 := by
  by_cases hj : j < F_list.length
  · rw [List.getD_eq_getElem _ _ hj] at hne
    exact ⟨F_list[j], List.getElem_mem hj, hne⟩
  · exfalso
    rw [List.getD, List.getElem?_eq_none (not_lt.1 hj)] at hne
    exact hne (slp_eval_empty_zero ℓ)

/-- **Uniform `PolyB` measure bound for `orth2fKSNDicksonFromGeomP`**. -/
theorem orth2fKSNDicksonFromGeomP_measure_le {n : ℕ} (O : GOracle)
    (inp : Orth2fGeomInput) (pts : List (SLP n)) (yApprox : List (ℚ × ℚ)) (M_bits : ℕ)
    (res : List ℤ × List (SLP n))
    (hrun : (orth2fKSNDicksonFromGeomP inp pts yApprox M_bits).run O = some res)
    {data : Orth2fKSNData} (hbuild : (orth2fKSNGeomBuildP inp).run O = some data) :
    let D := data.d₀ + data.dS; let rr := data.ψ.length
    let Bψ := (data.ψ.map bitLen).foldr max 2
    let Gbase := D ^ 2 * rr + 4 * D ^ 2 * rr * data.S + (D + 1) ^ 4 * (22 * rr ^ 2 + 12) + rr + 4
    let ptsG := ((List.range data.S).map fun s => (pts.getD s ⟨[]⟩).gates.length).sum
    let ptsCB := ((List.range data.S).map fun s =>
      ((pts.getD s ⟨[]⟩).gates.map SLPGate.constBits).sum).sum
    let ptsD := ((List.range data.S).map fun s => (pts.getD s ⟨[]⟩).deg).foldr max 1
    let hG := data.S * (2 * data.S + 3) + 1; let Dz := (2 * data.S + 3) * (ptsD + 1)
    let Gtot := 1 + (ptsG + data.S * (hG + 2)) + Gbase + 1
    ∀ F ∈ res.2,
      F.gates.length ≤ Gtot ∧ F.depth ≤ Gtot ∧
      F.deg ≤ max Dz (((D + 1) ^ 2 * (2 + data.S + 3 * rr + D + 6) + 2) * (Dz + 1)) ∧
      F.size ≤ 3 + (ptsG + data.S * (hG + 2)) +
        (ptsCB + data.S * (data.S * bitLen (D : ℤ) + 2 * data.S + 6)) +
        (Gbase + ringEntryConstBits (mProjKSNRingEntries rr data.S data.N₁ data.transvAct
          data.B₁ data.Wθ data.VS) + Bψ * Gbase) + 2 := by
  obtain ⟨data', hbuild', _, hdick⟩ := orth2fKSNDicksonFromGeomP_unpack hrun
  have hdeq : data' = data := by
    rw [hbuild] at hbuild'
    exact Option.some.inj hbuild'.symm
  subst hdeq
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hψ, _, hB₁, hWθ, hVS, _, _⟩ :=
    orth2fKSNGeomBuildP_sound hbuild
  have hm := orth2fKSNDicksonSLPP_measure_le O data' pts yApprox M_bits hψ hB₁ hWθ hVS
  rw [hdick] at hm
  exact hm

/-- **Uniform `PolyB` cost of `orth2fKSNDicksonFromGeomP`**: polynomial in `(X, S, N₁, M_bits, pts, yApprox)`,
with ZERO external bounds on `(ψ, B₁, W_θ, V_S, z₀)`. -/
theorem orth2fKSNDicksonFromGeomP_cost {O : GOracle} (hO : Level0Spec O)
    {B_S B_N1 B_M B_pts B_y : ℕ → ℕ}
    (hS : PolyB B_S) (hN1 : PolyB B_N1) (hM : PolyB B_M) (hPts : PolyB B_pts) (hY : PolyB B_y) :
    ∃ K : ℕ, ∀ (X n : ℕ) (inp : Orth2fGeomInput) (pts : List (SLP n))
      (yApprox : List (ℚ × ℚ)) (M_bits : ℕ),
      inp.sReps.length ≤ B_S X →
      (enumN1Vecs inp.ops inp.qMat).length ≤ B_N1 X →
      M_bits ≤ B_M X →
      (pts.map SLP.size).sum ≤ B_pts X →
      (yApprox.map approxSize).foldr max 1 ≤ B_y X →
      (orth2fKSNDicksonFromGeomP inp pts yApprox M_bits).cost O ≤ K * (X + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := orth2fKSNGeomBuildP_cost hO hS hN1
  let B_mat : ℕ → ℕ := fun X =>
    B_S X * ((B_S X + B_S X) * (B_S X * ((B_S X + 1) *
      (1 + B_N1 X * (B_S X + 2) * (B_S X + 2) ^ 2 + (B_S X + 2) * (B_S X + 2) ^ 2 + 1)))) + 2
  have hmat : PolyB B_mat := by
    dsimp only [B_mat]
    have hS2 := polyB_add hS (polyB_const 2)
    have hS2sq := polyB_pow hS2 2
    exact polyB_add
      (polyB_mul hS (polyB_mul (polyB_add hS hS) (polyB_mul hS (polyB_mul (polyB_add hS (polyB_const 1))
        (polyB_add (polyB_add (polyB_add (polyB_const 1)
          (polyB_mul (polyB_mul hN1 hS2) hS2sq)) (polyB_mul hS2 hS2sq)) (polyB_const 1))))))
      (polyB_const 2)
  let B_z : ℕ → ℕ := fun X => 8 * B_S X + 8
  have hz : PolyB B_z := by
    dsimp only [B_z]
    exact polyB_add (polyB_mul (polyB_const 8) hS) (polyB_const 8)
  obtain ⟨K₂, hK₂⟩ := orth2fKSNDicksonSLPP_cost hO hS hS hS hN1 hM hS hmat hPts hz hY
  let G : ℕ → ℕ := fun X => K₁ * (X + 2) ^ K₁ + K₂ * (X + 2) ^ K₂
  have hG : PolyB G := by
    dsimp only [G]
    exact polyB_add (polyB_mul (polyB_const K₁) (polyB_pow (polyB_add polyB_id (polyB_const 2)) K₁))
      (polyB_mul (polyB_const K₂) (polyB_pow (polyB_add polyB_id (polyB_const 2)) K₂))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun X n inp pts yApprox M_bits hSX hN1X hMX hPtsX hYX => ?_⟩
  unfold orth2fKSNDicksonFromGeomP
  rw [Prog.cost_bind]
  have hbuildCost : (orth2fKSNGeomBuildP inp).cost O ≤ K₁ * (X + 2) ^ K₁ := hK₁ X inp hSX hN1X
  cases hbuild : (orth2fKSNGeomBuildP inp).run O with
  | none =>
    simp only [Prog.cost_pure', add_zero]
    exact hbuildCost.trans ((Nat.le_add_right _ _).trans (hK X))
  | some data =>
    dsimp only
    by_cases hlen : (pts.length == data.S) = true
    · simp only [hlen, ↓reduceIte, Prog.cost_bind, Prog.cost_pure', add_zero]
      obtain ⟨hm₀_eq, hq_eq, hε_eq, hd₀, hdS, hS_eq, hq2, hqeven, hε_pm, hm_cases, hψ_pos, hψ_eq,
        hB₁_len, hWθ_len, hVS_len, _, _⟩ := orth2fKSNGeomBuildP_sound hbuild
      rw [hq_eq] at hq2 hqeven
      rw [hε_eq] at hε_pm
      rw [hm₀_eq, hε_eq] at hm_cases
      have hpure : orth2fKSNGeomBuildPure inp = some data := by
        unfold orth2fKSNGeomBuildP at hbuild
        rw [Prog.run_bind, Prog.run_pure'] at hbuild
        exact hbuild
      have hm2 : 2 ≤ inp.m₀ := by rcases hm_cases with h3 | ⟨h2, _⟩ <;> omega
      have hS_card : (inp.sReps.length : ℤ) = orthSCard inp.m₀ inp.q inp.ε := by
        unfold orth2fKSNGeomBuildPure at hpure
        dsimp only at hpure
        by_contra hne
        have hfl : (decide (2 ≤ inp.q) && (inp.q % 2 == 0) && (inp.ε == 1 || inp.ε == -1) &&
            (decide (3 ≤ inp.m₀) || (decide (inp.m₀ = 2) && (inp.ε == 1))) &&
            checkF2qOps inp.ops && ((inp.sReps.length : ℤ) == orthSCard inp.m₀ inp.q inp.ε) &&
            decide (1 ≤ (buildPsi inp.q).length)) = false := by
          simp [hne]
        rw [hfl] at hpure
        simp at hpure
      have hqpow : inp.q ^ (inp.m₀ - 1) ≤ inp.sReps.length := by
        have h1 := orth_q_pow_le_SCard hm2 hq2 hε_pm
        rw [← hS_card] at h1
        exact_mod_cast h1
      have hm_le_S : inp.m₀ ≤ inp.sReps.length := by
        have h_two_pow : ∀ m : ℕ, 2 ≤ m → m ≤ 2 ^ (m - 1) := by
          intro m hm
          induction m with
          | zero => omega
          | succ m ih =>
            by_cases hm2' : 2 ≤ m
            · have ih' := ih hm2'
              simp only [Nat.add_sub_cancel] at ih' ⊢
              have : 2 ^ m = 2 * 2 ^ (m - 1) := by
                rw [← pow_succ', show m - 1 + 1 = m by omega]
              have hp : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
              omega
            · have : m = 1 := by omega
              subst this; norm_num
        have h1 := h_two_pow inp.m₀ hm2
        have h2 : 2 ^ (inp.m₀ - 1) ≤ inp.q ^ (inp.m₀ - 1) := Nat.pow_le_pow_left hq2 _
        exact h1.trans (h2.trans hqpow)
      have hdims := orth_dims_le_S hm_cases hq2 hε_pm
      have hS_nat : data.S = (orthSCard inp.m₀ inp.q inp.ε).toNat := by omega
      have hd₀_le : data.d₀ ≤ data.S := by
        rw [hd₀, hS_nat]; exact hdims.2.2.1
      have hdS_le : data.dS ≤ data.S := by
        rw [hdS, hS_nat]; exact hdims.2.2.2
      have hψ_le_S : data.ψ.length ≤ data.S := by
        rw [hψ_eq, buildPsi_length, hS_eq]
        have hp_ge3 := three_le_smallestOddPrimeDiv_add_one hq2 hqeven
        have hp_dvd := smallestOddPrimeDiv_dvd (by omega : 2 < smallestOddPrimeDiv (inp.q + 1))
        have hp_le : smallestOddPrimeDiv (inp.q + 1) ≤ inp.q + 1 :=
          Nat.le_of_dvd (by omega) hp_dvd
        have hq_S : (inp.q : ℤ) + 1 ≤ (inp.sReps.length : ℤ) := by
          rw [hS_card]; exact orthSCard_ge_q_add_one hm_cases hq2 hε_pm
        have : inp.q + 1 ≤ inp.sReps.length := by exact_mod_cast hq_S
        omega
      have hfields : data.B₁ = buildB1Block inp ∧ data.VS = buildVSBlock inp ∧
          buildWThetaBlock inp = some data.Wθ ∧
          buildZ0Witness inp data.ψ (mProjKSNRingEntries data.ψ.length data.S data.N₁
            data.transvAct data.B₁ data.Wθ data.VS) (data.d₀ + data.dS) = some data.z₀ ∧
          data.N₁ = (enumN1Vecs inp.ops inp.qMat).length := by
        unfold orth2fKSNGeomBuildPure at hpure
        dsimp only at hpure
        have hc1 : (decide (2 ≤ inp.q) && (inp.q % 2 == 0) && (inp.ε == 1 || inp.ε == -1) &&
            (decide (3 ≤ inp.m₀) || (decide (inp.m₀ = 2) && (inp.ε == 1))) &&
            checkF2qOps inp.ops && ((inp.sReps.length : ℤ) == orthSCard inp.m₀ inp.q inp.ε) &&
            decide (1 ≤ (buildPsi inp.q).length)) = true := by
          by_contra hf
          rw [Bool.eq_false_iff.2 hf] at hpure
          simp at hpure
        rw [hc1] at hpure
        simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hpure
        cases hW : buildWThetaBlock inp with
        | none => rw [hW] at hpure; simp at hpure
        | some Wθ =>
          rw [hW] at hpure; dsimp only at hpure
          have hact_eq : buildTransvActFromTable inp.sReps.length
                (buildTransvTable (N₁ := (enumN1Vecs inp.ops inp.qMat).length) inp.ops inp.qMat
                  (enumN1Vecs inp.ops inp.qMat)
                  (fun s : Fin inp.sReps.length => inp.sReps.getD s.1 (fun _ => inp.ops.zero))) =
              buildTransvAct inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)
                (fun s : Fin inp.sReps.length => inp.sReps.getD s.1 (fun _ => inp.ops.zero)) :=
            funext fun w => funext fun s => buildTransvActFromTable_eq inp.ops inp.qMat
              (enumN1Vecs inp.ops inp.qMat)
              (fun u : Fin inp.sReps.length => inp.sReps.getD u.1 (fun _ => inp.ops.zero)) w s
          rw [hact_eq] at hpure
          have hc2 : ((buildB1Block inp).length == (orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat &&
              Wθ.length == (orthD0 inp.m₀ inp.q inp.ε).toNat &&
              (buildVSBlock inp).length == (orthDS inp.m₀ inp.q inp.ε).toNat &&
              checkTransvInv (N₁ := (enumN1Vecs inp.ops inp.qMat).length)
                (buildTransvAct inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)
                (fun s : Fin inp.sReps.length => inp.sReps.getD s.1 (fun _ => inp.ops.zero)))) = true := by
            by_contra hf
            rw [Bool.eq_false_iff.2 hf] at hpure
            simp at hpure
          rw [hc2] at hpure
          simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hpure
          cases hZ : buildZ0Witness inp (buildPsi inp.q) _ _ with
          | none => rw [hZ] at hpure; simp at hpure
          | some z₀ =>
            rw [hZ] at hpure; dsimp only at hpure
            rw [buildKSNRingEntriesFast_eq] at hpure hZ
            have hc3 : (matRankCyc (buildPsi inp.q ++ [1])
                ((orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat)
                (evalRingEntriesAtZ (mProjKSNRingEntries (buildPsi inp.q).length inp.sReps.length
                  (enumN1Vecs inp.ops inp.qMat).length
                  (buildTransvAct inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)
                    (fun s : Fin inp.sReps.length => inp.sReps.getD s.1 (fun _ => inp.ops.zero)))
                  (buildB1Block inp) Wθ (buildVSBlock inp)) z₀) ==
                (orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat) = true := by
              by_contra hf
              rw [Bool.eq_false_iff.2 hf] at hpure
              simp at hpure
            rw [hc3] at hpure
            simp only [ite_true, Option.some.injEq] at hpure
            subst hpure
            exact ⟨rfl, rfl, rfl, by simpa [hψ_eq, hd₀, hdS] using hZ, rfl⟩
      rcases hfields with ⟨hB1_eq, hVS_eq, hWθ_eq, hz0_eq, hN1_eq⟩
      have hB_mem : ∀ row ∈ data.B₁, ∀ z ∈ row, z.natAbs ≤ data.S + 2 := by
        rw [hB1_eq, hS_eq]; exact buildB1Block_mem_le inp hm2 hε_pm hqpow
      have hV_mem : ∀ row ∈ data.VS, ∀ z ∈ row, z.natAbs ≤ (data.S + 2) ^ 2 := by
        rw [hVS_eq, hS_eq]; exact buildVSBlock_mem_le inp hm2 hq2 hε_pm hqpow
      have hW_mem : ∀ row ∈ data.Wθ, ∀ e ∈ row, ∀ z ∈ e, z.natAbs ≤ data.S + 2 := by
        rw [hS_eq]; exact buildWThetaBlock_mem_le hWθ_eq hε_pm hqpow
      have hW_mem' : ∀ row ∈ data.Wθ, ∀ e ∈ row, ∀ z ∈ e, z.natAbs ≤ (data.S + 2) ^ 2 := by
        intro row hr e he z hz
        exact (hW_mem row hr e he z hz).trans (by nlinarith)
      have hring_le : ringEntryConstBits (mProjKSNRingEntries data.ψ.length data.S data.N₁
          data.transvAct data.B₁ data.Wθ data.VS) ≤ B_mat X := by
        refine (ringEntryConstBits_mProjKSNRingEntries_le data.transvAct data.B₁ data.Wθ data.VS
          hB_mem hW_mem' hV_mem).trans ?_
        rw [hB₁_len, hWθ_len, hVS_len]
        have hS' : data.S ≤ B_S X := by rw [hS_eq]; exact hSX
        have hN1' : data.N₁ ≤ B_N1 X := by rw [hN1_eq]; exact hN1X
        have hd0' : data.d₀ ≤ B_S X := hd₀_le.trans hS'
        have hdS' : data.dS ≤ B_S X := hdS_le.trans hS'
        have hψ' : data.ψ.length ≤ B_S X := hψ_le_S.trans hS'
        have hd0dS_S : data.d₀ + data.dS ≤ data.S := by
          have : (data.d₀ + data.dS : ℤ) ≤ data.S := by
            rw [hd₀, hdS, hS_eq, hS_card]
            obtain ⟨_, hsum⟩ := orth_dim_identities inp.m₀ inp.q inp.ε hε_pm hm2 hq2
            have h0 : 0 ≤ orthD0 inp.m₀ inp.q inp.ε := hdims.1
            have h1 : 0 ≤ orthDS inp.m₀ inp.q inp.ε := hdims.2.1
            omega
          exact_mod_cast this
        have hd0dS : data.d₀ + data.dS ≤ B_S X := hd0dS_S.trans hS'
        have h1 : data.S + 2 ≤ B_S X + 2 := by omega
        have h2 : (data.S + 2) ^ 2 ≤ (B_S X + 2) ^ 2 := Nat.pow_le_pow_left h1 2
        have h3 : data.S + 1 ≤ B_S X + 1 := by omega
        have h4 : data.N₁ * (data.S + 2) * (data.S + 2) ^ 2 ≤ B_N1 X * (B_S X + 2) * (B_S X + 2) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul hN1' h1) h2
        have h5 : (data.S + 2) * (data.S + 2) ^ 2 ≤ (B_S X + 2) * (B_S X + 2) ^ 2 :=
          Nat.mul_le_mul h1 h2
        have h6 : 1 + data.N₁ * (data.S + 2) * (data.S + 2) ^ 2 + (data.S + 2) * (data.S + 2) ^ 2 + 1 ≤
            1 + B_N1 X * (B_S X + 2) * (B_S X + 2) ^ 2 + (B_S X + 2) * (B_S X + 2) ^ 2 + 1 := by omega
        have h7 := Nat.mul_le_mul h3 h6
        have h8 := Nat.mul_le_mul hψ' h7
        have h9 := Nat.mul_le_mul (Nat.add_le_add hd0' hdS') h8
        have h10 := Nat.mul_le_mul hd0dS h9
        dsimp only [B_mat]
        omega
      have hψ_bits : (data.ψ.map bitLen).foldr max 2 ≤ B_mat X := by
        rw [hψ_eq, buildPsi]
        exact (cycPsi_bitLen_le _).trans (by dsimp only [B_mat]; omega)
      have hz_bits : (data.z₀.map bitLen).foldr max 1 ≤ B_z X := by
        refine foldr_max_le_of_forall bitLen 1 (B_z X) data.z₀ (by dsimp [B_z]; omega) fun z hzmem => ?_
        have hD_le : data.d₀ + data.dS ≤ 2 * inp.sReps.length := by
          rw [← hS_eq]; omega
        have hzabs := buildZ0Witness_mem_le hz0_eq hm_le_S hD_le z hzmem
        refine (bitLen_le_natAbs_add_one z).trans ?_
        dsimp only [B_z]
        omega
      have hslpp := hK₂ X n data pts yApprox M_bits hψ_pos hB₁_len hWθ_len hVS_len
        (hd₀_le.trans (hS_eq ▸ hSX)) (hdS_le.trans (hS_eq ▸ hSX))
        (hS_eq ▸ hSX) (hN1_eq ▸ hN1X) hMX (hψ_le_S.trans (hS_eq ▸ hSX))
        hψ_bits hring_le hPtsX hz_bits hYX
      exact (Nat.add_le_add hbuildCost hslpp).trans (hK X)
    · have hfl : (pts.length == data.S) = false := Bool.eq_false_iff.2 hlen
      rw [hfl]
      simp only [Bool.false_eq_true, ite_false, Prog.cost_pure', add_zero]
      exact hbuildCost.trans ((Nat.le_add_right _ _).trans (hK X))

private theorem orth2fKSNGeomCosetSepP_unpack {n : ℕ} {O : GOracle} {inp : Orth2fGeomInput}
    {pts : List (SLP n)} {yApprox : List (ℚ × ℚ)} {M_bits : ℕ} {F_list : List (SLP n)}
    (hrun : (orth2fKSNGeomCosetSepP inp pts yApprox M_bits).run O = some F_list) :
    ∃ shifts : List ℤ, (orth2fKSNDicksonFromGeomP inp pts yApprox M_bits).run O = some (shifts, F_list) := by
  unfold orth2fKSNGeomCosetSepP at hrun
  rw [Prog.run_bind] at hrun
  cases h : (orth2fKSNDicksonFromGeomP inp pts yApprox M_bits).run O with
  | none => rw [h] at hrun; simp at hrun
  | some p =>
    rw [h] at hrun
    rcases p with ⟨shifts, F_list'⟩
    simp only [Prog.run_pure', Option.some.injEq] at hrun
    subst hrun
    exact ⟨shifts, rfl⟩

/-- **`Ω`-invariance of `orth2fKSNGeomCosetSepP`**: every `g ∈ Ω^ε_{2m₀}(q)` fixes `F_0, ..., F_{r-1}`. -/
theorem orth2fKSNGeomCosetSepP_invariant {n : ℕ} (O : GOracle) (inp : Orth2fGeomInput)
    (pts : List (SLP n)) (yApprox : List (ℚ × ℚ)) (M_bits : ℕ)
    (F_list : List (SLP n))
    (hrun : (orth2fKSNGeomCosetSepP inp pts yApprox M_bits).run O = some F_list)
    (data : Orth2fKSNData) (hbuild : (orth2fKSNGeomBuildP inp).run O = some data)
    (α : ℂ) (hα : Polynomial.aeval α (monicPolyOfList data.ψ) = 0)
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
    ∀ F ∈ F_list, ∀ (K : Type*) [CommRing K] (x : Fin n → K), F.eval (fun i => x (π_n i)) = F.eval x := by
  obtain ⟨shifts, hfrom⟩ := orth2fKSNGeomCosetSepP_unpack hrun
  exact orth2fKSNDicksonFromGeomP_invariant O inp pts yApprox M_bits (shifts, F_list) hfrom
    data hbuild α hα π_n π_S π_N hact hpts_eqv L Q R hB₁_ev hWθ_ev hVS_ev hS_even hQ_one

/-- **Anti-invariance of `orth2fKSNGeomCosetSepP`**: every outer orthogonal transvection negates
`F_0, ..., F_{r-1}`. -/
theorem orth2fKSNGeomCosetSepP_antiinvariant {n : ℕ} (O : GOracle) (inp : Orth2fGeomInput)
    (pts : List (SLP n)) (yApprox : List (ℚ × ℚ)) (M_bits : ℕ)
    (F_list : List (SLP n))
    (hrun : (orth2fKSNGeomCosetSepP inp pts yApprox M_bits).run O = some F_list)
    (data : Orth2fKSNData) (hbuild : (orth2fKSNGeomBuildP inp).run O = some data)
    (α : ℂ) (hα : Polynomial.aeval α (monicPolyOfList data.ψ) = 0)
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
    ∀ F ∈ F_list, ∀ (K : Type*) [CommRing K] (x : Fin n → K), F.eval (fun i => x (π_n i)) = -F.eval x := by
  obtain ⟨shifts, hfrom⟩ := orth2fKSNGeomCosetSepP_unpack hrun
  exact orth2fKSNDicksonFromGeomP_antiinvariant O inp pts yApprox M_bits (shifts, F_list) hfrom
    data hbuild α hα π_n π_S π_N hact hpts_eqv L Q R hB₁_ev hWθ_ev hVS_ev hS_even hQ_neg

/-- **Non-vanishing of `orth2fKSNGeomCosetSepP`** at dyadic approximations `yApprox`. -/
theorem orth2fKSNGeomCosetSepP_nonvanishing_dyadic {O : GOracle} (hO : Level0Spec O)
    {n : ℕ} (inp : Orth2fGeomInput) (pts : List (SLP n)) (yApprox : List (ℚ × ℚ)) (M_bits : ℕ)
    (F_list : List (SLP n))
    (hrun : (orth2fKSNGeomCosetSepP inp pts yApprox M_bits).run O = some F_list)
    (data : Orth2fKSNData) (hbuild : (orth2fKSNGeomBuildP inp).run O = some data)
    (ℓ : Fin n → ℂ)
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
    ∃ F ∈ F_list, F.eval ℓ ≠ 0 := by
  obtain ⟨shifts, hfrom⟩ := orth2fKSNGeomCosetSepP_unpack hrun
  obtain ⟨_, _, j, _, hjne⟩ := orth2fKSNDicksonFromGeomP_nonvanishing_dyadic hO inp pts yApprox
    M_bits (shifts, F_list) hfrom data hbuild ℓ hdist hc_norm hy_norm hy_ex_norm hy_approx
  exact exists_mem_ne_of_getD_ne hjne

/-- **Uniform `PolyB` measure bound for `orth2fKSNGeomCosetSepP`**. -/
theorem orth2fKSNGeomCosetSepP_measure_le {n : ℕ} (O : GOracle)
    (inp : Orth2fGeomInput) (pts : List (SLP n)) (yApprox : List (ℚ × ℚ)) (M_bits : ℕ)
    (F_list : List (SLP n))
    (hrun : (orth2fKSNGeomCosetSepP inp pts yApprox M_bits).run O = some F_list)
    {data : Orth2fKSNData} (hbuild : (orth2fKSNGeomBuildP inp).run O = some data) :
    let D := data.d₀ + data.dS; let rr := data.ψ.length
    let Bψ := (data.ψ.map bitLen).foldr max 2
    let Gbase := D ^ 2 * rr + 4 * D ^ 2 * rr * data.S + (D + 1) ^ 4 * (22 * rr ^ 2 + 12) + rr + 4
    let ptsG := ((List.range data.S).map fun s => (pts.getD s ⟨[]⟩).gates.length).sum
    let ptsCB := ((List.range data.S).map fun s =>
      ((pts.getD s ⟨[]⟩).gates.map SLPGate.constBits).sum).sum
    let ptsD := ((List.range data.S).map fun s => (pts.getD s ⟨[]⟩).deg).foldr max 1
    let hG := data.S * (2 * data.S + 3) + 1; let Dz := (2 * data.S + 3) * (ptsD + 1)
    let Gtot := 1 + (ptsG + data.S * (hG + 2)) + Gbase + 1
    ∀ F ∈ F_list,
      F.gates.length ≤ Gtot ∧ F.depth ≤ Gtot ∧
      F.deg ≤ max Dz (((D + 1) ^ 2 * (2 + data.S + 3 * rr + D + 6) + 2) * (Dz + 1)) ∧
      F.size ≤ 3 + (ptsG + data.S * (hG + 2)) +
        (ptsCB + data.S * (data.S * bitLen (D : ℤ) + 2 * data.S + 6)) +
        (Gbase + ringEntryConstBits (mProjKSNRingEntries rr data.S data.N₁ data.transvAct
          data.B₁ data.Wθ data.VS) + Bψ * Gbase) + 2 := by
  obtain ⟨shifts, hfrom⟩ := orth2fKSNGeomCosetSepP_unpack hrun
  exact orth2fKSNDicksonFromGeomP_measure_le O inp pts yApprox M_bits (shifts, F_list) hfrom hbuild

/-- **Uniform `PolyB` cost of `orth2fKSNGeomCosetSepP`**. -/
theorem orth2fKSNGeomCosetSepP_cost {O : GOracle} (hO : Level0Spec O)
    {B_S B_N1 B_M B_pts B_y : ℕ → ℕ}
    (hS : PolyB B_S) (hN1 : PolyB B_N1) (hM : PolyB B_M) (hPts : PolyB B_pts) (hY : PolyB B_y) :
    ∃ K : ℕ, ∀ (X n : ℕ) (inp : Orth2fGeomInput) (pts : List (SLP n))
      (yApprox : List (ℚ × ℚ)) (M_bits : ℕ),
      inp.sReps.length ≤ B_S X →
      (enumN1Vecs inp.ops inp.qMat).length ≤ B_N1 X →
      M_bits ≤ B_M X →
      (pts.map SLP.size).sum ≤ B_pts X →
      (yApprox.map approxSize).foldr max 1 ≤ B_y X →
      (orth2fKSNGeomCosetSepP inp pts yApprox M_bits).cost O ≤ K * (X + 2) ^ K := by
  obtain ⟨K, hK⟩ := orth2fKSNDicksonFromGeomP_cost hO hS hN1 hM hPts hY
  refine ⟨K, fun X n inp pts yApprox M_bits hSX hN1X hMX hPtsX hYX => ?_⟩
  unfold orth2fKSNGeomCosetSepP
  rw [Prog.cost_bind]
  have hpure : (match (orth2fKSNDicksonFromGeomP inp pts yApprox M_bits).run O with
      | none => (pure none : GProg (Option (List (SLP n))))
      | some (_, F_list) => (pure (some F_list) : GProg (Option (List (SLP n))))).cost O = 0 := by
    cases (orth2fKSNDicksonFromGeomP inp pts yApprox M_bits).run O <;> simp [Prog.cost_pure']
  rw [hpure, add_zero]
  exact hK X n inp pts yApprox M_bits hSX hN1X hMX hPtsX hYX

end GeometricDicksonPipeline

#assert_computable orth2fKSNDicksonFromGeomP orth2fKSNGeomCosetSepP

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN
