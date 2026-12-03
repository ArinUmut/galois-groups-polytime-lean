import Mathlib
import GaloisGroups.E2E.Interface.Computable
import GaloisGroups.E2E.Core.SymSLP
import GaloisGroups.E2E.Core.PolyProd
import GaloisGroups.E2E.Core.Interp
import GaloisGroups.E2E.Precision.Interpolation
import GaloisGroups.E2E.NumberTheory.DiscBound

/-!
# Symmetric polynomials of conjugate-indexed SLPs over number fields (`GaloisGroups.E2E.Primitive`)

Computable implementation, correctness proof, and polynomial cost/size bound for `symPolyNFP`:
given `f : ℤ[X]`, root approximations `a`, number field presentation `K : NFData`, and a full
conjugate family `conjPairs = [(θ₀, E₀), …, (θ_{d-1}, E_{d-1})]` of SLPs in the roots of `f`
sweeping all `d = deg(K.μ)` embeddings of `K`, `symPolyNFP` computes the monic polynomial
`∏_{Q ∈ E₀} (X - Q(α)) ∈ K[X]` by:

1. computing `D = disc(K.μ)` via `discrP` (`discr_eq_sign_mul_prod_eval_derivative`),
2. evaluating the conjugate pairs at `labApproxP f a (symNFPrec f K conjPairs)`,
3. forming `D · coeff_k(∏_{Q ∈ E_j} (X - Q(α)))` for each conjugate `j`,
4. recovering `u_k ∈ ℤ[Y]` via `lagrangeInterpP` + `roundListP`, and dividing by `D`.
-/

namespace GaloisGroups.E2E.Primitive

open Polynomial IntermediateField Equiv
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.NumberTheory

/-! ### Section 1: Computable rational division and complex polynomial helpers (`GProg`) -/

/-- Rational division as a primitive query (`a / 0 = 0`).

Uncharged local steps: none (one query). -/
def qdivP (a b : ℚ) : GProg ℚ := primP (.qdiv a b)

/-- Pure complex division on `ℚ × ℚ` (`(0, 0)` when divisor is `0`). -/
def cdiv (x y : ℚ × ℚ) : ℚ × ℚ :=
  let d := y.1 * y.1 + y.2 * y.2
  ((x.1 * y.1 + x.2 * y.2) / d, (x.2 * y.1 - x.1 * y.2) / d)

/-- Complex division on `ℚ × ℚ` (`(0, 0)` when divisor is `0`).

Uncharged local steps: constant-size bookkeeping only. -/
def cdivP (x y : ℚ × ℚ) : GProg (ℚ × ℚ) := do
  let y1sq ← qmulP y.1 y.1
  let y2sq ← qmulP y.2 y.2
  let d ← qaddP y1sq y2sq
  let p1 ← qmulP x.1 y.1
  let p2 ← qmulP x.2 y.2
  let n1 ← qaddP p1 p2
  let p3 ← qmulP x.2 y.1
  let p4 ← qmulP x.1 y.2
  let n2 ← qsubP p3 p4
  let re ← qdivP n1 d
  let im ← qdivP n2 d
  pure (re, im)

/-- Coefficient list of the derivative `μ'` of `μ : ℤ[X]`, constant term first. -/
def derivCoeffs (μ : ℤ[X]) : List ℤ :=
  (List.range μ.natDegree).map fun i => ((i + 1 : ℕ) : ℤ) * μ.coeff (i + 1)

/-- Pure Horner evaluation of an integer coefficient list at `z : ℚ × ℚ`. -/
def cevalPoly : List ℤ → ℚ × ℚ → ℚ × ℚ
  | [], _ => (0, 0)
  | c :: cs, z => cadd ((c : ℚ), 0) (cmul z (cevalPoly cs z))

/-- Horner evaluation of an integer polynomial coefficient list at `z : ℚ × ℚ`.

Uncharged local steps: constant-size bookkeeping per coefficient; each coefficient is charged via
`cmulP` and `caddP` (8 primitive queries). -/
def cevalPolyP (cs : List ℤ) (z : ℚ × ℚ) : GProg (ℚ × ℚ) :=
  match cs with
  | [] => pure (0, 0)
  | c :: cs => do
    let acc ← cevalPolyP cs z
    let p ← cmulP z acc
    caddP ((c : ℚ), 0) p

/-- Pure scalar multiplication of a `ℚ × ℚ` coefficient list. -/
def cpolyScale (c : ℚ × ℚ) (p : List (ℚ × ℚ)) : List (ℚ × ℚ) :=
  p.map (cmul c)

/-- Scalar multiplication of a `ℚ × ℚ` polynomial coefficient list.

Uncharged local steps: constant-size bookkeeping per coefficient; each coefficient is charged via
`cmulP` (6 primitive queries). -/
def cpolyScaleP (c : ℚ × ℚ) (p : List (ℚ × ℚ)) : GProg (List (ℚ × ℚ)) :=
  p.mapM (cmulP c)

/-- Pure coefficientwise addition of `ℚ × ℚ` polynomials. -/
def cpolyAdd : List (ℚ × ℚ) → List (ℚ × ℚ) → List (ℚ × ℚ)
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => cadd a b :: cpolyAdd p q

/-- Coefficientwise addition of `ℚ × ℚ` polynomials.

Uncharged local steps: tail copy charged by `stepsP`; overlapping terms charged by `caddP`. -/
def cpolyAddP : List (ℚ × ℚ) → List (ℚ × ℚ) → GProg (List (ℚ × ℚ))
  | [], q => do stepsP q.length; pure q
  | p, [] => do stepsP p.length; pure p
  | a :: p, b :: q => do
    let s ← caddP a b
    let rest ← cpolyAddP p q
    pure (s :: rest)

/-- Pure denominator `∏_{i ≠ j} (v_j - v_i)` in Lagrange interpolation. -/
def lagrangeDen (vj : ℚ × ℚ) (others : List (ℚ × ℚ)) : ℚ × ℚ :=
  others.foldl (fun acc vi => cmul acc (csub vj vi)) (1, 0)

/-- Pure `j`-th Lagrange basis term `r_j / ∏_{i ≠ j}(v_j - v_i) · ∏_{i ≠ j} (X - v_i)`. -/
def lagrangeTerm (vs rs : List (ℚ × ℚ)) (j : ℕ) : List (ℚ × ℚ) :=
  let vj := vs.getD j (0, 0)
  let others := vs.eraseIdx j
  let num := prodLin others
  let den := lagrangeDen vj others
  let q := cdiv (rs.getD j (0, 0)) den
  cpolyScale q num

/-- Pure Lagrange interpolation over `ℚ × ℚ` from nodes `vs` and values `rs`. -/
def lagrangeInterp (vs rs : List (ℚ × ℚ)) : List (ℚ × ℚ) :=
  (List.range vs.length).foldl (fun acc j => cpolyAdd acc (lagrangeTerm vs rs j)) []

/-- Lagrange interpolation over `ℚ × ℚ` from nodes `vs` and values `rs`.

Uncharged local steps:
* `vs.getD j (0, 0)`, `vs.eraseIdx j`, `rs.getD j (0, 0)` per node `j`: charged by
  `stepsP (2 * vs.length + rs.length + 1)`;
* `prodLinP`, `csubP`/`cmulP` fold, `cdivP`, `cpolyScaleP`, `cpolyAddP`: charged by their
  respective oracle queries. -/
def lagrangeInterpP (vs rs : List (ℚ × ℚ)) : GProg (List (ℚ × ℚ)) :=
  (List.range vs.length).foldlM (fun acc j => do
    stepsP (2 * vs.length + rs.length + 1)
    let vj := vs.getD j (0, 0)
    let others := vs.eraseIdx j
    let num ← prodLinP others
    let den ← others.foldlM (fun d vi => do
      let diff ← csubP vj vi
      cmulP d diff) (1, 0)
    let q ← cdivP (rs.getD j (0, 0)) den
    let term ← cpolyScaleP q num
    cpolyAddP acc term) []

/-! ### Section 2: Computable discriminant `discrP` -/

/-- Precision for computing `μ.discr` from root approximations of `μ`. -/
def discrPrec (μ : ℤ[X]) : ℕ :=
  let d := μ.natDegree
  let s := polySize μ
  4 * Nat.size d + s + d * (s + 1) + d * (2 * Nat.size d + (d + 1) * s + 4) + 10

/-- Computable discriminant `μ.discr` via `approxP` and `discr_eq_sign_mul_prod_eval_derivative`.

Uncharged local steps:
* `discrPrec μ` arithmetic on `μ.natDegree` and `polySize μ`: charged by
  `stepsP (μ.natDegree + polySize μ + 1)`;
* `derivCoeffs μ` (extracting `(i + 1) * μ.coeff (i + 1)` for `i < μ.natDegree`): charged by
  `stepsP (μ.natDegree * (polySize μ + 1))`;
* `cevalPolyP`, `cmulP` fold, and `qroundP`: charged by their respective oracle queries. -/
def discrP (μ : ℤ[X]) : GProg ℤ :=
  if μ.natDegree = 0 then pure 1
  else do
    let d := μ.natDegree
    let P := discrPrec μ
    stepsP (d + polySize μ + 1)
    let roots ← approxP μ P
    let dcs := derivCoeffs μ
    stepsP (d * (polySize μ + 1))
    let vals ← roots.mapM fun r => cevalPolyP dcs r
    let prod ← vals.foldlM cmulP (1, 0)
    let signed := if (d * (d - 1) / 2) % 2 = 1 then (-prod.1, -prod.2) else prod
    qroundP signed.1

/-! ### Section 3: Precision `symNFPrec`, measure `conjMeasure`, and `symPolyNFP` -/

/-- Maximum `slpΔ θ + Σ slpΔ Q` across all conjugate pairs. -/
def conjDelta {n : ℕ} (conjPairs : List (SLP n × List (SLP n))) : ℕ :=
  conjPairs.foldl (fun acc p => max acc (slpΔ p.1 + (p.2.map slpΔ).sum)) 0

/-- Polynomial size measure of `conjPairs`. -/
def conjMeasure {n : ℕ} (conjPairs : List (SLP n × List (SLP n))) : ℕ :=
  conjPairs.length +
    (conjPairs.map fun p => slpMeasure p.1 + p.2.length + (p.2.map slpMeasure).sum).sum

/-- Number of conjugate roots `E₀.length` in `conjPairs`. -/
def conjM {n : ℕ} (conjPairs : List (SLP n × List (SLP n))) : ℕ :=
  match conjPairs with | [] => 0 | p :: _ => p.2.length

/-- Precision exponent for `symPolyNFP`. -/
def symNFPrec (f : ℤ[X]) (K : NFData)
    (conjPairs : List (SLP f.natDegree × List (SLP f.natDegree))) : ℕ :=
  let d := K.μ.natDegree
  let s_μ := polySize K.μ
  let s := polySize f
  let M := conjM conjPairs
  let Δ := conjDelta conjPairs
  let D_exp := 2 * d * (Nat.size (2 * d) + d + s_μ + 2) + 2
  let B_exp := max s_μ (D_exp + M * (Δ * (s + 2) + 1) + 2)
  let δ_exp := d ^ 2 * (s_μ + 1)
  let E_exp := 2 * Nat.size d + d * (B_exp + δ_exp + 2) + 2 * B_exp + 2 * δ_exp + 6
  let errShift := max (Δ * (s + 4)) (D_exp + (M + 1) * (Δ * (s + 4) + 3) + 2)
  max (δ_exp + errShift + 4) (E_exp + errShift + 4)

/-- Compute `∏_{Q ∈ E₀} (X - Q(α)) ∈ K[X]` from a conjugate-indexed family of SLPs
`conjPairs = [(θ₀, E₀), …, (θ_{d-1}, E_{d-1})]` sweeping all `d = deg(K.μ)` embeddings of `K`.

Uncharged local steps:
* `symNFPrec f K conjPairs`: arithmetic on input sizes, charged by
  `stepsP (f.natDegree + inSize f a + K.size + conjMeasure conjPairs)`;
* `SLP.evalApprox P y` on `p.1` and `p.2` for all `p ∈ conjPairs`, including `c.getD i (0, 0)`
  lookups per gate: charged by
  `stepsP ((conjPairs.map fun p => p.1.size + (p.2.map SLP.size).sum).sum * (c.length + 1))`;
* `pk.getD k (0, 0)` inside the coefficient loop: charged by
  `stepsP (conjPairs.length * (M + 1))` per coefficient `k < M`;
* `labApproxP`, `discrP`, `prodLinP`, `cmulP`, `lagrangeInterpP`, `roundListP`, `qdivP`:
  charged by their respective oracle queries. -/
def symPolyNFP (f : ℤ[X]) (a : List (ℚ × ℚ)) (K : NFData)
    (conjPairs : List (SLP f.natDegree × List (SLP f.natDegree))) : GProg NFPoly := do
  let P := symNFPrec f K conjPairs
  stepsP (f.natDegree + inSize f a + K.size + conjMeasure conjPairs)
  let D ← discrP K.μ
  let c ← labApproxP f a P
  let stepCost := (conjPairs.map fun p => p.1.size + (p.2.map SLP.size).sum).sum
  stepsP (stepCost * (c.length + 1))
  let y : Fin f.natDegree → ℚ × ℚ := fun i => c.getD i (0, 0)
  let vs := conjPairs.map fun p => p.1.evalApprox P y
  let polys ← conjPairs.mapM fun p =>
    prodLinP (p.2.map fun Q => Q.evalApprox P y)
  let M := conjM conjPairs
  let coeffs ← (List.range M).mapM fun k => do
    stepsP (conjPairs.length * (M + 1))
    let rs ← polys.mapM fun pk => do
      let z := pk.getD k (0, 0)
      cmulP ((D : ℚ), (0 : ℚ)) z
    let L ← lagrangeInterpP vs rs
    let uk ← roundListP L
    uk.mapM fun (z : ℤ) => qdivP (z : ℚ) (D : ℚ)
  pure (coeffs ++ [[(1 : ℚ)]])

/-! ### Computability checks (`#assert_computable`) -/

section ComputabilityChecks

/-- info: GaloisGroups.E2E.Primitive.qdivP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.qdivP

/-- info: GaloisGroups.E2E.Primitive.cdivP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.cdivP

/-- info: GaloisGroups.E2E.Primitive.cevalPolyP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.cevalPolyP

/-- info: GaloisGroups.E2E.Primitive.cpolyScaleP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.cpolyScaleP

/-- info: GaloisGroups.E2E.Primitive.cpolyAddP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.cpolyAddP

/-- info: GaloisGroups.E2E.Primitive.lagrangeInterpP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.lagrangeInterpP

/-- info: GaloisGroups.E2E.Primitive.discrP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.discrP

/-- info: GaloisGroups.E2E.Primitive.symPolyNFP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.symPolyNFP

end ComputabilityChecks

/-! ### Section 4: Algebraic correctness and size invariants of helpers -/

section Helpers

variable {O : GOracle}

@[simp] theorem run_qdivP (hO : Level0Spec O) (a b : ℚ) : (qdivP a b).run O = a / b :=
  run_primP hO _

@[simp] theorem queries_qdivP (a b : ℚ) : (qdivP a b).queries O = 1 :=
  queries_primP O _

@[simp] theorem allQ_qdivP {P : Query → Prop} (a b : ℚ) :
    (qdivP a b).AllQ O P ↔ P (.prim (.qdiv a b)) :=
  allQ_ask O _

theorem bitLen_ge_one (z : ℤ) : 1 ≤ bitLen z := by unfold bitLen; omega

theorem two_le_bitLen_pos {z : ℤ} (hz : 0 < z) : 2 ≤ bitLen z := by
  unfold bitLen
  have : 0 < z.natAbs := Int.natAbs_pos.2 hz.ne'
  have : 0 < Nat.size z.natAbs := Nat.size_pos.2 this
  omega

theorem three_le_ratSize (q : ℚ) : 3 ≤ ratSize q := by
  unfold ratSize
  have h1 := bitLen_ge_one q.num
  have h2 := two_le_bitLen_pos (by exact_mod_cast q.den_pos : (0 : ℤ) < q.den)
  omega

theorem ratSize_zero_eq : ratSize 0 = 3 := by
  simp [ratSize, bitLen]

theorem ratSize_div_q_le (a b : ℚ) : ratSize (a / b) ≤ ratSize a + ratSize b := by
  by_cases hb : b = 0
  · subst hb
    rw [div_zero, ratSize_zero_eq]
    have ha := three_le_ratSize a
    omega
  · have hbn : b.num ≠ 0 := Rat.num_ne_zero.2 hb
    have hd : ((a.den : ℤ) * b.num) ≠ 0 := mul_ne_zero (by exact_mod_cast a.den_pos.ne') hbn
    have heq : a / b = ((a.num * b.den : ℤ) : ℚ) / ((a.den * b.num : ℤ) : ℚ) := by
      rw [eq_div_iff (by push_cast; exact_mod_cast hd)]
      have ha := Rat.mul_den_eq_num a
      have hbq := Rat.mul_den_eq_num b
      calc (a / b) * (((a.den : ℤ) * b.num : ℤ) : ℚ)
          = (a * a.den) * (b.num / b) := by push_cast; ring
        _ = (a.num : ℚ) * ((b.num : ℚ) / b) := by rw [ha]
        _ = (a.num : ℚ) * (b.den : ℚ) := by
            congr 1
            rw [div_eq_iff hb, ← hbq, mul_comm]
        _ = ((a.num * b.den : ℤ) : ℚ) := by push_cast; ring
    rw [heq]
    refine (ratSize_div_le _ _ hd).trans ?_
    have h1 := bitLen_mul_le a.num b.den
    have h2 := bitLen_mul_le (a.den : ℤ) b.num
    unfold ratSize
    omega

theorem run_cdivP (hO : Level0Spec O) (x y : ℚ × ℚ) : (cdivP x y).run O = cdiv x y := by
  simp [cdivP, cdiv, hO]

theorem queries_cdivP (x y : ℚ × ℚ) : (cdivP x y).queries O = 11 := by
  simp [cdivP]

theorem toC_cdiv {x y : ℚ × ℚ} (hy : toC y ≠ 0) : toC (cdiv x y) = toC x / toC y := by
  have hne : y.1 ≠ 0 ∨ y.2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hy
    have hy0 : y = (0, 0) := Prod.ext h.1 h.2
    rw [hy0, toC_zero]
  have hd_pos : 0 < y.1 * y.1 + y.2 * y.2 := by
    rcases hne with h1 | h2
    · have : 0 < y.1 * y.1 := mul_self_pos.2 h1
      linarith [mul_self_nonneg y.2]
    · have : 0 < y.2 * y.2 := mul_self_pos.2 h2
      linarith [mul_self_nonneg y.1]
  have hd_ne : ((y.1 * y.1 + y.2 * y.2 : ℚ) : ℝ) ≠ 0 := by
    exact_mod_cast hd_pos.ne'
  apply Complex.ext
  · simp only [cdiv, toC, Complex.div_re, Complex.normSq_apply]
    push_cast
    field_simp [hd_ne]
  · simp only [cdiv, toC, Complex.div_im, Complex.normSq_apply]
    push_cast
    field_simp [hd_ne]

theorem approxSize_cdiv_le (x y : ℚ × ℚ) :
    approxSize (cdiv x y) ≤ 20 * (approxSize x + approxSize y) := by
  unfold cdiv approxSize
  dsimp only
  have h1 := ratSize_mul_le y.1 y.1
  have h2 := ratSize_mul_le y.2 y.2
  have h3 := ratSize_add_le (y.1 * y.1) (y.2 * y.2)
  have h4 := ratSize_mul_le x.1 y.1
  have h5 := ratSize_mul_le x.2 y.2
  have h6 := ratSize_add_le (x.1 * y.1) (x.2 * y.2)
  have h7 := ratSize_mul_le x.2 y.1
  have h8 := ratSize_mul_le x.1 y.2
  have h9 := ratSize_sub_le (x.2 * y.1) (x.1 * y.2)
  have h10 := ratSize_div_q_le (x.1 * y.1 + x.2 * y.2) (y.1 * y.1 + y.2 * y.2)
  have h11 := ratSize_div_q_le (x.2 * y.1 - x.1 * y.2) (y.1 * y.1 + y.2 * y.2)
  omega

theorem allQ_cdivP (hO : Level0Spec O) (x y : ℚ × ℚ) :
    (cdivP x y).AllQ O fun q => q.size ≤ 16 * (approxSize x + approxSize y) := by
  have h1 := ratSize_mul_le y.1 y.1
  have h2 := ratSize_mul_le y.2 y.2
  have h3 := ratSize_add_le (y.1 * y.1) (y.2 * y.2)
  have h4 := ratSize_mul_le x.1 y.1
  have h5 := ratSize_mul_le x.2 y.2
  have h6 := ratSize_add_le (x.1 * y.1) (x.2 * y.2)
  have h7 := ratSize_mul_le x.2 y.1
  have h8 := ratSize_mul_le x.1 y.2
  have h9 := ratSize_sub_le (x.2 * y.1) (x.1 * y.2)
  simp only [cdivP, allQ_bind, allQ_qmulP, allQ_qaddP, allQ_qsubP, allQ_qdivP, allQ_pure,
    run_qmulP hO, run_qaddP hO, run_qsubP hO, Query.size, PrimOp.size, and_true]
  unfold approxSize
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega⟩

theorem run_cevalPolyP (hO : Level0Spec O) (cs : List ℤ) (z : ℚ × ℚ) :
    (cevalPolyP cs z).run O = cevalPoly cs z := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [cevalPolyP, Prog.run_bind, ih, run_cmulP hO, run_caddP hO, cevalPoly]

theorem queries_cevalPolyP (cs : List ℤ) (z : ℚ × ℚ) :
    (cevalPolyP cs z).queries O = 8 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [cevalPolyP, Prog.queries_bind, queries_cmulP, queries_caddP, ih, List.length_cons]
    ring

theorem map_intPoly_cons (c : ℤ) (cs : List ℤ) :
    (intPoly (c :: cs)).map (Int.castRingHom ℂ) =
      C (c : ℂ) + X * ((intPoly cs).map (Int.castRingHom ℂ)) := by
  ext k
  rw [coeff_map, coeff_intPoly, coeff_add, coeff_C]
  cases k with
  | zero => simp
  | succ k => simp [coeff_X_mul, coeff_map, coeff_intPoly]

theorem toC_cevalPoly (cs : List ℤ) (z : ℚ × ℚ) :
    toC (cevalPoly cs z) = ((intPoly cs).map (Int.castRingHom ℂ)).eval (toC z) := by
  induction cs with
  | nil =>
    have h0 : intPoly [] = 0 := by ext k; simp [coeff_intPoly]
    simp [cevalPoly, toC_zero, h0]
  | cons c cs ih =>
    rw [cevalPoly, toC_cadd, toC_cmul, ih, toC_intCast, map_intPoly_cons]
    simp

theorem intPoly_derivCoeffs (μ : ℤ[X]) : intPoly (derivCoeffs μ) = μ.derivative := by
  ext k
  rw [coeff_intPoly, derivCoeffs, coeff_derivative]
  by_cases hk : k < μ.natDegree
  · rw [List.getD_eq_getElem _ _ (by simp [hk])]
    simp only [List.getElem_map, List.getElem_range]
    push_cast
    ring
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

theorem cSmall_cevalPoly {D W S : ℕ} {z : ℚ × ℚ} (hz : CSmall D 1 W z) :
    ∀ (cs : List ℤ), (∀ c ∈ cs, bitLen c ≤ S) →
      CSmall D cs.length (cs.length * (W + S + 2)) (cevalPoly cs z)
  | [], _ => ⟨small_zero _ _ _, small_zero _ _ _⟩
  | c :: cs, hcs => by
    have ih := cSmall_cevalPoly hz cs fun x hx => hcs x (List.mem_cons_of_mem _ hx)
    have hc := hcs c List.mem_cons_self
    have hp := hz.cmul ih
    have hc_small : CSmall D 0 (bitLen c) ((c : ℚ), 0) := ⟨small_intCast D c, small_zero _ _ _⟩
    have hm_le : max (W + cs.length * (W + S + 2) + 1) S + 1 ≤ (cs.length + 1) * (W + S + 2) := by
      have hmul : (cs.length + 1) * (W + S + 2) = cs.length * (W + S + 2) + W + S + 2 := by ring
      have hmax : max (W + cs.length * (W + S + 2) + 1) S ≤ cs.length * (W + S + 2) + W + S + 1 :=
        max_le (by omega) (by omega)
      omega
    have h1 := hc_small.mono (Nat.zero_le (1 + cs.length))
      (le_trans hc (le_max_right (W + cs.length * (W + S + 2) + 1) S))
    have h2 := hp.mono le_rfl (le_max_left (W + cs.length * (W + S + 2) + 1) S)
    have hres := (h1.cadd h2).mono (Nat.le_of_eq (Nat.add_comm 1 cs.length)) hm_le
    simpa [cevalPoly, List.length_cons] using hres

theorem allQ_cevalPolyP (hO : Level0Spec O) {D W S d : ℕ} (hD : 0 < D) (hDd : D ≤ 2 ^ d)
    {z : ℚ × ℚ} (hz : CSmall D 1 W z) :
    ∀ (cs : List ℤ), (∀ c ∈ cs, bitLen c ≤ S) →
      (cevalPolyP cs z).AllQ O fun q =>
        q.size ≤ 2 * (cs.length * (W + S + 2) + 2 * (cs.length * d) + 4)
  | [], _ => trivial
  | c :: cs, hcs => by
    have hc := hcs c List.mem_cons_self
    have hcs' : ∀ x ∈ cs, bitLen x ≤ S := fun x hx => hcs x (List.mem_cons_of_mem _ hx)
    have hrec := allQ_cevalPolyP hO hD hDd hz cs hcs'
    have hacc := cSmall_cevalPoly hz cs hcs'
    have hp := hz.cmul hacc
    have hc_small : CSmall D 0 (bitLen c) ((c : ℚ), 0) := ⟨small_intCast D c, small_zero _ _ _⟩
    have h1 := hc_small.mono (Nat.zero_le (1 + cs.length))
      (le_trans hc (le_max_right (W + cs.length * (W + S + 2) + 1) S))
    have h2 := hp.mono le_rfl (le_max_left (W + cs.length * (W + S + 2) + 1) S)
    have hm_le : max (W + cs.length * (W + S + 2) + 1) S ≤ (cs.length + 1) * (W + S + 2) := by
      have hmul : (cs.length + 1) * (W + S + 2) = cs.length * (W + S + 2) + W + S + 2 := by ring
      exact max_le (by omega) (by omega)
    have hk_le : cs.length * d ≤ (cs.length + 1) * d := Nat.mul_le_mul_right d (Nat.le_succ _)
    have hmul_le : cs.length * (W + S + 2) ≤ (cs.length + 1) * (W + S + 2) :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    simp only [cevalPolyP, allQ_bind, run_cevalPolyP hO, run_cmulP hO, List.length_cons]
    refine ⟨allQ_mono O (fun q hq => by omega) _ hrec,
      allQ_mono O (fun q hq => by
        have : (1 + cs.length) * d = (cs.length + 1) * d := by ring
        omega) _ (allQ_cmulP hO hD hDd hz hacc),
      allQ_mono O (fun q hq => by
        have : (1 + cs.length) * d = (cs.length + 1) * d := by ring
        omega) _ (allQ_caddP hO hD hDd h1 h2)⟩

/-! #### Polynomial list arithmetic & Lagrange interpolation lemmas -/

theorem run_cpolyScaleP (hO : Level0Spec O) (c : ℚ × ℚ) (p : List (ℚ × ℚ)) :
    (cpolyScaleP c p).run O = cpolyScale c p := by
  simp [cpolyScaleP, cpolyScale, Prog.run_mapM, run_cmulP hO]

theorem queries_cpolyScaleP (c : ℚ × ℚ) (p : List (ℚ × ℚ)) :
    (cpolyScaleP c p).queries O = 6 * p.length := by
  rw [cpolyScaleP, queries_mapM]
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [List.map_cons, List.sum_cons, queries_cmulP, ih, List.length_cons]
    ring

theorem cpoly_cpolyScale (c : ℚ × ℚ) (p : List (ℚ × ℚ)) :
    cpoly (cpolyScale c p) = C (toC c) * cpoly p := by
  induction p with
  | nil => simp [cpolyScale, cpoly]
  | cons a p ih =>
    rw [cpolyScale, List.map_cons, cpoly, toC_cmul]
    change C (toC c * toC a) + X * cpoly (cpolyScale c p) = _
    rw [ih]
    conv_rhs => rw [cpoly]
    rw [map_mul]
    ring

theorem run_cpolyAddP (hO : Level0Spec O) (p q : List (ℚ × ℚ)) :
    (cpolyAddP p q).run O = cpolyAdd p q := by
  induction p generalizing q with
  | nil => cases q <;> simp [cpolyAddP, cpolyAdd]
  | cons a p ih =>
    cases q with
    | nil => simp [cpolyAddP, cpolyAdd]
    | cons b q => simp [cpolyAddP, cpolyAdd, hO, ih]

theorem queries_cpolyAddP (p q : List (ℚ × ℚ)) :
    (cpolyAddP p q).queries O ≤ 2 * (p.length + q.length) := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => simp [cpolyAddP, queries_stepsP]
    | cons b q => simp [cpolyAddP, queries_stepsP]
  | cons a p ih =>
    cases q with
    | nil => simp [cpolyAddP, queries_stepsP]
    | cons b q =>
      simp only [cpolyAddP, Prog.queries_bind, queries_caddP, queries_pure', List.length_cons]
      have := ih q
      omega

theorem cpoly_cpolyAdd (p q : List (ℚ × ℚ)) :
    cpoly (cpolyAdd p q) = cpoly p + cpoly q := by
  induction p generalizing q with
  | nil => simp [cpolyAdd, cpoly]
  | cons a p ih =>
    cases q with
    | nil => simp [cpolyAdd, cpoly]
    | cons b q =>
      simp only [cpolyAdd, cpoly, toC_cadd, ih, C_add]
      ring

theorem length_cpolyAdd (p q : List (ℚ × ℚ)) :
    (cpolyAdd p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [cpolyAdd]
  | cons a p ih =>
    cases q with
    | nil => simp [cpolyAdd]
    | cons b q => simp [cpolyAdd, ih]

theorem run_lagrangeDenP (hO : Level0Spec O) (vj : ℚ × ℚ) (others : List (ℚ × ℚ)) :
    (others.foldlM (fun d vi => do let diff ← csubP vj vi; cmulP d diff) (1, 0)).run O =
      lagrangeDen vj others := by
  rw [lagrangeDen, run_foldlM]
  congr 1; funext acc vi
  simp [hO]

theorem run_lagrangeInterpP (hO : Level0Spec O) (vs rs : List (ℚ × ℚ)) :
    (lagrangeInterpP vs rs).run O = lagrangeInterp vs rs := by
  rw [lagrangeInterpP, lagrangeInterp, run_foldlM]
  congr 1; funext acc j
  simp only [Prog.run_bind, run_prodLinP hO, run_lagrangeDenP hO, run_cdivP hO,
    run_cpolyScaleP hO, run_cpolyAddP hO, lagrangeTerm]

theorem toC_lagrangeDen (vj : ℚ × ℚ) (others : List (ℚ × ℚ)) :
    toC (lagrangeDen vj others) = (others.map fun vi => toC vj - toC vi).prod := by
  unfold lagrangeDen
  have key : ∀ (l : List (ℚ × ℚ)) (acc : ℚ × ℚ),
      toC (l.foldl (fun d vi => cmul d (csub vj vi)) acc) =
        toC acc * (l.map fun vi => toC vj - toC vi).prod := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons vi l ih =>
      intro acc
      rw [List.foldl_cons, ih, toC_cmul, toC_csub, List.map_cons, List.prod_cons]
      ring
  rw [key, show toC ((1 : ℚ), (0 : ℚ)) = 1 by apply Complex.ext <;> simp [toC], one_mul]

theorem prod_map_eq_prod_univ {α M : Type*} [CommMonoid M] (l : List α) (F : α → M) :
    (l.map F).prod = ∏ i : Fin l.length, F (l.get i) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    exact (Fin.prod_univ_succ (fun i : Fin (l.length + 1) => F ((a :: l).get i))).symm

theorem prod_eraseIdx_eq {α M : Type*} [CommMonoid M] (l : List α) (F : α → M)
    (j : Fin l.length) :
    ((l.eraseIdx j).map F).prod = ∏ i ∈ Finset.univ.erase j, F (l.get i) := by
  induction l with
  | nil => exact Fin.elim0 j
  | cons a l ih =>
    cases j using Fin.cases with
    | zero =>
      rw [Fin.val_zero, List.eraseIdx_zero, List.tail_cons, prod_map_eq_prod_univ]
      have hsub : Finset.univ.erase (0 : Fin (l.length + 1)) =
          Finset.univ.map (Fin.succEmb l.length) := by
        ext x
        cases x using Fin.cases <;> simp
      rw [hsub, Finset.prod_map]
      rfl
    | succ j =>
      simp only [Fin.val_succ, List.eraseIdx_cons_succ, List.map_cons, List.prod_cons, ih j]
      have h0 : (0 : Fin (l.length + 1)) ∈ Finset.univ.erase j.succ :=
        Finset.mem_erase.2 ⟨(Fin.succ_ne_zero j).symm, Finset.mem_univ _⟩
      have hsub : (Finset.univ.erase j.succ).erase (0 : Fin (l.length + 1)) =
          (Finset.univ.erase j).map (Fin.succEmb l.length) := by
        ext x
        cases x using Fin.cases <;> simp
      change _ = ∏ i ∈ (Finset.univ.erase j.succ : Finset (Fin (l.length + 1))), F ((a :: l).get i)
      rw [← Finset.mul_prod_erase (Finset.univ.erase j.succ) (fun i : Fin (l.length + 1) => F ((a :: l).get i)) h0,
        hsub, Finset.prod_map]
      rfl

theorem cpoly_lagrangeInterp {vs rs : List (ℚ × ℚ)}
    (hinj : Function.Injective fun j : Fin vs.length => toC (vs.get j)) :
    cpoly (lagrangeInterp vs rs) =
      Lagrange.interpolate (Finset.univ : Finset (Fin vs.length))
        (fun j => toC (vs.get j)) (fun j => toC (rs.getD j (0, 0))) := by
  unfold lagrangeInterp
  have key : ∀ (k : ℕ) (hk : k ≤ vs.length) (acc : List (ℚ × ℚ)),
      cpoly ((List.range k).foldl (fun acc j => cpolyAdd acc (lagrangeTerm vs rs j)) acc) =
        cpoly acc + ∑ j ∈ (Finset.univ : Finset (Fin vs.length)).filter (fun j : Fin vs.length => (j : ℕ) < k),
          C (toC (rs.getD j (0, 0))) * Lagrange.basis Finset.univ (fun i => toC (vs.get i)) j := by
    intro k
    induction k with
    | zero =>
      intro _ acc
      simp
    | succ k ih =>
      intro hk acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        cpoly_cpolyAdd, ih (by omega) acc]
      let jk : Fin vs.length := ⟨k, hk⟩
      have hfilt : (Finset.univ : Finset (Fin vs.length)).filter (fun j : Fin vs.length => (j : ℕ) < k + 1) =
          insert jk ((Finset.univ : Finset (Fin vs.length)).filter (fun j : Fin vs.length => (j : ℕ) < k)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, jk]
        omega
      have hnotmem : jk ∉ (Finset.univ : Finset (Fin vs.length)).filter (fun j : Fin vs.length => (j : ℕ) < k) := by
        simp [jk]
      rw [hfilt, Finset.sum_insert hnotmem]
      have hterm : cpoly (lagrangeTerm vs rs k) =
          C (toC (rs.getD jk (0, 0))) * Lagrange.basis Finset.univ (fun i => toC (vs.get i)) jk := by
        simp only [lagrangeTerm, cpoly_cpolyScale, cpoly_prodLin]
        have hvj : vs.getD k (0, 0) = vs.get jk := by
          rw [List.getD_eq_getElem _ _ hk]; rfl
        have hden_ne : toC (lagrangeDen (vs.getD k (0, 0)) (vs.eraseIdx k)) ≠ 0 := by
          rw [toC_lagrangeDen, prod_eraseIdx_eq vs _ jk, Finset.prod_ne_zero_iff]
          intro i hi
          rw [Finset.mem_erase] at hi
          rw [hvj, sub_ne_zero]
          exact fun heq => hi.1.symm (hinj heq)
        rw [toC_cdiv hden_ne, toC_lagrangeDen, hvj,
          prod_eraseIdx_eq vs (fun x => toC (vs.get jk) - toC x) jk,
          prod_eraseIdx_eq vs (fun x => X - C (toC x)) jk]
        unfold Lagrange.basis Lagrange.basisDivisor
        have hcprod : (∏ x ∈ Finset.univ.erase jk, C (toC (vs.get jk) - toC (vs.get x))⁻¹) =
            C (∏ x ∈ Finset.univ.erase jk, (toC (vs.get jk) - toC (vs.get x)))⁻¹ := by
          rw [← map_prod, ← Finset.prod_inv_distrib]
        rw [div_eq_mul_inv, map_mul, Finset.prod_mul_distrib, hcprod]
        ring
      rw [hterm]
      ring
  have hfull := key vs.length le_rfl []
  have h0 : cpoly [] = 0 := rfl
  have hfilt : (Finset.univ : Finset (Fin vs.length)).filter (fun j : Fin vs.length => (j : ℕ) < vs.length) =
      Finset.univ := by
    ext j; simp
  rw [h0, zero_add, hfilt] at hfull
  exact hfull

theorem length_lagrangeInterp_le (vs rs : List (ℚ × ℚ)) :
    (lagrangeInterp vs rs).length ≤ vs.length := by
  unfold lagrangeInterp
  have hterm : ∀ j < vs.length, (lagrangeTerm vs rs j).length ≤ vs.length := fun j hj => by
    simp only [lagrangeTerm, cpolyScale, List.length_map, length_prodLin, List.length_eraseIdx]
    split_ifs; omega
  have key : ∀ (k : ℕ), k ≤ vs.length → ∀ acc : List (ℚ × ℚ), acc.length ≤ vs.length →
      ((List.range k).foldl (fun acc j => cpolyAdd acc (lagrangeTerm vs rs j)) acc).length ≤
        vs.length := by
    intro k
    induction k with
    | zero => intro _ acc hacc; simpa using hacc
    | succ k ih =>
      intro hk acc hacc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, length_cpolyAdd]
      exact max_le (ih (by omega) acc hacc) (hterm k hk)
  exact key vs.length le_rfl [] (by simp)

/-! #### Common denominator helper for finite lists of `ℚ × ℚ` -/

noncomputable def listDen (ls : List (ℚ × ℚ)) : ℕ :=
  (ls.map fun z => z.1.den * z.2.den).prod

theorem listDen_pos (ls : List (ℚ × ℚ)) : 0 < listDen ls := by
  unfold listDen
  induction ls with
  | nil => simp
  | cons z ls ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (Nat.mul_pos z.1.den_pos z.2.den_pos) ih

theorem listDen_le (ls : List (ℚ × ℚ)) {W : ℕ} (hW : ∀ z ∈ ls, approxSize z ≤ W) :
    listDen ls ≤ 2 ^ (2 * ls.length * W) := by
  unfold listDen
  induction ls with
  | nil => simp
  | cons z ls ih =>
    have hz := hW z List.mem_cons_self
    have h1 : z.1.den ≤ 2 ^ W := by
      have := den_le_two_pow_ratSize z.1
      have hrat : (z.1.den : ℝ) ≤ 2 ^ W := this.trans (pow_le_pow_right₀ (by norm_num) (by unfold approxSize at hz; omega))
      exact_mod_cast hrat
    have h2 : z.2.den ≤ 2 ^ W := by
      have := den_le_two_pow_ratSize z.2
      have hrat : (z.2.den : ℝ) ≤ 2 ^ W := this.trans (pow_le_pow_right₀ (by norm_num) (by unfold approxSize at hz; omega))
      exact_mod_cast hrat
    have ih' := ih fun w hw => hW w (List.mem_cons_of_mem _ hw)
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    calc z.1.den * z.2.den * (ls.map fun z => z.1.den * z.2.den).prod
        ≤ 2 ^ W * 2 ^ W * 2 ^ (2 * ls.length * W) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) ih'
      _ = 2 ^ (2 * (ls.length + 1) * W) := by rw [← pow_add, ← pow_add]; congr 1; ring

theorem cSmall_of_mem_listDen (ls : List (ℚ × ℚ)) {W : ℕ} (hW : ∀ z ∈ ls, approxSize z ≤ W)
    {z : ℚ × ℚ} (hz : z ∈ ls) : CSmall (listDen ls) 1 W z := by
  have hdvd : z.1.den * z.2.den ∣ listDen ls := by
    unfold listDen
    exact List.dvd_prod (List.mem_map_of_mem hz)
  obtain ⟨k, hk⟩ := hdvd
  have hzW := hW z hz
  refine ⟨⟨⟨z.1.num * (z.2.den * k : ℕ), ?_⟩, ?_⟩,
    ⟨⟨z.2.num * (z.1.den * k : ℕ), ?_⟩, ?_⟩⟩
  · rw [pow_one, hk]
    push_cast
    rw [← mul_assoc, ← mul_assoc, Rat.mul_den_eq_num]
    ring
  · have h1 : (|(z.1 : ℝ)|) ≤ 2 ^ W :=
      (abs_le_two_pow_ratSize z.1).trans (pow_le_pow_right₀ (by norm_num) (by unfold approxSize at hzW; omega))
    exact_mod_cast h1
  · rw [pow_one, hk]
    push_cast
    have : (z.2 : ℚ) * (z.1.den * z.2.den * k) = (z.2 * z.2.den) * (z.1.den * k) := by ring
    rw [this, Rat.mul_den_eq_num]
  · have h2 : (|(z.2 : ℝ)|) ≤ 2 ^ W :=
      (abs_le_two_pow_ratSize z.2).trans (pow_le_pow_right₀ (by norm_num) (by unfold approxSize at hzW; omega))
    exact_mod_cast h2

theorem polyB_max' {g h : ℕ → ℕ} (hg : PolyB g) (hh : PolyB h) :
    PolyB fun X => max (g X) (h X) :=
  polyB_mono (polyB_add hg hh) fun _ => Nat.max_le.2 ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩

theorem polyB_comp_le' {g h B : ℕ → ℕ} (hg : PolyB g) (hB : PolyB B) (hle : ∀ X, h X ≤ B X) :
    PolyB fun X => g (h X) := by
  obtain ⟨Kg, hgK⟩ := hg
  refine polyB_mono (polyB_mul (polyB_const Kg) (polyB_pow (polyB_add hB (polyB_const 2)) Kg))
    fun X => ?_
  exact (hgK (h X)).trans (Nat.mul_le_mul_left Kg (Nat.pow_le_pow_left (by have := hle X; omega) Kg))

theorem cost_stepsP_polyB' (hO : Level0Spec O) {B : ℕ → ℕ} (hB : PolyB B) :
    ∃ K : ℕ, ∀ (X k : ℕ), k ≤ B X → (stepsP k).cost O ≤ K * (X + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨K, hK⟩ := polyB_mul hB (polyB_const (K₀ * 3 ^ K₀))
  refine ⟨K, fun X k hk => ?_⟩
  exact ((cost_stepsP hK₀ k).trans (Nat.mul_le_mul_right _ hk)).trans (hK X)

theorem approxSize_cmul_le (x y : ℚ × ℚ) :
    approxSize (cmul x y) ≤ 4 * (approxSize x + approxSize y) := by
  unfold cmul approxSize
  dsimp only
  have h1 := ratSize_mul_le x.1 y.1
  have h2 := ratSize_mul_le x.2 y.2
  have h3 := ratSize_sub_le (x.1 * y.1) (x.2 * y.2)
  have h4 := ratSize_mul_le x.1 y.2
  have h5 := ratSize_mul_le x.2 y.1
  have h6 := ratSize_add_le (x.1 * y.2) (x.2 * y.1)
  omega

theorem approxSize_csub_le (x y : ℚ × ℚ) :
    approxSize (csub x y) ≤ 2 * (approxSize x + approxSize y) := by
  unfold csub approxSize
  dsimp only
  have h1 := ratSize_sub_le x.1 y.1
  have h2 := ratSize_sub_le x.2 y.2
  omega

theorem approxSize_cadd_le (x y : ℚ × ℚ) :
    approxSize (cadd x y) ≤ 2 * (approxSize x + approxSize y) := by
  unfold cadd approxSize
  dsimp only
  have h1 := ratSize_add_le x.1 y.1
  have h2 := ratSize_add_le x.2 y.2
  omega

theorem approxSize_of_cSmall {D k m d : ℕ} (hD : 0 < D) (hDd : D ≤ 2 ^ d) {z : ℚ × ℚ}
    (hz : CSmall D k m z) : approxSize z ≤ 2 * (m + 2 * (k * d) + 4) := by
  have h1 := ratSize_le_of_small hD hDd hz.1
  have h2 := ratSize_le_of_small hD hDd hz.2
  unfold approxSize
  omega

theorem allQ_cmulP_approxSize (hO : Level0Spec O) (x y : ℚ × ℚ) :
    (cmulP x y).AllQ O fun q => q.size ≤ 2 * (approxSize x + approxSize y) := by
  have h1 := ratSize_mul_le x.1 y.1
  have h2 := ratSize_mul_le x.2 y.2
  have h3 := ratSize_sub_le (x.1 * y.1) (x.2 * y.2)
  have h4 := ratSize_mul_le x.1 y.2
  have h5 := ratSize_mul_le x.2 y.1
  have h6 := ratSize_add_le (x.1 * y.2) (x.2 * y.1)
  simp only [cmulP, allQ_bind, allQ_qmulP, allQ_qsubP, allQ_qaddP, allQ_pure,
    run_qmulP hO, Query.size, PrimOp.size, and_true]
  unfold approxSize
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem hcadd_csmall_aux {Dterms m : ℕ} : ∀ {p q : List (ℚ × ℚ)},
    (∀ z ∈ p, CSmall Dterms 1 m z) → (∀ z ∈ q, CSmall Dterms 1 m z) →
    ∀ z ∈ cpolyAdd p q, CSmall Dterms 1 (m + 1) z
  | [], q, _, hq, z, hz => by simp only [cpolyAdd] at hz; exact (hq z hz).mono le_rfl (by omega)
  | a :: p, [], hp, _, z, hz => by simp only [cpolyAdd] at hz; exact (hp z hz).mono le_rfl (by omega)
  | a :: p, b :: q, hp, hq, z, hz => by
    simp only [cpolyAdd, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact (hp a List.mem_cons_self).cadd (hq b List.mem_cons_self)
    · exact hcadd_csmall_aux (fun x hx => hp x (List.mem_cons_of_mem _ hx))
        (fun x hx => hq x (List.mem_cons_of_mem _ hx)) z hz

theorem hcadd_allQ_aux (hO : Level0Spec O) {Dterms d : ℕ} (hDt_pos : 0 < Dterms)
    (hDt_le : Dterms ≤ 2 ^ d) : ∀ {m : ℕ} {p q : List (ℚ × ℚ)},
    (∀ z ∈ p, CSmall Dterms 1 m z) → (∀ z ∈ q, CSmall Dterms 1 m z) →
    (cpolyAddP p q).AllQ O fun qu => qu.size ≤ 2 * (m + 2 * d + 4)
  | m, [], [], _, _ => trivial
  | m, [], b :: q, _, _ => by
    simp only [cpolyAddP, allQ_bind, allQ_pure, and_true]
    exact allQ_mono O (fun qu hqu => by omega) _ (allQ_stepsP O _)
  | m, a :: p, [], _, _ => by
    simp only [cpolyAddP, allQ_bind, allQ_pure, and_true]
    exact allQ_mono O (fun qu hqu => by omega) _ (allQ_stepsP O _)
  | m, a :: p, b :: q, hp, hq => by
    simp only [cpolyAddP, allQ_bind, allQ_pure, and_true, run_caddP hO]
    refine ⟨allQ_mono O (fun qu hqu => ?_) _
        (allQ_caddP hO hDt_pos hDt_le (hp a List.mem_cons_self) (hq b List.mem_cons_self)),
      hcadd_allQ_aux hO hDt_pos hDt_le (fun x hx => hp x (List.mem_cons_of_mem _ hx))
        (fun x hx => hq x (List.mem_cons_of_mem _ hx))⟩
    have hmul1 : 1 * d = d := one_mul d
    omega

private def lB_dIn (X : ℕ) : ℕ := 2 * X * X
private def lB_mNum (X : ℕ) : ℕ := 1 + X * (X + 2)
private def lB_sNum (X : ℕ) : ℕ := prodSize X 1 X (lB_dIn X)
private def lB_wNum (X : ℕ) : ℕ := 2 * (lB_mNum X + 2 * (X * lB_dIn X) + 4)
private def lB_wDen (X : ℕ) : ℕ := 2 * (X * (X + 2) + 2 * (X * lB_dIn X) + 4)
private def lB_wQ (X : ℕ) : ℕ := 20 * (X + lB_wDen X)
private def lB_sDiv (X : ℕ) : ℕ := 16 * (X + lB_wDen X)
private def lB_wTerm (X : ℕ) : ℕ := 4 * (lB_wQ X + lB_wNum X)
private def lB_dTerms (X : ℕ) : ℕ := 2 * (X * X) * lB_wTerm X
private def lB_wOut (X : ℕ) : ℕ := 2 * (lB_wTerm X + X + 2 * lB_dTerms X + 4)
private def lB_sStep (X : ℕ) : ℕ := (3 * X + 1) + lB_sNum X + lB_wDen X + lB_sDiv X + lB_wOut X
private def lB_qStep (X : ℕ) : ℕ := (3 * X + 1) + X * (8 * (X + 1)) + 8 * X + 11 + 6 * X + 4 * X
private def lB_G (K₀ X : ℕ) : ℕ := lB_wOut X + X * (lB_qStep X * (K₀ * (lB_sStep X + 2) ^ K₀))

private theorem lB_G_polyB (K₀ : ℕ) : PolyB (lB_G K₀) := by
  have hdIn : PolyB lB_dIn := polyB_mul (polyB_mul (polyB_const 2) polyB_id) polyB_id
  have hmNum : PolyB lB_mNum := polyB_add (polyB_const 1) (polyB_mul polyB_id (polyB_add polyB_id (polyB_const 2)))
  have hsNum : PolyB lB_sNum := by
    have := polyB_mul (polyB_const 2) (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add
      (polyB_const 1) (polyB_mul polyB_id (polyB_add polyB_id (polyB_const 2)))) polyB_id)
      (polyB_const 1)) (polyB_mul (polyB_const 2) (polyB_mul (polyB_mul (polyB_add polyB_id
      (polyB_const 1)) (polyB_const 1)) hdIn))) (polyB_const 4))
    exact polyB_mono this fun X => le_rfl
  have hwNum : PolyB lB_wNum := polyB_mul (polyB_const 2) (polyB_add (polyB_add hmNum
    (polyB_mul (polyB_const 2) (polyB_mul polyB_id hdIn))) (polyB_const 4))
  have hwDen : PolyB lB_wDen := polyB_mul (polyB_const 2) (polyB_add (polyB_add
    (polyB_mul polyB_id (polyB_add polyB_id (polyB_const 2)))
    (polyB_mul (polyB_const 2) (polyB_mul polyB_id hdIn))) (polyB_const 4))
  have hwQ : PolyB lB_wQ := polyB_mul (polyB_const 20) (polyB_add polyB_id hwDen)
  have hsDiv : PolyB lB_sDiv := polyB_mul (polyB_const 16) (polyB_add polyB_id hwDen)
  have hwTerm : PolyB lB_wTerm := polyB_mul (polyB_const 4) (polyB_add hwQ hwNum)
  have hdTerms : PolyB lB_dTerms := polyB_mul (polyB_mul (polyB_const 2) (polyB_mul polyB_id polyB_id)) hwTerm
  have hwOut : PolyB lB_wOut := polyB_mul (polyB_const 2) (polyB_add (polyB_add (polyB_add hwTerm polyB_id)
    (polyB_mul (polyB_const 2) hdTerms)) (polyB_const 4))
  have hsStep : PolyB lB_sStep := polyB_add (polyB_add (polyB_add (polyB_add
    (polyB_add (polyB_mul (polyB_const 3) polyB_id) (polyB_const 1)) hsNum) hwDen) hsDiv) hwOut
  have hqStep : PolyB lB_qStep := polyB_add (polyB_add (polyB_add (polyB_add (polyB_add
    (polyB_add (polyB_mul (polyB_const 3) polyB_id) (polyB_const 1))
    (polyB_mul polyB_id (polyB_mul (polyB_const 8) (polyB_add polyB_id (polyB_const 1)))))
    (polyB_mul (polyB_const 8) polyB_id)) (polyB_const 11))
    (polyB_mul (polyB_const 6) polyB_id)) (polyB_mul (polyB_const 4) polyB_id)
  exact polyB_add hwOut (polyB_mul polyB_id (polyB_mul hqStep
    (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add hsStep (polyB_const 2)) K₀))))

theorem lagrangeInterpP_cost (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (vs rs : List (ℚ × ℚ)) (W : ℕ),
      (∀ v ∈ vs, approxSize v ≤ W) → (∀ r ∈ rs, approxSize r ≤ W) →
      (∀ z ∈ (lagrangeInterpP vs rs).run O, approxSize z ≤ K * (vs.length + rs.length + W + 2) ^ K) ∧
      (lagrangeInterpP vs rs).cost O ≤ K * (vs.length + rs.length + W + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨K, hK⟩ := lB_G_polyB K₀
  refine ⟨K * 4 ^ K + K, fun vs rs W hvs hrs => ?_⟩
  set X := vs.length + rs.length + W + 6
  have hKX : lB_G K₀ X ≤ (K * 4 ^ K + K) * (vs.length + rs.length + W + 2) ^ (K * 4 ^ K + K) := by
    refine (hK X).trans ?_
    have hX2 : X + 2 ≤ 4 * (vs.length + rs.length + W + 2) := by omega
    have hpow : (X + 2) ^ K ≤ (4 * (vs.length + rs.length + W + 2)) ^ K :=
      Nat.pow_le_pow_left hX2 K
    rw [mul_pow] at hpow
    have hk_le : K ≤ K * 4 ^ K + K := Nat.le_add_left _ _
    have hpow2 : (vs.length + rs.length + W + 2) ^ K ≤
        (vs.length + rs.length + W + 2) ^ (K * 4 ^ K + K) :=
      Nat.pow_le_pow_right (by omega) hk_le
    calc K * (X + 2) ^ K
        ≤ K * (4 ^ K * (vs.length + rs.length + W + 2) ^ K) := Nat.mul_le_mul_left K hpow
      _ = (K * 4 ^ K) * (vs.length + rs.length + W + 2) ^ K := by ring
      _ ≤ (K * 4 ^ K + K) * (vs.length + rs.length + W + 2) ^ (K * 4 ^ K + K) :=
          Nat.mul_le_mul (Nat.le_add_right _ _) hpow2
  have hW : W ≤ X := by omega
  have hvsX : vs.length ≤ X := by omega
  have hrsX : rs.length ≤ X := by omega
  let allIn := vs ++ rs
  have hallIn : ∀ z ∈ allIn, approxSize z ≤ X := fun z hz => by
    rcases List.mem_append.1 hz with h | h
    · exact (hvs z h).trans hW
    · exact (hrs z h).trans hW
  let Din := listDen allIn
  have hDin_pos : 0 < Din := listDen_pos allIn
  have hDin_le : Din ≤ 2 ^ (lB_dIn X) := by
    have h1 := listDen_le allIn hallIn
    have hlen : allIn.length = vs.length + rs.length := List.length_append
    have h2 : 2 * allIn.length * X ≤ lB_dIn X := by
      dsimp only [lB_dIn]
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_left
      omega
    exact h1.trans (Nat.pow_le_pow_right (by norm_num) h2)
  have hcIn : ∀ z ∈ allIn, CSmall Din 1 X z := fun z hz =>
    cSmall_of_mem_listDen allIn hallIn hz
  have hcVs : ∀ v ∈ vs, CSmall Din 1 X v := fun v hv => hcIn v (List.mem_append_left _ hv)
  have hothers_mem : ∀ j (v : ℚ × ℚ), v ∈ vs.eraseIdx j → v ∈ vs := fun j v hv =>
    List.mem_of_mem_eraseIdx hv
  have hothers_len : ∀ j, (vs.eraseIdx j).length ≤ X := fun j => by
    rw [List.length_eraseIdx]; split_ifs <;> omega
  have hnum_csmall : ∀ j, ∀ z ∈ prodLin (vs.eraseIdx j), CSmall Din X (lB_mNum X) z := fun j z hz => by
    have h := cSmall_prodLin (vs.eraseIdx j) (fun v hv => hcVs v (hothers_mem j v hv)) z hz
    exact h.mono (by simp only [mul_one]; exact hothers_len j)
      (by dsimp only [lB_mNum]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hothers_len j)) 1)
  have hnum_sz : ∀ j, ∀ z ∈ prodLin (vs.eraseIdx j), approxSize z ≤ lB_wNum X := fun j z hz =>
    (approxSize_of_cSmall hDin_pos hDin_le (hnum_csmall j z hz)).trans (by simp [lB_wNum])
  have hden_step : ∀ (vj : ℚ × ℚ), CSmall Din 1 X vj →
      ∀ (l : List (ℚ × ℚ)) (acc : ℚ × ℚ) (k : ℕ),
        (∀ v ∈ l, CSmall Din 1 X v) → CSmall Din k (k * (X + 2)) acc →
        CSmall Din (k + l.length) ((k + l.length) * (X + 2))
          (l.foldl (fun d vi => cmul d (csub vj vi)) acc) := by
    intro vj hvj l
    induction l with
    | nil => intro acc k _ hacc; simpa using hacc
    | cons vi l ih =>
      intro acc k hl hacc
      have hvi := hl vi List.mem_cons_self
      have hdiff := hvj.csub hvi
      have hmul := hacc.cmul hdiff
      have hmul' : CSmall Din (k + 1) ((k + 1) * (X + 2)) (cmul acc (csub vj vi)) :=
        hmul.mono le_rfl (by rw [add_mul]; omega)
      have ih' := ih (cmul acc (csub vj vi)) (k + 1) (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hmul'
      simpa only [List.foldl_cons, List.length_cons, Nat.add_assoc, Nat.add_comm 1 l.length] using ih'
  have hden_csmall : ∀ j, CSmall Din X (X * (X + 2)) (lagrangeDen (vs.getD j (0, 0)) (vs.eraseIdx j)) := by
    intro j
    have hvj : CSmall Din 1 X (vs.getD j (0, 0)) := by
      by_cases hj : j < vs.length
      · rw [List.getD_eq_getElem _ _ hj]; exact hcVs _ (List.getElem_mem hj)
      · rw [List.getD_eq_default _ _ (by omega)]; exact ⟨small_zero _ _ _, small_zero _ _ _⟩
    have h0 : CSmall Din 0 (0 * (X + 2)) ((1 : ℚ), (0 : ℚ)) :=
      ⟨⟨⟨1, by simp⟩, by simp⟩, small_zero _ _ _⟩
    have h := hden_step _ hvj (vs.eraseIdx j) (1, 0) 0 (fun v hv => hcVs v (hothers_mem j v hv)) h0
    simp only [zero_add] at h
    exact h.mono (hothers_len j) (Nat.mul_le_mul_right _ (hothers_len j))
  have hden_sz : ∀ j, approxSize (lagrangeDen (vs.getD j (0, 0)) (vs.eraseIdx j)) ≤ lB_wDen X := fun j =>
    (approxSize_of_cSmall hDin_pos hDin_le (hden_csmall j)).trans (by simp [lB_wDen])
  have hr_sz : ∀ j, approxSize (rs.getD j (0, 0)) ≤ X := fun j => by
    by_cases hj : j < rs.length
    · rw [List.getD_eq_getElem _ _ hj]; exact (hrs _ (List.getElem_mem hj)).trans hW
    · rw [List.getD_eq_default _ _ (by omega), approxSize_zero]; omega
  have hq_sz : ∀ j, approxSize (cdiv (rs.getD j (0, 0)) (lagrangeDen (vs.getD j (0, 0)) (vs.eraseIdx j))) ≤ lB_wQ X :=
    fun j => (approxSize_cdiv_le _ _).trans (by
      have h1 := hr_sz j; have h2 := hden_sz j; dsimp only [lB_wQ]; omega)
  have hterm_sz : ∀ j, ∀ z ∈ lagrangeTerm vs rs j, approxSize z ≤ lB_wTerm X := fun j z hz => by
    simp only [lagrangeTerm, cpolyScale, List.mem_map] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    have h1 := hq_sz j
    have h2 := hnum_sz j u hu
    exact (approxSize_cmul_le _ _).trans (by dsimp only [lB_wTerm]; omega)
  let allTerms := ((List.range vs.length).map (lagrangeTerm vs rs)).flatten
  have hallTerms_sz : ∀ z ∈ allTerms, approxSize z ≤ lB_wTerm X := by
    intro z hz
    simp only [allTerms, List.mem_flatten, List.mem_map, List.mem_range] at hz
    obtain ⟨t, ⟨j, hj, rfl⟩, hzt⟩ := hz
    exact hterm_sz j z hzt
  have hallTerms_len : allTerms.length ≤ X * X := by
    have key : ∀ l : List ℕ, (∀ j ∈ l, (lagrangeTerm vs rs j).length ≤ X) →
        ((l.map (lagrangeTerm vs rs)).flatten).length ≤ l.length * X := by
      intro l hl
      induction l with
      | nil => simp
      | cons j l ih =>
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have h1 := hl j List.mem_cons_self
        have h2 := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
        omega
    have hl : ∀ j ∈ List.range vs.length, (lagrangeTerm vs rs j).length ≤ X := fun j hj => by
      simp only [lagrangeTerm, cpolyScale, List.length_map, length_prodLin, List.length_eraseIdx]
      split_ifs <;> omega
    exact (key (List.range vs.length) hl).trans (by simp; exact Nat.mul_le_mul_right X hvsX)
  let Dterms := listDen allTerms
  have hDt_pos : 0 < Dterms := listDen_pos allTerms
  have hDt_le : Dterms ≤ 2 ^ lB_dTerms X := by
    have h1 := listDen_le allTerms hallTerms_sz
    exact h1.trans (Nat.pow_le_pow_right (by norm_num) (by
      dsimp only [lB_dTerms]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hallTerms_len)))
  have hcTerm : ∀ j < vs.length, ∀ z ∈ lagrangeTerm vs rs j, CSmall Dterms 1 (lB_wTerm X) z := by
    intro j hj z hz
    have hmem : z ∈ allTerms := by
      simp only [allTerms, List.mem_flatten, List.mem_map, List.mem_range]
      exact ⟨lagrangeTerm vs rs j, ⟨j, hj, rfl⟩, hz⟩
    exact cSmall_of_mem_listDen allTerms hallTerms_sz hmem
  have hcadd_csmall : ∀ {m : ℕ} {p q : List (ℚ × ℚ)},
      (∀ z ∈ p, CSmall Dterms 1 m z) → (∀ z ∈ q, CSmall Dterms 1 m z) →
      ∀ z ∈ cpolyAdd p q, CSmall Dterms 1 (m + 1) z := fun hp hq z hz =>
    hcadd_csmall_aux hp hq z hz
  have hcadd_allQ : ∀ {m : ℕ} {p q : List (ℚ × ℚ)},
      (∀ z ∈ p, CSmall Dterms 1 m z) → (∀ z ∈ q, CSmall Dterms 1 m z) →
      (cpolyAddP p q).AllQ O fun qu => qu.size ≤ 2 * (m + 2 * lB_dTerms X + 4) := fun hp hq =>
    hcadd_allQ_aux hO hDt_pos hDt_le hp hq
  let stepP : List (ℚ × ℚ) → ℕ → GProg (List (ℚ × ℚ)) := fun acc j => do
    stepsP (2 * vs.length + rs.length + 1)
    let vj := vs.getD j (0, 0)
    let others := vs.eraseIdx j
    let num ← prodLinP others
    let den ← others.foldlM (fun d vi => do let diff ← csubP vj vi; cmulP d diff) (1, 0)
    let q ← cdivP (rs.getD j (0, 0)) den
    let term ← cpolyScaleP q num
    cpolyAddP acc term
  have hstep_run : ∀ acc j, (stepP acc j).run O = cpolyAdd acc (lagrangeTerm vs rs j) := by
    intro acc j
    simp only [stepP, Prog.run_bind, run_prodLinP hO, run_lagrangeDenP hO, run_cdivP hO,
      run_cpolyScaleP hO, run_cpolyAddP hO, lagrangeTerm]
  have hstep_q : ∀ acc j, acc.length ≤ X → (stepP acc j).queries O ≤ lB_qStep X := by
    intro acc j hacc
    have hrun1 : (prodLinP (vs.eraseIdx j)).run O = prodLin (vs.eraseIdx j) := run_prodLinP hO _
    have hrun2 : ((vs.eraseIdx j).foldlM (fun d vi => do let diff ← csubP (vs.getD j (0, 0)) vi; cmulP d diff) (1, 0)).run O =
        lagrangeDen (vs.getD j (0, 0)) (vs.eraseIdx j) := run_lagrangeDenP hO _ _
    have hrun3 : (cdivP (rs.getD j (0, 0)) (lagrangeDen (vs.getD j (0, 0)) (vs.eraseIdx j))).run O =
        cdiv (rs.getD j (0, 0)) (lagrangeDen (vs.getD j (0, 0)) (vs.eraseIdx j)) := run_cdivP hO _ _
    have hrun4 : (cpolyScaleP (cdiv (rs.getD j (0, 0)) (lagrangeDen (vs.getD j (0, 0)) (vs.eraseIdx j)))
        (prodLin (vs.eraseIdx j))).run O =
        cpolyScale (cdiv (rs.getD j (0, 0)) (lagrangeDen (vs.getD j (0, 0)) (vs.eraseIdx j)))
          (prodLin (vs.eraseIdx j)) := run_cpolyScaleP hO _ _
    have hq1 : (2 * vs.length + rs.length + 1) ≤ 3 * X + 1 := by omega
    have hq2 : (prodLinP (vs.eraseIdx j)).queries O ≤ X * (8 * (X + 1)) := by
      have hlen_o := hothers_len j
      exact (queries_prodLinP (vs.eraseIdx j)).trans
        (Nat.mul_le_mul hlen_o (Nat.mul_le_mul_left 8 (by omega)))
    have hq3 : ((vs.eraseIdx j).foldlM (fun d vi => do let diff ← csubP (vs.getD j (0, 0)) vi; cmulP d diff) (1, 0)).queries O ≤ 8 * X := by
      have h := queries_foldlM_le O (fun d vi => do let diff ← csubP (vs.getD j (0, 0)) vi; cmulP d diff)
        (vs.eraseIdx j) (1, 0) (c := 8) fun s x _ => by
          simp [Prog.queries_bind, queries_csubP, queries_cmulP]
      exact h.trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left 8 (hothers_len j))
    have hq4 : 6 * (prodLin (vs.eraseIdx j)).length ≤ 6 * X := by
      rw [length_prodLin, List.length_eraseIdx]
      split_ifs <;> omega
    have hq5 : (cpolyAddP acc (cpolyScale (cdiv (rs.getD j (0, 0)) (lagrangeDen (vs.getD j (0, 0)) (vs.eraseIdx j)))
        (prodLin (vs.eraseIdx j)))).queries O ≤ 4 * X := by
      refine (queries_cpolyAddP _ _).trans ?_
      simp only [cpolyScale, List.length_map, length_prodLin, List.length_eraseIdx]
      split_ifs <;> omega
    simp only [stepP, Prog.queries_bind, queries_stepsP, hrun1, hrun2, queries_cdivP, hrun3,
      queries_cpolyScaleP, hrun4]
    dsimp only [lB_qStep]
    omega
  have h_snum_le : ∀ j, prodSize (vs.eraseIdx j).length 1 X (lB_dIn X) ≤ lB_sStep X := fun j => by
    have h := prodSize_mono (M := (vs.eraseIdx j).length) (M' := X) (K := 1) (K' := 1)
      (Me := X) (Me' := X) (d := lB_dIn X) (d' := lB_dIn X) (hothers_len j) le_rfl le_rfl le_rfl
    dsimp only [lB_sStep, lB_sNum]; omega
  have h_wden_le : lB_wDen X ≤ lB_sStep X := by dsimp only [lB_sStep]; omega
  have h_sdiv_le : lB_sDiv X ≤ lB_sStep X := by dsimp only [lB_sStep]; omega
  have h_wadd_le : 2 * (lB_wTerm X + X + 2 * lB_dTerms X + 4) ≤ lB_sStep X := by
    dsimp only [lB_sStep, lB_wOut]; omega
  have h_wterm_le : 2 * (lB_wQ X + lB_wNum X) ≤ lB_sStep X := by
    have h1 : 2 * (lB_wQ X + lB_wNum X) ≤ lB_wTerm X := by dsimp only [lB_wTerm]; omega
    have h2 : lB_wTerm X ≤ 2 * (lB_wTerm X + X + 2 * lB_dTerms X + 4) := by omega
    exact h1.trans (h2.trans h_wadd_le)
  have h_st1_le : 2 * vs.length + rs.length + 1 ≤ lB_sStep X := by dsimp only [lB_sStep]; omega
  have hstep_allQ : ∀ acc j k, j < vs.length → k ≤ X →
      (∀ z ∈ acc, CSmall Dterms 1 (lB_wTerm X + k) z) →
      (stepP acc j).AllQ O fun q => q.size ≤ lB_sStep X := by
    intro acc j k hj hk hacc
    simp only [stepP, allQ_bind, run_prodLinP hO, run_lagrangeDenP hO, run_cdivP hO,
      run_cpolyScaleP hO]
    refine ⟨allQ_mono O (fun q hq => hq.trans (le_trans (by omega) h_st1_le)) _ (allQ_stepsP O _),
      allQ_mono O (fun q hq => hq.trans (h_snum_le j)) _ (allQ_prodLinP hO hDin_pos hDin_le (vs.eraseIdx j)
        (fun v hv => hcVs v (hothers_mem j v hv))),
      ?_, ?_, ?_, ?_⟩
    · have hvj : CSmall Din 1 X (vs.getD j (0, 0)) := by
        rw [List.getD_eq_getElem _ _ hj]; exact hcVs _ (List.getElem_mem hj)
      have hkey : ∀ (l : List (ℚ × ℚ)) (d : ℚ × ℚ) (t : ℕ),
          t + l.length ≤ X → (∀ v ∈ l, CSmall Din 1 X v) → CSmall Din t (t * (X + 2)) d →
          (l.foldlM (fun d vi => do let diff ← csubP (vs.getD j (0, 0)) vi; cmulP d diff) d).AllQ O
            fun qu => qu.size ≤ lB_wDen X := by
        intro l
        induction l with
        | nil => intros; trivial
        | cons vi l ih =>
          intro d t htl hl hd
          have hvi := hl vi List.mem_cons_self
          have hdiff := hvj.csub hvi
          rw [List.foldlM_cons, allQ_bind, allQ_bind]
          have hsub_sz : 2 * (max (t * (X + 2)) (X + 2) + 2 * (max t 1 * lB_dIn X) + 4) ≤ lB_wDen X := by
            have ht0 : t ≤ X := by simp only [List.length_cons] at htl; omega
            have e0 : t * (X + 2) ≤ X * (X + 2) := Nat.mul_le_mul_right _ ht0
            have e_x : X + 2 ≤ X * (X + 2) := Nat.le_mul_of_pos_left (X + 2) (by omega)
            have e_g : max t 1 * lB_dIn X ≤ X * lB_dIn X := Nat.mul_le_mul_right _ (by omega)
            dsimp only [lB_wDen]; omega
          have hmul_sz : 2 * (t * (X + 2) + (X + 1) + 2 * ((t + 1) * lB_dIn X) + 4) ≤ lB_wDen X := by
            have ht1 : t + 1 ≤ X := by simp only [List.length_cons] at htl; omega
            have e0 : t * (X + 2) ≤ X * (X + 2) := Nat.mul_le_mul_right _ (by omega)
            have e1 : (t + 1) * (X + 2) ≤ X * (X + 2) := Nat.mul_le_mul_right _ ht1
            have e2 : (t + 1) * lB_dIn X ≤ X * lB_dIn X := Nat.mul_le_mul_right _ ht1
            rw [Nat.add_mul, one_mul] at e1
            dsimp only [lB_wDen]; omega
          refine ⟨⟨allQ_mono O (fun qu hqu => ?_) _ (allQ_csubP hO hDin_pos hDin_le hvj hvi),
            ?_⟩, ?_⟩
          · exact hqu.trans (by
              have : X ≤ X * (X + 2) := Nat.le_mul_of_pos_right X (by omega)
              have : 1 * lB_dIn X ≤ X * lB_dIn X :=
                Nat.mul_le_mul_right _ (by simp only [List.length_cons] at htl; omega)
              dsimp only [lB_wDen]; omega)
          · rw [run_csubP hO]
            exact allQ_mono O (fun qu hqu => hqu.trans hmul_sz) _ (allQ_cmulP hO hDin_pos hDin_le hd hdiff)
          · simp only [Prog.run_bind, run_csubP hO, run_cmulP hO]
            have hmul := hd.cmul hdiff
            exact ih _ (t + 1) (by simp only [List.length_cons] at htl; omega)
              (fun v hv => hl v (List.mem_cons_of_mem _ hv)) (hmul.mono le_rfl (by rw [Nat.add_mul, one_mul]; omega))
      exact allQ_mono O (fun qu hqu => hqu.trans h_wden_le) _
        (hkey (vs.eraseIdx j) (1, 0) 0 (by rw [zero_add]; exact hothers_len j)
          (fun v hv => hcVs v (hothers_mem j v hv))
          ⟨⟨⟨1, by simp⟩, by simp⟩, small_zero _ _ _⟩)
    · have h1 := hr_sz j; have h2 := hden_sz j
      exact allQ_mono O (fun qu hqu => (hqu.trans (by dsimp only [lB_sDiv]; omega)).trans h_sdiv_le) _
        (allQ_cdivP hO (rs.getD j (0, 0)) (lagrangeDen (vs.getD j (0, 0)) (vs.eraseIdx j)))
    · rw [cpolyScaleP, allQ_mapM]
      intro u hu
      have h1 := hq_sz j; have h2 := hnum_sz j u hu
      exact allQ_mono O (fun qu hqu => (hqu.trans (by omega)).trans h_wterm_le) _
        (allQ_cmulP_approxSize hO _ u)
    · have h_acc_le : 2 * (lB_wTerm X + k + 2 * lB_dTerms X + 4) ≤ lB_sStep X := by
        exact le_trans (by omega) h_wadd_le
      exact allQ_mono O (fun qu hqu => hqu.trans h_acc_le) _
        (hcadd_allQ hacc fun z hz => (hcTerm j hj z hz).mono le_rfl (by omega))
  have hloop : ∀ k : ℕ, k ≤ vs.length →
      (∀ z ∈ ((List.range k).foldlM stepP [] : GProg (List (ℚ × ℚ))).run O,
        CSmall Dterms 1 (lB_wTerm X + k) z) ∧
      (((List.range k).foldlM stepP [] : GProg (List (ℚ × ℚ))).run O).length ≤ X ∧
      ((List.range k).foldlM stepP [] : GProg (List (ℚ × ℚ))).queries O ≤ k * lB_qStep X ∧
      ((List.range k).foldlM stepP [] : GProg (List (ℚ × ℚ))).AllQ O fun q => q.size ≤ lB_sStep X := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      obtain ⟨hcs, hlen, hq, hall⟩ := ih (by omega)
      simp only [List.range_succ, List.foldlM_append, List.foldlM_cons, List.foldlM_nil]
      simp only [Prog.run_bind, Prog.queries_bind, allQ_bind, Prog.run_pure', queries_pure',
        allQ_pure, add_zero, and_true]
      refine ⟨?_, ?_, ?_, hall, hstep_allQ _ k k hk (by omega) hcs⟩
      · rw [hstep_run, ← Nat.add_assoc]
        exact hcadd_csmall hcs fun z hz => (hcTerm k hk z hz).mono le_rfl (Nat.le_add_right _ _)
      · rw [hstep_run, length_cpolyAdd]
        refine max_le hlen ?_
        simp only [lagrangeTerm, cpolyScale, List.length_map, length_prodLin, List.length_eraseIdx]
        split_ifs <;> omega
      · have := hstep_q _ k hlen
        rw [Nat.succ_mul]
        omega
  obtain ⟨hcs_full, -, hq_full, hall_full⟩ := hloop vs.length le_rfl
  change ∀ z ∈ (lagrangeInterpP vs rs).run O, _ at hcs_full
  change (lagrangeInterpP vs rs).queries O ≤ _ at hq_full
  change (lagrangeInterpP vs rs).AllQ O _ at hall_full
  constructor
  · intro z hz
    have h1 := approxSize_of_cSmall hDt_pos hDt_le (hcs_full z hz)
    have h2 : 2 * (lB_wTerm X + vs.length + 2 * (1 * lB_dTerms X) + 4) ≤ lB_wOut X := by
      dsimp only [lB_wOut]; rw [one_mul]; omega
    exact h1.trans (h2.trans (le_trans (by dsimp only [lB_G]; omega) hKX))
  · have hcost := cost_le_of_allQ_size O hK₀ (lagrangeInterpP vs rs) hall_full
    refine hcost.trans (le_trans (Nat.mul_le_mul_right _ (hq_full.trans (Nat.mul_le_mul_right _ hvsX))) ?_)
    exact le_trans (by dsimp only [lB_G]; rw [mul_assoc]; omega) hKX

/-! ### Section 5: Correctness and cost of `discrP` -/

theorem norm_pow_sub_pow_le {z w : ℂ} {M : ℝ} (hM : 1 ≤ M) (hz : ‖z‖ ≤ M) (hw : ‖w‖ ≤ M) :
    ∀ k : ℕ, ‖w ^ k - z ^ k‖ ≤ k * M ^ k * ‖w - z‖
  | 0 => by simp
  | k + 1 => by
    have ih := norm_pow_sub_pow_le hM hz hw k
    have hsplit : w ^ (k + 1) - z ^ (k + 1) = w * (w ^ k - z ^ k) + (w - z) * z ^ k := by ring
    rw [hsplit]
    have h1 : ‖w * (w ^ k - z ^ k)‖ ≤ M * (k * M ^ k * ‖w - z‖) := by
      rw [norm_mul]
      exact mul_le_mul hw ih (norm_nonneg _) (by linarith)
    have h2 : ‖(w - z) * z ^ k‖ ≤ ‖w - z‖ * M ^ k := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz k) (norm_nonneg _)
    have h3 : (k : ℝ) * M ^ (k + 1) + M ^ k ≤ (k + 1 : ℕ) * M ^ (k + 1) := by
      rw [pow_succ]; push_cast
      have hMk : 0 ≤ M ^ k := by positivity
      nlinarith
    calc ‖w * (w ^ k - z ^ k) + (w - z) * z ^ k‖
        ≤ ‖w * (w ^ k - z ^ k)‖ + ‖(w - z) * z ^ k‖ := norm_add_le _ _
      _ ≤ M * (k * M ^ k * ‖w - z‖) + ‖w - z‖ * M ^ k := add_le_add h1 h2
      _ = ((k : ℝ) * M ^ (k + 1) + M ^ k) * ‖w - z‖ := by rw [pow_succ]; ring
      _ ≤ (k + 1 : ℕ) * M ^ (k + 1) * ‖w - z‖ :=
          mul_le_mul_of_nonneg_right h3 (norm_nonneg _)

theorem run_discrP (hO : Level0Spec O) {μ : ℤ[X]} (hm : μ.Monic) (hsep : (fQ μ).Separable) :
    (discrP μ).run O = μ.discr := by
  by_cases h0 : μ.natDegree = 0
  · simp only [discrP, h0, ↓reduceIte, Prog.run_pure']
    rw [Polynomial.eq_one_of_monic_natDegree_zero hm h0, ← C_1, discr_C]
  have hpos : 0 < μ.natDegree := Nat.pos_of_ne_zero h0
  set d := μ.natDegree
  set s := polySize μ
  set P := discrPrec μ
  set roots := ansRoots O μ P
  obtain ⟨ℓ', hℓ'⟩ := hO.pan μ P hm hsep
  set μC := μ.map (Int.castRingHom ℂ)
  have hμC_sep : μC.Separable := by
    have : μC = (fQ μ).map (algebraMap ℚ ℂ) := by
      rw [fQ, Polynomial.map_map]; congr 1
    rw [this]; exact hsep.map
  have hnodup : μC.roots.Nodup := nodup_roots hμC_sep
  have hspl : μC.Splits := IsAlgClosed.splits _
  have hmonC : μC.Monic := hm.map _
  have hnatC : μC.natDegree = d := hm.natDegree_map _
  have hcard_roots : μC.roots.card = d := by rw [← hspl.natDegree_eq_card_roots, hnatC]
  have hroot_mem : ∀ z : ℂ, z ∈ μC.roots.toFinset ↔ z ∈ (fQ μ).rootSet ℂ := fun z => by
    rw [Multiset.mem_toFinset, mem_roots hmonC.ne_zero, IsRoot.def, mem_rootSet_of_ne (fQ_ne_zero hm.ne_zero)]
    simp only [μC, fQ, aeval_def, eval₂_map]
    have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := RingHom.ext_int _ _
    rw [hcomp, ← eval_map]
  have hlen : roots.length = d := by
    have hc1 : Fintype.card (Fin roots.length) = Fintype.card ((fQ μ).rootSet ℂ) :=
      Fintype.card_congr ℓ'
    have hset : μC.roots.toFinset = ((fQ μ).rootSet ℂ).toFinset := by
      ext z; simp [hroot_mem]
    rw [Fintype.card_fin, ← Set.toFinset_card, ← hset, Multiset.toFinset_card_of_nodup hnodup,
      hcard_roots] at hc1
    exact hc1
  have hprod_roots : (μC.roots.map fun r => μC.derivative.eval r).prod =
      ∏ i : Fin roots.length, μC.derivative.eval (ℓ' i : ℂ) := by
    have h1 : (μC.roots.map fun r => μC.derivative.eval r).prod =
        ∏ r ∈ μC.roots.toFinset, μC.derivative.eval r := by
      rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnodup]
    rw [h1]
    refine Finset.prod_bij (fun (r : ℂ) (hr : r ∈ μC.roots.toFinset) => ℓ'.symm ⟨r, (hroot_mem r).1 hr⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r₁ hr₁ r₂ hr₂ h
      have := congrArg (fun i => ((ℓ' i : (fQ μ).rootSet ℂ) : ℂ)) h
      simpa using this
    · intro i _
      exact ⟨(ℓ' i : ℂ), (hroot_mem _).2 (ℓ' i).2, by simp⟩
    · intro r hr; simp
  have hrun_eval : ∀ r, (cevalPolyP (derivCoeffs μ) r).run O = cevalPoly (derivCoeffs μ) r :=
    fun r => run_cevalPolyP hO _ r
  have htoC_eval : ∀ r, toC (cevalPoly (derivCoeffs μ) r) = μC.derivative.eval (toC r) := fun r => by
    rw [toC_cevalPoly, intPoly_derivCoeffs, derivative_map]
  have hrun_vals : ((roots.mapM fun r => cevalPolyP (derivCoeffs μ) r).run O) =
      roots.map fun r => cevalPoly (derivCoeffs μ) r := by
    rw [Prog.run_mapM]; congr 1; funext r; exact hrun_eval r
  have hrun_prod : ∀ l : List (ℚ × ℚ), toC ((l.foldlM cmulP (1, 0)).run O) = (l.map toC).prod := by
    intro l
    have key : ∀ (l : List (ℚ × ℚ)) (acc : ℚ × ℚ),
        toC ((l.foldlM cmulP acc).run O) = toC acc * (l.map toC).prod := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons x l ih =>
        intro acc
        rw [List.foldlM_cons, Prog.run_bind, ih, run_cmulP hO, toC_cmul, List.map_cons, List.prod_cons]
        ring
    rw [key, show toC ((1 : ℚ), (0 : ℚ)) = 1 by apply Complex.ext <;> simp [toC], one_mul]
  -- Error analysis for `∏_i μC'(toC roots[i]) - ∏_i μC'(ℓ' i)`
  set δ : ℝ := (2 : ℝ) ^ (-(P : ℤ))
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by
    dsimp only [δ]
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hR : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  have hM : (1 : ℝ) ≤ 2 ^ (s + 1) := one_le_pow₀ (by norm_num)
  have hd_le_pow : (d : ℝ) ≤ 2 ^ Nat.size d := by exact_mod_cast (Nat.lt_size_self d).le
  have hderiv_sum : ∀ z : ℂ, μC.derivative.eval z =
      ∑ k ∈ Finset.range d, ((μ.derivative.coeff k : ℤ) : ℂ) * z ^ k := fun z => by
    have hderiv_map : μC.derivative = μ.derivative.map (Int.castRingHom ℂ) := by
      dsimp only [μC]; exact derivative_map μ (Int.castRingHom ℂ)
    rw [hderiv_map, eval_eq_sum_range]
    have hdeg_le : (μ.derivative.map (Int.castRingHom ℂ)).natDegree < d := by
      rw [← hderiv_map, ← hnatC]
      exact natDegree_derivative_lt (by rw [hnatC]; omega)
    rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hdeg_le))]
    · refine Finset.sum_congr rfl fun k _ => by simp
    · intro k hk1 hk2
      rw [Finset.mem_range] at hk1 hk2
      have hk_gt : μC.derivative.natDegree < k := by rw [hderiv_map]; omega
      have hc0 : μC.derivative.coeff k = 0 := coeff_eq_zero_of_natDegree_lt hk_gt
      have hcd0 : μ.derivative.coeff k = 0 := by
        rw [hderiv_map] at hc0
        have := congrArg Complex.re hc0
        simp at this
        exact_mod_cast this
      simp [hcd0]
  have hcoeff_bnd : ∀ k : ℕ, ‖((μ.derivative.coeff k : ℤ) : ℂ)‖ ≤ 2 ^ (Nat.size d + s) := fun k => by
    rw [Complex.norm_intCast, ← Int.cast_abs]
    have h1 : ((|(μ.derivative.coeff k)| : ℤ) : ℝ) ≤ d * 2 ^ s := by
      exact_mod_cast abs_coeff_derivative_le μ k
    calc ((|(μ.derivative.coeff k)| : ℤ) : ℝ) ≤ d * 2 ^ s := h1
      _ ≤ 2 ^ Nat.size d * 2 ^ s := mul_le_mul_of_nonneg_right hd_le_pow (by positivity)
      _ = 2 ^ (Nat.size d + s) := by rw [pow_add]
  let B_deriv : ℝ := 2 ^ (2 * Nat.size d + (d + 1) * s)
  have hB_deriv0 : 0 ≤ B_deriv := by positivity
  have hf_bnd : ∀ i : Fin roots.length, ‖μC.derivative.eval (ℓ' i : ℂ)‖ ≤ B_deriv := fun i => by
    rw [hderiv_sum]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ Finset.range d,
        ‖((μ.derivative.coeff k : ℤ) : ℂ) * (ℓ' i : ℂ) ^ k‖ ≤ 2 ^ (Nat.size d + (d + 1) * s) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [norm_mul, norm_pow]
      have h1 := hcoeff_bnd k
      have h2 : ‖(ℓ' i : ℂ)‖ ^ k ≤ (2 ^ s) ^ d :=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_root_le hm (ℓ' i).2) k).trans
          (pow_le_pow_right₀ hR (by omega))
      calc ‖((μ.derivative.coeff k : ℤ) : ℂ)‖ * ‖(ℓ' i : ℂ)‖ ^ k
          ≤ 2 ^ (Nat.size d + s) * (2 ^ s) ^ d := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 2 ^ (Nat.size d + (d + 1) * s) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (d : ℝ) * 2 ^ (Nat.size d + (d + 1) * s)
        ≤ 2 ^ Nat.size d * 2 ^ (Nat.size d + (d + 1) * s) :=
          mul_le_mul_of_nonneg_right hd_le_pow (by positivity)
      _ = B_deriv := by simp only [B_deriv, ← pow_add]; congr 1; ring
  let e_deriv : ℝ := 2 ^ (3 * Nat.size d + s + d * (s + 1)) * δ
  have he_deriv0 : 0 ≤ e_deriv := by positivity
  have hg_err : ∀ i : Fin roots.length,
      ‖μC.derivative.eval (toC (roots.get i)) - μC.derivative.eval (ℓ' i : ℂ)‖ ≤ e_deriv := fun i => by
    rw [hderiv_sum, hderiv_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hxi : ‖toC (roots.get i) - (ℓ' i : ℂ)‖ ≤ δ := (hℓ' i).le
    have hxM : ‖toC (roots.get i)‖ ≤ 2 ^ (s + 1) := by
      have h1 := norm_le_norm_add_norm_sub' (toC (roots.get i)) (ℓ' i : ℂ)
      have h2 := norm_root_le hm (ℓ' i).2
      rw [pow_succ]
      linarith
    have hterm : ∀ k ∈ Finset.range d,
        ‖((μ.derivative.coeff k : ℤ) : ℂ) * (toC (roots.get i)) ^ k -
          ((μ.derivative.coeff k : ℤ) : ℂ) * (ℓ' i : ℂ) ^ k‖ ≤
          2 ^ (2 * Nat.size d + s + d * (s + 1)) * δ := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [← mul_sub, norm_mul]
      have h1 := hcoeff_bnd k
      have h2 := norm_pow_sub_pow_le hM (norm_root_le hm (ℓ' i).2 |>.trans
        (pow_le_pow_right₀ (by norm_num) (by omega))) hxM k
      have h3 : (k : ℝ) * (2 ^ (s + 1) : ℝ) ^ k * ‖toC (roots.get i) - (ℓ' i : ℂ)‖ ≤
          2 ^ Nat.size d * (2 ^ (s + 1)) ^ d * δ := by
        have hk1 : (k : ℝ) ≤ 2 ^ Nat.size d := le_trans (by exact_mod_cast hk.le) hd_le_pow
        have hk2 : ((2 : ℝ) ^ (s + 1)) ^ k ≤ (2 ^ (s + 1)) ^ d :=
          pow_le_pow_right₀ hM hk.le
        exact mul_le_mul (mul_le_mul hk1 hk2 (by positivity) (by positivity)) hxi
          (norm_nonneg _) (by positivity)
      have h2_le := h2.trans h3
      calc ‖((μ.derivative.coeff k : ℤ) : ℂ)‖ * ‖toC (roots.get i) ^ k - (ℓ' i : ℂ) ^ k‖
          ≤ 2 ^ (Nat.size d + s) * (2 ^ Nat.size d * (2 ^ (s + 1)) ^ d * δ) :=
            mul_le_mul h1 h2_le (norm_nonneg _) (by positivity)
        _ = 2 ^ (2 * Nat.size d + s + d * (s + 1)) * δ := by
            rw [← pow_mul]; ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (d : ℝ) * (2 ^ (2 * Nat.size d + s + d * (s + 1)) * δ)
        ≤ 2 ^ Nat.size d * (2 ^ (2 * Nat.size d + s + d * (s + 1)) * δ) :=
          mul_le_mul_of_nonneg_right hd_le_pow (by positivity)
      _ = e_deriv := by simp only [e_deriv]; rw [← mul_assoc, ← pow_add]; congr 1; ring
  have he_le1 : e_deriv ≤ 1 := by
    have hP_ge : 3 * Nat.size d + s + d * (s + 1) ≤ P := by
      simp only [P, discrPrec]; dsimp only [d, s]; omega
    simp only [e_deriv, δ, zpow_neg, zpow_natCast]
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) hP_ge
  have hprod_err := norm_prod_sub_prod_le (Finset.univ : Finset (Fin roots.length))
    (fun i => μC.derivative.eval (ℓ' i)) (fun i => μC.derivative.eval (toC (roots.get i)))
    hB_deriv0 he_deriv0 (fun i _ => hf_bnd i) (fun i _ => hg_err i)
  have hcard_univ : (Finset.univ : Finset (Fin roots.length)).card = d := by
    rw [Finset.card_univ, Fintype.card_fin, hlen]
  rw [hcard_univ] at hprod_err
  have hB1 : (B_deriv + e_deriv) ^ d - B_deriv ^ d < 1 / 2 := by
    obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero h0
    rw [hd']
    have h1 := pow_succ_sub_pow_succ_le hB_deriv0 (le_add_of_nonneg_right he_deriv0) d'
    have hB_add : B_deriv + e_deriv ≤ 2 ^ (2 * Nat.size d + (d + 1) * s + 1) := by
      have hB_ge1 : (1 : ℝ) ≤ B_deriv := one_le_pow₀ (by norm_num)
      rw [pow_succ]
      linarith
    have hpow_le : (B_deriv + e_deriv) ^ d' ≤ (2 : ℝ) ^ (d * (2 * Nat.size d + (d + 1) * s + 1)) := by
      calc (B_deriv + e_deriv) ^ d'
          ≤ (2 ^ (2 * Nat.size d + (d + 1) * s + 1)) ^ d' :=
            pow_le_pow_left₀ (by positivity) hB_add d'
        _ ≤ (2 ^ (2 * Nat.size d + (d + 1) * s + 1)) ^ d :=
            pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega)
        _ = _ := by rw [← pow_mul, mul_comm]
    have hd'_cast : ((d' + 1 : ℕ) : ℝ) ≤ 2 ^ Nat.size d := by
      rw [← Nat.succ_eq_add_one, ← hd']; exact hd_le_pow
    have hP_ge : 4 * Nat.size d + s + d * (s + 1) + d * (2 * Nat.size d + (d + 1) * s + 1) + 2 ≤ P := by
      have hmul_ds : d * (2 * Nat.size d + (d + 1) * s + 1) ≤
          d * (2 * Nat.size d + (d + 1) * s + 4) := Nat.mul_le_mul_left d (by omega)
      simp only [P, discrPrec]; dsimp only [d, s] at hmul_ds ⊢; omega
    calc (B_deriv + e_deriv) ^ (d' + 1) - B_deriv ^ (d' + 1)
        ≤ (d' + 1 : ℕ) * ((B_deriv + e_deriv) - B_deriv) * (B_deriv + e_deriv) ^ d' := by
          simpa [Nat.cast_add, Nat.cast_one] using h1
      _ = ((d' + 1 : ℕ) : ℝ) * e_deriv * (B_deriv + e_deriv) ^ d' := by ring
      _ ≤ 2 ^ Nat.size d * (2 ^ (3 * Nat.size d + s + d * (s + 1)) * δ) *
            2 ^ (d * (2 * Nat.size d + (d + 1) * s + 1)) := by gcongr
      _ = (2 ^ Nat.size d * 2 ^ (3 * Nat.size d + s + d * (s + 1)) *
            2 ^ (d * (2 * Nat.size d + (d + 1) * s + 1))) * δ := by ring
      _ = 2 ^ (4 * Nat.size d + s + d * (s + 1) + d * (2 * Nat.size d + (d + 1) * s + 1)) * δ := by
          rw [← pow_add, ← pow_add]; congr 2; ring
      _ ≤ 2 ^ (P - 2) * δ := by
          gcongr
          · norm_num
          · omega
      _ = 1 / 4 := by
          simp only [δ, zpow_neg, zpow_natCast]
          have hP2 : 2 ≤ P := by omega
          have : (2 : ℝ) ^ P = 2 ^ (P - 2) * 2 ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hP2]
          rw [this]
          field_simp
          norm_num
      _ < 1 / 2 := by norm_num
  have hprod_lt : ‖(∏ i : Fin roots.length, μC.derivative.eval (toC (roots.get i))) -
      (μC.roots.map fun r => μC.derivative.eval r).prod‖ < 1 / 2 := by
    rw [hprod_roots]
    exact hprod_err.trans_lt hB1
  -- Assemble `discrP` run
  have h0' : μ.natDegree ≠ 0 := h0
  simp only [discrP, h0', ↓reduceIte, Prog.run_bind, run_qroundP hO]
  change round (if (μ.natDegree * (μ.natDegree - 1) / 2) % 2 = 1 then
      (-((((roots.mapM fun r => cevalPolyP (derivCoeffs μ) r).run O |>.foldlM cmulP (1, 0)).run O).1),
       -((((roots.mapM fun r => cevalPolyP (derivCoeffs μ) r).run O |>.foldlM cmulP (1, 0)).run O).2))
    else ((roots.mapM fun r => cevalPolyP (derivCoeffs μ) r).run O |>.foldlM cmulP (1, 0)).run O).1 = μ.discr
  rw [hrun_vals]
  set prod := ((roots.map fun r => cevalPoly (derivCoeffs μ) r).foldlM cmulP (1, 0)).run O
  have hsgn_eq : (if (μ.natDegree * (μ.natDegree - 1) / 2) % 2 = 1 then (-prod.1, -prod.2) else prod).1 =
      if (d * (d - 1) / 2) % 2 = 1 then -prod.1 else prod.1 := by
    change (if (d * (d - 1) / 2) % 2 = 1 then (-prod.1, -prod.2) else prod).1 = _
    split_ifs <;> rfl
  rw [hsgn_eq]
  have htoC_prod : toC prod = ∏ i : Fin roots.length, μC.derivative.eval (toC (roots.get i)) := by
    rw [hrun_prod, List.map_map, list_prod_eq_fin_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [htoC_eval]
  have hsgn_re : (if (d * (d - 1) / 2) % 2 = 1 then -prod.1 else prod.1 : ℝ) =
      ((-1 : ℂ) ^ (d * (d - 1) / 2) * toC prod).re := by
    rcases Nat.mod_two_eq_zero_or_one (d * (d - 1) / 2) with hpar | hpar
    · rw [ite_eq_right_iff.2 (fun h => by omega), ← Nat.div_add_mod (d * (d - 1) / 2) 2, hpar,
        add_zero, pow_mul, neg_one_sq, one_pow, one_mul]
      rfl
    · rw [ite_eq_left_iff.2 (fun h => absurd hpar h), ← Nat.div_add_mod (d * (d - 1) / 2) 2, hpar,
        pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul]
      simp [toC]
  rw [show round (if (d * (d - 1) / 2) % 2 = 1 then -prod.1 else prod.1) =
      GaloisGroups.roundC ((-1 : ℂ) ^ (d * (d - 1) / 2) * toC prod) from by
    rw [← Rat.round_cast (α := ℝ)]
    simp only [GaloisGroups.roundC, ← hsgn_re]
    split_ifs <;> simp]
  refine roundC_eq_of_norm_sub_lt ?_
  rw [discr_eq_sign_mul_prod_eval_derivative hm hpos, ← mul_sub, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul, htoC_prod]
  exact hprod_lt

theorem discrP_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ μ : ℤ[X],
      bitLen ((discrP μ).run O) ≤ K * (μ.natDegree + polySize μ + 2) ^ K ∧
      (discrP μ).cost O ≤ K * (μ.natDegree + polySize μ + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨KA, hKA⟩ := hA
  let P_D : ℕ → ℕ := fun X => 4 * X + X + X * (X + 1) + X * (2 * X + (X + 1) * X + 4) + 10
  let Bs : ℕ → ℕ := fun X => KA * (X + P_D X + 2) ^ KA + 12
  let Sc : ℕ → ℕ := fun X => 2 * X + 2
  let dR : ℕ → ℕ := fun X => 2 * Bs X
  let wVal : ℕ → ℕ := fun X => 2 * (X * (Bs X + Sc X + 2) + 2 * (X * dR X) + 4)
  let sEval : ℕ → ℕ := fun X => 2 * (X * (Bs X + Sc X + 2) + 2 * (X * dR X) + 4)
  let dVals : ℕ → ℕ := fun X => 2 * Bs X * wVal X
  let wProd : ℕ → ℕ := fun X => 2 * (Bs X * (wVal X + 1) + 1 + 2 * (Bs X * dVals X) + 4)
  let sStep : ℕ → ℕ := fun X => X + P_D X + X * (X + 1) + sEval X + wProd X
  let qTot : ℕ → ℕ := fun X => (X + X + 1) + 1 + X * (X + 1) + Bs X * (8 * X) + 6 * Bs X + 1
  let G : ℕ → ℕ := fun X => (wProd X + 2) + qTot X * (K₀ * (sStep X + 2) ^ K₀)
  have hPD : PolyB P_D := by
    have := polyB_add (polyB_add (polyB_add (polyB_add (polyB_mul (polyB_const 4) polyB_id)
      polyB_id) (polyB_mul polyB_id (polyB_add polyB_id (polyB_const 1))))
      (polyB_mul polyB_id (polyB_add (polyB_add (polyB_mul (polyB_const 2) polyB_id)
        (polyB_mul (polyB_add polyB_id (polyB_const 1)) polyB_id)) (polyB_const 4))))
      (polyB_const 10)
    exact polyB_mono this fun X => le_rfl
  have hBs : PolyB Bs := polyB_add (polyB_mul (polyB_const KA)
    (polyB_pow (polyB_add (polyB_add polyB_id hPD) (polyB_const 2)) KA)) (polyB_const 12)
  have hSc : PolyB Sc := polyB_add (polyB_mul (polyB_const 2) polyB_id) (polyB_const 2)
  have hdR : PolyB dR := polyB_mul (polyB_const 2) hBs
  have hwVal : PolyB wVal := polyB_mul (polyB_const 2) (polyB_add (polyB_add
    (polyB_mul polyB_id (polyB_add (polyB_add hBs hSc) (polyB_const 2)))
    (polyB_mul (polyB_const 2) (polyB_mul polyB_id hdR))) (polyB_const 4))
  have hdVals : PolyB dVals := polyB_mul (polyB_mul (polyB_const 2) hBs) hwVal
  have hwProd : PolyB wProd := polyB_mul (polyB_const 2) (polyB_add (polyB_add (polyB_add
    (polyB_mul hBs (polyB_add hwVal (polyB_const 1))) (polyB_const 1))
    (polyB_mul (polyB_const 2) (polyB_mul hBs hdVals))) (polyB_const 4))
  have hsStep : PolyB sStep := polyB_add (polyB_add (polyB_add
    (polyB_add polyB_id hPD) (polyB_mul polyB_id (polyB_add polyB_id (polyB_const 1)))) hwVal) hwProd
  have hqTot : PolyB qTot := polyB_add (polyB_add (polyB_add (polyB_add (polyB_add
    (polyB_add (polyB_add polyB_id polyB_id) (polyB_const 1)) (polyB_const 1))
    (polyB_mul polyB_id (polyB_add polyB_id (polyB_const 1))))
    (polyB_mul hBs (polyB_mul (polyB_const 8) polyB_id))) (polyB_mul (polyB_const 6) hBs))
    (polyB_const 1)
  have hG : PolyB G := polyB_add (polyB_add hwProd (polyB_const 2))
    (polyB_mul hqTot (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add hsStep (polyB_const 2)) K₀)))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun μ => ?_⟩
  set X := μ.natDegree + polySize μ
  have hKX := hK X
  by_cases h0 : μ.natDegree = 0
  · simp only [discrP, h0, ↓reduceIte, Prog.run_pure', Prog.cost_pure']
    have hb1 : bitLen (1 : ℤ) = 2 := by simp [bitLen]
    refine ⟨le_trans (by simp only [G, wProd]; omega) hKX, Nat.zero_le _⟩
  have hdegX : μ.natDegree ≤ X := by omega
  have hpsX : polySize μ ≤ X := by omega
  have hsz_d : Nat.size μ.natDegree ≤ X := (Nat.size_le.2 Nat.lt_two_pow_self).trans hdegX
  have hP_le : discrPrec μ ≤ P_D X := by
    simp only [discrPrec, P_D]
    have e1 : μ.natDegree * (polySize μ + 1) ≤ X * (X + 1) := Nat.mul_le_mul hdegX (by omega)
    have e2 : (μ.natDegree + 1) * polySize μ ≤ (X + 1) * X := Nat.mul_le_mul (by omega) hpsX
    have e3 : μ.natDegree * (2 * Nat.size μ.natDegree + (μ.natDegree + 1) * polySize μ + 4) ≤
        X * (2 * X + (X + 1) * X + 4) := Nat.mul_le_mul hdegX (by omega)
    omega
  set P := discrPrec μ
  set roots := ansRoots O μ P
  have hroots_sz : approxListSize roots ≤ Bs X := by
    have h1 := hKA (.approxRoots μ P)
    change approxListSize roots ≤ KA * (polySize μ + P + 2) ^ KA at h1
    have h2 : KA * (polySize μ + P + 2) ^ KA ≤ KA * (X + P_D X + 2) ^ KA :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    simp only [Bs]; omega
  have hroots_len : roots.length ≤ Bs X := (length_le_approxListSize roots).trans hroots_sz
  have hroots_mem : ∀ r ∈ roots, approxSize r ≤ Bs X := fun r hr =>
    (approxSize_le_of_mem hr).trans hroots_sz
  let dcs := derivCoeffs μ
  have hdcs_len : dcs.length ≤ X := by simp [dcs, derivCoeffs, hdegX]
  have hdcs_bits : ∀ c ∈ dcs, bitLen c ≤ Sc X := fun c hc => by
    simp only [dcs, derivCoeffs, List.mem_map, List.mem_range] at hc
    obtain ⟨i, hi, rfl⟩ := hc
    have h1 : bitLen (((i + 1 : ℕ) : ℤ) * μ.coeff (i + 1)) ≤
        bitLen ((i + 1 : ℕ) : ℤ) + bitLen (μ.coeff (i + 1)) := bitLen_mul_le _ _
    have h2 : bitLen ((i + 1 : ℕ) : ℤ) ≤ X + 1 := by
      unfold bitLen
      rw [Int.natAbs_natCast]
      have : Nat.size (i + 1) ≤ i + 1 := Nat.size_le.2 Nat.lt_two_pow_self
      omega
    have h3 : bitLen (μ.coeff (i + 1)) ≤ X :=
      (bitLen_coeff_le_polySize μ (i + 1) (by omega)).trans hpsX
    simp only [Sc]; omega
  have hval_csmall : ∀ r ∈ roots, CSmall (r.1.den * r.2.den) 1 (Bs X) r ∧
      0 < r.1.den * r.2.den ∧ r.1.den * r.2.den ≤ 2 ^ dR X := fun r hr => by
    have hrw := hroots_mem r hr
    have hpos : 0 < r.1.den * r.2.den := Nat.mul_pos r.1.den_pos r.2.den_pos
    have h1 : r.1.den ≤ 2 ^ Bs X := by
      have : (r.1.den : ℝ) ≤ 2 ^ Bs X := (den_le_two_pow_ratSize r.1).trans
        (pow_le_pow_right₀ (by norm_num) (by unfold approxSize at hrw; omega))
      exact_mod_cast this
    have h2 : r.2.den ≤ 2 ^ Bs X := by
      have : (r.2.den : ℝ) ≤ 2 ^ Bs X := (den_le_two_pow_ratSize r.2).trans
        (pow_le_pow_right₀ (by norm_num) (by unfold approxSize at hrw; omega))
      exact_mod_cast this
    have hle : r.1.den * r.2.den ≤ 2 ^ dR X := by
      calc r.1.den * r.2.den ≤ 2 ^ Bs X * 2 ^ Bs X := Nat.mul_le_mul h1 h2
        _ = 2 ^ dR X := by simp only [dR, ← pow_add]; congr 1; ring
    have hcs : CSmall (r.1.den * r.2.den) 1 (Bs X) r := by
      refine ⟨⟨⟨r.1.num * r.2.den, ?_⟩, ?_⟩, ⟨⟨r.2.num * r.1.den, ?_⟩, ?_⟩⟩
      · rw [pow_one]; push_cast; rw [← mul_assoc, Rat.mul_den_eq_num]
      · exact_mod_cast (abs_le_two_pow_ratSize r.1).trans
          (pow_le_pow_right₀ (by norm_num) (by unfold approxSize at hrw; omega))
      · rw [pow_one]; push_cast
        calc (r.2 : ℚ) * (r.1.den * r.2.den) = (r.2 * r.2.den) * r.1.den := by ring
          _ = r.2.num * r.1.den := by rw [Rat.mul_den_eq_num]
      · exact_mod_cast (abs_le_two_pow_ratSize r.2).trans
          (pow_le_pow_right₀ (by norm_num) (by unfold approxSize at hrw; omega))
    exact ⟨hcs, hpos, hle⟩
  let vals := roots.map fun r => cevalPoly dcs r
  have hvals_len : vals.length ≤ Bs X := by simp [vals, hroots_len]
  have hvals_sz : ∀ v ∈ vals, approxSize v ≤ wVal X := fun v hv => by
    simp only [vals, List.mem_map] at hv
    obtain ⟨r, hr, rfl⟩ := hv
    obtain ⟨hcs, hpos, hle⟩ := hval_csmall r hr
    have hc := (cSmall_cevalPoly hcs dcs hdcs_bits).mono hdcs_len
      (Nat.mul_le_mul_right _ hdcs_len)
    exact (approxSize_of_cSmall hpos hle hc).trans (by simp [wVal])
  let Dvals := listDen vals
  have hDv_pos : 0 < Dvals := listDen_pos vals
  have hDv_le : Dvals ≤ 2 ^ dVals X := by
    have h1 := listDen_le vals hvals_sz
    exact h1.trans (Nat.pow_le_pow_right (by norm_num) (by
      simp only [dVals]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hvals_len)))
  have hfold_csmall : ∀ (l : List (ℚ × ℚ)) (acc : ℚ × ℚ) (k : ℕ),
      (∀ v ∈ l, CSmall Dvals 1 (wVal X) v) → CSmall Dvals k (k * (wVal X + 1)) acc →
      CSmall Dvals (k + l.length) ((k + l.length) * (wVal X + 1)) (l.foldl cmul acc) := by
    intro l
    induction l with
    | nil => intro acc k _ hacc; simpa using hacc
    | cons v l ih =>
      intro acc k hl hacc
      have hv := hl v List.mem_cons_self
      have hm : CSmall Dvals (k + 1) ((k + 1) * (wVal X + 1)) (cmul acc v) :=
        (hacc.cmul hv).mono le_rfl (by rw [Nat.add_mul, one_mul]; omega)
      have ih' := ih (cmul acc v) (k + 1) (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hm
      simpa only [List.foldl_cons, List.length_cons, Nat.add_assoc, Nat.add_comm 1 l.length] using ih'
  have hprod_csmall : CSmall Dvals (Bs X) (Bs X * (wVal X + 1) + 1) (vals.foldl cmul (1, 0)) := by
    have h0 : CSmall Dvals 0 (0 * (wVal X + 1)) ((1 : ℚ), (0 : ℚ)) :=
      ⟨⟨⟨1, by simp⟩, by simp⟩, small_zero _ _ _⟩
    have h := hfold_csmall vals (1, 0) 0 (fun v hv => cSmall_of_mem_listDen vals hvals_sz hv) h0
    simp only [zero_add] at h
    exact h.mono hvals_len (by nlinarith [Nat.mul_le_mul_right (wVal X + 1) hvals_len])
  have hprod_sz : approxSize (vals.foldl cmul (1, 0)) ≤ wProd X :=
    (approxSize_of_cSmall hDv_pos hDv_le hprod_csmall).trans (by simp [wProd])
  have hrun_approx : (approxP μ P).run O = roots := rfl
  have hrun_vals : (roots.mapM fun r => cevalPolyP dcs r).run O = vals := by
    rw [Prog.run_mapM]; congr 1; funext r; exact run_cevalPolyP hO dcs r
  have hrun_fold : (vals.foldlM cmulP (1, 0)).run O = vals.foldl cmul (1, 0) := by
    rw [run_foldlM]; congr 1; funext a b; exact run_cmulP hO a b
  let signed_expr := if (μ.natDegree * (μ.natDegree - 1) / 2) % 2 = 1 then
      (-(vals.foldl cmul (1, 0)).1, -(vals.foldl cmul (1, 0)).2) else vals.foldl cmul (1, 0)
  have hsigned_1 : signed_expr.1 = if (μ.natDegree * (μ.natDegree - 1) / 2) % 2 = 1 then
      -(vals.foldl cmul (1, 0)).1 else (vals.foldl cmul (1, 0)).1 := by
    dsimp only [signed_expr]; split_ifs <;> rfl
  have hrat_signed : ratSize signed_expr.1 ≤ wProd X := by
    rw [hsigned_1]
    split_ifs
    · rw [ratSize_neg]; unfold approxSize at hprod_sz; omega
    · unfold approxSize at hprod_sz; omega
  have hall_round : ∀ {x : ℚ}, ratSize x ≤ wProd X → (qroundP x).AllQ O fun q => q.size ≤ sStep X :=
    fun {x} hx => by
      change Query.size (.prim (.qround x)) ≤ sStep X ∧ True
      refine ⟨?_, trivial⟩
      simp only [Query.size, PrimOp.size, sStep]; omega
  constructor
  · have hrun : (discrP μ).run O = round signed_expr.1 := by
      simp only [discrP, h0, ↓reduceIte, Prog.run_bind, run_qroundP hO]
      change round (if (μ.natDegree * (μ.natDegree - 1) / 2) % 2 = 1 then
          (-(((((approxP μ P).run O).mapM fun r => cevalPolyP dcs r).run O).foldlM cmulP (1, 0)).run O |>.1,
           -(((((approxP μ P).run O).mapM fun r => cevalPolyP dcs r).run O).foldlM cmulP (1, 0)).run O |>.2)
        else (((((approxP μ P).run O).mapM fun r => cevalPolyP dcs r).run O).foldlM cmulP (1, 0)).run O).1 = _
      rw [hrun_approx, hrun_vals, hrun_fold]
      rfl
    rw [hrun]
    refine (bitLen_round_le _).trans ((Nat.add_le_add_right hrat_signed 1).trans ?_)
    exact le_trans (by simp only [G]; omega) hKX
  · have hq : (discrP μ).queries O ≤ qTot X := by
      have hq_approx : (approxP μ P).queries O = 1 := by rfl
      have hq1 : (roots.mapM fun r => cevalPolyP dcs r).queries O ≤ Bs X * (8 * X) := by
        refine (queries_mapM_le O (fun r => cevalPolyP dcs r) roots (c := 8 * X) fun r _ => ?_).trans
          (Nat.mul_le_mul_right _ hroots_len)
        rw [queries_cevalPolyP]
        exact Nat.mul_le_mul_left 8 hdcs_len
      have hq2 : (vals.foldlM cmulP (1, 0)).queries O ≤ 6 * Bs X := by
        have h := queries_foldlM_le O cmulP vals (1, 0) (c := 6) fun _ _ _ => (queries_cmulP _ _).le
        exact h.trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left 6 hvals_len)
      have hq3 : μ.natDegree + polySize μ + 1 ≤ X + X + 1 := by omega
      have hq4 : μ.natDegree * (polySize μ + 1) ≤ X * (X + 1) := Nat.mul_le_mul hdegX (by omega)
      simp only [discrP, h0, ↓reduceIte, Prog.queries_bind, queries_stepsP]
      change (μ.natDegree + polySize μ + 1) + ((approxP μ P).queries O + (μ.natDegree * (polySize μ + 1) +
        ((((approxP μ P).run O).mapM fun r => cevalPolyP dcs r).queries O +
          ((((((approxP μ P).run O).mapM fun r => cevalPolyP dcs r).run O).foldlM cmulP (1, 0)).queries O +
            (qroundP (if (μ.natDegree * (μ.natDegree - 1) / 2) % 2 = 1 then
              (-(((((approxP μ P).run O).mapM fun r => cevalPolyP dcs r).run O).foldlM cmulP (1, 0)).run O |>.1,
               -(((((approxP μ P).run O).mapM fun r => cevalPolyP dcs r).run O).foldlM cmulP (1, 0)).run O |>.2)
            else (((((approxP μ P).run O).mapM fun r => cevalPolyP dcs r).run O).foldlM cmulP (1, 0)).run O).1).queries O)))) ≤ qTot X
      rw [hq_approx, hrun_approx, hrun_vals, hrun_fold]
      change (μ.natDegree + polySize μ + 1) + (1 + (μ.natDegree * (polySize μ + 1) +
        ((roots.mapM fun r => cevalPolyP dcs r).queries O +
          ((vals.foldlM cmulP (1, 0)).queries O + (qroundP signed_expr.1).queries O)))) ≤ qTot X
      have hrw5 : (qroundP signed_expr.1).queries O = 1 := rfl
      rw [hrw5]
      simp only [qTot]
      omega
    have hall : (discrP μ).AllQ O fun q => q.size ≤ sStep X := by
      simp only [discrP, h0, ↓reduceIte, allQ_bind]
      change _ ∧ _ ∧ _ ∧
        (((approxP μ P).run O).mapM fun r => cevalPolyP dcs r).AllQ O (fun q => q.size ≤ sStep X) ∧
        (((((approxP μ P).run O).mapM fun r => cevalPolyP dcs r).run O).foldlM cmulP (1, 0)).AllQ O
          (fun q => q.size ≤ sStep X) ∧
        (qroundP _).AllQ O (fun q => q.size ≤ sStep X)
      rw [hrun_approx, hrun_vals, hrun_fold]
      refine ⟨allQ_mono O (fun q hq => by simp only [sStep]; omega) _ (allQ_stepsP O _),
        ?_, allQ_mono O (fun q hq => by simp only [sStep]; omega) _ (allQ_stepsP O _),
        ?_, ?_, hall_round hrat_signed⟩
      · change Query.size (.approxRoots μ P) ≤ sStep X ∧ True
        refine ⟨?_, trivial⟩
        simp only [Query.size, sStep]; omega
      · rw [allQ_mapM]
        intro r hr
        obtain ⟨hcs, hpos, hle⟩ := hval_csmall r hr
        refine allQ_mono O (fun q hq => ?_) _ (allQ_cevalPolyP hO hpos hle hcs dcs hdcs_bits)
        have e1 : dcs.length * (Bs X + Sc X + 2) ≤ X * (Bs X + Sc X + 2) :=
          Nat.mul_le_mul_right _ hdcs_len
        have e2 : dcs.length * dR X ≤ X * dR X := Nat.mul_le_mul_right _ hdcs_len
        simp only [sStep, sEval]; omega
      · have key : ∀ (l : List (ℚ × ℚ)) (acc : ℚ × ℚ) (k : ℕ),
            k + l.length ≤ Bs X → (∀ v ∈ l, CSmall Dvals 1 (wVal X) v) →
            CSmall Dvals k (k * (wVal X + 1)) acc →
            (l.foldlM cmulP acc).AllQ O fun q => q.size ≤ sStep X := by
          intro l
          induction l with
          | nil => intros; trivial
          | cons v l ih =>
            intro acc k hkl hl hacc
            have hv := hl v List.mem_cons_self
            rw [List.foldlM_cons, allQ_bind, run_cmulP hO]
            have hmul_cs : CSmall Dvals (k + 1) ((k + 1) * (wVal X + 1)) (cmul acc v) :=
              (hacc.cmul hv).mono le_rfl (by rw [Nat.add_mul, one_mul]; omega)
            refine ⟨allQ_mono O (fun q hq => ?_) _ (allQ_cmulP hO hDv_pos hDv_le hacc hv),
              ih (cmul acc v) (k + 1) (by simp only [List.length_cons] at hkl; omega)
                (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hmul_cs⟩
            have hk1 : k + 1 ≤ Bs X := by simp only [List.length_cons] at hkl; omega
            have e1 : k * (wVal X + 1) + wVal X + 1 ≤ Bs X * (wVal X + 1) + 1 := by
              have hle := Nat.mul_le_mul_right (wVal X + 1) hk1
              rw [Nat.add_mul, one_mul] at hle
              omega
            have e2 : (k + 1) * dVals X ≤ Bs X * dVals X := Nat.mul_le_mul_right _ hk1
            simp only [sStep, wProd]; omega
        exact key vals (1, 0) 0 (by rw [zero_add]; exact hvals_len)
          (fun v hv => cSmall_of_mem_listDen vals hvals_sz hv)
          ⟨⟨⟨1, by simp⟩, by simp⟩, small_zero _ _ _⟩
    exact (cost_le_of_allQ_size O hK₀ _ hall).trans
      (le_trans (Nat.mul_le_mul_right _ hq) (le_trans (by simp only [G]; omega) hKX))

end Helpers

/-! ### Section 6: Specification `SymPolyNFSpec` and correctness proof `symPolyNF_spec` -/

/-- Specification hypotheses for `symPolyNFP`: `K.Valid`, `GoodInput f a ℓ`, and `conjPairs`
has length `deg(K.μ)` with head `(θ₀, E₀)` representing `K.gen` and `Gal(Split(f)/K)`-invariant
`E₀`, while every pair `(θ_j, E_j)` is a `GalLab f ℓ`-conjugate of `(θ₀, E₀)` sweeping all
distinct roots of `K.μ`. -/
def SymPolyNFSpec (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f) (K : NFData)
    (conjPairs : List (SLP f.natDegree × List (SLP f.natDegree))) : Prop :=
  GoodInput f a ℓ ∧ K.Valid ∧ conjPairs.length = K.μ.natDegree ∧
  ∃ p0 ∈ conjPairs, conjPairs.head? = some p0 ∧
    slpVal ℓ p0.1 = K.gen ∧
    (∀ π ∈ GalLab f ℓ, slpVal ℓ (p0.1.relabel π) = K.gen →
      (p0.2.map fun Q => slpVal ℓ (Q.relabel π) : Multiset ℂ) =
        (p0.2.map (slpVal ℓ) : Multiset ℂ)) ∧
    (∀ p ∈ conjPairs, p.2.length = p0.2.length) ∧
    (conjPairs.map fun p => slpVal ℓ p.1).Nodup ∧
    (∀ p ∈ conjPairs, slpVal ℓ p.1 ∈ (fQ K.μ).rootSet ℂ) ∧
    (∀ p ∈ conjPairs, ∃ π ∈ GalLab f ℓ,
      slpVal ℓ (p0.1.relabel π) = slpVal ℓ p.1 ∧
      (p.2.map (slpVal ℓ) : Multiset ℂ) = (p0.2.map fun Q => slpVal ℓ (Q.relabel π) : Multiset ℂ))

section SpecProof

theorem listToPoly_intCast (l : List ℤ) :
    listToPoly (l.map fun (z : ℤ) => (z : ℚ)) = (intPoly l).map (Int.castRingHom ℚ) := by
  ext k
  rw [coeff_map, coeff_intPoly]
  induction l generalizing k with
  | nil => simp [listToPoly]
  | cons a l ih =>
    cases k with
    | zero =>
      change (listToPoly ((a : ℚ) :: l.map fun (z : ℤ) => (z : ℚ))).coeff 0 =
        (Int.castRingHom ℚ) ((a :: l).getD 0 0)
      simp [listToPoly]
    | succ k =>
      change (listToPoly ((a : ℚ) :: l.map fun (z : ℤ) => (z : ℚ))).coeff (k + 1) =
        (Int.castRingHom ℚ) ((a :: l).getD (k + 1) 0)
      rw [listToPoly, coeff_add, coeff_C, coeff_X_mul, ih k]
      simp

theorem listToPoly_div_int (l : List ℤ) (D : ℤ) :
    listToPoly (l.map fun (z : ℤ) => (z : ℚ) / (D : ℚ)) =
      C ((D : ℚ)⁻¹) * listToPoly (l.map fun (z : ℤ) => (z : ℚ)) := by
  induction l with
  | nil => simp [listToPoly]
  | cons a l ih =>
    change listToPoly (((a : ℚ) / (D : ℚ)) :: l.map fun (z : ℤ) => (z : ℚ) / (D : ℚ)) =
      C ((D : ℚ)⁻¹) * listToPoly ((a : ℚ) :: l.map fun (z : ℤ) => (z : ℚ))
    simp only [listToPoly, ih]
    rw [mul_add, ← mul_assoc, ← C_mul, div_eq_mul_inv, mul_comm (D : ℚ)⁻¹ (a : ℚ)]
    ring

theorem eltVal_div_int (K : NFData) (l : List ℤ) (D : ℤ) :
    eltVal K (l.map fun (z : ℤ) => (z : ℚ) / (D : ℚ)) =
      ((D : ℂ)⁻¹) * aeval K.gen (intPoly l) := by
  rw [eltVal, listToPoly_div_int, map_mul, aeval_C, listToPoly_intCast,
    ← algebraMap_int_eq, aeval_map_algebraMap]
  simp only [eq_ratCast, Rat.cast_inv, Rat.cast_intCast]

theorem coeff_NFPoly_toC (K : NFData) (g : NFPoly) (k : ℕ) :
    (g.toC K).coeff k = if k < g.length then eltVal K (g.getD k []) else 0 := by
  induction g generalizing k with
  | nil => simp [NFPoly.toC]
  | cons c g ih =>
    cases k with
    | zero => simp [NFPoly.toC]
    | succ k => simp [NFPoly.toC, ih]

theorem slpVal_isIntegral {f : ℤ[X]} (hm : f.Monic) (ℓ : Labelling f) (P : SLP f.natDegree) :
    IsIntegral ℤ (slpVal ℓ P) := by
  rw [slpVal_eq_exprVal, exprVal]
  induction P.toMvPolynomial using MvPolynomial.induction_on with
  | C a => simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := a)
  | add P Q hP hQ => simpa using hP.add hQ
  | mul_X P i hP => simpa using hP.mul (isIntegral_root hm (ℓ i))

theorem slpΔ_le_conjDelta {n : ℕ} {conjPairs : List (SLP n × List (SLP n))}
    {p : SLP n × List (SLP n)} (hp : p ∈ conjPairs) :
    slpΔ p.1 + (p.2.map slpΔ).sum ≤ conjDelta conjPairs := by
  unfold conjDelta
  have key : ∀ (l : List (SLP n × List (SLP n))) (acc : ℕ),
      acc ≤ l.foldl (fun acc p => max acc (slpΔ p.1 + (p.2.map slpΔ).sum)) acc ∧
      ∀ p ∈ l, slpΔ p.1 + (p.2.map slpΔ).sum ≤
        l.foldl (fun acc p => max acc (slpΔ p.1 + (p.2.map slpΔ).sum)) acc := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons q l ih =>
      intro acc
      obtain ⟨h1, h2⟩ := ih (max acc (slpΔ q.1 + (q.2.map slpΔ).sum))
      refine ⟨(le_max_left _ _).trans h1, fun r hr => ?_⟩
      rcases List.mem_cons.1 hr with rfl | hr
      · exact (le_max_right _ _).trans h1
      · exact h2 r hr
  exact (key conjPairs 0).2 p hp

theorem discr_ne_zero_of_monic_separable {μ : ℤ[X]} (hm : μ.Monic) (hpos : 0 < μ.natDegree)
    (hsep : (fQ μ).Separable) : μ.discr ≠ 0 := by
  set μC := μ.map (Int.castRingHom ℂ)
  have hμC_sep : μC.Separable := by
    have : μC = (fQ μ).map (algebraMap ℚ ℂ) := by
      rw [fQ, Polynomial.map_map]; congr 1
    rw [this]; exact hsep.map
  obtain ⟨u, v, huv⟩ := hμC_sep
  have hderiv_ne : ∀ r ∈ μC.roots, μC.derivative.eval r ≠ 0 := by
    intro r hr hzero
    have hr_root : μC.eval r = 0 := (mem_roots (hm.map _).ne_zero).1 hr
    have hev := congrArg (eval r) huv
    simp only [eval_add, eval_mul, hr_root, hzero, mul_zero, add_zero, eval_one] at hev
    exact zero_ne_one hev
  intro hd0
  have heq := discr_eq_sign_mul_prod_eval_derivative hm hpos
  rw [hd0, Int.cast_zero, zero_eq_mul] at heq
  rcases heq with h1 | h2
  · exact pow_ne_zero _ (by norm_num) h1
  · rw [Multiset.prod_eq_zero_iff] at h2
    obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.1 h2
    exact hderiv_ne r hr hr0

theorem natAbs_discr_le_two_pow {μ : ℤ[X]} (hm : μ.Monic) :
    (μ.discr.natAbs : ℝ) ≤
      (2 : ℝ) ^ (2 * μ.natDegree * (Nat.size (2 * μ.natDegree) + μ.natDegree + polySize μ + 2) + 2) := by
  set d := μ.natDegree
  set s := polySize μ
  have h1 : (μ.discr.natAbs : ℝ) ≤
      ((2 * d).factorial : ℝ) * ((d : ℝ) * 2 ^ s) ^ (2 * d) := by
    exact_mod_cast natAbs_discr_le hm
  have hfac : ((2 * d).factorial : ℝ) ≤ (2 ^ Nat.size (2 * d)) ^ (2 * d) := by
    have ha : (2 * d).factorial ≤ (2 * d) ^ (2 * d) := Nat.factorial_le_pow (2 * d)
    have hb : (2 * d) ^ (2 * d) ≤ (2 ^ Nat.size (2 * d)) ^ (2 * d) :=
      Nat.pow_le_pow_left (Nat.lt_size_self (2 * d)).le _
    exact_mod_cast ha.trans hb
  have hd_le : (d : ℝ) ≤ 2 ^ d := by
    exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
  have hbase : ((d : ℝ) * 2 ^ s) ^ (2 * d) ≤ ((2 : ℝ) ^ (d + s)) ^ (2 * d) := by
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right hd_le (by positivity)
  calc (μ.discr.natAbs : ℝ)
      ≤ ((2 * d).factorial : ℝ) * ((d : ℝ) * 2 ^ s) ^ (2 * d) := h1
    _ ≤ (2 ^ Nat.size (2 * d)) ^ (2 * d) * ((2 : ℝ) ^ (d + s)) ^ (2 * d) :=
        mul_le_mul hfac hbase (by positivity) (by positivity)
    _ = 2 ^ (2 * d * Nat.size (2 * d) + 2 * d * (d + s)) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm (Nat.size (2 * d)), mul_comm (d + s)]
    _ ≤ 2 ^ (2 * d * (Nat.size (2 * d) + d + s + 2) + 2) := by
        refine pow_le_pow_right₀ (by norm_num) ?_
        nlinarith

theorem conjM_eq {n : ℕ} (l : List (SLP n × List (SLP n))) (p0 : SLP n × List (SLP n))
    (h : l.head? = some p0) : conjM l = p0.2.length := by
  cases l <;> simp_all [conjM]

private theorem interpErr_bound_aux (d B_exp δ_exp : ℕ) :
    let B : ℝ := 2 ^ B_exp
    let δ : ℝ := (2 : ℝ) ^ (-(δ_exp : ℤ))
    let E_exp : ℕ := 2 * Nat.size d + d * (B_exp + δ_exp + 2) + 2 * B_exp + 2 * δ_exp + 6
    interpErr d B δ ≤ 2 ^ E_exp := by
  intro B δ E_exp
  simp only [interpErr]
  have hd_cast : (d : ℝ) ≤ 2 ^ Nat.size d := by exact_mod_cast (Nat.lt_size_self d).le
  have h1B : (1 + B) / δ + 1 ≤ 2 ^ (B_exp + δ_exp + 2) := by
    have hinv : 1 / δ = 2 ^ δ_exp := by simp [δ, zpow_neg, zpow_natCast]
    have h1 : (1 : ℝ) ≤ B := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ 2 ^ δ_exp := one_le_pow₀ (by norm_num)
    rw [div_eq_mul_one_div, hinv, show (B_exp + δ_exp + 2) = B_exp + 1 + δ_exp + 1 by ring,
      pow_add, pow_add, pow_add, pow_one]
    nlinarith
  have h4B : 4 * (B + 2) / δ ^ 2 + 1 / δ ≤ 2 ^ (B_exp + 2 * δ_exp + 5) := by
    have hinv1 : 1 / δ = 2 ^ δ_exp := by simp [δ, zpow_neg, zpow_natCast]
    have hinv2 : 1 / δ ^ 2 = 2 ^ (2 * δ_exp) := by
      simp only [δ, zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv, ← pow_mul, mul_comm 2]
    have h1 : (1 : ℝ) ≤ B := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℝ) ^ δ_exp ≤ 2 ^ (2 * δ_exp) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (1 : ℝ) ≤ 2 ^ (2 * δ_exp) := one_le_pow₀ (by norm_num)
    rw [div_eq_mul_one_div, hinv2, hinv1, pow_add, pow_add]
    norm_num
    nlinarith
  have hfac1 : ((1 + B) / δ + 1) ^ d ≤ 2 ^ (d * (B_exp + δ_exp + 2)) := by
    calc ((1 + B) / δ + 1) ^ d ≤ (2 ^ (B_exp + δ_exp + 2)) ^ d :=
          pow_le_pow_left₀ (by positivity) h1B d
      _ = 2 ^ (d * (B_exp + δ_exp + 2)) := by rw [← pow_mul, mul_comm]
  have hfac2 : 1 + B * d * (4 * (B + 2) / δ ^ 2 + 1 / δ) ≤
      2 ^ (Nat.size d + 2 * B_exp + 2 * δ_exp + 6) := by
    calc 1 + B * (d : ℝ) * (4 * (B + 2) / δ ^ 2 + 1 / δ)
        ≤ 1 + 2 ^ B_exp * 2 ^ Nat.size d * 2 ^ (B_exp + 2 * δ_exp + 5) := by gcongr
      _ = 1 + 2 ^ (Nat.size d + 2 * B_exp + 2 * δ_exp + 5) := by
          rw [← pow_add, ← pow_add]; congr 2; ring
      _ ≤ 2 ^ (Nat.size d + 2 * B_exp + 2 * δ_exp + 6) := by
          have : (1 : ℝ) ≤ 2 ^ (Nat.size d + 2 * B_exp + 2 * δ_exp + 5) :=
            one_le_pow₀ (by norm_num)
          rw [pow_succ (2 : ℝ) (Nat.size d + 2 * B_exp + 2 * δ_exp + 5)]; linarith
  calc (d : ℝ) * ((1 + B) / δ + 1) ^ d * (1 + B * d * (4 * (B + 2) / δ ^ 2 + 1 / δ))
      ≤ 2 ^ Nat.size d * 2 ^ (d * (B_exp + δ_exp + 2)) *
          2 ^ (Nat.size d + 2 * B_exp + 2 * δ_exp + 6) := by gcongr
    _ = 2 ^ E_exp := by
        rw [← pow_add, ← pow_add]
        congr 1; simp only [E_exp]; ring

private theorem symNF_prod_coeff_err_aux (D_exp P M Δ s : ℕ) (hΔ1 : 1 ≤ Δ) :
    (2 : ℝ) ^ D_exp * ((M : ℝ) * (((2 : ℝ) ^ P)⁻¹ * 2 ^ (Δ * (s + 4))) *
      (2 + 2 ^ (Δ * (s + 2))) ^ (M - 1)) ≤
      (2 : ℝ) ^ (-(P : ℤ)) * 2 ^ (max (Δ * (s + 4)) (D_exp + (M + 1) * (Δ * (s + 4) + 3) + 2)) := by
  let δ₀ : ℝ := ((2 : ℝ) ^ P)⁻¹ * 2 ^ (Δ * (s + 4))
  have hδ₀_nonneg : 0 ≤ δ₀ := by positivity
  have hM_le : (M : ℝ) ≤ 2 ^ M := by exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
  have h2B_le : ((2 : ℝ) + 2 ^ (Δ * (s + 2))) ^ (M - 1) ≤ (2 ^ (Δ * (s + 4) + 2)) ^ M := by
    have h1 : (2 : ℝ) + 2 ^ (Δ * (s + 2)) ≤ 2 ^ (Δ * (s + 4) + 2) := by
      have ha : (2 : ℝ) ≤ 2 ^ (Δ * (s + 4)) := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (Δ * (s + 4)) :=
              pow_le_pow_right₀ (by norm_num) (by simpa using Nat.mul_le_mul hΔ1 (by omega : 1 ≤ s + 4))
      have hb : (2 : ℝ) ^ (Δ * (s + 2)) ≤ 2 ^ (Δ * (s + 4)) :=
        pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left Δ (by omega))
      rw [pow_add]; norm_num; linarith
    calc ((2 : ℝ) + 2 ^ (Δ * (s + 2))) ^ (M - 1)
        ≤ (2 ^ (Δ * (s + 4) + 2)) ^ (M - 1) := pow_le_pow_left₀ (by positivity) h1 _
      _ ≤ (2 ^ (Δ * (s + 4) + 2)) ^ M :=
          pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (Nat.sub_le _ _)
  have hbound_prod : (M : ℝ) * δ₀ * (2 + 2 ^ (Δ * (s + 2))) ^ (M - 1) ≤
      ((2 : ℝ) ^ P)⁻¹ * 2 ^ ((M + 1) * (Δ * (s + 4) + 3)) := by
    calc (M : ℝ) * δ₀ * (2 + 2 ^ (Δ * (s + 2))) ^ (M - 1)
        ≤ 2 ^ M * δ₀ * (2 ^ (Δ * (s + 4) + 2)) ^ M :=
          mul_le_mul (mul_le_mul_of_nonneg_right hM_le hδ₀_nonneg) h2B_le (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ P)⁻¹ * (2 ^ (Δ * (s + 4)) * (2 ^ M * 2 ^ (M * (Δ * (s + 4) + 2)))) := by
          dsimp only [δ₀]; rw [← pow_mul]; ring
      _ ≤ ((2 : ℝ) ^ P)⁻¹ * 2 ^ ((M + 1) * (Δ * (s + 4) + 3)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← pow_add, ← pow_add]
          exact pow_le_pow_right₀ (by norm_num) (by ring_nf; omega)
  calc (2 : ℝ) ^ D_exp * ((M : ℝ) * δ₀ * (2 + 2 ^ (Δ * (s + 2))) ^ (M - 1))
      ≤ 2 ^ D_exp * (((2 : ℝ) ^ P)⁻¹ * 2 ^ ((M + 1) * (Δ * (s + 4) + 3))) :=
        mul_le_mul_of_nonneg_left hbound_prod (by positivity)
    _ = ((2 : ℝ) ^ P)⁻¹ * 2 ^ (D_exp + (M + 1) * (Δ * (s + 4) + 3)) := by
        rw [← mul_assoc, mul_comm (2 ^ D_exp), mul_assoc, ← pow_add]
    _ ≤ (2 : ℝ) ^ (-(P : ℤ)) * 2 ^ (max (Δ * (s + 4)) (D_exp + (M + 1) * (Δ * (s + 4) + 3) + 2)) := by
        rw [zpow_neg, zpow_natCast]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num)
            (le_trans (by omega) (le_max_right (Δ * (s + 4)) (D_exp + (M + 1) * (Δ * (s + 4) + 3) + 2))))
          (by positivity)

private theorem interpErr_ge_tail (d : ℕ) (hd : 0 < d) {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 < δ) :
    4 * (B + 2) / δ ^ 2 + 1 / δ ≤ interpErr d B δ := by
  have hpos_d : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos_R : (1 : ℝ) ≤ (1 + B) / δ + 1 := by
    have : 0 ≤ (1 + B) / δ := by positivity
    linarith
  have hpos_Bd : (1 : ℝ) ≤ B * d := one_le_mul_of_one_le_of_one_le hB hpos_d
  have ht_nn : 0 ≤ 4 * (B + 2) / δ ^ 2 + 1 / δ := by positivity
  simp only [interpErr]
  have h1 : 4 * (B + 2) / δ ^ 2 + 1 / δ ≤ 1 + B * d * (4 * (B + 2) / δ ^ 2 + 1 / δ) := by
    nlinarith
  have h2 : (1 : ℝ) ≤ d * ((1 + B) / δ + 1) ^ d :=
    one_le_mul_of_one_le_of_one_le hpos_d (one_le_pow₀ hpos_R)
  nlinarith

/-- **Correctness of `symPolyNFP`.** -/
theorem symPolyNF_spec {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {K : NFData}
    {conjPairs : List (SLP f.natDegree × List (SLP f.natDegree))}
    (hspec : SymPolyNFSpec f a ℓ K conjPairs) :
    let H := (symPolyNFP f a K conjPairs).run O
    (H.toK K).Monic ∧
      H.toC K = (((conjPairs.head?.map Prod.snd).getD []).map fun Q => X - C (slpVal ℓ Q)).prod := by
  classical
  obtain ⟨hg, hK, hlen, p0, hp0_mem, hhead, hgen, hstab, heqLen, hinj, hroots, hconj⟩ := hspec
  have hm := hg.1
  have hirr := hg.2.1
  have hsep_f : (fQ f).Separable := (irreducible_map_rat hm.isPrimitive hirr).separable
  have hKmon := hK.1
  have hKirr := hK.2.1
  have hKsep : (fQ K.μ).Separable := (irreducible_map_rat hKmon.isPrimitive hKirr).separable
  have hKpos : 0 < K.μ.natDegree := by
    have hq := (irreducible_map_rat hKmon.isPrimitive hKirr).natDegree_pos
    rwa [hKmon.natDegree_map] at hq
  have hKgen_int : IsIntegral ℤ K.gen := by
    refine ⟨K.μ, hKmon, ?_⟩
    have h1 := (mem_rootSet_of_ne (fQ_ne_zero hKmon.ne_zero)).1 (K.gen_isRoot hK)
    rwa [fQ, ← algebraMap_int_eq, aeval_map_algebraMap, aeval_def] at h1
  have hμ_eq_minpoly : K.μ = minpoly ℤ K.gen := by
    have hdvd : minpoly ℤ K.gen ∣ K.μ := by
      apply minpoly.isIntegrallyClosed_dvd hKgen_int
      have h1 := (mem_rootSet_of_ne (fQ_ne_zero hKmon.ne_zero)).1 (K.gen_isRoot hK)
      rwa [fQ, ← algebraMap_int_eq, aeval_map_algebraMap] at h1
    have hnu : ¬ IsUnit (minpoly ℤ K.gen) := by
      intro hu
      have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hp := minpoly.natDegree_pos hKgen_int
      omega
    rcases hdvd with ⟨q, hq⟩
    rcases hKirr.isUnit_or_isUnit hq with hu | hu
    · exact absurd hu hnu
    · have : minpoly ℤ K.gen = K.μ := eq_of_monic_of_associated (minpoly.monic hKgen_int) hKmon
        ⟨hu.unit, by rw [IsUnit.unit_spec]; exact hq.symm⟩
      exact this.symm
  have hD_ne : K.μ.discr ≠ 0 := discr_ne_zero_of_monic_separable hKmon hKpos hKsep
  have hD_run : (discrP K.μ).run O = K.μ.discr := run_discrP hO hKmon hKsep
  have hhead_snd : (conjPairs.head?.map Prod.snd).getD [] = p0.2 := by
    simp [hhead]
  have hM_match : conjM conjPairs = p0.2.length := conjM_eq conjPairs p0 hhead
  -- Unfold `symPolyNFP.run O`
  set P := symNFPrec f K conjPairs
  set D := K.μ.discr
  set c := (labApproxP f a P).run O
  set y : Fin f.natDegree → ℚ × ℚ := fun i => c.getD i (0, 0)
  set vs := conjPairs.map fun p => p.1.evalApprox P y
  set polys := conjPairs.map fun p => prodLin (p.2.map fun Q => Q.evalApprox P y)
  set M := p0.2.length
  set coeffProg : ℕ → GProg (List ℚ) := fun k => do
    stepsP (conjPairs.length * (M + 1))
    let rs ← polys.mapM fun pk => do
      let z := pk.getD k (0, 0)
      cmulP ((D : ℚ), (0 : ℚ)) z
    let L ← lagrangeInterpP vs rs
    let uk ← roundListP L
    uk.mapM fun (z : ℤ) => qdivP (z : ℚ) (D : ℚ)
  have hsym_run : (symPolyNFP f a K conjPairs).run O =
      ((List.range M).map fun k => (coeffProg k).run O) ++ [[(1 : ℚ)]] := by
    have hpolys_run : (conjPairs.mapM fun p => prodLinP (p.2.map fun Q => Q.evalApprox P y)).run O =
        polys := by
      rw [Prog.run_mapM]; congr 1; funext p; exact run_prodLinP hO _
    simp only [symPolyNFP, Prog.run_bind, hD_run, Prog.run_pure']
    rw [hpolys_run, Prog.run_mapM]
    simp only [hM_match]
    rfl
  set H := (symPolyNFP f a K conjPairs).run O
  set F₀ : ℂ[X] := (p0.2.map fun Q => X - C (slpVal ℓ Q)).prod
  have hF₀_mon : F₀.Monic := by
    have hF₀_ms : F₀ = ((p0.2 : Multiset (SLP f.natDegree)).map fun Q => X - C (slpVal ℓ Q)).prod := by
      dsimp only [F₀]; rw [Multiset.map_coe, Multiset.prod_coe]
    rw [hF₀_ms]
    exact monic_multiset_prod_of_monic _ _ fun Q _ => monic_X_sub_C _
  have hF₀_deg : F₀.natDegree = M := by
    have hF₀_ms : F₀ = ((p0.2.map fun Q => slpVal ℓ Q : Multiset ℂ).map fun x => X - C x).prod := by
      dsimp only [F₀]
      rw [Multiset.map_coe, Multiset.prod_coe, List.map_map]
      rfl
    rw [hF₀_ms, natDegree_multiset_prod_X_sub_C_eq_card]
    simp [M]
  -- Core claim: `H.toC K = F₀`
  have htoC : H.toC K = F₀ := by
    ext k
    rw [coeff_NFPoly_toC, hsym_run, List.length_append, List.length_map, List.length_range,
      List.length_singleton]
    by_cases hk : k < M
    · simp only [show k < M + 1 by omega, ↓reduceIte]
      have hget : (((List.range M).map fun k => (coeffProg k).run O) ++ [[(1 : ℚ)]]).getD k [] =
          (coeffProg k).run O := by
        have hlt : k < ((List.range M).map fun k => (coeffProg k).run O).length := by
          simp [hk]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt,
          List.getElem_map, List.getElem_range]
      rw [hget]
      -- Evaluate `(coeffProg k).run O`
      set rs_pure := polys.map fun pk => cmul ((D : ℚ), (0 : ℚ)) (pk.getD k (0, 0))
      set L_pure := lagrangeInterp vs rs_pure
      set uk_pure := L_pure.map fun z => round z.1
      have hcoeff_run : (coeffProg k).run O = uk_pure.map fun (z : ℤ) => (z : ℚ) / (D : ℚ) := by
        simp only [coeffProg, Prog.run_bind, run_lagrangeInterpP hO, run_roundListP hO, Prog.run_mapM]
        have hrs_eq : (List.map (fun x => Prog.run O (cmulP ((D : ℚ), (0 : ℚ)) (x.getD k (0, 0)))) polys) =
            rs_pure := by
          congr 1; funext pk; exact run_cmulP hO _ _
        rw [hrs_eq]
        congr 1; funext z; exact run_qdivP hO _ _
      -- Galois-theoretic interpolation for coefficient `k`
      set L := rootField (fQ f) ℂ
      have : IsGalois ℚ L := isGalois_adjoin_rootSet (fQ f) hsep_f (IsAlgClosed.splits _)
      have : FiniteDimensional ℚ L := finiteDimensional_adjoin_rootSet (fQ f) (IsAlgClosed.splits _)
      let lab : Fin f.natDegree → L := fun i => ⟨ℓ i, mem_rootField _ ℂ (ℓ i).2⟩
      let vL : SLP f.natDegree → L := fun Q => MvPolynomial.aeval lab Q.toMvPolynomial
      have hvL : ∀ Q, (vL Q : ℂ) = slpVal ℓ Q := fun Q => by
        rw [slpVal_eq_exprVal, exprVal]
        exact ringHom_aeval_int (L.val : L →+* ℂ) lab Q.toMvPolynomial
      have hφ_vL : ∀ (φ : L ≃ₐ[ℚ] L) (Q : SLP f.natDegree),
          (φ (vL Q) : ℂ) = slpVal ℓ (Q.relabel (permOfAut (fQ f) ℂ ℓ φ)) := fun φ Q => by
        rw [slpVal_relabel_eq_exprVal_rename, exprVal]
        have h1 : φ (vL Q) = MvPolynomial.aeval ((φ : L →+* L) ∘ lab) Q.toMvPolynomial :=
          ringHom_aeval_int (φ : L →+* L) lab Q.toMvPolynomial
        have h2 : ((φ : L →+* L) ∘ lab) = lab ∘ permOfAut (fQ f) ℂ ℓ φ := by
          funext i
          apply Subtype.val_injective
          exact (coe_permOfAut (fQ f) ℂ ℓ φ i).symm
        change (L.val : L →+* ℂ) (φ (vL Q)) = _
        rw [h1, h2, ringHom_aeval_int (L.val : L →+* ℂ) (lab ∘ permOfAut (fQ f) ℂ ℓ φ),
          MvPolynomial.aeval_rename]
        rfl
      have hKgen_L : K.gen ∈ L := by
        rw [← hgen, ← hvL p0.1]
        exact (vL p0.1).2
      let genL : L := ⟨K.gen, hKgen_L⟩
      let Ksub : IntermediateField ℚ L := IntermediateField.adjoin ℚ {genL}
      let FL : L[X] := (p0.2.map fun Q => X - C (vL Q)).prod
      have hFL_map : (FL.map L.val : ℂ[X]) = F₀ := by
        rw [Polynomial.map_list_prod, List.map_map]
        congr 1
        refine List.map_congr_left fun Q _ => ?_
        simp [hvL]
      have hFL_fix : ∀ φ ∈ IntermediateField.fixingSubgroup Ksub,
          FL.map (φ : L →+* L) = FL := by
        intro φ hφ
        rw [IntermediateField.mem_fixingSubgroup_iff] at hφ
        have hfix_gen : slpVal ℓ (p0.1.relabel (permOfAut (fQ f) ℂ ℓ φ)) = K.gen := by
          rw [← hφ_vL φ p0.1]
          have hmem_gen : genL ∈ Ksub := IntermediateField.mem_adjoin_simple_self ℚ genL
          have hfx := hφ genL hmem_gen
          have hv_eq : vL p0.1 = genL := Subtype.ext (hvL p0.1 |>.trans hgen)
          rw [hv_eq, hfx]
        have hπ := permOfAut_mem (fQ f) ℂ ℓ φ
        have hmsC := hstab _ hπ hfix_gen
        have hmsL : (p0.2.map (fun Q => vL (Q.relabel (permOfAut (fQ f) ℂ ℓ φ))) : Multiset L) =
            (p0.2.map vL : Multiset L) := by
          apply Multiset.map_injective Subtype.val_injective
          simp only [Multiset.map_coe, List.map_map]
          simpa [Function.comp_def, hvL] using hmsC
        have hFL_ms : FL = ((p0.2.map vL : Multiset L).map fun x => X - C x).prod := by
          simp [FL, Multiset.map_coe, Multiset.prod_coe, List.map_map, Function.comp_def]
        rw [hFL_ms, Polynomial.map_multiset_prod, Multiset.map_map]
        have hcomp : ((fun q : L[X] => q.map (φ : L →+* L)) ∘ fun x => X - C x) =
            (fun x => X - C x) ∘ (φ : L →+* L) := by
          funext x; simp
        have hlist : (p0.2.map vL).map (φ : L →+* L) =
            p0.2.map fun Q => vL (Q.relabel (permOfAut (fQ f) ℂ ℓ φ)) := by
          rw [List.map_map]
          refine List.map_congr_left fun Q _ => ?_
          apply Subtype.val_injective
          exact (hφ_vL φ Q).trans (hvL _).symm
        rw [hcomp, ← Multiset.map_map, Multiset.map_coe, hlist, hmsL]
      have he_Ksub : FL.coeff k ∈ Ksub := by
        rw [← IsGalois.fixedField_fixingSubgroup Ksub, mem_fixedField_iff]
        intro φ hφ
        have h := congrArg (fun R : L[X] => R.coeff k) (hFL_fix φ hφ)
        simpa only [coeff_map, RingHom.coe_coe] using h
      have he_mem : F₀.coeff k ∈ ℚ⟮K.gen⟯ := by
        rw [← hFL_map, coeff_map]
        have hle : Ksub ≤ IntermediateField.comap L.val ℚ⟮K.gen⟯ :=
          IntermediateField.adjoin_le_iff.2 fun x hx => by
            simp only [Set.mem_singleton_iff] at hx
            subst hx
            change K.gen ∈ ℚ⟮K.gen⟯
            exact IntermediateField.mem_adjoin_simple_self ℚ K.gen
        exact hle he_Ksub
      have he_int : IsIntegral ℤ (F₀.coeff k) := by
        set S := integralClosure ℤ ℂ
        have hlift : F₀ ∈ Polynomial.liftsRing (S.val : S →+* ℂ) := by
          refine Subring.list_prod_mem _ fun q hq => ?_
          obtain ⟨Q, _, rfl⟩ := List.mem_map.1 hq
          refine Subring.sub_mem _ ((lifts_iff_liftsRing _ _).1 (X_mem_lifts _)) ?_
          exact (lifts_iff_liftsRing _ _).1
            (by simpa using C_mem_lifts (S.val : S →+* ℂ) ⟨slpVal ℓ Q, slpVal_isIntegral hm ℓ Q⟩)
        rw [← lifts_iff_liftsRing, lifts_iff_coeff_lifts] at hlift
        obtain ⟨s, hs⟩ := hlift k
        rw [← hs]
        exact s.2
      -- Conjugates setup on `Fin conjPairs.length`
      let d := conjPairs.length
      have hd_eq : d = K.μ.natDegree := hlen
      have hd_pos : 0 < d := by rw [hd_eq]; exact hKpos
      let c0 : Fin d := ⟨0, hd_pos⟩
      have hc0 : conjPairs.get c0 = p0 := by
        cases conjPairs with
        | nil => exact Fin.elim0 c0
        | cons q qs =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          simpa [c0] using hhead
      let v : Fin d → ℂ := fun j => slpVal ℓ (conjPairs.get j).1
      let Fp : Fin d → ℂ[X] := fun j => ((conjPairs.get j).2.map fun Q => X - C (slpVal ℓ Q)).prod
      let ε : Fin d → ℂ := fun j => (Fp j).coeff k
      have hv_c0 : v c0 = K.gen := by simp only [v, hc0, hgen]
      have hε_c0 : ε c0 = F₀.coeff k := by simp only [ε, Fp, hc0, F₀]
      have hv_inj : Set.InjOn v (Finset.univ : Finset (Fin d)) := by
        intro i _ j _ hij
        have hnd := List.nodup_iff_injective_get.1 hinj
        have hget : (conjPairs.map fun p => slpVal ℓ p.1).get ⟨i.1, by simp [d]⟩ =
            (conjPairs.map fun p => slpVal ℓ p.1).get ⟨j.1, by simp [d]⟩ := by
          simpa [v] using hij
        have heq := hnd hget
        exact Fin.ext (by simpa using congrArg Fin.val heq)
      have hroots_iff : ∀ z : ℂ, aeval z (minpoly ℤ (v c0)) = 0 ↔
          ∃ c' ∈ (Finset.univ : Finset (Fin d)), v c' = z := by
        let S : Finset ℂ := Finset.univ.image v
        let R : Finset ℂ := ((fQ K.μ).aroots ℂ).toFinset
        have hSR : S ⊆ R := by
          intro z hz
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
          dsimp only [R]
          rw [Multiset.mem_toFinset, mem_aroots]
          exact ⟨fQ_ne_zero hKmon.ne_zero, (mem_rootSet_of_ne (fQ_ne_zero hKmon.ne_zero)).1
            (hroots _ (List.get_mem _ j))⟩
        have hcardS : S.card = K.μ.natDegree := by
          rw [Finset.card_image_of_injOn hv_inj, Finset.card_univ, Fintype.card_fin, hd_eq]
        have hcardR : R.card ≤ K.μ.natDegree := by
          refine (Multiset.toFinset_card_le _).trans ?_
          rw [Polynomial.aroots_def]
          refine (Polynomial.card_roots' _).trans ?_
          rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective,
            fQ, hKmon.natDegree_map]
        have hS_eq_R : S = R := Finset.eq_of_subset_of_card_le hSR (by omega)
        intro z
        rw [hv_c0, ← hμ_eq_minpoly]
        have hz_aeval : aeval z K.μ = 0 ↔ z ∈ R := by
          dsimp only [R]
          rw [Multiset.mem_toFinset, mem_aroots]
          have hcomp : aeval z K.μ = aeval z (fQ K.μ) := by
            rw [fQ, ← algebraMap_int_eq, aeval_map_algebraMap]
          rw [hcomp]
          exact ⟨fun h => ⟨fQ_ne_zero hKmon.ne_zero, h⟩, fun h => h.2⟩
        rw [hz_aeval, ← hS_eq_R, Finset.mem_image]
      have hconj_emb : ∀ c' ∈ (Finset.univ : Finset (Fin d)),
          ∃ σ : ℚ⟮v c0⟯ →ₐ[ℚ] ℂ,
            σ (AdjoinSimple.gen ℚ (v c0)) = v c' ∧
            σ ⟨ε c0, by rw [hv_c0, hε_c0]; exact he_mem⟩ = ε c' := by
        intro c' _
        obtain ⟨π, hπ, hπ1, hπ2⟩ := hconj (conjPairs.get c') (List.get_mem _ c')
        obtain ⟨φ, hφ⟩ := (mem_galPermGroup_iff_adjoin (fQ f) ℂ ℓ π).1 hπ
        have hφ_rel : ∀ Q : SLP f.natDegree, (φ (vL Q) : ℂ) = slpVal ℓ (Q.relabel π) := by
          intro Q
          rw [slpVal_relabel_eq_exprVal_rename, exprVal]
          have h1 : φ (vL Q) = MvPolynomial.aeval ((φ : L →+* L) ∘ lab) Q.toMvPolynomial :=
            ringHom_aeval_int (φ : L →+* L) lab Q.toMvPolynomial
          have h2 : ((φ : L →+* L) ∘ lab) = fun i => ⟨ℓ (π i), mem_rootField _ ℂ (ℓ (π i)).2⟩ := by
            funext i
            apply Subtype.val_injective
            exact hφ i
          change (L.val : L →+* ℂ) (φ (vL Q)) = _
          rw [h1, h2, ringHom_aeval_int (L.val : L →+* ℂ)
            (fun i => ⟨ℓ (π i), mem_rootField _ ℂ (ℓ (π i)).2⟩), MvPolynomial.aeval_rename]
          rfl
        have hle_L : ℚ⟮v c0⟯ ≤ L := IntermediateField.adjoin_le_iff.2 fun x hx => by
          simp only [Set.mem_singleton_iff] at hx
          subst hx; rw [hv_c0]; exact hKgen_L
        let σ : ℚ⟮v c0⟯ →ₐ[ℚ] ℂ :=
          L.val.comp (φ.toAlgHom.comp (IntermediateField.inclusion hle_L))
        refine ⟨σ, ?_, ?_⟩
        · change (φ ⟨v c0, hle_L (IntermediateField.mem_adjoin_simple_self ℚ (v c0))⟩ : ℂ) = v c'
          have hv0 : (⟨v c0, hle_L (IntermediateField.mem_adjoin_simple_self ℚ (v c0))⟩ : L) =
              vL p0.1 := by
            apply Subtype.val_injective
            rw [hvL p0.1, ← hc0]
          rw [hv0, hφ_rel p0.1, hπ1]
        · have he_sub_mem : ε c0 ∈ ℚ⟮v c0⟯ := by rw [hv_c0, hε_c0]; exact he_mem
          change (φ ⟨ε c0, hle_L he_sub_mem⟩ : ℂ) = ε c'
          have heL : (⟨ε c0, hle_L he_sub_mem⟩ : L) = FL.coeff k := by
            apply Subtype.val_injective
            have h1 : (L.val (FL.coeff k) : ℂ) = (FL.map L.val).coeff k := (coeff_map _ _).symm
            change ε c0 = L.val (FL.coeff k)
            rw [h1, hFL_map, hε_c0]
          rw [heL]
          have hmap_FL : (φ (FL.coeff k) : ℂ) =
              (FL.map (L.val.toRingHom.comp (φ : L →+* L))).coeff k := by
            rw [coeff_map]; rfl
          rw [hmap_FL]
          have hpoly_eq : FL.map (L.val.toRingHom.comp (φ : L →+* L)) = Fp c' := by
            have h1 : FL.map (L.val.toRingHom.comp (φ : L →+* L)) =
                ((p0.2.map fun Q => slpVal ℓ (Q.relabel π) : Multiset ℂ).map
                  fun x => X - C x).prod := by
              simp only [FL, Polynomial.map_list_prod, Multiset.map_coe, Multiset.prod_coe,
                List.map_map, Function.comp_def]
              congr 1
              refine List.map_congr_left fun Q _ => ?_
              simp [hφ_rel Q]
            have h2 : Fp c' = (((conjPairs.get c').2.map (slpVal ℓ) : Multiset ℂ).map
                fun x => X - C x).prod := by
              simp [Fp, Multiset.map_coe, Multiset.prod_coe, List.map_map, Function.comp_def]
            rw [h1, h2, hπ2]
          rw [hpoly_eq]
      obtain ⟨u_k, hu_deg, hu_val, hu_all, -, -⟩ :=
        interpolation_of_conjugates (Finset.univ : Finset (Fin d)) v ε
          (by rw [hv_c0]; exact hKgen_int) (by rw [hv_c0, hε_c0]; exact he_mem)
          (by rw [hε_c0]; exact he_int) hv_inj hroots_iff hconj_emb
      have hu_deg' : u_k.natDegree < d := by simpa using hu_deg
      have hminp_eq : minpoly ℤ (v c0) = K.μ := by rw [hv_c0, ← hμ_eq_minpoly]
      -- Error bound showing `intPoly uk_pure = u_k`
      let v' : Fin d → ℂ := fun j => toC (vs.getD j (0, 0))
      let r : Fin d → ℂ := fun j => (D : ℂ) * ε j
      let r' : Fin d → ℂ := fun j => toC (rs_pure.getD j (0, 0))
      have hv_len : vs.length = d := List.length_map _
      have hpolys_len : polys.length = d := List.length_map _
      have hrs_len : rs_pure.length = d := (List.length_map _).trans hpolys_len
      have hv'_def : ∀ j : Fin d, v' j = toC ((conjPairs.get j).1.evalApprox P y) := fun j => by
        have hjv : (j : ℕ) < vs.length := by rw [hv_len]; exact j.isLt
        simp only [v', List.getD_eq_getElem _ _ hjv, vs, List.getElem_map]
        rfl
      have hr'_def : ∀ j : Fin d, r' j = (D : ℂ) *
          ((conjPairs.get j).2.map fun (Q : SLP f.natDegree) =>
            X - C (toC (Q.evalApprox P y))).prod.coeff k := fun j => by
        have hjr : (j : ℕ) < rs_pure.length := by rw [hrs_len]; exact j.isLt
        simp only [r', rs_pure, polys, List.getD_eq_getElem _ _ hjr, List.getElem_map]
        rw [toC_cmul, show toC ((D : ℚ), (0 : ℚ)) = (D : ℂ) by apply Complex.ext <;> simp [toC],
          ← coeff_cpoly, cpoly_prodLin, List.map_map]
        rfl
      -- Set explicit parameters matching `symNFPrec`
      let s_μ := polySize K.μ
      let s := polySize f
      let Δ := conjDelta conjPairs
      let D_exp := 2 * d * (Nat.size (2 * d) + d + s_μ + 2) + 2
      let B_exp := max s_μ (D_exp + M * (Δ * (s + 2) + 1) + 2)
      let δ_exp := d ^ 2 * (s_μ + 1)
      let E_exp := 2 * Nat.size d + d * (B_exp + δ_exp + 2) + 2 * B_exp + 2 * δ_exp + 6
      let errShift := max (Δ * (s + 4)) (D_exp + (M + 1) * (Δ * (s + 4) + 3) + 2)
      have hP_unfold : P = max (δ_exp + errShift + 4) (E_exp + errShift + 4) := by
        simp only [P, symNFPrec, hd_eq, s_μ, s, Δ, D_exp, B_exp, δ_exp, E_exp, errShift, hM_match, M]
      have hP_ge1 : δ_exp + errShift + 4 ≤ P := by
        rw [hP_unfold]; exact le_max_left _ _
      have hP_ge2 : E_exp + errShift + 4 ≤ P := by
        rw [hP_unfold]; exact le_max_right _ _
      let B : ℝ := 2 ^ B_exp
      let δ : ℝ := (2 : ℝ) ^ (-(δ_exp : ℤ))
      let ε_err : ℝ := (2 : ℝ) ^ (-(P : ℤ)) * 2 ^ errShift
      have hδ_pos : 0 < δ := by positivity
      have hB_nonneg : 0 ≤ B := by positivity
      have hε_nonneg : 0 ≤ ε_err := by positivity
      have hε_le1 : ε_err ≤ 1 := by
        simp only [ε_err, zpow_neg, zpow_natCast]
        rw [mul_comm, ← div_eq_mul_inv, div_le_one (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hεδ : 4 * ε_err ≤ δ := by
        simp only [ε_err, δ, zpow_neg, zpow_natCast]
        have hexp : errShift + 2 + δ_exp ≤ P := by omega
        calc (4 : ℝ) * (((2 : ℝ) ^ P)⁻¹ * 2 ^ errShift)
            = 2 ^ (errShift + 2) * ((2 : ℝ) ^ P)⁻¹ := by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, pow_add]; ring
          _ ≤ 2 ^ (errShift + 2) * ((2 : ℝ) ^ (errShift + 2 + δ_exp))⁻¹ :=
              mul_le_mul_of_nonneg_left
                (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hexp)) (by positivity)
          _ = ((2 : ℝ) ^ δ_exp)⁻¹ := by
              rw [pow_add, pow_add]
              field_simp
              rw [← pow_add]
      have hD_bnd : |(D : ℝ)| ≤ 2 ^ D_exp := by
        have h1 : |(D : ℝ)| = (D.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
        rw [h1]
        have h2 := natAbs_discr_le_two_pow hKmon
        simpa only [D, D_exp, hd_eq, s_μ] using h2
      have hroot_f : ∀ i, ‖(ℓ i : ℂ)‖ ≤ 2 ^ s := fun i => norm_root_le hm (ℓ i).2
      obtain ⟨-, hlab_err⟩ := labApprox_spec hO hg P
      have hxy : ∀ i, ‖toC (y i) - (ℓ i : ℂ)‖ ≤ ((2 : ℝ) ^ P)⁻¹ := fun i => by
        have := (hlab_err i).le
        rwa [zpow_neg, zpow_natCast] at this
      have hv_bnd : ∀ i ∈ (Finset.univ : Finset (Fin d)), ‖v i‖ ≤ B := fun i _ => by
        have h1 : ‖v i‖ ≤ 2 ^ s_μ := norm_root_le hKmon (hroots _ (List.get_mem _ i))
        exact h1.trans (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))
      have hΔ_le : ∀ j : Fin d, slpΔ (conjPairs.get j).1 ≤ Δ ∧
          ∀ Q ∈ (conjPairs.get j).2, slpΔ Q ≤ Δ := fun j => by
        have hj := slpΔ_le_conjDelta (List.get_mem _ j)
        refine ⟨by omega, fun Q hQ => ?_⟩
        have hQ' := List.le_sum_of_mem (List.mem_map_of_mem (f := slpΔ) hQ)
        omega
      have hr_bnd : ∀ j ∈ (Finset.univ : Finset (Fin d)), ‖r j‖ ≤ B := fun j _ => by
        simp only [r, norm_mul, Complex.norm_intCast, ← Int.cast_abs]
        have hjlen : (conjPairs.get j).2.length = M := heqLen _ (List.get_mem _ j)
        have hF : Fp j = ∏ q ∈ (Finset.univ : Finset (Fin (conjPairs.get j).2.length)),
            (X - C (slpVal ℓ ((conjPairs.get j).2.get q))) := by
          simp only [Fp]; rw [list_prod_eq_fin_prod]; rfl
        dsimp only [ε]
        rw [hF]
        have hq_bnd : ∀ q ∈ (Finset.univ : Finset (Fin (conjPairs.get j).2.length)),
            ‖slpVal ℓ ((conjPairs.get j).2.get q)‖ ≤ 2 ^ (Δ * (s + 2)) := fun q _ => by
          have hΔq := (hΔ_le j).2 _ (List.get_mem _ q)
          exact (slp_val_le _ _ hroot_f).trans
            (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hΔq))
        have hcoeff := norm_coeff_prod_X_sub_C_le Finset.univ _ (by positivity) hq_bnd k
        simp only [Finset.card_univ, Fintype.card_fin, hjlen] at hcoeff
        have h1_le : (1 : ℝ) + 2 ^ (Δ * (s + 2)) ≤ 2 ^ (Δ * (s + 2) + 1) := by
          have : (1 : ℝ) ≤ 2 ^ (Δ * (s + 2)) := one_le_pow₀ (by norm_num)
          rw [pow_succ]; linarith
        have hpow_le : (1 + (2 : ℝ) ^ (Δ * (s + 2))) ^ M ≤ 2 ^ (M * (Δ * (s + 2) + 1)) := by
          calc (1 + (2 : ℝ) ^ (Δ * (s + 2))) ^ M
              ≤ (2 ^ (Δ * (s + 2) + 1)) ^ M := pow_le_pow_left₀ (by positivity) h1_le M
            _ = 2 ^ (M * (Δ * (s + 2) + 1)) := by rw [← pow_mul, mul_comm]
        calc ((|D| : ℤ) : ℝ) * ‖(∏ q ∈ (Finset.univ : Finset (Fin (conjPairs.get j).2.length)),
              (X - C (slpVal ℓ ((conjPairs.get j).2.get q)))).coeff k‖
            ≤ 2 ^ D_exp * 2 ^ (M * (Δ * (s + 2) + 1)) :=
              mul_le_mul (by rw [Int.cast_abs]; exact hD_bnd) (hcoeff.trans hpow_le) (norm_nonneg _) (by positivity)
          _ = 2 ^ (D_exp + M * (Δ * (s + 2) + 1)) := by rw [← pow_add]
          _ ≤ B := pow_le_pow_right₀ (by norm_num) (le_trans (by omega) (le_max_right _ _))
      have hsep_v : ∀ i ∈ (Finset.univ : Finset (Fin d)), ∀ j ∈ (Finset.univ : Finset (Fin d)),
          i ≠ j → δ ≤ ‖v i - v j‖ := fun i _ j _ hij => by
        let E_rt : Finset ℂ := ((fQ K.μ).rootSet ℂ).toFinset
        have hE_cc : ConjClosed E_rt := fun e he z hz => by
          rw [Set.mem_toFinset] at he ⊢
          have he' := (mem_rootSet_of_ne (fQ_ne_zero hKmon.ne_zero)).1 he
          have hmin : minpoly ℚ e = fQ K.μ := by
            have hq_mon : (fQ K.μ).Monic := by
              rw [fQ, ← algebraMap_int_eq]; exact hKmon.map _
            have hq_irr : Irreducible (fQ K.μ) := irreducible_map_rat hKmon.isPrimitive hKirr
            exact (minpoly.eq_of_irreducible_of_monic hq_irr he' hq_mon).symm
          rw [hmin] at hz
          exact (mem_rootSet_of_ne (fQ_ne_zero hKmon.ne_zero)).2 hz
        have hE_int : ∀ e ∈ E_rt, IsIntegral ℤ e := fun e he =>
          isIntegral_root hKmon ⟨e, (Set.mem_toFinset.1 he)⟩
        have hE_bnd : ∀ e ∈ E_rt, ‖e‖ ≤ 2 ^ s_μ := fun e he =>
          norm_root_le hKmon (Set.mem_toFinset.1 he)
        have hE_card : E_rt.card ≤ d := by
          rw [hd_eq]
          have hsub : E_rt ⊆ ((fQ K.μ).aroots ℂ).toFinset := fun x hx => by
            rw [Multiset.mem_toFinset, mem_aroots]
            exact ⟨fQ_ne_zero hKmon.ne_zero, (mem_rootSet_of_ne (fQ_ne_zero hKmon.ne_zero)).1
              (Set.mem_toFinset.1 hx)⟩
          refine (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ?_)
          have h := Polynomial.card_roots' ((fQ K.μ).map (algebraMap ℚ ℂ))
          rw [← aroots_def, Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective,
            fQ, hKmon.natDegree_map] at h
          exact h
        have hsep := separation_of_card_le hE_cc hE_int (one_le_pow₀ (by norm_num)) hE_bnd hE_card
          (Set.mem_toFinset.2 (hroots _ (List.get_mem _ i)))
          (Set.mem_toFinset.2 (hroots _ (List.get_mem _ j)))
          (fun h => hij (hv_inj (Finset.mem_univ i) (Finset.mem_univ j) h))
        refine le_trans (le_of_eq ?_) hsep
        simp only [δ, δ_exp, zpow_neg, zpow_natCast]
        congr 1
        rw [show (2 : ℝ) * 2 ^ s_μ = 2 ^ (s_μ + 1) by rw [pow_succ]; ring, ← pow_mul, mul_comm]
      have hv'_err : ∀ j ∈ (Finset.univ : Finset (Fin d)), ‖v' j - v j‖ ≤ ε_err := fun j _ => by
        rw [hv'_def j]
        have hΔ1 := (hΔ_le j).1
        have hp : slpΔ (conjPairs.get j).1 * (s + 4) ≤ P := by
          calc slpΔ (conjPairs.get j).1 * (s + 4) ≤ Δ * (s + 4) := Nat.mul_le_mul_right _ hΔ1
            _ ≤ errShift := le_max_left _ _
            _ ≤ P := by omega
        refine (slp_err _ _ y hroot_f hxy hp).trans ?_
        simp only [ε_err, zpow_neg, zpow_natCast]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_right _ hΔ1).trans (le_max_left _ _)))
          (by positivity)
      have hr'_err : ∀ j ∈ (Finset.univ : Finset (Fin d)), ‖r' j - r j‖ ≤ ε_err := fun j _ => by
        rw [hr'_def j]
        simp only [r, ε, ← mul_sub, norm_mul, Complex.norm_intCast, ← Int.cast_abs]
        have hjlen : (conjPairs.get j).2.length = M := heqLen _ (List.get_mem _ j)
        let e : Fin (conjPairs.get j).2.length → ℂ := fun q => slpVal ℓ ((conjPairs.get j).2.get q)
        let e' : Fin (conjPairs.get j).2.length → ℂ := fun q =>
          toC (((conjPairs.get j).2.get q).evalApprox P y)
        have hFe : Fp j = Finset.prod (Finset.univ : Finset (Fin (conjPairs.get j).2.length))
            fun q => X - C (e q) := by
          simp only [Fp, e]; rw [list_prod_eq_fin_prod]; rfl
        have hFe' : ((conjPairs.get j).2.map fun Q => X - C (toC (Q.evalApprox P y))).prod =
            Finset.prod (Finset.univ : Finset (Fin (conjPairs.get j).2.length))
            fun q => X - C (e' q) := by
          simp only [e']; rw [list_prod_eq_fin_prod]; rfl
        rw [hFe, hFe']
        let δ₀ : ℝ := ((2 : ℝ) ^ P)⁻¹ * 2 ^ (Δ * (s + 4))
        have hδ₀_nonneg : 0 ≤ δ₀ := by positivity
        have hδ₀_le1 : δ₀ ≤ 1 := by
          simp only [δ₀]
          rw [mul_comm, ← div_eq_mul_inv, div_le_one (by positivity)]
          exact pow_le_pow_right₀ (by norm_num)
            (le_trans (le_max_left (Δ * (s + 4)) (D_exp + (M + 1) * (Δ * (s + 4) + 3) + 2))
              (by show errShift ≤ P; omega))
        have he_bnd : ∀ q ∈ (Finset.univ : Finset (Fin (conjPairs.get j).2.length)),
            ‖e q‖ ≤ 2 ^ (Δ * (s + 2)) := fun q _ => by
          have hΔq := (hΔ_le j).2 _ (List.get_mem _ q)
          exact (slp_val_le _ _ hroot_f).trans
            (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hΔq))
        have he'_err : ∀ q ∈ (Finset.univ : Finset (Fin (conjPairs.get j).2.length)),
            ‖e' q - e q‖ ≤ δ₀ := fun q _ => by
          have hΔq := (hΔ_le j).2 _ (List.get_mem _ q)
          have hp : slpΔ ((conjPairs.get j).2.get q) * (s + 4) ≤ P :=
            (Nat.mul_le_mul_right _ hΔq).trans
              (le_trans (le_max_left (Δ * (s + 4)) (D_exp + (M + 1) * (Δ * (s + 4) + 3) + 2))
                (by show errShift ≤ P; omega))
          refine (slp_err _ _ y hroot_f hxy hp).trans ?_
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hΔq)) (by positivity)
        have hdiff := norm_coeff_prod_X_sub_C_sub_le Finset.univ e e' (by positivity) hδ₀_nonneg
          he_bnd he'_err k
        have hone := one_add_pow_sub_le (by positivity : (0 : ℝ) ≤ 2 ^ (Δ * (s + 2)))
          hδ₀_nonneg hδ₀_le1 M
        simp only [Finset.card_univ, Fintype.card_fin, hjlen] at hdiff
        have hΔ1 : 1 ≤ Δ := by
          have := (hΔ_le c0).1
          unfold slpΔ at this; omega
        have htail := symNF_prod_coeff_err_aux D_exp P M Δ s hΔ1
        have hD_bnd' : ((|D| : ℤ) : ℝ) ≤ 2 ^ D_exp := by rw [Int.cast_abs]; exact hD_bnd
        refine (mul_le_mul hD_bnd' (hdiff.trans hone) (norm_nonneg _) (by positivity)).trans ?_
        simpa only [δ₀, ε_err, errShift] using htail
      -- Bound `interpErr d B δ ≤ 2 ^ E_exp`
      have hinterp_le : interpErr (Finset.univ : Finset (Fin d)).card B δ ≤ 2 ^ E_exp := by
        simpa only [Finset.card_univ, Fintype.card_fin] using interpErr_bound_aux d B_exp δ_exp
      have hsmall : ε_err * interpErr (Finset.univ : Finset (Fin d)).card B δ < 1 / 2 := by
        have hε_eq : ε_err = ((2 : ℝ) ^ P)⁻¹ * 2 ^ errShift := by
          simp only [ε_err, zpow_neg, zpow_natCast]
        calc ε_err * interpErr (Finset.univ : Finset (Fin d)).card B δ
            = (((2 : ℝ) ^ P)⁻¹ * 2 ^ errShift) *
                interpErr (Finset.univ : Finset (Fin d)).card B δ := by rw [hε_eq]
          _ ≤ (((2 : ℝ) ^ P)⁻¹ * 2 ^ errShift) * 2 ^ E_exp :=
              mul_le_mul_of_nonneg_left hinterp_le (by positivity)
          _ = ((2 : ℝ) ^ P)⁻¹ * 2 ^ (errShift + E_exp) := by rw [mul_assoc, ← pow_add]
          _ ≤ ((2 : ℝ) ^ (E_exp + errShift + 4))⁻¹ * 2 ^ (errShift + E_exp) :=
              mul_le_mul_of_nonneg_right
                (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hP_ge2)) (by positivity)
          _ = 1 / 16 := by
              rw [show E_exp + errShift + 4 = (errShift + E_exp) + 4 by ring, pow_add]
              field_simp; norm_num
          _ < 1 / 2 := by norm_num
      have he1 : ε_err * (4 * (B + 2) / δ ^ 2 + 1 / δ) ≤ 1 := by
        have hle_ie : 4 * (B + 2) / δ ^ 2 + 1 / δ ≤
            interpErr (Finset.univ : Finset (Fin d)).card B δ := by
          simpa only [Finset.card_univ, Fintype.card_fin] using
            interpErr_ge_tail d hd_pos (one_le_pow₀ (by norm_num)) hδ_pos
        exact (mul_le_mul_of_nonneg_left hle_ie hε_nonneg).trans (hsmall.le.trans (by norm_num))
      have hinj_v' : Function.Injective fun j : Fin vs.length => toC (vs.get j) := by
        intro i j hij
        let i' : Fin d := ⟨i.1, by rw [← hv_len]; exact i.isLt⟩
        let j' : Fin d := ⟨j.1, by rw [← hv_len]; exact j.isLt⟩
        have hij' : v' i' = v' j' := by
          simpa [v', i', j', List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt] using hij
        by_contra hne
        have hne' : i' ≠ j' := fun h => hne (Fin.ext (by simpa [i', j'] using congrArg Fin.val h))
        have hd1 := hsep_v i' (Finset.mem_univ _) j' (Finset.mem_univ _) hne'
        have hd2 := hv'_err i' (Finset.mem_univ _)
        have hd3 := hv'_err j' (Finset.mem_univ _)
        have htri : ‖v i' - v j'‖ ≤ ‖v' i' - v i'‖ + ‖v' j' - v j'‖ := by
          calc ‖v i' - v j'‖ = ‖(v' j' - v j') - (v' i' - v i')‖ := by rw [hij']; ring_nf
            _ ≤ ‖v' j' - v j'‖ + ‖v' i' - v i'‖ := norm_sub_le _ _
            _ = ‖v' i' - v i'‖ + ‖v' j' - v j'‖ := add_comm _ _
        have hδ_pos' : 0 < δ := hδ_pos
        linarith
      have hinterp_eq : cpoly L_pure = Lagrange.interpolate (Finset.univ : Finset (Fin d)) v' r' := by
        dsimp only [L_pure]
        rw [cpoly_lagrangeInterp hinj_v']
        let e : Fin vs.length ≃ Fin d := finCongr hv_len
        change ∑ i : Fin vs.length, C (toC (rs_pure.getD i (0, 0))) *
            Lagrange.basis Finset.univ (fun x => toC (vs.get x)) i =
          ∑ j : Fin d, C (r' j) * Lagrange.basis Finset.univ v' j
        refine Fintype.sum_equiv e _ _ fun i => ?_
        have hr_i : toC (rs_pure.getD i (0, 0)) = r' (e i) := rfl
        have hbas : Lagrange.basis Finset.univ (fun x => toC (vs.get x)) i =
            Lagrange.basis Finset.univ v' (e i) := by
          unfold Lagrange.basis Lagrange.basisDivisor
          refine Finset.prod_bij (fun x _ => e x) ?_ ?_ ?_ ?_
          · intro x hx
            rw [Finset.mem_erase] at hx ⊢
            exact ⟨e.injective.ne hx.1, Finset.mem_univ _⟩
          · intro x₁ _ x₂ _ h; exact e.injective h
          · intro y hy
            rw [Finset.mem_erase] at hy
            refine ⟨e.symm y, Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩, e.apply_symm_apply y⟩
            exact fun h => hy.1 (by rw [← h, e.apply_symm_apply])
          · intro x _
            have hv_eq : ∀ y : Fin vs.length, toC (vs.get y) = v' (e y) := fun y => by
              simp [v', e]
            simp only [hv_eq]
        rw [hr_i, hbas]
      have huk_eq : intPoly uk_pure = u_k := by
        have hdiff_coeff : ∀ m : ℕ, ‖(cpoly L_pure).coeff m -
            (Lagrange.interpolate (Finset.univ : Finset (Fin d)) v r).coeff m‖ < 1 / 2 := by
          intro m
          rw [hinterp_eq]
          exact (norm_coeff_interpolate_sub_le (Finset.univ : Finset (Fin d)) v v' r r'
            hδ_pos hB_nonneg hε_nonneg hε_le1 hεδ he1 hsep_v hv_bnd hr_bnd hv'_err hr'_err m).trans_lt hsmall
        have hu_interp : u_k.map (Int.castRingHom ℂ) =
            Lagrange.interpolate (Finset.univ : Finset (Fin d)) v r :=
          map_eq_interpolate (Finset.univ : Finset (Fin d)) v r hv_inj hu_deg fun c' hc' => by
            simpa [hminp_eq] using hu_all c' hc'
        ext m
        rw [coeff_intPoly]
        have hmc : ((Lagrange.interpolate (Finset.univ : Finset (Fin d)) v r).coeff m) =
            (u_k.coeff m : ℂ) := by
          rw [← hu_interp, coeff_map]; simp
        have hlt := hdiff_coeff m
        rw [hmc] at hlt
        by_cases hm_len : m < L_pure.length
        · rw [List.getD_eq_getElem _ _ (by simp [uk_pure, hm_len]), List.getElem_map]
          have hc_eq : (cpoly L_pure).coeff m = toC (L_pure.getD m (0, 0)) := coeff_cpoly L_pure m
          rw [hc_eq, List.getD_eq_getElem _ _ hm_len] at hlt
          have hrc := roundC_eq_of_norm_sub_lt hlt
          dsimp only [GaloisGroups.roundC, toC] at hrc
          rw [Rat.round_cast] at hrc
          exact hrc
        · rw [List.getD_eq_default _ _ (by simp [uk_pure]; omega)]
          have hc0 : (cpoly L_pure).coeff m = 0 := by
            rw [coeff_cpoly, List.getD_eq_default _ _ (by omega), toC_zero']
          rw [hc0, zero_sub, norm_neg, Complex.norm_intCast, ← Int.cast_abs] at hlt
          rw [Int.abs_eq_natAbs, Int.cast_natCast] at hlt
          have h1 : (u_k.coeff m).natAbs = 0 := by
            by_contra hnz
            have : (1 : ℝ) ≤ (u_k.coeff m).natAbs := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hnz
            linarith
          exact (Int.natAbs_eq_zero.1 h1).symm
      rw [hcoeff_run, eltVal_div_int, huk_eq]
      have hae : aeval K.gen u_k = (D : ℂ) * F₀.coeff k := by
        rw [← hv_c0, ← hε_c0]
        simpa [hminp_eq, D] using hu_val
      rw [hae]
      have hD_C : (D : ℂ) ≠ 0 := by exact_mod_cast hD_ne
      field_simp [hD_C]
    · by_cases hkM : k = M
      · subst hkM
        simp only [show M < M + 1 by omega, ↓reduceIte]
        have hget : (((List.range M).map fun k => (coeffProg k).run O) ++ [[(1 : ℚ)]]).getD M [] =
            [(1 : ℚ)] := by
          have hlt : M < (((List.range M).map fun k => (coeffProg k).run O) ++ [[(1 : ℚ)]]).length := by
            simp
          rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_right (by simp)]
          simp
        rw [hget]
        have h1 : eltVal K [(1 : ℚ)] = 1 := by simp [eltVal, listToPoly]
        rw [h1, ← hF₀_deg]
        change 1 = F₀.leadingCoeff
        rw [hF₀_mon.leadingCoeff]
      · simp only [show ¬ k < M + 1 by omega, ↓reduceIte]
        rw [coeff_eq_zero_of_natDegree_lt (by rw [hF₀_deg]; omega)]
  refine ⟨?_, by rw [hhead_snd]; exact htoC⟩
  · have hmonC : ((H.toK K).map (algebraMap K.field ℂ)).Monic := by
      rw [NFPoly.map_toK, htoC]
      exact hF₀_mon
    exact monic_of_injective (algebraMap K.field ℂ).injective hmonC

end SpecProof

/-! ### Section 7: Output size and polynomial cost proof `symPolyNF_cost` -/

section Cost

theorem cost_mapM_le {α β : Type} (O : GOracle) {C : ℕ} (f : α → GProg β) (l : List α)
    (h : ∀ x ∈ l, (f x).cost O ≤ C) : (l.mapM f).cost O ≤ l.length * C := by
  induction l with
  | nil => simp [List.mapM_nil]
  | cons a l ih =>
    simp only [List.mapM_cons, Prog.cost_bind, Prog.cost_pure', add_zero, List.length_cons,
      Nat.succ_mul]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    omega

theorem ratSize_intCast (z : ℤ) : ratSize (z : ℚ) = bitLen z + 2 := by
  simp [ratSize, bitLen]

theorem listSize_append_singleton (cs : List (List ℚ)) (c : List ℚ) :
    NFPoly.size (cs ++ [c]) = (cs.map listSize).sum + listSize c + 1 := by
  simp [NFPoly.size]

private def nfB_Δ (X : ℕ) : ℕ := (X + 1) * ((X + 1) ^ 2 * (X + 1) + 1)
private def nfB_D (X : ℕ) : ℕ := 2 * X * (2 * X + X + X + 2) + 2
private def nfB_B (X : ℕ) : ℕ := X + (nfB_D X + X * (nfB_Δ X * (X + 2) + 1) + 2)
private def nfB_δ (X : ℕ) : ℕ := X ^ 2 * (X + 1)
private def nfB_E (X : ℕ) : ℕ :=
  2 * X + X * (nfB_B X + nfB_δ X + 2) + 2 * nfB_B X + 2 * nfB_δ X + 6
private def nfB_err (X : ℕ) : ℕ :=
  nfB_Δ X * (X + 4) + (nfB_D X + (X + 1) * (nfB_Δ X * (X + 4) + 3) + 2)
private def nfB_SP (X : ℕ) : ℕ := (nfB_δ X + nfB_err X + 4) + (nfB_E X + nfB_err X + 4)
private def nfB_E' (X : ℕ) : ℕ := (X + nfB_SP X) + matchExp (X + nfB_SP X) (X + nfB_SP X + 2) + 2
private def nfB_W (KA X : ℕ) : ℕ := KA * (X + nfB_E' X + 2) ^ KA + 12
private def nfB_m (KA X : ℕ) : ℕ := (X + nfB_W KA X + 2) * X
private def nfB_wV (KA X : ℕ) : ℕ := 2 * (nfB_m KA X + 2 * nfB_SP X + 4)
private def nfB_sPL (KA X : ℕ) : ℕ := prodSize X 1 (nfB_m KA X) (nfB_SP X)
private def nfB_cPL (K₀ KA X : ℕ) : ℕ := X * (8 * (X + 1)) * (K₀ * (nfB_sPL KA X + 2) ^ K₀)
private def nfB_wP (KA X : ℕ) : ℕ :=
  2 * (1 + X * (nfB_m KA X + 2) + 2 * (X * nfB_SP X) + 4) + 6
private def nfB_bD (Kd X : ℕ) : ℕ := Kd * (2 * X + 2) ^ Kd
private def nfB_wD (Kd X : ℕ) : ℕ := nfB_bD Kd X + 5
private def nfB_W_L (KA Kd X : ℕ) : ℕ := nfB_wV KA X + 4 * (nfB_wD Kd X + nfB_wP KA X)
private def nfB_wL (KA Kd Ki X : ℕ) : ℕ := Ki * (2 * X + nfB_W_L KA Kd X + 2) ^ Ki
private def nfB_cStep (K₀ KA Kd Ki X : ℕ) : ℕ :=
  (X * (X + 1)) * (K₀ * 3 ^ K₀) +
  X * (6 * (K₀ * (2 * (nfB_wD Kd X + nfB_wP KA X) + 2) ^ K₀)) +
  nfB_wL KA Kd Ki X +
  X * (K₀ * (nfB_wL KA Kd Ki X + 2) ^ K₀) +
  X * (K₀ * (nfB_wL KA Kd Ki X + 3 + nfB_wD Kd X + 2) ^ K₀)
private def nfB_szCoeff (KA Kd Ki X : ℕ) : ℕ := X * (nfB_wL KA Kd Ki X + 3 + nfB_wD Kd X) + 1
private def nfB_G (K₀ KA Kd Kl Ki X : ℕ) : ℕ :=
  X * nfB_szCoeff KA Kd Ki X + 6 +
  (X * (K₀ * 3 ^ K₀) + nfB_bD Kd X + Kl * (X + nfB_SP X + 2) ^ Kl +
    (X * (KA * (X + nfB_E' X + 2) ^ KA + X + 1) * (K₀ * 3 ^ K₀)) +
    X * nfB_cPL K₀ KA X + X * nfB_cStep K₀ KA Kd Ki X)

private theorem nfB_G_polyB (K₀ KA Kd Kl Ki : ℕ) : PolyB (nfB_G K₀ KA Kd Kl Ki) := by
  have hΔ_N : PolyB nfB_Δ := polyB_mul (polyB_add polyB_id (polyB_const 1))
    (polyB_add (polyB_mul (polyB_pow (polyB_add polyB_id (polyB_const 1)) 2)
      (polyB_add polyB_id (polyB_const 1))) (polyB_const 1))
  have hD_N : PolyB nfB_D := polyB_add (polyB_mul (polyB_mul (polyB_const 2) polyB_id)
    (polyB_add (polyB_add (polyB_add (polyB_mul (polyB_const 2) polyB_id) polyB_id) polyB_id)
      (polyB_const 2))) (polyB_const 2)
  have hB_N : PolyB nfB_B := polyB_add polyB_id (polyB_add (polyB_add hD_N
    (polyB_mul polyB_id (polyB_add (polyB_mul hΔ_N (polyB_add polyB_id (polyB_const 2)))
      (polyB_const 1)))) (polyB_const 2))
  have hδ_N : PolyB nfB_δ := polyB_mul (polyB_pow polyB_id 2) (polyB_add polyB_id (polyB_const 1))
  have hE_N : PolyB nfB_E := polyB_add (polyB_add (polyB_add (polyB_add
    (polyB_mul (polyB_const 2) polyB_id)
    (polyB_mul polyB_id (polyB_add (polyB_add hB_N hδ_N) (polyB_const 2))))
    (polyB_mul (polyB_const 2) hB_N)) (polyB_mul (polyB_const 2) hδ_N)) (polyB_const 6)
  have herr_N : PolyB nfB_err := polyB_add (polyB_mul hΔ_N (polyB_add polyB_id (polyB_const 4)))
    (polyB_add (polyB_add hD_N (polyB_mul (polyB_add polyB_id (polyB_const 1))
      (polyB_add (polyB_mul hΔ_N (polyB_add polyB_id (polyB_const 4))) (polyB_const 3))))
      (polyB_const 2))
  have hSP : PolyB nfB_SP := polyB_add (polyB_add (polyB_add hδ_N herr_N) (polyB_const 4))
    (polyB_add (polyB_add hE_N herr_N) (polyB_const 4))
  have hXS : PolyB fun X => X + nfB_SP X := polyB_add polyB_id hSP
  have hE' : PolyB nfB_E' := polyB_add (polyB_add hXS (polyB_comp (h := fun Y => matchExp Y (Y + 2))
    (g := fun X => X + nfB_SP X) polyB_matchExp hXS)) (polyB_const 2)
  have hW : PolyB (nfB_W KA) := polyB_add (polyB_mul (polyB_const KA)
    (polyB_pow (polyB_add (polyB_add polyB_id hE') (polyB_const 2)) KA)) (polyB_const 12)
  have hm : PolyB (nfB_m KA) := polyB_mul (polyB_add (polyB_add polyB_id hW) (polyB_const 2)) polyB_id
  have hwV : PolyB (nfB_wV KA) := polyB_mul (polyB_const 2) (polyB_add (polyB_add hm
    (polyB_mul (polyB_const 2) hSP)) (polyB_const 4))
  have hsPL : PolyB (nfB_sPL KA) := by
    have := polyB_mul (polyB_const 2) (polyB_add (polyB_add (polyB_add (polyB_add
      (polyB_add (polyB_const 1) (polyB_mul polyB_id (polyB_add hm (polyB_const 2)))) hm)
      (polyB_const 1)) (polyB_mul (polyB_const 2) (polyB_mul (polyB_mul (polyB_add polyB_id
        (polyB_const 1)) (polyB_const 1)) hSP))) (polyB_const 4))
    exact polyB_mono this fun X => le_rfl
  have hcPL : PolyB (nfB_cPL K₀ KA) := polyB_mul (polyB_mul polyB_id (polyB_mul (polyB_const 8)
    (polyB_add polyB_id (polyB_const 1)))) (polyB_mul (polyB_const K₀)
    (polyB_pow (polyB_add hsPL (polyB_const 2)) K₀))
  have hwP : PolyB (nfB_wP KA) := polyB_add (polyB_mul (polyB_const 2) (polyB_add (polyB_add (polyB_add
    (polyB_const 1) (polyB_mul polyB_id (polyB_add hm (polyB_const 2))))
    (polyB_mul (polyB_const 2) (polyB_mul polyB_id hSP))) (polyB_const 4))) (polyB_const 6)
  have hbD : PolyB (nfB_bD Kd) := polyB_mul (polyB_const Kd)
    (polyB_pow (polyB_add (polyB_mul (polyB_const 2) polyB_id) (polyB_const 2)) Kd)
  have hwD : PolyB (nfB_wD Kd) := polyB_add hbD (polyB_const 5)
  have hW_L : PolyB (nfB_W_L KA Kd) := polyB_add hwV (polyB_mul (polyB_const 4) (polyB_add hwD hwP))
  have hwL : PolyB (nfB_wL KA Kd Ki) := polyB_mul (polyB_const Ki)
    (polyB_pow (polyB_add (polyB_add (polyB_mul (polyB_const 2) polyB_id) hW_L) (polyB_const 2)) Ki)
  have hcStep : PolyB (nfB_cStep K₀ KA Kd Ki) := polyB_add (polyB_add (polyB_add (polyB_add
    (polyB_mul (polyB_mul polyB_id (polyB_add polyB_id (polyB_const 1))) (polyB_const (K₀ * 3 ^ K₀)))
    (polyB_mul polyB_id (polyB_mul (polyB_const 6) (polyB_mul (polyB_const K₀)
      (polyB_pow (polyB_add (polyB_mul (polyB_const 2) (polyB_add hwD hwP)) (polyB_const 2)) K₀)))))
    hwL)
    (polyB_mul polyB_id (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add hwL (polyB_const 2)) K₀))))
    (polyB_mul polyB_id (polyB_mul (polyB_const K₀)
      (polyB_pow (polyB_add (polyB_add (polyB_add hwL (polyB_const 3)) hwD) (polyB_const 2)) K₀)))
  have hszCoeff : PolyB (nfB_szCoeff KA Kd Ki) := polyB_add (polyB_mul polyB_id
    (polyB_add (polyB_add hwL (polyB_const 3)) hwD)) (polyB_const 1)
  exact polyB_add (polyB_add (polyB_mul polyB_id hszCoeff) (polyB_const 6))
    (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add
      (polyB_mul polyB_id (polyB_const (K₀ * 3 ^ K₀))) hbD)
      (polyB_mul (polyB_const Kl) (polyB_pow (polyB_add hXS (polyB_const 2)) Kl)))
      (polyB_mul (polyB_mul polyB_id (polyB_add (polyB_add (polyB_mul (polyB_const KA)
        (polyB_pow (polyB_add (polyB_add polyB_id hE') (polyB_const 2)) KA)) polyB_id)
        (polyB_const 1))) (polyB_const (K₀ * 3 ^ K₀))))
      (polyB_mul polyB_id hcPL)) (polyB_mul polyB_id hcStep))

/-- **Polynomial output size and cost of `symPolyNFP`.** -/
theorem symPolyNF_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K_c : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (K : NFData)
      (conjPairs : List (SLP f.natDegree × List (SLP f.natDegree))),
      ((symPolyNFP f a K conjPairs).run O).size ≤
        K_c * (f.natDegree + inSize f a + K.size + conjMeasure conjPairs + 2) ^ K_c ∧
      (symPolyNFP f a K conjPairs).cost O ≤
        K_c * (f.natDegree + inSize f a + K.size + conjMeasure conjPairs + 2) ^ K_c := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨Kd, hKd⟩ := discrP_cost hO hA
  obtain ⟨Kl, hKl⟩ := labApprox_cost hO hA
  obtain ⟨Ki, hKi⟩ := lagrangeInterpP_cost hO
  obtain ⟨KA, hKA⟩ := hA
  obtain ⟨Kc, hKc⟩ := nfB_G_polyB K₀ KA Kd Kl Ki
  refine ⟨Kc, fun f a K conjPairs => ?_⟩
  set X := f.natDegree + inSize f a + K.size + conjMeasure conjPairs
  have hKX := hKc X
  have hin : inSize f a ≤ X := by omega
  have hps : polySize f ≤ X := by unfold inSize at hin; omega
  have hKs : K.size ≤ X := by omega
  have hsμ : polySize K.μ ≤ X := by unfold NFData.size at hKs; omega
  have hdμ : K.μ.natDegree ≤ X := (natDegree_le_polySize K.μ).trans hsμ
  have hcm : conjMeasure conjPairs ≤ X := by omega
  have hcp_len : conjPairs.length ≤ X := by unfold conjMeasure at hcm; omega
  set M := conjM conjPairs
  have hM : M ≤ X := by
    cases conjPairs with
    | nil => simp [M, conjM]
    | cons p ps =>
      simp only [M, conjM, conjMeasure, List.map_cons, List.sum_cons] at hcm ⊢
      omega
  have hp_mem : ∀ p ∈ conjPairs,
      p.1.size ≤ X ∧ p.1.deg ≤ X ∧ slpMeasure p.1 ≤ X ∧ p.2.length ≤ X ∧
      (∀ Q ∈ p.2, Q.size ≤ X ∧ Q.deg ≤ X ∧ slpMeasure Q ≤ X) := by
    intro p hp
    unfold conjMeasure at hcm
    have hsum := List.le_sum_of_mem (List.mem_map_of_mem
      (f := fun p : SLP f.natDegree × List (SLP f.natDegree) =>
        slpMeasure p.1 + p.2.length + (p.2.map slpMeasure).sum) hp)
    have h1 : p.1.size + p.1.deg = slpMeasure p.1 := rfl
    refine ⟨by omega, by omega, by omega, by omega, fun Q hQ => ?_⟩
    have hQsum := List.le_sum_of_mem (List.mem_map_of_mem (f := slpMeasure) hQ)
    have hQ1 : Q.size + Q.deg = slpMeasure Q := rfl
    omega
  have hΔ_le : conjDelta conjPairs ≤ nfB_Δ X := by
    unfold conjDelta
    have key : ∀ (l : List (SLP f.natDegree × List (SLP f.natDegree))) (acc : ℕ),
        acc ≤ nfB_Δ X →
        (∀ p ∈ l, p.1.size ≤ X ∧ p.1.deg ≤ X ∧ slpMeasure p.1 ≤ X ∧ p.2.length ≤ X ∧
          (∀ Q ∈ p.2, Q.size ≤ X ∧ Q.deg ≤ X ∧ slpMeasure Q ≤ X)) →
        l.foldl (fun acc p => max acc (slpΔ p.1 + (p.2.map slpΔ).sum)) acc ≤ nfB_Δ X := by
      intro l
      induction l with
      | nil => intro acc hacc _; simpa using hacc
      | cons p l ih =>
        intro acc hacc hl
        obtain ⟨_, _, hm1, h3, h4⟩ := hl p List.mem_cons_self
        have hs1 : slpΔ p.1 ≤ (X + 1) ^ 2 * (X + 1) + 1 := slpΔ_le p.1 hm1
        have hs2 : (p.2.map slpΔ).sum ≤ X * ((X + 1) ^ 2 * (X + 1) + 1) := by
          have hsum := List.sum_le_length_nsmul (p.2.map slpΔ) ((X + 1) ^ 2 * (X + 1) + 1) fun d hd => by
            obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hd
            exact slpΔ_le Q (h4 Q hQ).2.2
          rw [List.length_map, smul_eq_mul] at hsum
          exact hsum.trans (Nat.mul_le_mul_right _ h3)
        have hstep : slpΔ p.1 + (p.2.map slpΔ).sum ≤ nfB_Δ X := by
          dsimp only [nfB_Δ]; nlinarith
        exact ih _ (max_le hacc hstep) fun q hq => hl q (List.mem_cons_of_mem _ hq)
    exact key conjPairs 0 (Nat.zero_le _) hp_mem
  have hP_le : symNFPrec f K conjPairs ≤ nfB_SP X := by
    simp only [symNFPrec]
    set d := K.μ.natDegree
    set s_μ := polySize K.μ
    set s := polySize f
    set Δ := conjDelta conjPairs
    have hsz2d : Nat.size (2 * d) ≤ 2 * X :=
      (Nat.size_le.2 Nat.lt_two_pow_self).trans (by omega)
    have hszd : Nat.size d ≤ X :=
      (Nat.size_le.2 Nat.lt_two_pow_self).trans hdμ
    let D_e := 2 * d * (Nat.size (2 * d) + d + s_μ + 2) + 2
    let B_e := max s_μ (D_e + M * (Δ * (s + 2) + 1) + 2)
    let δ_e := d ^ 2 * (s_μ + 1)
    let E_e := 2 * Nat.size d + d * (B_e + δ_e + 2) + 2 * B_e + 2 * δ_e + 6
    let err_e := max (Δ * (s + 4)) (D_e + (M + 1) * (Δ * (s + 4) + 3) + 2)
    have hD_le : D_e ≤ nfB_D X := by
      dsimp only [D_e, nfB_D]
      have := Nat.mul_le_mul (by omega : 2 * d ≤ 2 * X)
        (by omega : Nat.size (2 * d) + d + s_μ + 2 ≤ 2 * X + X + X + 2)
      omega
    have hB_le : B_e ≤ nfB_B X := by
      refine max_le (by dsimp only [nfB_B]; omega) ?_
      have e1 : Δ * (s + 2) + 1 ≤ nfB_Δ X * (X + 2) + 1 := by
        have := Nat.mul_le_mul hΔ_le (by omega : s + 2 ≤ X + 2)
        omega
      have e2 := Nat.mul_le_mul hM e1
      dsimp only [nfB_B]; omega
    have hδ_le : δ_e ≤ nfB_δ X := by
      dsimp only [δ_e, nfB_δ]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hdμ 2) (by omega)
    have hE_le : E_e ≤ nfB_E X := by
      have e1 := Nat.mul_le_mul hdμ (by omega : B_e + δ_e + 2 ≤ nfB_B X + nfB_δ X + 2)
      dsimp only [E_e, nfB_E]; omega
    have herr_le : err_e ≤ nfB_err X := by
      have e1 : Δ * (s + 4) ≤ nfB_Δ X * (X + 4) := Nat.mul_le_mul hΔ_le (by omega)
      have e2 : (M + 1) * (Δ * (s + 4) + 3) ≤ (X + 1) * (nfB_Δ X * (X + 4) + 3) :=
        Nat.mul_le_mul (by omega : M + 1 ≤ X + 1) (by omega)
      refine max_le (by dsimp only [nfB_err]; omega) (by dsimp only [nfB_err]; omega)
    have h1 : max (δ_e + err_e + 4) (E_e + err_e + 4) ≤ nfB_SP X :=
      max_le (by dsimp only [nfB_SP]; omega) (by dsimp only [nfB_SP]; omega)
    exact h1
  set P := symNFPrec f K conjPairs
  set D := (discrP K.μ).run O
  have hD_b : bitLen D ≤ nfB_bD Kd X := by
    have h1 := (hKd K.μ).1
    have h2 : K.μ.natDegree + polySize K.μ + 2 ≤ 2 * X + 2 := by omega
    exact h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _))
  have hD_cost : (discrP K.μ).cost O ≤ nfB_bD Kd X := by
    have h1 := (hKd K.μ).2
    have h2 : K.μ.natDegree + polySize K.μ + 2 ≤ 2 * X + 2 := by omega
    exact h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _))
  have hD_sz : approxSize ((D : ℚ), (0 : ℚ)) ≤ nfB_wD Kd X := by
    unfold approxSize
    dsimp only
    rw [ratSize_intCast, ratSize_zero_eq]
    dsimp only [nfB_wD]; omega
  set c := (labApproxP f a P).run O
  have hc_len : c.length ≤ X := by
    have hl : c.length = a.length := by dsimp only [c]; rw [run_labApproxP hO, List.length_map]
    have h2 : a.length ≤ approxListSize a := length_le_approxListSize a
    unfold inSize at hin
    omega
  set P' := matchPrec f a P
  have hP' : P' ≤ nfB_E' X := by
    have h1 := matchPrec_le f a P
    have h2 := matchExp_mono (n := inSize f a + P) (n' := X + nfB_SP X)
      (T := inSize f a + P + 2) (T' := X + nfB_SP X + 2) (by omega) (by omega)
    dsimp only [nfB_E']; omega
  have hcw : ∀ w ∈ c, approxSize w ≤ KA * (X + nfB_E' X + 2) ^ KA + 6 := by
    intro w hw
    rcases labApprox_mem hO hw with hw | rfl
    · have h1 : approxSize w ≤ approxListSize (ansRoots O f P') := approxSize_le_of_mem hw
      have h2 := hKA (.approxRoots f P')
      change approxListSize (ansRoots O f P') ≤ KA * (polySize f + P' + 2) ^ KA at h2
      have h3 : KA * (polySize f + P' + 2) ^ KA ≤ KA * (X + nfB_E' X + 2) ^ KA :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      omega
    · rw [approxSize_zero]; omega
  set y : Fin f.natDegree → ℚ × ℚ := fun i => c.getD i (0, 0)
  have hy : ∀ i, approxSize (y i) ≤ nfB_W KA X := fun i =>
    (approxSize_getD_le hcw i).trans (by dsimp only [nfB_W]; omega)
  have hlab_cost : (labApproxP f a P).cost O ≤ Kl * (X + nfB_SP X + 2) ^ Kl :=
    (hKl f a P).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  set stepCost := (conjPairs.map fun p => p.1.size + (p.2.map SLP.size).sum).sum
  have hstepCost_le : stepCost ≤ X := by
    have key : ∀ l : List (SLP f.natDegree × List (SLP f.natDegree)),
        (l.map fun p => p.1.size + (p.2.map SLP.size).sum).sum ≤
          (l.map fun p => slpMeasure p.1 + p.2.length + (p.2.map slpMeasure).sum).sum := by
      intro l
      induction l with
      | nil => simp
      | cons p l ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 : p.1.size ≤ slpMeasure p.1 := by unfold slpMeasure; omega
        have h2 : (p.2.map SLP.size).sum ≤ (p.2.map slpMeasure).sum := by
          clear ih
          induction p.2 with
          | nil => simp
          | cons Q qs ihq =>
            simp only [List.map_cons, List.sum_cons]
            have : Q.size ≤ slpMeasure Q := by unfold slpMeasure; omega
            omega
        omega
    exact (key conjPairs).trans (by unfold conjMeasure at hcm; omega)
  have hD0 : 0 < 2 ^ P := by positivity
  have hDd : 2 ^ P ≤ 2 ^ nfB_SP X := Nat.pow_le_pow_right (by norm_num) hP_le
  set vs := conjPairs.map fun p => p.1.evalApprox P y
  have hvs_len : vs.length ≤ X := by simp [vs, hcp_len]
  have hvs_sz : ∀ v ∈ vs, approxSize v ≤ nfB_wV KA X := fun v hv => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
    have hp' := hp_mem p hp
    have hcs := cSmall_evalApprox p.1 P y hy hp'.1 hp'.2.1
    exact (approxSize_of_cSmall hD0 hDd hcs).trans (by dsimp only [nfB_wV, nfB_m]; omega)
  set polys := conjPairs.map fun p => prodLin (p.2.map fun Q => Q.evalApprox P y)
  have hpolys_len : polys.length ≤ X := by simp [polys, hcp_len]
  have hpolys_run : (conjPairs.mapM fun p => prodLinP (p.2.map fun Q => Q.evalApprox P y)).run O =
      polys := by
    rw [Prog.run_mapM]; congr 1; funext p; exact run_prodLinP hO _
  have hpolys_cost : (conjPairs.mapM fun p => prodLinP (p.2.map fun Q => Q.evalApprox P y)).cost O ≤
      X * nfB_cPL K₀ KA X := by
    refine (cost_mapM_le O _ conjPairs (C := nfB_cPL K₀ KA X) fun p hp => ?_).trans
      (Nat.mul_le_mul_right _ hcp_len)
    have hp' := hp_mem p hp
    set vals := p.2.map fun Q => Q.evalApprox P y
    have hvlen : vals.length ≤ X := by simp [vals, hp'.2.2.2.1]
    have hvals : ∀ u ∈ vals, CSmall (2 ^ P) 1 (nfB_m KA X) u := fun u hu => by
      obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hu
      exact cSmall_evalApprox Q P y hy (hp'.2.2.2.2 Q hQ).1 (hp'.2.2.2.2 Q hQ).2.1
    dsimp only [nfB_cPL]
    refine (cost_le_of_allQ_size O hK₀ _ ?_).trans (Nat.mul_le_mul_right _ ?_)
    · refine allQ_mono O (fun q hq => ?_) _ (allQ_prodLinP hO hD0 hDd vals hvals)
      have := prodSize_mono (M := vals.length) (M' := X) (K := 1) (K' := 1) (Me := nfB_m KA X)
        (Me' := nfB_m KA X) (d := nfB_SP X) (d' := nfB_SP X) hvlen le_rfl le_rfl le_rfl
      dsimp only [nfB_sPL]; omega
    · refine (queries_prodLinP vals).trans ?_
      exact Nat.mul_le_mul hvlen (Nat.mul_le_mul_left 8 (by omega))
  have hpolys_sz : ∀ pk ∈ polys, ∀ z ∈ pk, approxSize z ≤ nfB_wP KA X := fun pk hpk z hz => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hpk
    have hp' := hp_mem p hp
    set vals := p.2.map fun Q => Q.evalApprox P y
    have hvlen : vals.length ≤ X := by simp [vals, hp'.2.2.2.1]
    have hvals : ∀ u ∈ vals, CSmall (2 ^ P) 1 (nfB_m KA X) u := fun u hu => by
      obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hu
      exact cSmall_evalApprox Q P y hy (hp'.2.2.2.2 Q hQ).1 (hp'.2.2.2.2 Q hQ).2.1
    have hcs := (cSmall_prodLin vals hvals z hz).mono (by simpa using hvlen)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hvlen) 1)
    exact (approxSize_of_cSmall hD0 hDd hcs).trans (by dsimp only [nfB_wP, nfB_m]; omega)
  set coeffProg : ℕ → GProg (List ℚ) := fun k => do
    stepsP (conjPairs.length * (M + 1))
    let rs ← polys.mapM fun pk => do
      let z := pk.getD k (0, 0)
      cmulP ((D : ℚ), (0 : ℚ)) z
    let L ← lagrangeInterpP vs rs
    let uk ← roundListP L
    uk.mapM fun (z : ℤ) => qdivP (z : ℚ) (D : ℚ)
  have hcoeff_bnd : ∀ k : ℕ,
      listSize ((coeffProg k).run O) ≤ nfB_szCoeff KA Kd Ki X ∧ (coeffProg k).cost O ≤ nfB_cStep K₀ KA Kd Ki X := by
    intro k
    have hpk_getD : ∀ pk ∈ polys, approxSize (pk.getD k (0, 0)) ≤ nfB_wP KA X := fun pk hpk => by
      by_cases hk : k < pk.length
      · rw [List.getD_eq_getElem _ _ hk]; exact hpolys_sz pk hpk _ (List.getElem_mem hk)
      · rw [List.getD_eq_default _ _ (by omega), approxSize_zero]
        dsimp only [nfB_wP]; omega
    set rs := polys.map fun pk => cmul ((D : ℚ), (0 : ℚ)) (pk.getD k (0, 0))
    have hrs_run : (polys.mapM fun pk => cmulP ((D : ℚ), (0 : ℚ)) (pk.getD k (0, 0))).run O = rs := by
      rw [Prog.run_mapM]; congr 1; funext pk; exact run_cmulP hO _ _
    have hrs_len : rs.length ≤ X := by simp [rs, hpolys_len]
    have hrs_sz : ∀ r ∈ rs, approxSize r ≤ 4 * (nfB_wD Kd X + nfB_wP KA X) := fun r hr => by
      obtain ⟨pk, hpk, rfl⟩ := List.mem_map.1 hr
      have h1 := hpk_getD pk hpk
      exact (approxSize_cmul_le _ _).trans (by omega)
    have hrs_cost : (polys.mapM fun pk => cmulP ((D : ℚ), (0 : ℚ)) (pk.getD k (0, 0))).cost O ≤
        X * (6 * (K₀ * (2 * (nfB_wD Kd X + nfB_wP KA X) + 2) ^ K₀)) := by
      refine (cost_mapM_le O _ polys fun pk hpk => ?_).trans (Nat.mul_le_mul_right _ hpolys_len)
      refine (cost_le_of_allQ_size O hK₀ _ (S := 2 * (nfB_wD Kd X + nfB_wP KA X)) ?_).trans ?_
      · refine allQ_mono O (fun q hq => ?_) _ (allQ_cmulP_approxSize hO ((D : ℚ), (0 : ℚ)) _)
        have := hpk_getD pk hpk
        omega
      · rw [queries_cmulP]
    set L := (lagrangeInterpP vs rs).run O
    have hL_pair := hKi vs rs (nfB_W_L KA Kd X)
      (fun v hv => (hvs_sz v hv).trans (by dsimp only [nfB_W_L]; omega))
      (fun r hr => (hrs_sz r hr).trans (by dsimp only [nfB_W_L]; omega))
    have hL_sz : ∀ z ∈ L, approxSize z ≤ nfB_wL KA Kd Ki X := fun z hz => by
      refine (hL_pair.1 z hz).trans ?_
      dsimp only [nfB_wL]
      exact Nat.mul_le_mul_left Ki (Nat.pow_le_pow_left (by omega) Ki)
    have hL_cost : (lagrangeInterpP vs rs).cost O ≤ nfB_wL KA Kd Ki X := by
      refine hL_pair.2.trans ?_
      dsimp only [nfB_wL]
      exact Nat.mul_le_mul_left Ki (Nat.pow_le_pow_left (by omega) Ki)
    have hL_len : L.length ≤ X := by
      rw [show L = lagrangeInterp vs rs from run_lagrangeInterpP hO vs rs]
      exact (length_lagrangeInterp_le vs rs).trans hvs_len
    set uk := (roundListP L).run O
    have huk_def : uk = L.map fun z => round z.1 := run_roundListP hO L
    have huk_len : uk.length ≤ X := by rw [huk_def, List.length_map]; exact hL_len
    have huk_bits : ∀ u ∈ uk, bitLen u ≤ nfB_wL KA Kd Ki X + 1 := fun u hu => by
      rw [huk_def, List.mem_map] at hu
      obtain ⟨z, hz, rfl⟩ := hu
      have := hL_sz z hz
      unfold approxSize at this
      exact (bitLen_round_le z.1).trans (by omega)
    have huk_cost : (roundListP L).cost O ≤ X * (K₀ * (nfB_wL KA Kd Ki X + 2) ^ K₀) := by
      refine (cost_le_of_allQ_size O hK₀ _ ?_).trans (Nat.mul_le_mul_right _ ?_)
      · rw [roundListP, allQ_mapM]
        intro z hz
        change Query.size (.prim (.qround z.1)) ≤ nfB_wL KA Kd Ki X ∧ True
        have := hL_sz z hz
        unfold approxSize at this
        exact ⟨by simp only [Query.size, PrimOp.size]; omega, trivial⟩
      · rw [queries_roundListP]; exact hL_len
    have hdiv_cost : (uk.mapM fun (z : ℤ) => qdivP (z : ℚ) (D : ℚ)).cost O ≤
        X * (K₀ * (nfB_wL KA Kd Ki X + 3 + nfB_wD Kd X + 2) ^ K₀) := by
      refine (cost_mapM_le O (fun (z : ℤ) => qdivP (z : ℚ) (D : ℚ)) uk fun u hu => ?_).trans
        (Nat.mul_le_mul_right _ huk_len)
      refine (cost_le_of_allQ_size O hK₀ _ (S := nfB_wL KA Kd Ki X + 3 + nfB_wD Kd X) ?_).trans ?_
      · simp only [allQ_qdivP, Query.size, PrimOp.size]
        rw [ratSize_intCast, ratSize_intCast]
        have := huk_bits u hu
        dsimp only [nfB_wD]; omega
      · rw [queries_qdivP, one_mul]
    have hdiv_sz : listSize ((uk.mapM fun (z : ℤ) => qdivP (z : ℚ) (D : ℚ)).run O) ≤
        nfB_szCoeff KA Kd Ki X := by
      have hrun_div : (uk.mapM fun (z : ℤ) => qdivP (z : ℚ) (D : ℚ)).run O =
          uk.map fun (z : ℤ) => (z : ℚ) / (D : ℚ) := by
        rw [Prog.run_mapM]; congr 1; funext z; exact run_qdivP hO _ _
      rw [hrun_div]
      unfold listSize
      have hsum := List.sum_le_length_nsmul ((uk.map fun (z : ℤ) => (z : ℚ) / (D : ℚ)).map ratSize)
        (nfB_wL KA Kd Ki X + 3 + nfB_wD Kd X) fun r hr => by
          rw [List.mem_map] at hr
          obtain ⟨q, hq, rfl⟩ := hr
          rw [List.mem_map] at hq
          obtain ⟨u, hu, rfl⟩ := hq
          have := ratSize_div_q_le (u : ℚ) (D : ℚ)
          rw [ratSize_intCast, ratSize_intCast] at this
          have := huk_bits u hu
          dsimp only [nfB_wD]; omega
      rw [List.length_map, List.length_map, smul_eq_mul] at hsum
      have hmul := Nat.mul_le_mul_right (nfB_wL KA Kd Ki X + 3 + nfB_wD Kd X) huk_len
      dsimp only [nfB_szCoeff]; omega
    constructor
    · simp only [coeffProg, Prog.run_bind, hrs_run]
      exact hdiv_sz
    · have hst_cost : (stepsP (conjPairs.length * (M + 1))).cost O ≤ (X * (X + 1)) * (K₀ * 3 ^ K₀) := by
        refine (cost_stepsP hK₀ _).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hcp_len (by omega)))
      simp only [coeffProg, Prog.cost_bind, hrs_run]
      change (stepsP (conjPairs.length * (M + 1))).cost O +
        ((polys.mapM fun pk => cmulP ((D : ℚ), (0 : ℚ)) (pk.getD k (0, 0))).cost O +
          ((lagrangeInterpP vs rs).cost O +
            ((roundListP L).cost O +
              (uk.mapM fun (z : ℤ) => qdivP (z : ℚ) (D : ℚ)).cost O))) ≤ nfB_cStep K₀ KA Kd Ki X
      dsimp only [nfB_cStep]
      omega
  have hcoeffs_cost : ((List.range M).mapM coeffProg).cost O ≤ X * nfB_cStep K₀ KA Kd Ki X := by
    refine (cost_mapM_le O coeffProg (List.range M) fun k _ => (hcoeff_bnd k).2).trans ?_
    rw [List.length_range]
    exact Nat.mul_le_mul_right _ hM
  constructor
  · have hrun : (symPolyNFP f a K conjPairs).run O =
        ((List.range M).map fun k => (coeffProg k).run O) ++ [[(1 : ℚ)]] := by
      simp only [symPolyNFP, Prog.run_bind, Prog.run_pure']
      rw [hpolys_run, Prog.run_mapM]
    rw [hrun, listSize_append_singleton]
    have hlist1 : listSize [(1 : ℚ)] = 5 := by simp [listSize, ratSize, bitLen]
    have hsum := List.sum_le_length_nsmul
      (((List.range M).map fun k => (coeffProg k).run O).map listSize)
      (nfB_szCoeff KA Kd Ki X) fun s hs => by
        rw [List.mem_map] at hs
        obtain ⟨c_k, hc_k, rfl⟩ := hs
        rw [List.mem_map] at hc_k
        obtain ⟨k, _, rfl⟩ := hc_k
        exact (hcoeff_bnd k).1
    rw [List.length_map, List.length_map, List.length_range, smul_eq_mul] at hsum
    have hmul := Nat.mul_le_mul_right (nfB_szCoeff KA Kd Ki X) hM
    refine le_trans ?_ hKX
    dsimp only [nfB_G]
    omega
  · have hsteps1 : (stepsP (f.natDegree + inSize f a + K.size + conjMeasure conjPairs)).cost O ≤
        X * (K₀ * 3 ^ K₀) :=
      cost_stepsP hK₀ X
    have hsteps2 : (stepsP (stepCost * (c.length + 1))).cost O ≤
        (X * (KA * (X + nfB_E' X + 2) ^ KA + X + 1)) * (K₀ * 3 ^ K₀) := by
      refine (cost_stepsP hK₀ _).trans (Nat.mul_le_mul_right _ ?_)
      exact Nat.mul_le_mul hstepCost_le (by omega)
    simp only [symPolyNFP, Prog.cost_bind, Prog.cost_pure']
    rw [hpolys_run]
    change (stepsP (f.natDegree + inSize f a + K.size + conjMeasure conjPairs)).cost O +
      ((discrP K.μ).cost O + ((labApproxP f a P).cost O +
        ((stepsP (stepCost * (c.length + 1))).cost O +
          ((conjPairs.mapM fun p => prodLinP (p.2.map fun Q => Q.evalApprox P y)).cost O +
            (((List.range M).mapM coeffProg).cost O + 0))))) ≤ Kc * (X + 2) ^ Kc
    refine le_trans ?_ hKX
    dsimp only [nfB_G]
    omega

end Cost

end GaloisGroups.E2E.Primitive

