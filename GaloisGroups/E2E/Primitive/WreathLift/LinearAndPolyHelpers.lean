import Mathlib
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.RelNF
import GaloisGroups.E2E.Primitive.SymPolyNF
import GaloisGroups.E2E.Primitive.WreathLift.AlgebraicLemmas
import GaloisGroups.E2E.Primitive.WreathLift.GroupHelpers
import GaloisGroups.E2E.Primitive.WreathLift.LinearAndPolyHelpersBase

/-!
# Computable mod-`p` linear algebra and `NFPoly` evaluation/interpolation helpers

This module implements:
1. `modPRankSolveP` and `modPKernelBasisP`: computable `𝔽_p` Gaussian elimination and
   nullspace basis over `ZMod p`.
2. `qevalCP`, `nfPolyEvalAtP`, `interpQPolyP`, `roundNFPolyP`: computable `NFPoly` evaluation
   at complex dyadic approximations and Lagrange/rounding reconstruction.
-/

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 2. Computable `NFPoly` evaluation and interpolation (`nfPolyEvalAtP`, `interpQPolyP`, `roundNFPolyP`) -/

section NFPolyEvalAndInterp

/-- Pure Horner evaluation of a rational polynomial `cs : List ℚ` at `z : ℚ × ℚ`. -/
def qevalC : List ℚ → ℚ × ℚ → ℚ × ℚ
  | [], _ => (0, 0)
  | c :: cs, z => cadd (c, 0) (cmul z (qevalC cs z))

/-- Horner evaluation of a rational polynomial `cs : List ℚ` at `z : ℚ × ℚ`.

Uncharged local steps: constant-size bookkeeping per coefficient; each coefficient is charged via
`cmulP` and `caddP`. -/
def qevalCP (cs : List ℚ) (z : ℚ × ℚ) : GProg (ℚ × ℚ) :=
  match cs with
  | [] => pure (0, 0)
  | c :: cs => do
    let acc ← qevalCP cs z
    let p ← cmulP z acc
    caddP (c, 0) p

/-- Horner evaluation of `P : NFPoly` at `z : ℚ × ℚ` using `approxNFGenP K prec`.

Uncharged local steps: those of `approxNFGenP`, `qevalCP`, `cmulP`, and `caddP`. -/
def nfPolyEvalAtP (K : NFData) (P : NFPoly) (z : ℚ × ℚ) (prec : ℕ) : GProg (ℚ × ℚ) := do
  let θ ← approxNFGenP K prec
  let coeffs ← P.mapM fun c => qevalCP c θ
  coeffs.foldrM (fun c acc => do
    let p ← cmulP z acc
    caddP c p) (0, 0)

/-- Interpolate an integer/rational polynomial from approximate complex evaluations `(vs, rs)`.

Uncharged local steps: those of `lagrangeInterpP`, `roundListP`, and dividing by `D`. -/
def interpQPolyP (vs rs : List (ℚ × ℚ)) (D : ℤ) : GProg (List ℚ) := do
  let L ← lagrangeInterpP vs rs
  let zs ← roundListP L
  zs.mapM fun (z : ℤ) => qdivP (z : ℚ) (D : ℚ)

/-- Reconstruct an `NFPoly` from conjugate evaluations `vs` and coefficient values `rsList`
over `K`, dividing by `D = disc(K.μ)`.

Uncharged local steps: those of `lagrangeInterpP`, `roundListP`, and `qdivP`. -/
def roundNFPolyP (D : ℤ) (vs : List (ℚ × ℚ)) (rsList : List (List (ℚ × ℚ))) : GProg NFPoly :=
  rsList.mapM fun rs => interpQPolyP vs rs D

end NFPolyEvalAndInterp

/-! ### Computability checks (`#assert_computable`) -/

section ComputabilityChecks

/-- info: GaloisGroups.E2E.Primitive.qevalCP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.qevalCP

/-- info: GaloisGroups.E2E.Primitive.nfPolyEvalAtP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.nfPolyEvalAtP

/-- info: GaloisGroups.E2E.Primitive.interpQPolyP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.interpQPolyP

/-- info: GaloisGroups.E2E.Primitive.roundNFPolyP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.roundNFPolyP

end ComputabilityChecks

/-! ## 3. Correctness and cost theorems -/

section SpecsAndCosts

variable {O : GOracle}

/-! ### `nfPolyEvalAtP`, `interpQPolyP`, `roundNFPolyP` -/

private lemma ratSize_pos (q : ℚ) : 1 ≤ ratSize q := by
  simp only [ratSize, bitLen]
  omega

private lemma length_le_listSize (cs : List ℚ) : cs.length ≤ listSize cs := by
  induction cs with
  | nil => simp [listSize]
  | cons a l ih =>
    have ha := ratSize_pos a
    simp only [List.length_cons, listSize, List.map_cons, List.sum_cons] at ih ⊢
    omega

private lemma ratSize_mem_le_listSize {q : ℚ} {cs : List ℚ} (hq : q ∈ cs) :
    ratSize q ≤ listSize cs := by
  have := List.le_sum_of_mem (List.mem_map_of_mem hq (f := ratSize))
  simp only [listSize]
  omega

private lemma listSize_pos (cs : List ℚ) : 1 ≤ listSize cs := by
  simp only [listSize]; omega

private lemma length_le_nfPolySize (P : NFPoly) : P.length ≤ P.size := by
  induction P with
  | nil => simp [NFPoly.size]
  | cons a l ih =>
    have ha := listSize_pos a
    simp only [List.length_cons, NFPoly.size, List.map_cons, List.sum_cons] at ih ⊢
    omega

private lemma listSize_mem_le_nfPolySize {c : List ℚ} {P : NFPoly} (hc : c ∈ P) :
    listSize c ≤ P.size := by
  have := List.le_sum_of_mem (List.mem_map_of_mem hc (f := listSize))
  simp only [NFPoly.size]
  omega

private lemma flatten_length_le_nfPolySize (P : NFPoly) : P.flatten.length ≤ P.size := by
  induction P with
  | nil => simp [NFPoly.size]
  | cons a l ih =>
    have ha := length_le_listSize a
    simp only [List.flatten_cons, List.length_append, NFPoly.size, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem toC_qevalC (cs : List ℚ) (z : ℚ × ℚ) :
    toC (qevalC cs z) = aeval (toC z) (listToPoly cs) := by
  induction cs with
  | nil =>
    simp only [qevalC, listToPoly, toC, map_zero]
    apply Complex.ext <;> simp
  | cons c cs ih =>
    simp only [qevalC, listToPoly, toC_cadd, toC_cmul, ih, map_add, map_mul, aeval_C, aeval_X]
    apply Complex.ext <;> simp [toC]

theorem run_qevalCP {O : GOracle} (hO : Level0Spec O) (cs : List ℚ) (z : ℚ × ℚ) :
    (qevalCP cs z).run O = qevalC cs z := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [qevalCP, Prog.run_bind, ih, run_cmulP hO, run_caddP hO, qevalC]

private lemma cSmall_qevalC {D W : ℕ} {z : ℚ × ℚ} (hz : CSmall D 1 W z) :
    ∀ (cs : List ℚ), (∀ c ∈ cs, CSmall D 1 W (c, 0)) →
      CSmall D (cs.length + 1) ((cs.length + 1) * (W + 2)) (qevalC cs z)
  | [], _ => ⟨small_zero _ _ _, small_zero _ _ _⟩
  | c :: cs, hcs => by
    have ih := cSmall_qevalC hz cs fun x hx => hcs x (List.mem_cons_of_mem _ hx)
    have hc := hcs c List.mem_cons_self
    have hp := hz.cmul ih
    have hm_le : max (W + (cs.length + 1) * (W + 2) + 1) W + 1 ≤ (cs.length + 2) * (W + 2) := by
      have : (cs.length + 2) * (W + 2) = (cs.length + 1) * (W + 2) + W + 2 := by ring
      have : max (W + (cs.length + 1) * (W + 2) + 1) W ≤ (cs.length + 1) * (W + 2) + W + 1 :=
        max_le (by omega) (by omega)
      omega
    have h1 := hc.mono (Nat.le_add_right 1 (cs.length + 1))
      (le_max_right (W + (cs.length + 1) * (W + 2) + 1) W)
    have h2 := hp.mono le_rfl (le_max_left (W + (cs.length + 1) * (W + 2) + 1) W)
    simpa [qevalC, List.length_cons, Nat.add_assoc] using (h1.cadd h2).mono (by omega) hm_le

private lemma allQ_qevalCP (hO : Level0Spec O) {D W d : ℕ} (hD : 0 < D) (hDd : D ≤ 2 ^ d)
    {z : ℚ × ℚ} (hz : CSmall D 1 W z) :
    ∀ (cs : List ℚ), (∀ c ∈ cs, CSmall D 1 W (c, 0)) →
      (qevalCP cs z).AllQ O fun q =>
        q.size ≤ 20 * (cs.length + 1) * (W + 2 * d + 8) := by
  intro cs hcs
  induction cs with
  | nil => trivial
  | cons c cs ih =>
    have hc := hcs c List.mem_cons_self
    have ih_q := ih fun x hx => hcs x (List.mem_cons_of_mem _ hx)
    have ih_cs := cSmall_qevalC hz cs fun x hx => hcs x (List.mem_cons_of_mem _ hx)
    have hp_cs := hz.cmul ih_cs
    have hmul_q := allQ_cmulP hO hD hDd hz ih_cs
    simp only [qevalCP, allQ_bind, run_qevalCP hO, run_cmulP hO]
    refine ⟨allQ_mono O (fun q hq => ?_) _ ih_q,
      allQ_mono O (fun q hq => ?_) _ hmul_q,
      allQ_mono O (fun q hq => ?_) _ (allQ_caddP hO hD hDd
        (hc.mono (by omega) (le_max_right (W + (cs.length + 1) * (W + 2) + 1) W))
        (hp_cs.mono le_rfl (le_max_left (W + (cs.length + 1) * (W + 2) + 1) W)))⟩
    · simp only [List.length_cons]
      refine hq.trans ?_
      gcongr; omega
    · simp only [List.length_cons]
      refine hq.trans ?_
      have h1 : W + (cs.length + 1) * (W + 2) + 2 * ((1 + (cs.length + 1)) * d) + 4 ≤
          (cs.length + 2) * (W + 2 * d + 8) := by
        have hW2 : W ≤ W + 2 := Nat.le_add_right W 2
        have hcs1 : W + (cs.length + 1) * (W + 2) ≤ (cs.length + 2) * (W + 2) := by
          calc W + (cs.length + 1) * (W + 2)
              ≤ (W + 2) + (cs.length + 1) * (W + 2) := Nat.add_le_add_right hW2 _
            _ = (cs.length + 2) * (W + 2) := by ring
        have h2d : 2 * ((1 + (cs.length + 1)) * d) = (cs.length + 2) * (2 * d) := by ring
        have h4 : 4 ≤ (cs.length + 2) * 4 := Nat.le_mul_of_pos_left _ (by omega)
        calc W + (cs.length + 1) * (W + 2) + 2 * ((1 + (cs.length + 1)) * d) + 4
            ≤ (cs.length + 2) * (W + 2) + (cs.length + 2) * (2 * d) + (cs.length + 2) * 4 :=
              Nat.add_le_add (Nat.add_le_add hcs1 (le_of_eq h2d)) h4
          _ ≤ (cs.length + 2) * (W + 2 * d + 8) := by
              have hm : W + 2 + 2 * d + 4 ≤ W + 2 * d + 8 := by omega
              calc (cs.length + 2) * (W + 2) + (cs.length + 2) * (2 * d) + (cs.length + 2) * 4
                  = (cs.length + 2) * (W + 2 + 2 * d + 4) := by ring
                _ ≤ (cs.length + 2) * (W + 2 * d + 8) := Nat.mul_le_mul_left _ hm
      calc 2 * (W + (cs.length + 1) * (W + 2) + 2 * ((1 + (cs.length + 1)) * d) + 4)
          ≤ 2 * ((cs.length + 2) * (W + 2 * d + 8)) := Nat.mul_le_mul_left 2 h1
        _ ≤ 20 * (cs.length + 1 + 1) * (W + 2 * d + 8) := by
            have hle : 2 * (cs.length + 2) ≤ 20 * (cs.length + 1 + 1) := by omega
            calc 2 * ((cs.length + 2) * (W + 2 * d + 8))
                = (2 * (cs.length + 2)) * (W + 2 * d + 8) := by ring
              _ ≤ (20 * (cs.length + 1 + 1)) * (W + 2 * d + 8) := Nat.mul_le_mul_right _ hle
              _ = 20 * (cs.length + 1 + 1) * (W + 2 * d + 8) := by ring
    · simp only [List.length_cons]
      rw [max_eq_left (by omega)] at hq
      refine hq.trans ?_
      have h1 : W + (cs.length + 1) * (W + 2) + 1 ≤ (cs.length + 2) * (W + 2) := by
        calc W + (cs.length + 1) * (W + 2) + 1
            ≤ (W + 2) + (cs.length + 1) * (W + 2) := by omega
          _ = (cs.length + 2) * (W + 2) := by ring
      have h2d : 2 * ((1 + (cs.length + 1)) * d) ≤ 4 * (cs.length + 2) * d := by
        calc 2 * ((1 + (cs.length + 1)) * d)
            = 2 * (cs.length + 2) * d := by ring
          _ ≤ 4 * (cs.length + 2) * d := by gcongr; omega
      have h4 : 4 ≤ 4 * (cs.length + 2) := by omega
      calc 2 * (W + (cs.length + 1) * (W + 2) + 1 + 2 * ((1 + (cs.length + 1)) * d) + 4)
          ≤ 2 * ((cs.length + 2) * (W + 2) + 4 * (cs.length + 2) * d + 4 * (cs.length + 2)) :=
            Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.add_le_add h1 h2d) h4)
        _ = 2 * ((cs.length + 2) * (W + 4 * d + 6)) := by ring
        _ ≤ 2 * ((cs.length + 2) * (2 * (W + 2 * d + 8))) := by
            gcongr; omega
        _ ≤ 20 * (cs.length + 1 + 1) * (W + 2 * d + 8) := by
            calc 2 * ((cs.length + 2) * (2 * (W + 2 * d + 8)))
                = (4 * (cs.length + 2)) * (W + 2 * d + 8) := by ring
              _ ≤ (20 * (cs.length + 1 + 1)) * (W + 2 * d + 8) := by gcongr; omega
              _ = 20 * (cs.length + 1 + 1) * (W + 2 * d + 8) := by ring

theorem cost_qevalCP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (cs : List ℚ) (z : ℚ × ℚ),
      (qevalCP cs z).cost O ≤ K * (listSize cs + approxSize z + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hq_gen : ∀ (l : List ℚ) (z : ℚ × ℚ), (qevalCP l z).queries O = 8 * l.length := by
    intro l z
    induction l with
    | nil => simp [qevalCP]
    | cons c l ih =>
      rw [qevalCP]
      simp only [Prog.queries_bind, queries_cmulP, queries_caddP, List.length_cons]
      rw [ih]
      omega
  refine ⟨8 * K₀ * 200 ^ K₀ + 2 * K₀ + 8, fun cs z => ?_⟩
  set W := listSize cs + approxSize z + 2
  set ls : List (ℚ × ℚ) := z :: cs.map fun c => (c, 0)
  have hls_sz : ∀ w ∈ ls, approxSize w ≤ W := fun w hw => by
    rcases List.mem_cons.1 hw with rfl | hw
    · omega
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hw
      have hc_sz : ratSize c ≤ listSize cs := ratSize_mem_le_listSize hc
      have h0 : ratSize 0 = 3 := by decide
      have hz_ge : 2 ≤ approxSize z := by simp only [approxSize, ratSize, bitLen]; omega
      simp only [approxSize]
      rw [h0]
      omega
  have hD_pos : 0 < listDen ls := listDen_pos ls
  have hD_le : listDen ls ≤ 2 ^ (2 * ls.length * W) := listDen_le ls hls_sz
  have hz_cs : CSmall (listDen ls) 1 W z := cSmall_of_mem_listDen ls hls_sz List.mem_cons_self
  have hcs_cs : ∀ c ∈ cs, CSmall (listDen ls) 1 W (c, 0) := fun c hc =>
    cSmall_of_mem_listDen ls hls_sz (List.mem_cons_of_mem _ (List.mem_map_of_mem hc))
  have hallQ := allQ_qevalCP hO hD_pos hD_le hz_cs cs hcs_cs
  have hq : (qevalCP cs z).queries O = 8 * cs.length := hq_gen cs z
  have hcs_len : cs.length ≤ listSize cs := length_le_listSize cs
  have hls_len : ls.length ≤ W := by simp [ls]; omega
  have hcost := (cost_le_of_allQ_size O hK₀ _ hallQ).trans (Nat.mul_le_mul_right _ (by rw [hq]))
  have hbound : 20 * (cs.length + 1) * (W + 2 * (2 * ls.length * W) + 8) + 2 ≤ 200 * W ^ 3 := by
    have hcs_w : cs.length + 1 ≤ W := by omega
    have hW1 : 1 ≤ W := by omega
    have hW2 : 2 ≤ W := by omega
    have hsq1 : W + 8 ≤ 5 * W ^ 2 := by nlinarith
    have hsq2 : 4 * ls.length * W ≤ 4 * W ^ 2 := by nlinarith
    have hsum_w : W + 2 * (2 * ls.length * W) + 8 ≤ 9 * W ^ 2 := by
      calc W + 2 * (2 * ls.length * W) + 8
          = (W + 8) + 4 * ls.length * W := by ring
        _ ≤ 5 * W ^ 2 + 4 * W ^ 2 := Nat.add_le_add hsq1 hsq2
        _ = 9 * W ^ 2 := by ring
    have hcube1 : 20 * (cs.length + 1) * (W + 2 * (2 * ls.length * W) + 8) ≤ 180 * W ^ 3 := by
      calc 20 * (cs.length + 1) * (W + 2 * (2 * ls.length * W) + 8)
          ≤ 20 * W * (9 * W ^ 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 20 hcs_w) hsum_w
        _ = 180 * W ^ 3 := by ring
    have h1cube : 1 ≤ W ^ 3 := Nat.one_le_pow 3 W hW1
    omega
  have hW1 : 1 ≤ W := by omega
  set K := 8 * K₀ * 200 ^ K₀ + 2 * K₀ + 8
  have hk_exp : 3 * K₀ + 1 ≤ K := by
    have : 1 ≤ 200 ^ K₀ := Nat.one_le_pow _ _ (by omega)
    dsimp only [K]
    nlinarith
  have hk_coef : 8 * K₀ * 200 ^ K₀ ≤ K := by omega
  calc (qevalCP cs z).cost O
      ≤ 8 * cs.length * (K₀ * (20 * (cs.length + 1) * (W + 2 * (2 * ls.length * W) + 8) + 2) ^ K₀) := hcost
    _ ≤ 8 * cs.length * (K₀ * (200 * W ^ 3) ^ K₀) := by gcongr
    _ ≤ 8 * W * (K₀ * (200 ^ K₀ * (W ^ 3) ^ K₀)) := by
        rw [mul_pow]; gcongr; omega
    _ = 8 * K₀ * 200 ^ K₀ * W ^ (3 * K₀ + 1) := by rw [← pow_mul]; ring
    _ ≤ K * W ^ K := Nat.mul_le_mul hk_coef (Nat.pow_le_pow_right hW1 hk_exp)

private lemma cSmall_foldr_eval {D W : ℕ} {z : ℚ × ℚ} (hz : CSmall D 1 W z) :
    ∀ (cs : List (ℚ × ℚ)), (∀ c ∈ cs, CSmall D 1 W c) →
      CSmall D (cs.length + 1) ((cs.length + 1) * (W + 2))
        (cs.foldr (fun c acc => cadd c (cmul z acc)) (0, 0))
  | [], _ => ⟨small_zero _ _ _, small_zero _ _ _⟩
  | c :: cs, hcs => by
    have ih := cSmall_foldr_eval hz cs fun x hx => hcs x (List.mem_cons_of_mem _ hx)
    have hc := hcs c List.mem_cons_self
    have hp := hz.cmul ih
    have hm_le : max (W + (cs.length + 1) * (W + 2) + 1) W + 1 ≤ (cs.length + 2) * (W + 2) := by
      have : (cs.length + 2) * (W + 2) = (cs.length + 1) * (W + 2) + W + 2 := by ring
      have : max (W + (cs.length + 1) * (W + 2) + 1) W ≤ (cs.length + 1) * (W + 2) + W + 1 :=
        max_le (by omega) (by omega)
      omega
    have h1 := hc.mono (Nat.le_add_right 1 (cs.length + 1))
      (le_max_right (W + (cs.length + 1) * (W + 2) + 1) W)
    have h2 := hp.mono le_rfl (le_max_left (W + (cs.length + 1) * (W + 2) + 1) W)
    simpa [List.foldr_cons, List.length_cons, Nat.add_assoc] using (h1.cadd h2).mono (by omega) hm_le

private lemma run_foldr_eval (hO : Level0Spec O) (z : ℚ × ℚ) (cs : List (ℚ × ℚ)) :
    (cs.foldrM (fun c acc => do let p ← cmulP z acc; caddP c p) (0, 0)).run O =
      cs.foldr (fun c acc => cadd c (cmul z acc)) (0, 0) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldrM_cons, Prog.run_bind, ih, run_cmulP hO, run_caddP hO, List.foldr_cons]

theorem nfPolyEvalAtP_spec {O : GOracle} (hO : Level0Spec O) (K_nf : NFData) (P : NFPoly)
    (z : ℚ × ℚ) (prec : ℕ) :
    let θ := (approxNFGenP K_nf prec).run O
    toC ((nfPolyEvalAtP K_nf P z prec).run O) =
      ((P.map fun c => aeval (toC θ) (listToPoly c)).foldr (fun c acc => c + toC z * acc) 0) := by
  intro θ
  simp only [nfPolyEvalAtP, Prog.run_bind]
  have hcoeffs : (P.mapM fun c => qevalCP c θ).run O = P.map fun c => qevalC c θ := by
    rw [Prog.run_mapM]
    congr 1; funext c; exact run_qevalCP hO c θ
  rw [hcoeffs, run_foldr_eval hO z]
  have hfold : ∀ (l : List (List ℚ)),
      toC ((l.map fun c => qevalC c θ).foldr (fun c acc => cadd c (cmul z acc)) (0, 0)) =
      (l.map fun c => aeval (toC θ) (listToPoly c)).foldr (fun c acc => c + toC z * acc) 0 := by
    intro l
    induction l with
    | nil => simp [toC]; apply Complex.ext <;> simp
    | cons c l ih =>
      simp only [List.map_cons, List.foldr_cons, toC_cadd, toC_cmul, ih, toC_qevalC]
  exact hfold P

theorem cost_nfPolyEvalAtP {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (K_nf : NFData) (P : NFPoly) (z : ℚ × ℚ) (prec : ℕ),
      (nfPolyEvalAtP K_nf P z prec).cost O ≤
        K * (K_nf.size + P.size + approxSize z + prec + 2) ^ K := by
  obtain ⟨Ka, hKa⟩ := approxNFGen_size_cost hO hA
  obtain ⟨Kq, hKq⟩ := cost_qevalCP hO
  obtain ⟨K₀, hK₀⟩ := hO.cost
  set C := max (max Ka Kq) K₀ + 2
  refine ⟨10 * C * (200 * (C + 2)) ^ C + C ^ 2 + 12 * C + 12, fun K_nf P z prec => ?_⟩
  set X := K_nf.size + P.size + approxSize z + prec + 2
  have hX1 : 1 ≤ X := by omega
  simp only [nfPolyEvalAtP, Prog.cost_bind]
  set θ := (approxNFGenP K_nf prec).run O
  have hθ := hKa K_nf prec
  have hθ_sz : approxSize θ ≤ C * X ^ C := by
    have hpow : (K_nf.size + prec + 2) ^ Ka ≤ X ^ C :=
      (Nat.pow_le_pow_left (by omega) Ka).trans (Nat.pow_le_pow_right hX1 (by omega))
    have hKaC : Ka ≤ C := (le_max_left Ka Kq).trans ((le_max_left _ K₀).trans (by omega))
    exact hθ.1.trans (Nat.mul_le_mul hKaC hpow)
  have h1 : (approxNFGenP K_nf prec).cost O ≤ C * X ^ C := by
    have hpow : (K_nf.size + prec + 2) ^ Ka ≤ X ^ C :=
      (Nat.pow_le_pow_left (by omega) Ka).trans (Nat.pow_le_pow_right hX1 (by omega))
    have hKaC : Ka ≤ C := (le_max_left Ka Kq).trans ((le_max_left _ K₀).trans (by omega))
    exact hθ.2.trans (Nat.mul_le_mul hKaC hpow)
  have hP_len : P.length ≤ P.size := length_le_nfPolySize P
  have hP_mem : ∀ c ∈ P, listSize c ≤ P.size := fun _ hc => listSize_mem_le_nfPolySize hc
  have h2 : (P.mapM fun c => qevalCP c θ).cost O ≤ P.length * (C * (P.size + C * X ^ C + 2) ^ C) := by
    refine (cost_mapM_le O (fun c => qevalCP c θ) P fun c hc => ?_).trans (le_rfl)
    refine (hKq c θ).trans ?_
    have hKqC : Kq ≤ C := (le_max_right Ka Kq).trans ((le_max_left _ K₀).trans (by omega))
    have hcsz := hP_mem c hc
    have hpow := (Nat.pow_le_pow_left (by omega : listSize c + approxSize θ + 2 ≤ P.size + C * X ^ C + 2) Kq).trans
      (Nat.pow_le_pow_right (by omega) hKqC)
    exact Nat.mul_le_mul hKqC hpow
  set ls : List (ℚ × ℚ) := z :: θ :: P.flatten.map fun q => (q, 0)
  set Wls := C * X ^ C + P.size + approxSize z + 2
  have hls_sz : ∀ w ∈ ls, approxSize w ≤ Wls := fun w hw => by
    rcases List.mem_cons.1 hw with rfl | hw
    · omega
    · rcases List.mem_cons.1 hw with rfl | hw
      · omega
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hw
        have hq_sz : ratSize q ≤ P.size := by
          rw [List.mem_flatten] at hq
          obtain ⟨c, hc, hqc⟩ := hq
          have hcs := hP_mem c hc
          have hqc' : ratSize q ≤ listSize c := ratSize_mem_le_listSize hqc
          omega
        have h0 : ratSize 0 = 3 := by decide
        have hz_ge : 2 ≤ approxSize z := by simp only [approxSize, ratSize, bitLen]; omega
        simp only [approxSize]
        rw [h0]
        omega
  have hD_pos : 0 < listDen ls := listDen_pos ls
  have hD_le : listDen ls ≤ 2 ^ (2 * ls.length * Wls) := listDen_le ls hls_sz
  have hz_cs : CSmall (listDen ls) 1 Wls z := cSmall_of_mem_listDen ls hls_sz List.mem_cons_self
  have hθ_cs : CSmall (listDen ls) 1 Wls θ :=
    cSmall_of_mem_listDen ls hls_sz (List.mem_cons_of_mem _ List.mem_cons_self)
  have hq_cs : ∀ c ∈ P, ∀ q ∈ c, CSmall (listDen ls) 1 Wls (q, 0) := fun c hc q hq =>
    cSmall_of_mem_listDen ls hls_sz (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map_of_mem (List.mem_flatten.2 ⟨c, hc, hq⟩))))
  have hcoeffs_run : (P.mapM fun c => qevalCP c θ).run O = P.map fun c => qevalC c θ := by
    rw [Prog.run_mapM]; congr 1; funext c; exact run_qevalCP hO c θ
  rw [hcoeffs_run]
  set coeffs := P.map fun c => qevalC c θ
  have hcs_coeff : ∀ c ∈ coeffs, CSmall (listDen ls) (P.size + 1) ((P.size + 1) * (Wls + 2)) c := by
    intro c hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
    have hps := hP_mem p hp
    have hplen : p.length ≤ P.size := (length_le_listSize p).trans hps
    exact (cSmall_qevalC hθ_cs p (hq_cs p hp)).mono (by omega) (Nat.mul_le_mul_right _ (by omega))
  set Wc := (P.size + 1) * (Wls + 2)
  have hWls_le : Wls ≤ Wc :=
    (Nat.le_add_right Wls 2).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hz_wc : CSmall (listDen ls) 1 Wc z := hz_cs.mono le_rfl hWls_le
  have hfold_cs : ∀ (l : List (ℚ × ℚ)), (∀ c ∈ l, CSmall (listDen ls) (P.size + 1) Wc c) →
      CSmall (listDen ls) (l.length * (P.size + 2) + 1) (l.length * (Wc + 2) + 1)
        (l.foldr (fun c acc => cadd c (cmul z acc)) (0, 0)) := by
    intro l
    induction l with
    | nil => intro _; exact ⟨small_zero _ _ _, small_zero _ _ _⟩
    | cons a l ih =>
      intro hl
      have ihl := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      have ha := hl a List.mem_cons_self
      have hp := hz_wc.cmul ihl
      have hlen1 : (a :: l).length = l.length + 1 := rfl
      let r := max (P.size + 1) (1 + (l.length * (P.size + 2) + 1))
      let w := Wc + (l.length * (Wc + 2) + 1) + 1
      have h1 : CSmall (listDen ls) r w a := ha.mono (le_max_left _ _) (by omega : Wc ≤ w)
      have h2 : CSmall (listDen ls) r w
          (cmul z (l.foldr (fun c acc => cadd c (cmul z acc)) (0, 0))) :=
        hp.mono (le_max_right _ _) le_rfl
      have hr_le : r ≤ (a :: l).length * (P.size + 2) + 1 := by
        have hlen_pos : 1 ≤ l.length + 1 := by omega
        have hP : P.size + 2 ≤ (l.length + 1) * (P.size + 2) := by
          calc P.size + 2 = 1 * (P.size + 2) := (one_mul _).symm
            _ ≤ (l.length + 1) * (P.size + 2) := Nat.mul_le_mul_right _ hlen_pos
        dsimp only [r]
        rw [hlen1, Nat.succ_mul]
        omega
      have hm_le : w + 1 ≤ (a :: l).length * (Wc + 2) + 1 := by
        have hlen_pos : 1 ≤ l.length + 1 := by omega
        have hW : Wc + 2 ≤ (l.length + 1) * (Wc + 2) := by
          calc Wc + 2 = 1 * (Wc + 2) := (one_mul _).symm
            _ ≤ (l.length + 1) * (Wc + 2) := Nat.mul_le_mul_right _ hlen_pos
        dsimp only [w]
        rw [hlen1, Nat.succ_mul]
        omega
      simpa only [List.foldr_cons] using (h1.cadd h2).mono hr_le hm_le
  have hfold_allQ : ∀ (l : List (ℚ × ℚ)), (∀ c ∈ l, CSmall (listDen ls) (P.size + 1) Wc c) →
      (l.foldrM (fun c acc => do let p ← cmulP z acc; caddP c p) (0, 0)).AllQ O fun q =>
        q.size ≤ 20 * (l.length + 1) * (P.size + 2) * (Wc + 2 * (2 * ls.length * Wls) + 8) := by
    intro l
    induction l with
    | nil => intro _; trivial
    | cons a l ih =>
      intro hl
      have ihl_q := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      have ihl_cs := hfold_cs l fun x hx => hl x (List.mem_cons_of_mem _ hx)
      have ha := hl a List.mem_cons_self
      have hp_cs := hz_wc.cmul ihl_cs
      have ha_rank : P.size + 1 ≤ (l.length + 1) * (P.size + 2) + 1 := by
        have h1pos : 1 ≤ l.length + 1 := by omega
        calc P.size + 1 ≤ 1 * (P.size + 2) := by rw [one_mul]; omega
          _ ≤ (l.length + 1) * (P.size + 2) := Nat.mul_le_mul_right _ h1pos
          _ ≤ (l.length + 1) * (P.size + 2) + 1 := Nat.le_add_right _ _
      have hp_rank : 1 + (l.length * (P.size + 2) + 1) ≤ (l.length + 1) * (P.size + 2) + 1 := by
        rw [Nat.succ_mul]; omega
      simp only [List.foldrM_cons, allQ_bind, run_foldr_eval hO, run_cmulP hO]
      refine ⟨allQ_mono O (fun q hq => ?_) _ ihl_q,
        allQ_mono O (fun q hq => ?_) _ (allQ_cmulP hO hD_pos hD_le hz_wc ihl_cs),
        allQ_mono O (fun q hq => ?_) _ (allQ_caddP hO hD_pos hD_le
          (ha.mono ha_rank (le_max_right _ _))
          (hp_cs.mono hp_rank (le_max_left _ _)))⟩
      · simp only [List.length_cons]
        refine hq.trans ?_
        gcongr; omega
      · simp only [List.length_cons]
        have hlen_l1 : 1 + (l.length * (P.size + 2) + 1) ≤ (l.length + 1) * (P.size + 2) := by
          rw [Nat.succ_mul]; omega
        have h1_w : Wc + (l.length * (Wc + 2) + 1) + 1 ≤ (l.length + 2) * (Wc + 2) := by
          rw [show l.length + 2 = 2 + l.length from by omega, Nat.add_mul]; omega
        have hP2 : 1 ≤ P.size + 2 := by omega
        have hl1 : 1 ≤ l.length + 2 := by omega
        calc q.size
            ≤ 2 * (Wc + (l.length * (Wc + 2) + 1) + 2 * ((1 + (l.length * (P.size + 2) + 1)) * (2 * ls.length * Wls)) + 4) := hq
          _ ≤ 2 * ((l.length + 2) * (Wc + 2) + 2 * (((l.length + 1) * (P.size + 2)) * (2 * ls.length * Wls)) + 4) := by
              gcongr; omega
          _ ≤ 2 * ((l.length + 2) * (P.size + 2) * Wc + (l.length + 2) * (P.size + 2) * (2 * (2 * ls.length * Wls)) +
                (l.length + 2) * (P.size + 2) * 8) := by
              have hA : (l.length + 2) * (Wc + 2) ≤ (l.length + 2) * (P.size + 2) * Wc + 2 * (l.length + 2) := by
                calc (l.length + 2) * (Wc + 2) = (l.length + 2) * 1 * Wc + 2 * (l.length + 2) := by ring
                  _ ≤ (l.length + 2) * (P.size + 2) * Wc + 2 * (l.length + 2) := by gcongr
              have hB : 2 * (((l.length + 1) * (P.size + 2)) * (2 * ls.length * Wls)) ≤
                  (l.length + 2) * (P.size + 2) * (2 * (2 * ls.length * Wls)) := by
                calc 2 * (((l.length + 1) * (P.size + 2)) * (2 * ls.length * Wls))
                    = (l.length + 1) * (P.size + 2) * (2 * (2 * ls.length * Wls)) := by ring
                  _ ≤ (l.length + 2) * (P.size + 2) * (2 * (2 * ls.length * Wls)) := by gcongr; omega
              have hC : 2 * (l.length + 2) + 4 ≤ (l.length + 2) * (P.size + 2) * 8 := by
                calc 2 * (l.length + 2) + 4 ≤ 2 * (l.length + 2) + 4 * (l.length + 2) := by gcongr; omega
                  _ = (l.length + 2) * 1 * 6 := by ring
                  _ ≤ (l.length + 2) * (P.size + 2) * 8 := by gcongr; omega
              omega
          _ ≤ 20 * (l.length + 1 + 1) * (P.size + 2) * (Wc + 2 * (2 * ls.length * Wls) + 8) := by
              have hfact : (l.length + 2) * (P.size + 2) * Wc +
                  (l.length + 2) * (P.size + 2) * (2 * (2 * ls.length * Wls)) +
                  (l.length + 2) * (P.size + 2) * 8 =
                  (l.length + 1 + 1) * (P.size + 2) * (Wc + 2 * (2 * ls.length * Wls) + 8) := by ring
              rw [hfact]
              calc 2 * ((l.length + 1 + 1) * (P.size + 2) * (Wc + 2 * (2 * ls.length * Wls) + 8))
                  ≤ 20 * ((l.length + 1 + 1) * (P.size + 2) * (Wc + 2 * (2 * ls.length * Wls) + 8)) :=
                    Nat.mul_le_mul_right _ (by omega)
                _ = 20 * (l.length + 1 + 1) * (P.size + 2) * (Wc + 2 * (2 * ls.length * Wls) + 8) := by ring
      · rw [max_eq_left (by omega)] at hq
        simp only [List.length_cons]
        have hlen_l1 : (l.length + 1) * (P.size + 2) + 1 ≤ (l.length + 2) * (P.size + 2) := by
          have h1' : (l.length + 1) * (P.size + 2) + 1 ≤ (l.length + 1) * (P.size + 2) + (P.size + 2) := by omega
          calc (l.length + 1) * (P.size + 2) + 1
              ≤ (l.length + 1) * (P.size + 2) + (P.size + 2) := h1'
            _ = (l.length + 2) * (P.size + 2) := by ring
        have h1_w : Wc + (l.length * (Wc + 2) + 1) + 1 ≤ (l.length + 2) * (Wc + 2) := by
          rw [show l.length + 2 = 2 + l.length from by omega, Nat.add_mul]; omega
        have hP2 : 1 ≤ P.size + 2 := by omega
        calc q.size
            ≤ 2 * (Wc + (l.length * (Wc + 2) + 1) + 1 + 2 * (((l.length + 1) * (P.size + 2) + 1) * (2 * ls.length * Wls)) + 4) := hq
          _ ≤ 2 * ((l.length + 2) * (Wc + 2) + 2 * (((l.length + 2) * (P.size + 2)) * (2 * ls.length * Wls)) + 4) := by
              gcongr
          _ ≤ 2 * ((l.length + 2) * (P.size + 2) * Wc + (l.length + 2) * (P.size + 2) * (2 * (2 * ls.length * Wls)) +
                (l.length + 2) * (P.size + 2) * 8) := by
              have hA : (l.length + 2) * (Wc + 2) ≤ (l.length + 2) * (P.size + 2) * Wc + 2 * (l.length + 2) := by
                calc (l.length + 2) * (Wc + 2) = (l.length + 2) * 1 * Wc + 2 * (l.length + 2) := by ring
                  _ ≤ (l.length + 2) * (P.size + 2) * Wc + 2 * (l.length + 2) := by gcongr
              have hB : 2 * (((l.length + 2) * (P.size + 2)) * (2 * ls.length * Wls)) =
                  (l.length + 2) * (P.size + 2) * (2 * (2 * ls.length * Wls)) := by ring
              have hC : 2 * (l.length + 2) + 4 ≤ (l.length + 2) * (P.size + 2) * 8 := by
                calc 2 * (l.length + 2) + 4 ≤ 2 * (l.length + 2) + 4 * (l.length + 2) := by gcongr; omega
                  _ = (l.length + 2) * 1 * 6 := by ring
                  _ ≤ (l.length + 2) * (P.size + 2) * 8 := by gcongr; omega
              omega
          _ ≤ 20 * (l.length + 1 + 1) * (P.size + 2) * (Wc + 2 * (2 * ls.length * Wls) + 8) := by
              have hfact : (l.length + 2) * (P.size + 2) * Wc +
                  (l.length + 2) * (P.size + 2) * (2 * (2 * ls.length * Wls)) +
                  (l.length + 2) * (P.size + 2) * 8 =
                  (l.length + 1 + 1) * (P.size + 2) * (Wc + 2 * (2 * ls.length * Wls) + 8) := by ring
              rw [hfact]
              calc 2 * ((l.length + 1 + 1) * (P.size + 2) * (Wc + 2 * (2 * ls.length * Wls) + 8))
                  ≤ 20 * ((l.length + 1 + 1) * (P.size + 2) * (Wc + 2 * (2 * ls.length * Wls) + 8)) :=
                    Nat.mul_le_mul_right _ (by omega)
                _ = 20 * (l.length + 1 + 1) * (P.size + 2) * (Wc + 2 * (2 * ls.length * Wls) + 8) := by ring
  have hfold_q : ∀ (l : List (ℚ × ℚ)),
      (l.foldrM (fun c acc => do let p ← cmulP z acc; caddP c p) (0, 0)).queries O = 8 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [List.foldrM_cons, ih, queries_cmulP, queries_caddP]; omega
  have h3_allQ := hfold_allQ coeffs hcs_coeff
  have hls_len : ls.length ≤ P.size + 2 := by
    have hflat_len : P.flatten.length ≤ P.size := flatten_length_le_nfPolySize P
    have hls_eq : ls.length = P.flatten.length + 2 := by
      simp only [ls, List.length_cons, List.length_map]
    omega
  have hcoeffs_len : coeffs.length = P.length := List.length_map _
  have h3 := (cost_le_of_allQ_size O hK₀ _ h3_allQ).trans
    (Nat.mul_le_mul_right _ (by rw [hfold_q, hcoeffs_len]))
  have hWls_X : Wls ≤ (C + 2) * X ^ C := by
    have hpx : P.size + approxSize z + 2 ≤ X := by omega
    have hxx : X ≤ X ^ C := Nat.le_self_pow (by omega) X
    calc Wls = C * X ^ C + (P.size + approxSize z + 2) := by dsimp only [Wls]; ring
      _ ≤ C * X ^ C + X := Nat.add_le_add_left hpx _
      _ ≤ C * X ^ C + X ^ C := Nat.add_le_add_left hxx _
      _ = (C + 1) * X ^ C := by ring
      _ ≤ (C + 2) * X ^ C := by gcongr; omega
  have hWc_X : Wc ≤ 2 * (C + 2) * X ^ (C + 1) := by
    have h1' : P.size + 1 ≤ X := by omega
    have h2' : Wls + 2 ≤ 2 * (C + 2) * X ^ C := by
      have h1x : 1 ≤ X ^ C := Nat.one_le_pow _ _ hX1
      have h2le : 2 ≤ (C + 2) * X ^ C := by
        calc 2 ≤ 2 * 1 := by omega
          _ ≤ (C + 2) * X ^ C := by gcongr; omega
      calc Wls + 2 ≤ (C + 2) * X ^ C + (C + 2) * X ^ C := Nat.add_le_add hWls_X h2le
        _ = 2 * (C + 2) * X ^ C := by ring
    calc Wc = (P.size + 1) * (Wls + 2) := rfl
      _ ≤ X * (2 * (C + 2) * X ^ C) := Nat.mul_le_mul h1' h2'
      _ = 2 * (C + 2) * X ^ (C + 1) := by ring
  have hsz_fold : 20 * (coeffs.length + 1) * (P.size + 2) * (Wc + 2 * (2 * ls.length * Wls) + 8) + 2 ≤
      200 * (C + 2) * X ^ (C + 3) := by
    have ha : coeffs.length + 1 ≤ X := by rw [hcoeffs_len]; omega
    have hb : P.size + 2 ≤ X := by omega
    have hc : ls.length ≤ X := by omega
    have hd : 1 ≤ X ^ (C + 1) := Nat.one_le_pow _ _ hX1
    have he : 4 * ls.length * Wls ≤ 4 * (C + 2) * X ^ (C + 1) := by
      calc 4 * ls.length * Wls ≤ 4 * X * ((C + 2) * X ^ C) := by gcongr
        _ = 4 * (C + 2) * X ^ (C + 1) := by ring
    have hf : Wc + 2 * (2 * ls.length * Wls) + 8 ≤ 9 * (C + 2) * X ^ (C + 1) := by
      have h8 : 8 ≤ 3 * (C + 2) * X ^ (C + 1) := by
        calc 8 ≤ 3 * 4 * 1 := by omega
          _ ≤ 3 * (C + 2) * X ^ (C + 1) := Nat.mul_le_mul (Nat.mul_le_mul_left 3 (by omega)) hd
      calc Wc + 2 * (2 * ls.length * Wls) + 8
          = Wc + 4 * ls.length * Wls + 8 := by ring
        _ ≤ 2 * (C + 2) * X ^ (C + 1) + 4 * (C + 2) * X ^ (C + 1) + 3 * (C + 2) * X ^ (C + 1) :=
            Nat.add_le_add (Nat.add_le_add hWc_X he) h8
        _ = 9 * (C + 2) * X ^ (C + 1) := by ring
    have h2le : 2 ≤ 20 * (C + 2) * X ^ (C + 3) := by
      have h2C : 2 ≤ C + 2 := by omega
      have h1x : 1 ≤ X ^ (C + 3) := Nat.one_le_pow _ _ hX1
      calc 2 ≤ 20 * 2 * 1 := by omega
        _ ≤ 20 * (C + 2) * X ^ (C + 3) := by gcongr
    calc 20 * (coeffs.length + 1) * (P.size + 2) * (Wc + 2 * (2 * ls.length * Wls) + 8) + 2
        ≤ 20 * X * X * (9 * (C + 2) * X ^ (C + 1)) + 2 := by gcongr
      _ = 180 * (C + 2) * X ^ (C + 3) + 2 := by ring
      _ ≤ 180 * (C + 2) * X ^ (C + 3) + 20 * (C + 2) * X ^ (C + 3) := Nat.add_le_add_left h2le _
      _ = 200 * (C + 2) * X ^ (C + 3) := by ring
  have hK₀C : K₀ ≤ C := by dsimp only [C]; omega
  have h2_fin : (P.mapM fun c => qevalCP c θ).cost O ≤
      C * (2 * C) ^ C * X ^ (C ^ 2 + 1) := by
    refine h2.trans ?_
    have hP_X : P.length ≤ X := by omega
    have hpow_base : P.size + C * X ^ C + 2 ≤ 2 * C * X ^ C := by
      have hps2 : P.size + 2 ≤ X := by omega
      have hxx : X ≤ X ^ C := Nat.le_self_pow (by omega) X
      have hc1 : 1 ≤ C := by omega
      have hxc : X ^ C ≤ C * X ^ C := Nat.le_mul_of_pos_left _ hc1
      have hsum : P.size + C * X ^ C + 2 ≤ C * X ^ C + C * X ^ C := by
        calc P.size + C * X ^ C + 2 = (P.size + 2) + C * X ^ C := by ring
          _ ≤ X + C * X ^ C := Nat.add_le_add_right hps2 _
          _ ≤ C * X ^ C + C * X ^ C := Nat.add_le_add_right (hxx.trans hxc) _
      generalize hXC : X ^ C = XC at hsum ⊢
      calc P.size + C * XC + 2 ≤ C * XC + C * XC := hsum
        _ = 2 * C * XC := by ring
    have hexp : C * C + 1 = C ^ 2 + 1 := by ring
    have hmul1 : P.length * (C * (P.size + C * X ^ C + 2) ^ C) ≤ X * (C * (2 * C * X ^ C) ^ C) := by
      gcongr
    refine hmul1.trans_eq ?_
    rw [mul_pow, ← pow_mul]
    have hsucc : X * (C * ((2 * C) ^ C * X ^ (C * C))) = C * (2 * C) ^ C * (X * X ^ (C * C)) := by
      generalize (2 * C) ^ C = CC
      generalize X ^ (C * C) = XCC
      ring
    rw [hsucc, ← pow_succ', hexp]
  have h3_fin : ((P.map fun c => qevalC c θ).foldrM (fun c acc => do let p ← cmulP z acc; caddP c p) (0, 0)).cost O ≤
      8 * C * (200 * (C + 2)) ^ C * X ^ (C ^ 2 + 3 * C + 1) := by
    refine h3.trans ?_
    have hP_X : P.length ≤ X := by omega
    have h1x : 1 ≤ (200 * (C + 2) * X ^ (C + 3)) := Nat.mul_pos (by omega) (Nat.pow_pos hX1)
    have hpow_K : (20 * (coeffs.length + 1) * (P.size + 2) * (Wc + 2 * (2 * ls.length * Wls) + 8) + 2) ^ K₀ ≤
        (200 * (C + 2) * X ^ (C + 3)) ^ C :=
      (Nat.pow_le_pow_left hsz_fold K₀).trans (Nat.pow_le_pow_right h1x hK₀C)
    have hexp : (C + 3) * C + 1 = C ^ 2 + 3 * C + 1 := by ring
    have hmul1 : 8 * P.length * (K₀ * (20 * (coeffs.length + 1) * (P.size + 2) * (Wc + 2 * (2 * ls.length * Wls) + 8) + 2) ^ K₀) ≤
        8 * X * (C * (200 * (C + 2) * X ^ (C + 3)) ^ C) := by
      gcongr
    refine hmul1.trans_eq ?_
    rw [mul_pow, ← pow_mul]
    have hsucc : 8 * X * (C * ((200 * (C + 2)) ^ C * X ^ ((C + 3) * C))) =
        8 * C * (200 * (C + 2)) ^ C * (X * X ^ ((C + 3) * C)) := by
      generalize (200 * (C + 2)) ^ C = BC
      generalize X ^ ((C + 3) * C) = XCC
      ring
    rw [hsucc, ← pow_succ', hexp]
  set K := 10 * C * (200 * (C + 2)) ^ C + C ^ 2 + 12 * C + 12
  have h2C_le : 2 * C ≤ 200 * (C + 2) := by omega
  have h2C_pow : (2 * C) ^ C ≤ (200 * (C + 2)) ^ C := Nat.pow_le_pow_left h2C_le C
  have he1 : C ≤ C ^ 2 + 3 * C + 1 := by omega
  have he2 : C ^ 2 + 1 ≤ C ^ 2 + 3 * C + 1 := by omega
  have he3 : C ^ 2 + 3 * C + 1 ≤ K := by
    dsimp only [K]
    omega
  have hp1 : X ^ C ≤ X ^ K := Nat.pow_le_pow_right hX1 (he1.trans he3)
  have hp2 : X ^ (C ^ 2 + 1) ≤ X ^ K := Nat.pow_le_pow_right hX1 (he2.trans he3)
  have hp3 : X ^ (C ^ 2 + 3 * C + 1) ≤ X ^ K := Nat.pow_le_pow_right hX1 he3
  have h123 : (approxNFGenP K_nf prec).cost O + ((P.mapM fun c => qevalCP c θ).cost O +
      ((P.map fun c => qevalC c θ).foldrM (fun c acc => do let p ← cmulP z acc; caddP c p) (0, 0)).cost O) ≤
      C * X ^ C + (C * (2 * C) ^ C * X ^ (C ^ 2 + 1) +
        8 * C * (200 * (C + 2)) ^ C * X ^ (C ^ 2 + 3 * C + 1)) :=
    Nat.add_le_add h1 (Nat.add_le_add h2_fin h3_fin)
  have h910 : 9 * C * (200 * (C + 2)) ^ C ≤ 10 * C * (200 * (C + 2)) ^ C :=
    Nat.mul_le_mul_right _ (by gcongr; omega)
  have hcoef_le : C + 9 * C * (200 * (C + 2)) ^ C ≤ K := by dsimp only [K]; omega
  have hpow_sum : C * X ^ C + (C * (2 * C) ^ C * X ^ (C ^ 2 + 1) +
      8 * C * (200 * (C + 2)) ^ C * X ^ (C ^ 2 + 3 * C + 1)) ≤
      C * X ^ K + (C * (200 * (C + 2)) ^ C * X ^ K +
        8 * C * (200 * (C + 2)) ^ C * X ^ K) :=
    Nat.add_le_add (Nat.mul_le_mul_left C hp1)
      (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left C h2C_pow) hp2)
        (Nat.mul_le_mul_left _ hp3))
  calc _
      ≤ C * X ^ C + (C * (2 * C) ^ C * X ^ (C ^ 2 + 1) +
          8 * C * (200 * (C + 2)) ^ C * X ^ (C ^ 2 + 3 * C + 1)) := h123
    _ ≤ C * X ^ K + (C * (200 * (C + 2)) ^ C * X ^ K +
          8 * C * (200 * (C + 2)) ^ C * X ^ K) := hpow_sum
    _ = (C + 9 * C * (200 * (C + 2)) ^ C) * X ^ K := by
        generalize (X ^ K) = XK
        ring
    _ ≤ K * X ^ K := Nat.mul_le_mul_right _ hcoef_le

theorem cost_interpQPolyP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (vs rs : List (ℚ × ℚ)) (D : ℤ) (W : ℕ),
      (∀ v ∈ vs, approxSize v ≤ W) → (∀ r ∈ rs, approxSize r ≤ W) →
      (interpQPolyP vs rs D).cost O ≤
        K * (vs.length + rs.length + W + bitLen D + 2) ^ K := by
  obtain ⟨Kl, hKl⟩ := lagrangeInterpP_cost hO
  obtain ⟨K₀, hK₀⟩ := hO.cost
  set C := max Kl K₀ + 2
  refine ⟨2 * C * (4 * C) ^ C + C ^ 2 + 10 * C + 10, fun vs rs D W hvs hrs => ?_⟩
  simp only [interpQPolyP, Prog.cost_bind]
  set N := vs.length + rs.length + W + bitLen D + 2
  have hN1 : 1 ≤ N := by omega
  have hM : vs.length + rs.length + W + 2 ≤ N := by omega
  have h1 := hKl vs rs W hvs hrs
  set L := (lagrangeInterpP vs rs).run O
  have hL_run : L = lagrangeInterp vs rs := by
    simpa [L] using run_lagrangeInterpP hO vs rs
  have hL_len : L.length ≤ vs.length := hL_run ▸ length_lagrangeInterp_le vs rs
  have hL_sz : ∀ z ∈ L, approxSize z ≤ C * N ^ C := fun z hz => by
    have hKlC : Kl ≤ C := (le_max_left Kl K₀).trans (by omega)
    exact (h1.1 z hz).trans (Nat.mul_le_mul hKlC ((Nat.pow_le_pow_left hM Kl).trans (Nat.pow_le_pow_right hN1 hKlC)))
  have hc1 : (lagrangeInterpP vs rs).cost O ≤ C * N ^ C := by
    have hKlC : Kl ≤ C := (le_max_left Kl K₀).trans (by omega)
    exact h1.2.trans (Nat.mul_le_mul hKlC ((Nat.pow_le_pow_left hM Kl).trans (Nat.pow_le_pow_right hN1 hKlC)))
  have hc2 : (roundListP L).cost O ≤ L.length * (K₀ * (C * N ^ C + 2) ^ K₀) := by
    refine (cost_le_of_allQ_size O hK₀ _ ?_).trans (Nat.mul_le_mul_right _ ?_)
    · rw [roundListP, allQ_mapM]
      intro z hz
      have hzs := hL_sz z hz
      unfold approxSize at hzs
      change Query.size (.prim (.qround z.1)) ≤ C * N ^ C ∧ True
      exact ⟨by simp only [Query.size, PrimOp.size]; omega, trivial⟩
    · rw [queries_roundListP]
  set zs := (roundListP L).run O
  have hzs_def : zs = L.map fun z => round z.1 := run_roundListP hO L
  have hzs_len : zs.length ≤ vs.length := by rw [hzs_def, List.length_map]; exact hL_len
  have hzs_bits : ∀ u ∈ zs, bitLen u ≤ C * N ^ C + 1 := fun u hu => by
    rw [hzs_def, List.mem_map] at hu
    obtain ⟨z, hz, rfl⟩ := hu
    have hzs := hL_sz z hz
    unfold approxSize at hzs
    exact (bitLen_round_le z.1).trans (by omega)
  have hc3 : (zs.mapM fun (z : ℤ) => qdivP (z : ℚ) (D : ℚ)).cost O ≤
      zs.length * (K₀ * (C * N ^ C + bitLen D + 10) ^ K₀) := by
    refine (cost_mapM_le O (fun (z : ℤ) => qdivP (z : ℚ) (D : ℚ)) zs fun u hu => ?_).trans (le_rfl)
    refine (cost_le_of_allQ_size O hK₀ _ (S := C * N ^ C + bitLen D + 8) ?_).trans ?_
    · rw [allQ_qdivP]
      simp only [Query.size, PrimOp.size, ratSize_intCast]
      have hu_sz := hzs_bits u hu
      omega
    · simp only [queries_qdivP, one_mul]
      gcongr
  have hC1 : 1 ≤ C := by omega
  have hC_pow : C * N ^ C + bitLen D + 10 ≤ 4 * C * N ^ C := by
    have hbitN : bitLen D ≤ N := by omega
    have hN_le : N ≤ C * N ^ C := (Nat.le_mul_of_pos_left _ hC1).trans (Nat.mul_le_mul_left C (Nat.le_self_pow (by omega) N))
    have hN3 : 3 ≤ N := by
      have hbd : 1 ≤ bitLen D := by simp [bitLen]
      dsimp only [N]; omega
    have h18 : 10 ≤ C * N ^ C := by
      calc 10 ≤ 2 * 3 ^ 2 := by omega
        _ ≤ C * N ^ 2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hN3 2)
        _ ≤ C * N ^ C := Nat.mul_le_mul_left C (Nat.pow_le_pow_right hN1 (by omega))
    have h4eq : 4 * C * N ^ C = 4 * (C * N ^ C) := by ring
    rw [h4eq]
    omega
  have hK₀C : K₀ ≤ C := (le_max_right Kl K₀).trans (by omega)
  have hpow2 : (C * N ^ C + 2) ^ K₀ ≤ (4 * C * N ^ C) ^ C :=
    (Nat.pow_le_pow_left (by omega) K₀).trans (Nat.pow_le_pow_right (by omega) hK₀C)
  have hpow3 : (C * N ^ C + bitLen D + 10) ^ K₀ ≤ (4 * C * N ^ C) ^ C :=
    (Nat.pow_le_pow_left hC_pow K₀).trans (Nat.pow_le_pow_right (by omega) hK₀C)
  have h4c : (4 * C * N ^ C) ^ C = (4 * C) ^ C * N ^ (C ^ 2) := by
    have hexp : C * C = C ^ 2 := by ring
    rw [mul_pow, ← pow_mul, hexp]
  set K := 2 * C * (4 * C) ^ C + C ^ 2 + 10 * C + 10
  have he1 : C ≤ C ^ 2 + 1 := by nlinarith
  have he2 : C ^ 2 + 1 ≤ K := by
    have : 1 ≤ (4 * C) ^ C := Nat.one_le_pow _ _ (by omega)
    dsimp only [K]
    nlinarith
  have hp1 : N ^ C ≤ N ^ K := Nat.pow_le_pow_right hN1 (he1.trans he2)
  have hp2 : N ^ (C ^ 2 + 1) ≤ N ^ K := Nat.pow_le_pow_right hN1 he2
  have hL_N : L.length ≤ N := by omega
  have hzs_N : zs.length ≤ N := by omega
  have hC_pos : 1 ≤ (4 * C) ^ C := Nat.one_le_pow _ _ (by omega)
  have hc123 : (lagrangeInterpP vs rs).cost O +
      ((roundListP L).cost O + (zs.mapM fun (z : ℤ) => qdivP (z : ℚ) (D : ℚ)).cost O) ≤
      C * N ^ C + (L.length * (K₀ * (C * N ^ C + 2) ^ K₀) +
        zs.length * (K₀ * (C * N ^ C + bitLen D + 10) ^ K₀)) :=
    Nat.add_le_add hc1 (Nat.add_le_add hc2 hc3)
  have hKcoef : 2 * C * (4 * C) ^ C + C ≤ K := by dsimp only [K]; omega
  calc _
      ≤ C * N ^ C + (L.length * (K₀ * (C * N ^ C + 2) ^ K₀) +
          zs.length * (K₀ * (C * N ^ C + bitLen D + 10) ^ K₀)) := hc123
    _ ≤ C * N ^ C + (N * (C * ((4 * C) ^ C * N ^ (C ^ 2))) +
          N * (C * ((4 * C) ^ C * N ^ (C ^ 2)))) := by
        rw [← h4c]
        gcongr
    _ = C * N ^ C + 2 * C * (4 * C) ^ C * N ^ (C ^ 2 + 1) := by
        have hsucc : N * (C * ((4 * C) ^ C * N ^ (C ^ 2))) = C * (4 * C) ^ C * (N * N ^ (C ^ 2)) := by ring
        rw [hsucc, ← pow_succ']
        ring
    _ ≤ C * N ^ K + 2 * C * (4 * C) ^ C * N ^ K := by gcongr
    _ = (2 * C * (4 * C) ^ C + C) * N ^ K := by
        generalize (N ^ K) = NK
        ring
    _ ≤ K * N ^ K := Nat.mul_le_mul_right _ hKcoef

theorem cost_roundNFPolyP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (D : ℤ) (vs : List (ℚ × ℚ)) (rsList : List (List (ℚ × ℚ))) (W : ℕ),
      (∀ v ∈ vs, approxSize v ≤ W) → (∀ rs ∈ rsList, ∀ r ∈ rs, approxSize r ≤ W) →
      (roundNFPolyP D vs rsList).cost O ≤
        K * (vs.length + rsList.length + (rsList.map List.length).sum + W + bitLen D + 2) ^ K := by
  obtain ⟨Ki, hKi⟩ := cost_interpQPolyP hO
  refine ⟨Ki + 2, fun D vs rsList W hvs hrs => ?_⟩
  set N := vs.length + rsList.length + (rsList.map List.length).sum + W + bitLen D + 2
  have hN1 : 1 ≤ N := by omega
  simp only [roundNFPolyP]
  refine (cost_mapM_le (C := Ki * N ^ Ki) O (fun rs => interpQPolyP vs rs D) rsList fun rs hrs_mem => ?_).trans ?_
  · refine (hKi vs rs D W hvs (hrs rs hrs_mem)).trans ?_
    have hrs_len : rs.length ≤ (rsList.map List.length).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hrs_mem)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) Ki)
  · have hrl : rsList.length ≤ N := by omega
    calc rsList.length * (Ki * N ^ Ki) ≤ N * (Ki * N ^ Ki) := Nat.mul_le_mul_right _ hrl
      _ = Ki * N ^ (Ki + 1) := by ring
      _ ≤ (Ki + 2) * N ^ (Ki + 2) :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hN1 (by omega))

end SpecsAndCosts

end GaloisGroups.E2E.Primitive
